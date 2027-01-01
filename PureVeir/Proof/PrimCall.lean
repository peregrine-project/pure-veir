module

public import PureVeir.Proof.PrimArith
import all Veir.Data.LLVM.Int.Basic
import all Veir.Data.LLVM.Ptr.Basic
import all Veir.Interpreter.Memory

/-!
# Builtins that call one linked function, of any arity

The emitter compiles a builtin of the table `natCalls` to one call of the entry's symbol on all its
arguments, whether they are boxes or runtime number objects, as Lean's C back end calls the functions
of `lean.h` with borrowed arguments (`compileBuiltin`, `linkedBody`, `PureVeir/Compiler/Emit.lean`).
The entry `Nat.shiftLeft` has a short way before that call; `linkCode` (`PrimShl.lean`) is the emitted function
of an entry with this case.

* `Prim.stubFn name s ps rt` is the function that calls `s` on its arguments, for every signature, and
  `Prim.run_stub` its run;
* `linkedFn e` is the function that is one call of the symbol of the entry `e`;
* `primRes_call` inverts the λpure meaning of an entry: `e.ar` numbers, and the number `e.f` of them;
* `linked_spec` is the specification `PrimFnSpec` of `linkedFn e`, for every entry, from the field `calls` of `RtModels`;
* `callFn name g` is the case of two arguments, with any name.
-/

@[expose] public section

namespace PureVeir.Proof.Prim

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

/-! ## The function that calls one symbol, for every signature -/

/-- The parameters `x_i, x_{i+1}, …` at the representations `ps`. -/
def stubParams : Nat → List RTy → List MArg
  | _, [] => []
  | i, t :: ts => ("x" ++ toString i, t.mty) :: stubParams (i + 1) ts

/-- The function `name` that calls `s` on its arguments and returns the result. -/
def stubFn (name s : String) (ps : List RTy) (rt : RTy) : MFunc :=
  { name := name, params := ps.map RTy.mty, ret := rt.mty,
    blocks := [
      { label := "entry", args := stubParams 0 ps,
        ops := #[.call ("v" ++ toString ps.length) rt.mty s (stubParams 0 ps)],
        term := .ret ("v" ++ toString ps.length, rt.mty) }] }

theorem digitFree_x : DigitFree "x" := by
  intro c hc
  simp at hc
  subst hc; rfl

theorem stubParams_set (v : RuntimeValue) (i : Nat) (regs : Regs) :
    ∀ (ps : List RTy) (j : Nat), i < j →
      (stubParams j ps).mapM (fun a => (regs.set ("x" ++ toString i) v) a.1) =
        (stubParams j ps).mapM (fun a => regs a.1)
  | [], _, _ => rfl
  | t :: ts, j, h => by
    have hne : "x" ++ toString j ≠ "x" ++ toString i := fun he => by
      have := fresh_ne digitFree_x digitFree_x he; omega
    simp only [stubParams, List.mapM_cons, Regs.set_other _ _ hne,
      stubParams_set v i regs ts (j + 1) (by omega)]

/-- The parameters are bound to the arguments. -/
theorem stub_bind : ∀ (ps : List RTy) (args : List RuntimeValue) (i : Nat), ps.length = args.length →
    ∃ regs, bindArgs (stubParams i ps) args = some regs ∧
      (stubParams i ps).mapM (fun a => regs a.1) = some args
  | [], [], _, _ => ⟨_, rfl, rfl⟩
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | t :: ts, v :: vs, i, h => by
    obtain ⟨regs, h1, h2⟩ := stub_bind ts vs (i + 1) (by simpa using h)
    refine ⟨regs.set ("x" ++ toString i) v, by simp [stubParams, bindArgs, h1], ?_⟩
    simp only [stubParams, List.mapM_cons, Regs.set_same, stubParams_set v i regs ts (i + 1) (by omega),
      h2]
    rfl

/-- The run of `stubFn` at positive fuel is the call of the symbol in a new frame. -/
theorem run_stub (T : MTy → TypeAttr) (call : CallOracle) (k : Nat) (name s : String)
    (ps : List RTy) (rt : RTy) (m : MemoryState) (args : List RuntimeValue)
    (h : ps.length = args.length) :
    runFuncCFG T call (k + 1) (stubFn name s ps rt) args.toArray m =
      (call (sym s) args.toArray { m with depth := m.depth + 1 }) >>=
        fun r => match r.2.toList with
          | [rv] => .ok (r.1.popFrame m.depth, #[rv])
          | _ => .fail none := by
  obtain ⟨regs, h1, h2⟩ := stub_bind ps args 0 h
  simp only [runFuncCFG, stubFn, h1, runFrom, execOps, execOp, h2]
  rcases call (sym s) args.toArray { m with depth := m.depth + 1 } with _ | _ | ⟨m', rs⟩ <;>
    simp
  rcases h : rs.toList with _ | ⟨rv, _ | ⟨_, _⟩⟩ <;> simp [Regs.set]

end PureVeir.Proof.Prim

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

/-! ## The linked primitives of `natCalls` -/

/-- The signature of a linked primitive: objects. -/
abbrev linkedPs (e : NatCall) : List RTy := List.replicate e.ar .obj

/-- The call of the symbol of the linked primitive `e` on all its arguments: the emitted function of `e`, but for
    `Nat.shiftLeft`. -/
def linkedFn (e : NatCall) : MFunc := Prim.stubFn (mangle (nameStr e.name)) e.sym (linkedPs e) .obj

/-- The run of `linkedFn` on `e.ar` pointers. -/
theorem run_linked (T : MTy → TypeAttr) (call : CallOracle) (k : Nat) (e : NatCall) (m : MemoryState)
    (xs : List (Pointer × Nat)) (h : xs.length = e.ar) :
    runFuncCFG T call (k + 1) (linkedFn e) (linkArgs xs).toArray m =
      (call (sym e.sym) (linkArgs xs).toArray { m with depth := m.depth + 1 }) >>=
        fun r => match r.2.toList with
          | [rv] => .ok (r.1.popFrame m.depth, #[rv])
          | _ => .fail none :=
  Prim.run_stub T call k _ _ _ _ m _ (by simp [h])

/-- The call of the entry point `g` on two objects. -/
abbrev callFn (name g : String) : MFunc := Prim.stubFn name g [.obj, .obj] .obj

/-- The run of `callFn` at positive fuel is the call of the entry point in a new frame. -/
theorem run_call (T : MTy → TypeAttr) (call : CallOracle) (k : Nat) (name g : String)
    (m : MemoryState) (p q : Pointer) :
    runFuncCFG T call (k + 1) (callFn name g) #[.addr (.val p), .addr (.val q)] m =
      (call (sym g) #[.addr (.val p), .addr (.val q)] { m with depth := m.depth + 1 }) >>=
        fun r => match r.2.toList with
          | [rv] => .ok (r.1.popFrame m.depth, #[rv])
          | _ => .fail none :=
  Prim.run_stub T call k name g [.obj, .obj] .obj m [.addr (.val p), .addr (.val q)] rfl

/-- A run of `callFn` does not depend on its name. -/
theorem run_call_name (T : MTy → TypeAttr) (call : CallOracle) (k : Nat) (name name' g : String)
    (m : MemoryState) (p q : Pointer) :
    runFuncCFG T call (k + 1) (callFn name g) #[.addr (.val p), .addr (.val q)] m =
      runFuncCFG T call (k + 1) (callFn name' g) #[.addr (.val p), .addr (.val q)] m := by
  rw [run_call, run_call]

theorem impurePrims_call :
    ∀ e ∈ natCalls, impurePrims false e.name = (Mono.monoNatPrims false e.name).map ofMono := by
  simp only [natCalls, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  and_intros <;> rfl

theorem mapM_toMono_nats : ∀ {vs : List IVal} {ms : List Val} {ns : List Nat},
    vs.mapM toMono? = some ms → ms.mapM Val.nat? = some ns → vs = ns.map .num
  | [], ms, ns, h, h' => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h'
    subst h'; rfl
  | v :: vs, ms, ns, h, h' => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨x, hx, ms', hms, rfl⟩ := h
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h'
    obtain ⟨n, hn, ns', hns, rfl⟩ := h'
    cases x with
    | nat a => cases hn; rw [toMono_nat hx, mapM_toMono_nats hms hns]; rfl
    | _ => cases hn

/-- **The λpure meaning of a linked primitive**: it returns only on `e.ar` numbers, the number `e.f` of
    them. -/
theorem primRes_call {e : NatCall} (he : e ∈ natCalls) {vs : List IVal} {w : IVal}
    (h : primRes e.name vs = some w) :
    ∃ ns : List Nat, ns.length = e.ar ∧ vs = ns.map .num ∧ w = .num (e.f ns) := by
  simp only [primRes, impurePrims_call e he, Mono.monoNatPrims, natPrims_call e he, Option.map_some, ofMono,
    natN] at h
  split at h
  · rename_i hl
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨ms, hms, x, h, hw⟩ := h
    split at h
    · simp only [Option.map_map, Option.map_eq_some_iff, Function.comp_apply] at h
      obtain ⟨ns, hns, rfl⟩ := h
      have hv := mapM_toMono_nats hms hns
      exact ⟨ns, by rw [hl, hv]; simp, hv, ofMono_nat hw⟩
    · cases h
  · cases h

/-- The meaning on `e.ar` numbers. -/
theorem primRes_call_eq {e : NatCall} (he : e ∈ natCalls) {ns : List Nat} (hl : ns.length = e.ar) :
    primRes e.name (ns.map .num) = some (.num (e.f ns)) := by
  have h1 : ∀ ns : List Nat, (ns.map IVal.num).mapM toMono? = some (ns.map .nat) := by
    intro ns
    induction ns with
    | nil => rfl
    | cons n ns ih => simp [List.mapM_cons, toMono?, ih]
  have h2 : ∀ ns : List Nat, (ns.map Val.nat).mapM Val.nat? = some ns := by
    intro ns
    induction ns with
    | nil => rfl
    | cons n ns ih => simp [List.mapM_cons, Val.nat?, ih]
  simp only [primRes, impurePrims_call e he, Mono.monoNatPrims, natPrims_call e he, Option.map_some, ofMono,
    natN, List.length_map, hl, if_true, h1, Option.bind_eq_bind, Option.bind_some, h2]
  rfl

/-- Arguments related to numbers at the object representation are pointers that represent them. -/
theorem rvList_link {R : RtCtx} {m : MemoryState} : ∀ {ns : List Nat} {n : Nat} {args : List RuntimeValue},
    RvListT R m (List.replicate n .obj) (ns.map .num) args →
    ∃ xs : List (Pointer × Nat), args = linkArgs xs ∧ xs.map (·.2) = ns ∧
      ∀ x ∈ xs, NatObj R.nat m x.1.address.toNat x.2
  | [], _, args, h => by
    have : args = [] := List.eq_nil_of_length_eq_zero (by simpa using h.1.symm)
    exact ⟨[], this, rfl, by simp⟩
  | a :: ns, n, args, ⟨hl, hn, hr⟩ => by
    match args, n, hl, hn with
    | r :: rs, n + 1, hl, hn =>
      obtain ⟨p, rfl, hp⟩ := rv_obj_num (hr 0 (by simp) (by simp) (by simp))
      obtain ⟨xs, rfl, rfl, hx⟩ := rvList_link (n := n) (ns := ns) (args := rs)
        ⟨by simpa using hl, by simpa using hn, fun j h1 h2 h3 => by
          have := hr (j + 1) (by simpa using h1) (by simpa using h2) (by simpa using h3)
          simpa using this⟩
      refine ⟨(p, a) :: xs, rfl, rfl, fun x hx' => ?_⟩
      rcases List.mem_cons.mp hx' with rfl | hx'
      · exact hp
      · exact hx x hx'

/-- **The specification of a linked primitive**, of any arity, from the model of its symbol. -/
theorem linked_spec {e : NatCall} (he : e ∈ natCalls) (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T e.name (linkedPs e) .obj (linkedFn e) := by
  intro _ call _ hmod k m vs args w hinv hrl hres
  obtain ⟨ns, hns, rfl, rfl⟩ := primRes_call he hres
  obtain ⟨xs, rfl, rfl, hx⟩ := rvList_link hrl
  cases k with
  | zero => exact .inl (runFuncCFG_zero T call _ _ m)
  | succ k =>
    have hl : xs.length = e.ar := by simpa using hns
    rw [run_linked T call k e m xs hl]
    exact callRet_spec _ rv_num_mono
      (natRes_post (hmod.calls e he _ xs (heapInv_depth hinv _) hl
        fun x h => (hx x h).mono (extends_depth m _)))

end PureVeir.Proof
