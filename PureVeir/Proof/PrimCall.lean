module

public import PureVeir.Proof.PrimArith
import all Veir.Data.LLVM.Int.Basic
import all Veir.Data.LLVM.Ptr.Basic
import all Veir.Interpreter.Memory

/-!
# Builtins that call one runtime entry point: `Nat.pow`, `Nat.shiftLeft`, `Nat.gcd`, `Nat.log2`

The emitter compiles a builtin `f` of `natCallFn?` to one call of Lean's runtime entry point
`natCallFn? f` on both arguments, whether they are boxes or runtime number objects, as Lean's C
back end calls them (`compileBuiltin`, `PureVeir/Compiler/Emit.lean`): `Nat.pow` calls
`lean_nat_pow`, `Nat.shiftLeft` calls `lean_nat_shiftl` (`lean.h`:
`lean_obj_res lean_nat_pow(b_lean_obj_arg a1, b_lean_obj_arg a2)`, the same for
`lean_nat_shiftl`). `callFn name g` is the emitted function and `call_spec` its specification
`PrimFnSpec`, for every builtin `f` with a binary meaning `op` whose entry point meets the model
`NatFnAll` with `op`; `pow_spec`, `shiftLeft_spec` and `gcd_spec` are its instances, from the fields
`pow`, `shiftl` and `gcd` of `RtModels`. `call1Fn` and `log2_spec` are the unary case
(`natCall1Fn?`).
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

/-- The function the emitter emits for a builtin of `natCallFn?`: the call of the entry point `g`
    on the two arguments. -/
def callFn (name g : String) : MFunc :=
  { name := name, params := [.ptr, .ptr], ret := .ptr,
    blocks := [
      { label := "entry", args := [("x0", .ptr), ("x1", .ptr)],
        ops := #[.call "v2" .ptr g [("x0", .ptr), ("x1", .ptr)]],
        term := .ret ("v2", .ptr) }] }

set_option maxRecDepth 20000 in
/-- The run of `callFn` at positive fuel is the call of the entry point in a new frame. -/
theorem run_call (T : MTy → TypeAttr) (call : CallOracle) (k : Nat) (name g : String)
    (m : MemoryState) (p q : Pointer) :
    runFuncCFG T call (k + 1) (callFn name g) #[.addr (.val p), .addr (.val q)] m =
      (call (sym g) #[.addr (.val p), .addr (.val q)] { m with depth := m.depth + 1 }) >>=
        fun r => match r.2.toList with
          | [rv] => .ok (r.1.popFrame m.depth, #[rv])
          | _ => .fail none := by
  simp only [runFuncCFG, callFn]
  simp [bindArgs, runFrom, execOps, execOp, Regs.int, blockOf, bindInto, Regs.set, Id.run]
  rcases call (sym g) #[.addr (.val p), .addr (.val q)] { m with depth := m.depth + 1 } with
    _ | _ | ⟨m', rs⟩ <;> simp
  rcases h : rs.toList with _ | ⟨rv, _ | ⟨_, _⟩⟩ <;> simp [Regs.set]

/-- **The specification of a builtin that calls one entry point**: for a builtin `f` whose λpure
meaning is `op` on two numbers, from the model `NatFnAll` of its entry point `g` with `op`. -/
theorem call_spec (R : RtCtx) (T : MTy → TypeAttr) (f : Name) (g : String) (op : Nat → Nat → Nat)
    (hf0 : impurePrims false f = (Mono.monoNatPrims false f).map ofMono)
    (hf1 : natPrims false f = some (nat2 fun a b => .nat (op a b)))
    (hmodel : ∀ {N : NatRep} {E : CallOracle}, RtModels N E → NatFnAll N (E (sym g)) op) :
    PrimFnSpec R T f [.obj, .obj] .obj (callFn (mangle (nameStr f)) g) := by
  intro _ call _ hmod k m vs args w hinv hrl hres
  obtain ⟨a, b, rfl, hw⟩ := primRes_natPrims hf0 hf1 hres
  have hw' := ofMono_nat hw
  obtain ⟨p, q, rfl, hp0, hq0⟩ := rvList_num2 hrl
  cases k with
  | zero => exact .inl (runFuncCFG_zero T call _ _ m)
  | succ k =>
    show OkOrFail (runFuncCFG T call (k + 1) _ #[.addr (.val p), .addr (.val q)] m) _
    rw [run_call, hw']
    exact callRet_spec _ rv_num_mono
      (natRes_post (hmodel hmod _ p q a b (heapInv_depth hinv _) (hp0.mono (extends_depth m _))
        (hq0.mono (extends_depth m _))))

theorem impurePrims_pow :
    impurePrims false ``Nat.pow = (Mono.monoNatPrims false ``Nat.pow).map ofMono := rfl

theorem impurePrims_shiftLeft :
    impurePrims false ``Nat.shiftLeft = (Mono.monoNatPrims false ``Nat.shiftLeft).map ofMono := rfl

/-- **The emitted `Nat.pow`** (`lean_nat_pow`). -/
theorem pow_spec (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``Nat.pow [.obj, .obj] .obj (callFn (mangle (nameStr ``Nat.pow)) "lean_nat_pow") :=
  call_spec R T ``Nat.pow "lean_nat_pow" (· ^ ·) impurePrims_pow rfl (fun h => h.pow)

/-- **The emitted `Nat.shiftLeft`** (`lean_nat_shiftl`). -/
theorem shiftLeft_spec (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``Nat.shiftLeft [.obj, .obj] .obj
      (callFn (mangle (nameStr ``Nat.shiftLeft)) "lean_nat_shiftl") :=
  call_spec R T ``Nat.shiftLeft "lean_nat_shiftl" (· <<< ·) impurePrims_shiftLeft rfl
    (fun h => h.shiftl)

theorem impurePrims_gcd :
    impurePrims false ``Nat.gcd = (Mono.monoNatPrims false ``Nat.gcd).map ofMono := rfl

theorem impurePrims_log2 :
    impurePrims false ``Nat.log2 = (Mono.monoNatPrims false ``Nat.log2).map ofMono := rfl

/-- **The emitted `Nat.gcd`** (`lean_nat_gcd`). -/
theorem gcd_spec (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``Nat.gcd [.obj, .obj] .obj (callFn (mangle (nameStr ``Nat.gcd)) "lean_nat_gcd") :=
  call_spec R T ``Nat.gcd "lean_nat_gcd" Nat.gcd impurePrims_gcd rfl (fun h => h.gcd)

/-- The function the emitter emits for a builtin of `natCall1Fn?`: the call of the entry point `g` on
    the argument (`emit_Nat_log2` of `NatCallEmit.lean`). -/
def call1Fn (name g : String) : MFunc :=
  { name := name, params := [.ptr], ret := .ptr,
    blocks := [
      { label := "entry", args := [("x0", .ptr)],
        ops := #[.call "v1" .ptr g [("x0", .ptr)]],
        term := .ret ("v1", .ptr) }] }

/-- As `run_call`. -/
theorem run_call1 (T : MTy → TypeAttr) (call : CallOracle) (k : Nat) (name g : String)
    (m : MemoryState) (p : Pointer) :
    runFuncCFG T call (k + 1) (call1Fn name g) #[.addr (.val p)] m =
      (call (sym g) #[.addr (.val p)] { m with depth := m.depth + 1 }) >>=
        fun r => match r.2.toList with
          | [rv] => .ok (r.1.popFrame m.depth, #[rv])
          | _ => .fail none := by
  simp only [runFuncCFG, call1Fn]
  simp [bindArgs, runFrom, execOps, execOp, Regs.set]
  rcases call (sym g) #[.addr (.val p)] { m with depth := m.depth + 1 } with
    _ | _ | ⟨m', rs⟩ <;> simp
  rcases h : rs.toList with _ | ⟨rv, _ | ⟨_, _⟩⟩ <;> simp [Regs.set]

/-- As `primRes_natPrims`, for `Nat.log2`. -/
theorem primRes_log2 {vs : List IVal} {w : IVal} (h : primRes ``Nat.log2 vs = some w) :
    ∃ a, vs = [.num a] ∧ w = .num (Nat.log2 a) := by
  simp only [primRes, impurePrims_log2, Mono.monoNatPrims, natPrims, Option.map_some, ofMono,
    nat1] at h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨ms, hms, h⟩ := h
    match vs, hms with
    | [v], hms =>
      simp only [List.mapM_cons, List.mapM_nil, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at hms
      obtain ⟨x, hx, _, rfl, rfl⟩ := hms
      cases x with
      | nat a =>
        simp only [Option.map_some, Option.some.injEq] at h
        obtain ⟨y, rfl, h⟩ := h
        exact ⟨a, by rw [toMono_nat hx], ofMono_nat h⟩
      | _ => simp at h
  · cases h

/-- **The emitted `Nat.log2`** (`lean_nat_log2`). -/
theorem log2_spec (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``Nat.log2 [.obj] .obj
      (call1Fn (mangle (nameStr ``Nat.log2)) "lean_nat_log2") := by
  intro _ call _ hmod k m vs args w hinv hrl hres
  obtain ⟨a, rfl, rfl⟩ := primRes_log2 hres
  obtain ⟨hl, -, hr⟩ := hrl
  match args, hl with
  | [r0], _ =>
    obtain ⟨p, rfl, hp⟩ := rv_obj_num (hr 0 (by simp) (by simp) (by simp))
    cases k with
    | zero => exact .inl (runFuncCFG_zero T call _ _ m)
    | succ k =>
      show OkOrFail (runFuncCFG T call (k + 1) _ #[.addr (.val p)] m) _
      rw [run_call1]
      exact callRet_spec _ rv_num_mono
        (natRes_post (hmod.log2 _ p a (heapInv_depth hinv _) (hp.mono (extends_depth m _))))

end PureVeir.Proof
