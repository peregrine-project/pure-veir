module

public import PureVeir.Proof.RcLink.Typed
public import PureVeir.Proof.RCKnot
public import PureVeir.Proof.RCApplyLit
public import PureVeir.Proof.KnotPrimMask
import all Veir.Interpreter.Memory

/-!
# The counted knot is below VeIR's interpreter

* `RcHandlers M`: the two hypotheses on the runtime handlers of the parsed counted module `M`:
  `pg_alloc` is `pgAlloc`, `pg_free` is `pgFreeModel`. `rcHandlers_of_externals`: they hold when
  `M` has no body for the two symbols and binds them to these models.
* `sgRC fns`: the signatures of the module; `typedRC fns`: every function of the knot's table is
  typed (`fnTyB`), has its key as symbol, and returns a pointer if it has one parameter.
* `RcShaped M T fns`: the shapes of the parsed functions, for `pg_inc`, `pg_dec` and the table.
* `ovfOf M`: the function of `M` at `lean_nat_overflow_mul`, as the parameter `OvfRt` of the knot. The
  knot answers a call of it by this function where the result is good, and fails elsewhere (`ovfRt`), so
  **nothing is assumed about the function** (`OvfMulOK`, `Proof/RcNumRt/OvfMul.lean`).
* `knotRC_le_interp`: **a run of the counted knot that returns, on arguments of the callee's
  types, is VeIR's `interpretSym M`**, at every level and fuel.

`pg_inc` and `pg_dec` are the limit of their iterates in the model; a result of the limit is a
result of an iterate (`rcLim_ok`), so the proof is by induction on the iterate, inside the
induction on the level.
-/

@[expose] public section

namespace PureVeir.Proof.RcLink

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof

/-! ## The handlers -/

/-- **The hypotheses on the runtime handlers of the counted module.** -/
structure RcHandlers {vctx : WfIRContext OpCode} (M : ModuleEnv vctx) : Prop where
  alloc : ∀ a m, interpretSym M (sym "pg_alloc") a m = pgAlloc a m
  free : ∀ a m, interpretSym M (sym "pg_free") a m = pgFreeModel a m

theorem rcHandlers_of_externals {vctx : WfIRContext OpCode} {M : ModuleEnv vctx}
    (h1 : M.functions[sym "pg_alloc"]? = none) (h2 : M.externals (sym "pg_alloc") = some pgAlloc)
    (h3 : M.functions[sym "pg_free"]? = none) (h4 : M.externals (sym "pg_free") = some pgFreeModel) :
    RcHandlers M :=
  ⟨interpretSym_eq_external M h1 h2, interpretSym_eq_external M h3 h4⟩

/-- **The function of the module `M` at `lean_nat_overflow_mul`**, as the parameter of the knot. -/
@[reducible] def ovfOf {vctx : WfIRContext OpCode} (M : ModuleEnv vctx) : OvfRt :=
  ⟨interpretSym M (sym "lean_nat_overflow_mul")⟩

/-! ## Signatures -/

/-- The signatures of the four counted runtime functions. -/
def sgRt (s : ByteArray) : Option (List MTy × MTy) :=
  if s = sym "pg_inc" then some ([.ptr], .ptr)
  else if s = sym "pg_dec" then some ([.ptr], .ptr)
  else if s = sym "pg_free" then some ([.ptr], .ptr)
  else if s = sym "pg_alloc" then some ([.i 64], .ptr)
  else none

/-- The signatures of the counted module: the runtime functions, the table, the externals. -/
def sgRC (fns : List (ByteArray × Nat × MFunc)) (s : ByteArray) : Option (List MTy × MTy) :=
  match sgRt s with
  | some x => some x
  | none =>
    match fns.find? (fun q => q.1 == s) with
    | some q => some (q.2.2.params, q.2.2.ret)
    | none =>
      if s = sym "pg_unsupported" then some ([], .ptr)
      else (rtExterns.find? (fun e => sym e.name == s)).map fun e => (e.params, e.ret)

/-- The result types of the masked oracle for the functions of the counted module. -/
def tyRC (fns : List (ByteArray × Nat × MFunc)) (s : ByteArray) : Option MTy := (sgRC fns s).map (·.2)

/-- The runtime functions with a body. They use a dynamic `getelementptr` and (`pg_apply_1`) a call
    through a pointer; directly they call only the four functions of `sgRt`, which return pointers. -/
def rtBodies : List String := ["pg_inc", "pg_dec", "pg_apply_1"]

/-- `n` is three or more, and every function of the table with `n` parameters takes pointers and returns a pointer. In
    such a table `pg_apply_1` may call closures on `n` registers. A function with a scalar among its `n` parameters
    excludes the count `n` only. -/
def ptrN (fns : List (ByteArray × Nat × MFunc)) (n : Nat) : Bool :=
  decide (3 ≤ n) && fns.all fun q => decide (q.2.2.params.length ≠ n) ||
    (decide (q.2.2.params = List.replicate n .ptr) && decide (q.2.2.ret = .ptr))

theorem ptrN_three {fns : List (ByteArray × Nat × MFunc)} {n : Nat} (h : ptrN fns n = true) : 3 ≤ n := by
  simp only [ptrN, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1

/-- The signatures against which the function `fn` is checked. -/
def sgOf (fns : List (ByteArray × Nat × MFunc)) (fn : MFunc) : Sigs :=
  if fn.name ∈ rtBodies then ⟨sgRt, true, ptrN fns⟩ else ⟨sgRC fns, false, fun _ => false⟩

/-- The result types with which the shapes of `fn` are checked. -/
def tyFor (fns : List (ByteArray × Nat × MFunc)) (fn : MFunc) : ByteArray → Option MTy :=
  if fn.name ∈ rtBodies then tyPtrAll else tyRC fns

/-- **The typing check of the knot's table.** -/
def typedRC (fns : List (ByteArray × Nat × MFunc)) : Bool :=
  fns.all fun q => fnTyB (sgOf fns q.2.2) q.2.2 && decide (sym q.2.2.name = q.1) &&
    (decide (q.2.2.params.length ≠ 1) || (decide (q.2.2.params = [.ptr]) && decide (q.2.2.ret = .ptr)))

/-- The shapes of the parsed module: `pg_inc`, `pg_dec` and the functions of the table. -/
def RcShaped {vctx : WfIRContext OpCode} (M : ModuleEnv vctx) (T : MTy → TypeAttr)
    (fns : List (ByteArray × Nat × MFunc)) : Prop :=
  FuncShapedC M T (tyFor fns incFnLit) incFnLit ∧ FuncShapedC M T (tyFor fns decFnLit) decFnLit ∧
    ∀ q ∈ fns, FuncShapedC M T (tyFor fns q.2.2) q.2.2

theorem sgRt_ret {s : ByteArray} {ps : List MTy} {rt : MTy} (h : sgRt s = some (ps, rt)) : rt = .ptr := by
  unfold sgRt at h
  split at h
  · cases h; rfl
  · split at h
    · cases h; rfl
    · split at h
      · cases h; rfl
      · split at h
        · cases h; rfl
        · cases h

theorem sgRt_none {s : ByteArray} (h : sgRt s = none) : s ≠ sym "pg_inc" ∧ s ≠ sym "pg_dec" ∧
    s ≠ sym "pg_free" ∧ s ≠ sym "pg_alloc" := by
  unfold sgRt at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · exact ⟨‹_›, ‹_›, ‹_›, ‹_›⟩

theorem sgRC_of_rt {fns : List (ByteArray × Nat × MFunc)} {s : ByteArray} {x : List MTy × MTy}
    (h : sgRt s = some x) : sgRC fns s = some x := by
  unfold sgRC; rw [h]

/-! ## The two literals -/

/-- `pg_inc` and `pg_dec` call only the runtime functions. -/
theorem inc_typed (fns : List (ByteArray × Nat × MFunc)) : fnTyB (sgOf fns incFnLit) incFnLit = true := by
  have h : fnTyB ⟨sgRt, true, fun _ => false⟩ incFnLit = true := by decide +kernel
  unfold sgOf; rw [ite_eq_left (by decide)]; exact h
theorem dec_typed (fns : List (ByteArray × Nat × MFunc)) : fnTyB (sgOf fns decFnLit) decFnLit = true := by
  have h : fnTyB ⟨sgRt, true, fun _ => false⟩ decFnLit = true := by decide +kernel
  unfold sgOf; rw [ite_eq_left (by decide)]; exact h

variable {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {T : MTy → TypeAttr}
  {fns : List (ByteArray × Nat × MFunc)}

/-! ## One function -/

/-- The counted knot's relation to the interpreter. -/
abbrev Below (M : ModuleEnv vctx) (T : MTy → TypeAttr) (fns : List (ByteArray × Nat × MFunc))
    (c : CallOracle) : Prop := TyLe T ⟨sgRC fns, true, ptrN fns⟩ c (interpretSym M)

theorem mask_ok {ty : ByteArray → Option MTy} {s : ByteArray} {a : Array RuntimeValue} {m : MemoryState}
    {r : MemoryState × Array RuntimeValue} (h : interpretSym M s a m = .ok r)
    (hc : ∀ t, ty s = some t → RsConform T t r.2) : maskOracle M T ty s a m = .ok r := by
  obtain ⟨m', rs⟩ := r
  unfold maskOracle; rw [h]; simp only; rw [ite_eq_left hc]

/-- Below the interpreter, hence below its mask, for the functions without indirect calls. -/
theorem Below.mask {c : CallOracle} (h : Below M T fns c) :
    TyLe T ⟨sgRC fns, false, fun _ => false⟩ c (maskOracle M T (tyRC fns)) := by
  refine ⟨fun s ps rt a m r hs ha hr => ?_, fun h => (by cases h), fun h => (by cases h)⟩
  have hs' : sgRC fns s = some (ps, rt) := hs
  obtain ⟨h1, h2⟩ := h.dir s ps rt a m r hs' ha hr
  refine ⟨mask_ok h1 fun t ht => ?_, h2⟩
  simp only [tyRC, hs', Option.map_some, Option.some.injEq] at ht
  subst ht; exact h2

/-- The same for the runtime functions, whose callees all return pointers. -/
theorem Below.maskA {c : CallOracle} (h : Below M T fns c) :
    TyLe T ⟨sgRt, true, ptrN fns⟩ c (maskOracle M T tyPtrAll) := by
  refine ⟨fun s ps rt a m r hs ha hr => ?_, fun _ s v m r hv hr => ?_, fun _ s a m r h3 ha hr => ?_⟩
  · obtain ⟨h1, h2⟩ := h.dir s ps rt a m r (sgRC_of_rt hs) ha hr
    refine ⟨mask_ok h1 fun t ht => ?_, h2⟩
    cases ht; obtain rfl := sgRt_ret hs; exact h2
  · obtain ⟨h1, h2⟩ := h.ind rfl s v m r hv hr
    refine ⟨mask_ok h1 fun t ht => ?_, h2⟩
    cases ht; exact h2
  · obtain ⟨h1, h2⟩ := h.ind3 rfl s a m r h3 ha hr
    refine ⟨mask_ok h1 fun t ht => ?_, h2⟩
    cases ht; exact h2

/-- At a count that `ptrN` accepts, a function on that many pointers has these parameter types and returns a
    pointer. -/
theorem ptrN_sound {q : ByteArray × Nat × MFunc} (hq : q ∈ fns) {a : Array RuntimeValue} (h : ptrN fns a.size = true)
    (hs : a.size = q.2.2.params.length) (ha : ConfL T (List.replicate a.size .ptr) a.toList) :
    ConfL T q.2.2.params a.toList ∧ q.2.2.ret = .ptr := by
  rw [ptrN, Bool.and_eq_true] at h
  have h1 := List.all_eq_true.1 h.2 q hq
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h1
  rcases h1 with h1 | ⟨h1, h2⟩
  · exact absurd hs.symm h1
  · exact ⟨by rw [h1]; exact ha, h2⟩

/-- **One function**: with an oracle below the interpreter, a returning run of a typed function
    with its shapes in `M` is the interpreter's run. -/
theorem run_below (hT : TOK T) {c : CallOracle} (hc : Below M T fns c) {fn : MFunc}
    (hty : fnTyB (sgOf fns fn) fn = true) (hsh : FuncShapedC M T (tyFor fns fn) fn) {fuel : Nat}
    {a : Array RuntimeValue} {m : MemoryState} {r : MemoryState × Array RuntimeValue}
    (ha : ConfL T fn.params a.toList) (h : runFuncCFG T c fuel fn a m = .ok r) :
    interpretSym M (sym fn.name) a m = .ok r ∧ RsConform T fn.ret r.2 := by
  have hl := funcLinkMask_of_shaped hsh
  unfold sgOf at hty
  unfold tyFor at hl
  split at hty
  · rename_i hn
    rw [ite_eq_left hn] at hl
    obtain ⟨h1, h2⟩ := runFuncCFG_typed hT hc.maskA hty ha h
    exact ⟨hl a m fuel r ha.fit h1, h2⟩
  · rename_i hn
    rw [ite_eq_right hn] at hl
    obtain ⟨h1, h2⟩ := runFuncCFG_typed hT hc.mask hty ha h
    exact ⟨hl a m fuel r ha.fit h1, h2⟩

/-! ## The externals -/

theorem pgFree_conf (hT : TOK T) {a : Array RuntimeValue} {m : MemoryState}
    {r : MemoryState × Array RuntimeValue} (h : pgFreeModel a m = .ok r) : RsConform T .ptr r.2 := by
  unfold pgFreeModel at h
  split at h
  · split at h
    · cases h
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      subst hx; exact conforms_addr hT.ptr _
    · cases h
  · cases h

/-! ## The iterates and the limit -/

/-- What the outer oracle `E` has to satisfy: `Below` outside the four runtime symbols. -/
structure BelowE (M : ModuleEnv vctx) (T : MTy → TypeAttr) (fns : List (ByteArray × Nat × MFunc))
    (E : CallOracle) : Prop where
  dir : ∀ s ps rt a m r, sgRt s = none → sgRC fns s = some (ps, rt) → ConfL T ps a.toList →
    E s a m = .ok r → interpretSym M s a m = .ok r ∧ RsConform T rt r.2
  ind : ∀ s v m r, sgRt s = none → v.Conforms (T .ptr) → E s #[v] m = .ok r →
    interpretSym M s #[v] m = .ok r ∧ RsConform T .ptr r.2
  ind3 : ∀ s (a : Array RuntimeValue) m r, sgRt s = none → ptrN fns a.size = true →
    ConfL T (List.replicate a.size .ptr) a.toList → E s a m = .ok r →
    interpretSym M s a m = .ok r ∧ RsConform T .ptr r.2

/-- The arguments of a call of a runtime function: typed, or those of an indirect call. -/
def RtArgs (T : MTy → TypeAttr) (ps : List MTy) (a : Array RuntimeValue) : Prop :=
  ConfL T ps a.toList ∨ (∃ v, v.Conforms (T .ptr) ∧ a = #[v]) ∨ 3 ≤ a.size

/-- A single argument of an indirect call is a pointer. -/
theorem RtArgs.one {a : Array RuntimeValue} (h : RtArgs T [.ptr] a) (h1 : a.size = 1) : ConfL T [.ptr] a.toList := by
  rcases h with h | ⟨v, hv, rfl⟩ | h
  · exact h
  · exact ⟨hv, trivial⟩
  · omega

theorem rcF_below (hT : TOK T) (hM : RcHandlers M)
    (hinc : FuncShapedC M T (tyFor fns incFnLit) incFnLit)
    (hdec : FuncShapedC M T (tyFor fns decFnLit) decFnLit) {fi : Nat} {E c : CallOracle}
    (hE : BelowE M T fns E) (hc : Below M T fns c) : Below M T fns (rcF T fi [] E c) := by
  have key : ∀ s x a m r, sgRt s = some x → RtArgs T x.1 a →
      rcF T fi [] E c s a m = .ok r → interpretSym M s a m = .ok r ∧ RsConform T .ptr r.2 := by
    intro s x a m r hs ha h
    unfold sgRt at hs
    simp only [rcF] at h
    split at hs
    · rename_i h1; cases hs
      rw [ite_eq_left h1] at h; rw [h1]
      exact run_below hT hc (inc_typed fns) hinc (ha.one (runFuncCFG_size (inc_typed fns) h)) h
    · rename_i h1
      rw [ite_eq_right h1] at h
      split at hs
      · rename_i h2; cases hs
        rw [ite_eq_left h2] at h; rw [h2]
        exact run_below hT hc (dec_typed fns) hdec (ha.one (runFuncCFG_size (dec_typed fns) h)) h
      · rename_i h2
        rw [ite_eq_right h2] at h
        split at hs
        · rename_i h3; cases hs
          rw [ite_eq_left h3] at h; rw [h3, hM.free]
          exact ⟨h, pgFree_conf hT h⟩
        · rename_i h3
          rw [ite_eq_right h3] at h
          split at hs
          · rename_i h4; cases hs
            rw [ite_eq_left h4] at h; rw [h4, hM.alloc]
            obtain ⟨pa, hpa⟩ := hT.ptr
            exact ⟨h, pgAlloc_conforms hpa h⟩
          · cases hs
  have other : ∀ s a m, sgRt s = none → rcF T fi [] E c s a m = E s a m := by
    intro s a m hs
    obtain ⟨h1, h2, h3, h4⟩ := sgRt_none hs
    simp [rcF, h1, h2, h3, h4]
  refine ⟨fun s ps rt a m r hs ha h => ?_, fun _ s v m r hv h => ?_, fun _ s a m r h3 ha h => ?_⟩
  · cases hrt : sgRt s with
    | some x =>
      have hs' : sgRC fns s = some (ps, rt) := hs
      rw [sgRC_of_rt hrt] at hs'
      cases hs'
      have := key s _ a m r hrt (.inl ha) h
      rwa [sgRt_ret hrt]
    | none => rw [other s a m hrt] at h; exact hE.dir s ps rt a m r hrt hs ha h
  · cases hrt : sgRt s with
    | some x => exact key s x _ m r hrt (.inr (.inl ⟨v, hv, rfl⟩)) h
    | none => rw [other s _ m hrt] at h; exact hE.ind s v m r hrt hv h
  · cases hrt : sgRt s with
    | some x => exact key s x _ m r hrt (.inr (.inr (ptrN_three h3))) h
    | none => rw [other s _ m hrt] at h; exact hE.ind3 s a m r hrt h3 ha h

/-- A result of the limit is a result of an iterate. -/
theorem rcLim_ok {fi : Nat} {gs : List (ByteArray × Nat × MFunc)} {E : CallOracle} {s : ByteArray}
    {a : Array RuntimeValue} {m : MemoryState} {r : MemoryState × Array RuntimeValue}
    (h : rcLim T fi gs E s a m = .ok r) : ∃ n, rcChain T fi gs E n s a m = .ok r := by
  obtain ⟨N, hN⟩ := rcLim_stable s a m (by rw [h]; simp)
  exact ⟨N, by rw [hN N (Nat.le_refl _), h]⟩

theorem rcLim_below (hT : TOK T) (hM : RcHandlers M)
    (hinc : FuncShapedC M T (tyFor fns incFnLit) incFnLit)
    (hdec : FuncShapedC M T (tyFor fns decFnLit) decFnLit) {fi : Nat} {E : CallOracle}
    (hE : BelowE M T fns E) : Below M T fns (rcLim T fi [] E) := by
  have hch : ∀ n, Below M T fns (rcChain T fi [] E n) := by
    intro n
    induction n with
    | zero => exact ⟨fun _ _ _ _ _ _ _ _ h => by simp [rcChain] at h,
        fun _ _ _ _ _ _ h => by simp [rcChain] at h, fun _ _ _ _ _ _ _ h => by simp [rcChain] at h⟩
    | succ n ih => exact rcF_below hT hM hinc hdec hE ih
  refine ⟨fun s ps rt a m r hs ha h => ?_, fun hci s v m r hv h => ?_, fun hci s a m r h3 ha h => ?_⟩
  · obtain ⟨n, hn⟩ := rcLim_ok h; exact (hch n).dir s ps rt a m r hs ha hn
  · obtain ⟨n, hn⟩ := rcLim_ok h; exact (hch n).ind hci s v m r hv hn
  · obtain ⟨n, hk⟩ := rcLim_ok h; exact (hch n).ind3 hci s a m r h3 ha hk

/-! ## The levels -/

/-- The module declares `lean_nat_overflow_mul` with a pointer as result. -/
theorem ovfMul_ret {ps : List MTy} {rt : MTy}
    (h : (if sym "lean_nat_overflow_mul" = sym "pg_unsupported" then some ([], MTy.ptr)
      else (rtExterns.find? (fun e => sym e.name == sym "lean_nat_overflow_mul")).map
        fun e => (e.params, e.ret)) = some (ps, rt)) : rt = .ptr := by
  have hc : (if sym "lean_nat_overflow_mul" = sym "pg_unsupported" then some ([], MTy.ptr)
      else (rtExterns.find? (fun e => sym e.name == sym "lean_nat_overflow_mul")).map
        fun e => (e.params, e.ret)) = some ([.i 64, .i 64], .ptr) := by decide +kernel
  rw [hc] at h; cases h; rfl

/-- The knot's answer to `lean_nat_overflow_mul` is the run of the module's function. -/
theorem ovfRt_below (hT : TOK T) {ps : List MTy} {rt : MTy}
    (hrt : sgRt (sym "lean_nat_overflow_mul") = none)
    (hq : fns.find? (fun q => q.1 == sym "lean_nat_overflow_mul") = none)
    (hs : sgRC fns (sym "lean_nat_overflow_mul") = some (ps, rt))
    {a : Array RuntimeValue} {m : MemoryState} {r : MemoryState × Array RuntimeValue}
    (h : @ovfRt (ovfOf M) a m = .ok r) :
    interpretSym M (sym "lean_nat_overflow_mul") a m = .ok r ∧ RsConform T rt r.2 := by
  have hrt' : rt = .ptr := by
    simp only [sgRC, hrt, hq] at hs
    exact ovfMul_ret hs
  obtain ⟨-, p, hp⟩ := @ovfRt_ok (ovfOf M) _ _ _ h
  refine ⟨@ovfRt_le (ovfOf M) _ _ _ h, ?_⟩
  rw [hp, hrt']
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  subst hx; exact conforms_addr hT.ptr _

/-- **The counted knot is below VeIR's interpreter**, at every level. -/
theorem knotRC_below (hT : TOK T) (hM : RcHandlers M) (hty : typedRC fns = true)
    (hsh : RcShaped M T fns) (fi : Nat) :
    ∀ n, Below M T fns (@knotRC (ovfOf M) T fi fns n) := by
  letI : OvfRt := ovfOf M
  obtain ⟨hinc, hdec, hfn⟩ := hsh
  intro n
  induction n with
  | zero =>
    exact rcLim_below hT hM hinc hdec
      ⟨fun _ _ _ _ _ _ _ _ _ h => by simp at h, fun _ _ _ _ _ _ h => by simp at h,
        fun _ _ _ _ _ _ _ h => by simp at h⟩
  | succ n ih =>
    have step : ∀ q ∈ fns, ∀ a m r, ConfL T q.2.2.params a.toList →
        runFuncCFG T (knotRC T fi fns n) q.2.1 q.2.2 a m = .ok r →
        interpretSym M q.1 a m = .ok r ∧ RsConform T q.2.2.ret r.2 := by
      intro q hq a m r ha h
      have h1 := List.all_eq_true.1 hty q hq
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      rw [← h1.1.2]
      exact run_below hT ih h1.1.1 (hfn q hq) ha h
    refine rcLim_below hT hM hinc hdec ⟨fun s ps rt a m r hrt hs ha h => ?_, fun s v m r hrt hv h => ?_,
      fun s a m r hrt h3 ha h => ?_⟩
    · split at h
      · rename_i q hq
        obtain ⟨hmem, hk⟩ := find?_some_mem hq
        simp only [beq_iff_eq] at hk
        simp only [sgRC, hrt, hq, Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl⟩ := hs
        rw [← hk]; exact step q hmem a m r ha h
      · rename_i hq
        split at h
        · rename_i hm
          subst hm
          exact ovfRt_below hT hrt hq hs h
        · cases h
    · split at h
      · rename_i q hq
        obtain ⟨hmem, hk⟩ := find?_some_mem hq
        simp only [beq_iff_eq] at hk
        have h1 := List.all_eq_true.1 hty q hmem
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h1
        have hsz : 1 = q.2.2.params.length := by simpa using runFuncCFG_size h1.1.1 h
        rcases h1.2 with h2 | ⟨h2, h3⟩
        · exact absurd hsz.symm h2
        · rw [← hk, ← h3]
          exact step q hmem _ m r (by rw [h2]; exact ⟨hv, trivial⟩) h
      · split at h
        · have h2 := (ovfRt_ok h).1
          simp at h2
        · cases h
    · split at h
      · rename_i q hq
        obtain ⟨hmem, hk⟩ := find?_some_mem hq
        simp only [beq_iff_eq] at hk
        have h1 := List.all_eq_true.1 hty q hmem
        simp only [Bool.and_eq_true] at h1
        obtain ⟨h4, h5⟩ := ptrN_sound hmem h3 (runFuncCFG_size h1.1.1 h) ha
        rw [← hk, ← h5]
        exact step q hmem _ m r h4 h
      · split at h
        · have h2 := (ovfRt_ok h).1
          have := ptrN_three h3
          omega
        · cases h

/-- **The link**: a run of the counted knot from a function of the table, on arguments of its
    parameter types, that returns, is the run of VeIR's interpreter on the parsed module. -/
theorem knotRC_le_interp (hT : TOK T) (hM : RcHandlers M) (hty : typedRC fns = true)
    (hsh : RcShaped M T fns) (fi n : Nat) {s : ByteArray} {ps : List MTy} {rt : MTy}
    (hs : sgRC fns s = some (ps, rt)) {a : Array RuntimeValue} (ha : ConfL T ps a.toList)
    {m : MemoryState} {r : MemoryState × Array RuntimeValue}
    (h : @knotRC (ovfOf M) T fi fns n s a m = .ok r) :
    interpretSym M s a m = .ok r ∧ RsConform T rt r.2 :=
  (knotRC_below hT hM hty hsh fi n).dir s ps rt a m r hs ha h

end PureVeir.Proof.RcLink
