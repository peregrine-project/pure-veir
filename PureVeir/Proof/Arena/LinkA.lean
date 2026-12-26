module

public import PureVeir.Proof.Arena.Inline
public import PureVeir.Proof.RcBlink.KnotN
import all Veir.Interpreter.Memory

/-!
# The arena's knot is below VeIR's interpreter

`knotRCN_below` (the borrow-link development) is about a module whose `pg_alloc` and `pg_free` are `pgAlloc` and
`pgFreeModel`. `ArHandlers M T`: they are the functions of the arena, `raAlloc T slowFail` and `raFree T`.
`knotAN_below`, `knotAN_le_interp`: the same link for `knotAN`, with the multiplication of the module
(`ovfOf M`) under the check `arMul`.
-/

@[expose] public section

namespace PureVeir.Proof.Arena

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof PureVeir.Proof.RcLink
open PureVeir.Proof.Ren PureVeir.Proof.RcBlink

/-- **The hypotheses on the runtime handlers of a module with the arena.** The slow path of the allocator
    stops the program (`slowFail`). -/
structure ArHandlers {vctx : WfIRContext OpCode} (M : ModuleEnv vctx) (T : MTy → TypeAttr) : Prop where
  alloc : ∀ a m, interpretSym M (sym "pg_alloc") a m = raAlloc T slowFail a m
  free : ∀ a m, interpretSym M (sym "pg_free") a m = raFree T a m

theorem arHandlers_of_externals {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {T : MTy → TypeAttr}
    (h1 : M.functions[sym "pg_alloc"]? = none)
    (h2 : M.externals (sym "pg_alloc") = some (raAlloc T slowFail))
    (h3 : M.functions[sym "pg_free"]? = none) (h4 : M.externals (sym "pg_free") = some (raFree T)) :
    ArHandlers M T :=
  ⟨interpretSym_eq_external M h1 h2, interpretSym_eq_external M h3 h4⟩

/-! ## The functions of the arena return an address -/

variable {T : MTy → TypeAttr}

theorem rs_addr (hT : TOK T) (p : LLVM.Ptr) : RsConform T .ptr #[.addr p] := by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  subst hx; exact conforms_addr hT.ptr _

theorem raFree_conf (hT : TOK T) {a : Array RuntimeValue} {m : MemoryState}
    {r : MemoryState × Array RuntimeValue} (h : raFree T a m = .ok r) : RsConform T .ptr r.2 := by
  unfold raFree at h
  split at h
  · obtain ⟨s, -, h⟩ := Interp.bind_eq_ok h
    split at h
    · split at h
      · cases h; exact rs_addr hT _
      · obtain ⟨h1, -, h⟩ := Interp.bind_eq_ok h
        obtain ⟨m1, -, h⟩ := Interp.bind_eq_ok h
        obtain ⟨m2, -, h⟩ := Interp.bind_eq_ok h
        cases h; exact rs_addr hT _
    · cases h
    · cases h
  · cases h
  · cases h

theorem raPop_conf (hT : TOK T) {hp : LLVM.Ptr} {fq : Pointer} {m : MemoryState}
    {r : MemoryState × Array RuntimeValue} (h : raPop T hp fq m = .ok r) : RsConform T .ptr r.2 := by
  unfold raPop at h
  split at h
  · cases h
  · obtain ⟨v, -, h⟩ := Interp.bind_eq_ok h
    obtain ⟨m1, -, h⟩ := Interp.bind_eq_ok h
    cases h; exact rs_addr hT _

theorem raBump_conf (hT : TOK T) {n : Nat} {a : Array RuntimeValue} {m : MemoryState}
    {r : MemoryState × Array RuntimeValue} (h : raBump T slowFail n a m = .ok r) : RsConform T .ptr r.2 := by
  unfold raBump at h
  split at h
  · cases h
  obtain ⟨p, -, h⟩ := Interp.bind_eq_ok h
  split at h
  · cases h
  obtain ⟨e, -, h⟩ := Interp.bind_eq_ok h
  split at h
  · dsimp only at h
    split at h
    · cases h
    split at h
    · obtain ⟨m1, -, h⟩ := Interp.bind_eq_ok h
      cases h; exact rs_addr hT _
    · cases h
  · cases h

theorem raAlloc_conf (hT : TOK T) {a : Array RuntimeValue} {m : MemoryState}
    {r : MemoryState × Array RuntimeValue} (h : raAlloc T slowFail a m = .ok r) : RsConform T .ptr r.2 := by
  unfold raAlloc at h
  split at h
  · split at h
    · unfold raFast at h
      split at h
      · cases h
      · obtain ⟨v, -, h⟩ := Interp.bind_eq_ok h
        split at h
        · split at h
          · cases h
          · split at h
            · exact raBump_conf hT h
            · exact raPop_conf hT h
        · cases h
    · cases h
  · cases h

/-! ## The iterates and the limit -/

variable {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {fns : List (ByteArray × Nat × MFunc)}

theorem rcGN_below (hT : TOK T) (hM : ArHandlers M T)
    (hinc : FuncShapedC M T (tyFor fns incFnLit) incFnLit)
    (hdec : FuncShapedC M T (tyFor fns decFnNLit) decFnNLit) {fi : Nat} {E c : CallOracle}
    (hE : BelowE M T fns E) (hc : Below M T fns c) (hb : BigFail c) :
    Below M T fns (rcGN (raAlloc T slowFail) (raFree T) T fi E c) := by
  have key : ∀ s x a m r, sgRt s = some x → RtArgs T x.1 a →
      rcGN (raAlloc T slowFail) (raFree T) T fi E c s a m = .ok r →
      interpretSym M s a m = .ok r ∧ RsConform T .ptr r.2 := by
    intro s x a m r hs ha h
    unfold sgRt at hs
    simp only [rcGN, rcG] at h
    split at hs
    · rename_i h1; cases hs
      have h2 : s ≠ sym "pg_dec" := by rw [h1]; exact sym_ne (by decide)
      rw [ite_eq_right h2, ite_eq_right h2, ite_eq_left h1] at h; rw [h1]
      exact run_below hT hc (inc_typed fns) hinc (ha.one (runFuncCFG_size (inc_typed fns) h)) h
    · rename_i h1
      split at hs
      · rename_i h2; cases hs
        rw [ite_eq_left h2] at h; rw [h2]
        exact decN_below hT hc hb hdec (ha.one (runFuncCFG_size (decN_typed fun _ => false) h)) h
      · rename_i h2
        rw [ite_eq_right h2, ite_eq_right h2, ite_eq_right h1] at h
        split at hs
        · rename_i h3; cases hs
          rw [ite_eq_left h3] at h; rw [h3, hM.free]
          exact ⟨h, raFree_conf hT h⟩
        · rename_i h3
          rw [ite_eq_right h3] at h
          split at hs
          · rename_i h4; cases hs
            rw [ite_eq_left h4] at h; rw [h4, hM.alloc]
            exact ⟨h, raAlloc_conf hT h⟩
          · cases hs
  have other : ∀ s a m, sgRt s = none → rcGN (raAlloc T slowFail) (raFree T) T fi E c s a m = E s a m := by
    intro s a m hs
    obtain ⟨h1, h2, h3, h4⟩ := sgRt_none hs
    simp [rcGN, rcG, h1, h2, h3, h4]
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

theorem limGN_below (hT : TOK T) (hM : ArHandlers M T)
    (hinc : FuncShapedC M T (tyFor fns incFnLit) incFnLit)
    (hdec : FuncShapedC M T (tyFor fns decFnNLit) decFnNLit) {fi : Nat} {E : CallOracle}
    (hE : BelowE M T fns E) (hb : BigFail E) :
    Below M T fns (limF (rcGN (raAlloc T slowFail) (raFree T) T fi E)) := by
  have hch : ∀ n, Below M T fns (chainF (rcGN (raAlloc T slowFail) (raFree T) T fi E) n) ∧
      BigFail (chainF (rcGN (raAlloc T slowFail) (raFree T) T fi E) n) := by
    intro n
    induction n with
    | zero => exact ⟨⟨fun _ _ _ _ _ _ _ _ h => by simp [chainF] at h,
        fun _ _ _ _ _ _ h => by simp [chainF] at h, fun _ _ _ _ _ _ _ h => by simp [chainF] at h⟩,
        fun _ _ => ⟨none, rfl⟩⟩
    | succ n ih => exact ⟨rcGN_below hT hM hinc hdec hE ih.1 ih.2, rcGN_big hb _⟩
  refine ⟨fun s ps rt a m r hs ha h => ?_, fun hci s v m r hv h => ?_, fun hci s a m r h3 ha h => ?_⟩
  · obtain ⟨n, hn⟩ := limF_ok h; exact (hch n).1.dir s ps rt a m r hs ha hn
  · obtain ⟨n, hn⟩ := limF_ok h; exact (hch n).1.ind hci s v m r hv hn
  · obtain ⟨n, hk⟩ := limF_ok h; exact (hch n).1.ind3 hci s a m r h3 ha hk

/-- A returning run of `arMul` has two arguments and returns a pointer. -/
theorem arMul_ok [OvfRt] {a : Array RuntimeValue} {m : MemoryState} {r : MemoryState × Array RuntimeValue}
    (h : arMul a m = .ok r) : a.size = 2 ∧ ∃ p : Pointer, r.2 = #[.addr (.val p)] := by
  obtain ⟨x, y, rfl, -, hr⟩ := (arMul_iff.mp h).2.res
  exact ⟨rfl, _, hr⟩

/-- The arena's answer to `lean_nat_overflow_mul` is the run of the module's function. -/
theorem arMul_below (hT : TOK T) {ps : List MTy} {rt : MTy} (hrt : sgRt ovfSym = none)
    (hq : fns.find? (fun q => q.1 == ovfSym) = none) (hs : sgRC fns ovfSym = some (ps, rt))
    {a : Array RuntimeValue} {m : MemoryState} {r : MemoryState × Array RuntimeValue}
    (h : @arMul (ovfOf M) a m = .ok r) : interpretSym M ovfSym a m = .ok r ∧ RsConform T rt r.2 := by
  have hrt' : rt = .ptr := by
    simp only [sgRC, hrt, hq] at hs
    exact ovfMul_ret hs
  obtain ⟨-, p, hp⟩ := @arMul_ok (ovfOf M) _ _ _ h
  refine ⟨@arMul_le (ovfOf M) _ _ _ h, ?_⟩
  rw [hp, hrt']
  exact rs_addr hT _

/-- **The arena's knot is below VeIR's interpreter**, at every level, for every typed table without the
    symbol `pg_free_big`. -/
theorem knotAN_below (hT : TOK T) (hM : ArHandlers M T) (hty : typedRC fns = true)
    (hsh : RcShapedN M T fns) (hno : NoBig fns) (fi : Nat) :
    ∀ n, Below M T fns (@knotAN (ovfOf M) T fi fns n) := by
  letI : OvfRt := ovfOf M
  obtain ⟨hinc, hdec, hfn⟩ := hsh
  intro n
  induction n with
  | zero =>
    exact limGN_below hT hM hinc hdec
      ⟨fun _ _ _ _ _ _ _ _ _ h => by simp at h, fun _ _ _ _ _ _ h => by simp at h,
        fun _ _ _ _ _ _ _ h => by simp at h⟩ fun _ _ => ⟨none, rfl⟩
  | succ n ih =>
    have step : ∀ q ∈ fns, ∀ a m r, ConfL T q.2.2.params a.toList →
        runFuncCFG T (knotAN T fi fns n) q.2.1 q.2.2 a m = .ok r →
        interpretSym M q.1 a m = .ok r ∧ RsConform T q.2.2.ret r.2 := by
      intro q hq a m r ha h
      have h1 := List.all_eq_true.1 hty q hq
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      rw [← h1.1.2]
      exact run_below hT ih h1.1.1 (hfn q hq) ha h
    refine limGN_below hT hM hinc hdec
      ⟨fun s ps rt a m r hrt hs ha h => ?_, fun s v m r hrt hv h => ?_,
        fun s a m r hrt h3 ha h => ?_⟩ fun a m => ?_
    · unfold tabE at h
      split at h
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
          exact arMul_below hT hrt hq hs h
        · cases h
    · unfold tabE at h
      split at h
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
        · have h2 := (arMul_ok h).1
          simp at h2
        · cases h
    · unfold tabE at h
      split at h
      · rename_i q hq
        obtain ⟨hmem, hk⟩ := find?_some_mem hq
        simp only [beq_iff_eq] at hk
        have h1 := List.all_eq_true.1 hty q hmem
        simp only [Bool.and_eq_true] at h1
        obtain ⟨h4, h5⟩ := ptrN_sound hmem h3 (runFuncCFG_size h1.1.1 h) ha
        rw [← hk, ← h5]
        exact step q hmem _ m r h4 h
      · split at h
        · have h2 := (arMul_ok h).1
          have := ptrN_three h3
          omega
        · cases h
    · have h : fns.find? (fun q => q.1 == sym "pg_free_big") = none := by
        rw [List.find?_eq_none]
        intro q hq; simpa using hno q hq
      simp only [tabE, h]
      rw [ite_eq_right (sym_ne (by decide))]
      exact ⟨none, rfl⟩

/-- **The link**: a returning run of the arena's knot, on arguments of the callee's types, is the run of
    VeIR's interpreter on the parsed module. -/
theorem knotAN_le_interp (hT : TOK T) (hM : ArHandlers M T) (hty : typedRC fns = true)
    (hsh : RcShapedN M T fns) (hno : NoBig fns) (fi n : Nat) {s : ByteArray} {ps : List MTy} {rt : MTy}
    (hs : sgRC fns s = some (ps, rt)) {a : Array RuntimeValue} (ha : ConfL T ps a.toList)
    {m : MemoryState} {r : MemoryState × Array RuntimeValue}
    (h : @knotAN (ovfOf M) T fi fns n s a m = .ok r) :
    interpretSym M s a m = .ok r ∧ RsConform T rt r.2 :=
  (knotAN_below hT hM hty hsh hno fi n).dir s ps rt a m r hs ha h

/-- The limit answers at the other symbols by its outer oracle. -/
theorem limGN_other {fi : Nat} {al fr : AllocFn} {E : CallOracle} {s : ByteArray} (h1 : s ≠ sym "pg_inc")
    (h2 : s ≠ sym "pg_dec") (h3 : s ≠ sym "pg_free") (h4 : s ≠ sym "pg_alloc")
    {a : Array RuntimeValue} {m : MemoryState} {r : MemoryState × Array RuntimeValue}
    (h : limF (rcGN al fr T fi E) s a m = .ok r) : E s a m = .ok r := by
  obtain ⟨n, hn⟩ := limF_ok h
  cases n with
  | zero => cases hn
  | succ n =>
    have hn' : rcGN al fr T fi E (chainF (rcGN al fr T fi E) n) s a m = .ok r := hn
    simpa [rcGN, rcG, h1, h2, h3, h4] using hn'

/-- A symbol of the table at which the arena's knot returns without arguments has no parameters. -/
theorem knotAN_nullary [OvfRt] (hty : typedRC fns = true) {fi n : Nat} {s : ByteArray} (hs : sgRt s = none)
    {m : MemoryState} {r : MemoryState × Array RuntimeValue} (h : knotAN T fi fns n s #[] m = .ok r) :
    ∃ rt, sgRC fns s = some ([], rt) := by
  obtain ⟨h1, h2, h3, h4⟩ := sgRt_none hs
  cases n with
  | zero => have := limGN_other h1 h2 h3 h4 h; cases this
  | succ n =>
    have h := limGN_other h1 h2 h3 h4 h
    unfold tabE at h
    split at h
    · rename_i q hq
      have ht := List.all_eq_true.1 hty q (find?_some_mem hq).1
      simp only [Bool.and_eq_true] at ht
      have hsz := runFuncCFG_size ht.1.1 h
      have hnil : q.2.2.params = [] := List.eq_nil_of_length_eq_zero (by simpa using hsz.symm)
      exact ⟨q.2.2.ret, by simp only [sgRC, hs, hq, hnil]⟩
    · split at h
      · have h2 := (arMul_ok h).1
        simp at h2
      · cases h

end PureVeir.Proof.Arena
