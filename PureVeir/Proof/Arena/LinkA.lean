module

public import PureVeir.Proof.Arena.Inline
public import PureVeir.Proof.RcBlink.KnotN
import all Veir.Interpreter.Memory

/-!
# The arena's knot is below VeIR's interpreter

`knotRCN_below` (the borrow-link development) is about a module whose `pg_alloc` and `pg_free` are `pgAlloc` and
`pgFreeModel`. `ArHandlers M T`: they are the functions of the arena, `raAlloc T slowFail` and `raFree T`.
`knotGN_below`: the same link for the knot of the arena with any multiplication `mu` whose results are those of the module.
`knotAN_below`, `knotAN_le_interp`: the link for `knotAN`, with the multiplication of the module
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

/-! ## The knot -/

variable {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {fns : List (ByteArray × Nat × MFunc)}

/-- The runtime part of the arena's knot runs what `DecStep` asks. -/
theorem rcGN_step (hT : TOK T) (hM : ArHandlers M T) (fi : Nat) (E : CallOracle) :
    DecStep M T E (rcGN (raAlloc T slowFail) (raFree T) T fi E) fi := by
  have h1 : sym "pg_inc" ≠ sym "pg_dec" := sym_ne (by decide)
  have h2 : sym "pg_free" ≠ sym "pg_dec" := sym_ne (by decide)
  have h3 : sym "pg_free" ≠ sym "pg_inc" := sym_ne (by decide)
  have h4 : sym "pg_alloc" ≠ sym "pg_dec" := sym_ne (by decide)
  have h5 : sym "pg_alloc" ≠ sym "pg_inc" := sym_ne (by decide)
  have h6 : sym "pg_alloc" ≠ sym "pg_free" := sym_ne (by decide)
  refine ⟨rcGN_mono, fun c a m => ?_, fun c a m => ?_, fun c a m r h => ?_, fun c a m r h => ?_, fun c s a m hs => ?_⟩
  · simp only [rcGN, ite_true]; rfl
  · simp only [rcGN, rcG, h1, ite_true, ite_false]
  · simp only [rcGN, rcG, h2, h3, ite_true, ite_false] at h
    exact ⟨⟨by rw [hM.free]; exact h, raFree_conf hT h⟩, raFree_nla h⟩
  · simp only [rcGN, rcG, h4, h5, h6, ite_true, ite_false] at h
    exact ⟨⟨by rw [hM.alloc]; exact h, raAlloc_conf hT h⟩, raAlloc_nla h⟩
  · obtain ⟨h1, h2, h3, h4⟩ := sgRt_none hs
    simp [rcGN, rcG, h1, h2, h3, h4]

/-- **The knot of the arena with the multiplication `mu` is below VeIR's interpreter**, at every level, for every typed
    table, on the memories with `NLA`, and it keeps `NLA`. The results of `mu` are results of the module. -/
theorem knotGN_below (hT : TOK T) (hM : ArHandlers M T) {mu : AllocFn}
    (hb : ∀ a m r, mu a m = .ok r →
      interpretSym M ovfSym a m = .ok r ∧ a.size = 2 ∧ ∃ p : Pointer, r.2 = #[.addr (.val p)])
    (hn : ∀ a m r, mu a m = .ok r → NLA m → NLA r.1 ∧ r.1.depth = m.depth) (hty : typedRC fns = true)
    (hsh : RcShapedN M T fns) (fi n : Nat) :
    Below M T fns (nlaO (knotGN (raAlloc T slowFail) (raFree T) mu (fun _ g => g) T fi fns n)) ∧
      OracleNLA (knotGN (raAlloc T slowFail) (raFree T) mu (fun _ g => g) T fi fns n) :=
  knot_belowN (rcGN_step hT hM fi) hT (rt := mulRt mu) (mulRt_below hT hb) (mulRt_nla hn) hty hsh rfl
    (fun n => ⟨_, rfl, fun s a m => rfl⟩) n

/-- A returning run of `arMul` has two arguments and returns a pointer. -/
theorem arMul_ok [OvfRt] {a : Array RuntimeValue} {m : MemoryState} {r : MemoryState × Array RuntimeValue}
    (h : arMul a m = .ok r) : a.size = 2 ∧ ∃ p : Pointer, r.2 = #[.addr (.val p)] := by
  obtain ⟨x, y, rfl, -, hr⟩ := (arMul_iff.mp h).2.res
  exact ⟨rfl, _, hr⟩

/-- **The arena's knot is below VeIR's interpreter**, at every level, for every typed table, on the memories with `NLA`,
    and it keeps `NLA`. -/
theorem knotAN_below (hT : TOK T) (hM : ArHandlers M T) (hty : typedRC fns = true)
    (hsh : RcShapedN M T fns) (fi n : Nat) :
    Below M T fns (nlaO (@knotAN (ovfOf M) T fi fns n)) ∧ OracleNLA (@knotAN (ovfOf M) T fi fns n) := by
  letI : OvfRt := ovfOf M
  exact knotGN_below hT hM (fun a m r h => ⟨arMul_le h, arMul_ok h⟩) (fun a m r h => arMul_nla h) hty hsh fi n

/-- **The link**: a returning run of the arena's knot, on arguments of the callee's types and from a memory with `NLA`, is
    the run of VeIR's interpreter on the parsed module. -/
theorem knotAN_le_interp (hT : TOK T) (hM : ArHandlers M T) (hty : typedRC fns = true)
    (hsh : RcShapedN M T fns) (fi n : Nat) {s : ByteArray} {ps : List MTy} {rt : MTy}
    (hs : sgRC fns s = some (ps, rt)) {a : Array RuntimeValue} (ha : ConfL T ps a.toList)
    {m : MemoryState} (hm : NLA m) {r : MemoryState × Array RuntimeValue}
    (h : @knotAN (ovfOf M) T fi fns n s a m = .ok r) :
    interpretSym M s a m = .ok r ∧ RsConform T rt r.2 :=
  nlaO_interp (knotAN_below hT hM hty hsh fi n).1 hs ha hm h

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
