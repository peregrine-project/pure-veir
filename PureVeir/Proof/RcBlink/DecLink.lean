module

public import PureVeir.Proof.RcNumR.Inline
public import PureVeir.Proof.RcNumRt.LinkCnt
public import PureVeir.Proof.RcBorrow.DecN
public import PureVeir.Proof.InlineDec.DecPair
import all Veir.Interpreter.Memory
import all Init.Data.Repr

/-!
# The knot runs `decFnNLit`, the module has `decFnI`

The emitter inlines the fast path of `pg_dec` also at the calls in the loops of `pg_dec` (`decFnI`). The knots and the
counting proofs run the function without it (`decFnNLit`). This file has the step between the two, once for all knots:
**what the knot returns from a memory with `NLA`, VeIR's interpreter returns in a module with `decFnI`.**

* `nlaO c`: the oracle `c` on the memories with `NLA`. All statements `Below` are about it.
* `DecStep`: what the proof needs of a functional whose limit is the knot: `pg_dec` runs `decFnNLit`, `pg_inc` runs
  `incFnLit`, allocation and freeing are those of the module.
* `limF_belowN`: the limit is below the interpreter. The iterates start at `fastD`, which answers `pg_dec` where the inline
  path does not call it, so that `inlineDec_ret` applies to every iterate.
* `BelowRt M T rt`: the answers of the runtime `rt` are typed results of the module `M`, and have arguments.
* `tab_belowN`: the step from a level of the knot to the next one.

The two functions are `DecC.code` and `DecI.code` of any `DecPair`. Without another choice they are the two above.
-/

@[expose] public section

namespace PureVeir.Proof.Arena

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof PureVeir.Proof.RcLink

/-- The signatures of the symbols that the table lacks. -/
def sgExt (s : ByteArray) : Option (List MTy × MTy) :=
  if s = sym "pg_unsupported" then some ([], .ptr)
  else (rtExterns.find? (fun e => sym e.name == s)).map fun e => (e.params, e.ret)

/-- **The answers of the runtime `rt` are typed results of the module `M`.** -/
structure BelowRt {vctx : WfIRContext OpCode} (M : ModuleEnv vctx) (T : MTy → TypeAttr) (rt : CallOracle) : Prop where
  dir : ∀ s ps t a m r, sgExt s = some (ps, t) → rt s a m = .ok r →
    interpretSym M s a m = .ok r ∧ RsConform T t r.2
  ind : ∀ s v m r, rt s #[v] m = .ok r → interpretSym M s #[v] m = .ok r ∧ RsConform T .ptr r.2
  args : ∀ s m r, rt s #[] m ≠ .ok r
  args3 : ∀ s a m r, 3 ≤ a.size → rt s a m ≠ .ok r

end PureVeir.Proof.Arena

namespace PureVeir.Proof.RcBlink

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof PureVeir.Proof.RcLink
open PureVeir.Proof.Ren
open PureVeir.Proof.Arena (DecC sgExt BelowRt)
open PureVeir.Proof.RcMain.Free.CntLink (sgDec below_maskD)

variable {T : MTy → TypeAttr} {c : CallOracle}

/-! ## The oracle on the memories with `NLA` -/

open Classical in
/-- `c` on the memories with `NLA`. -/
noncomputable def nlaO (c : CallOracle) : CallOracle := fun s a m => if NLA m then c s a m else .fail none

theorem nlaO_iff {s : ByteArray} {a : Array RuntimeValue} {m : MemoryState} {r : MemoryState × Array RuntimeValue} :
    nlaO c s a m = .ok r ↔ NLA m ∧ c s a m = .ok r := by
  unfold nlaO
  split
  · rename_i h; exact ⟨fun h' => ⟨h, h'⟩, fun h' => h'.2⟩
  · rename_i h; exact ⟨fun h' => (by cases h'), fun h' => absurd h'.1 h⟩

theorem nlaO_nla (hc : OracleNLA c) : OracleNLA (nlaO c) := fun s a m r h hm => hc s a m r (nlaO_iff.1 h).2 hm

/-- A run from a memory with `NLA` stays in such memories. -/
theorem run_nlaO (hc : OracleNLA c) {fuel : Nat} {fn : MFunc} {a : Array RuntimeValue} {m : MemoryState}
    {r : MemoryState × Array RuntimeValue} (hm : NLA m) (h : runFuncCFG T c fuel fn a m = .ok r) :
    runFuncCFG T (nlaO c) fuel fn a m = .ok r :=
  (runFuncCFG_refR (T := T) (c' := c) (c := nlaO c) (fun s a m hm => by
    unfold nlaO; rw [ite_eq_left hm]; exact RefR.refl _) (nlaO_nla hc) fuel fn a hm).eq_of_ok h

/-! ## One run of the `pg_dec` of the module -/

/-- The `pg_dec` of the module is typed when `pg_free_big` has its signature. -/
theorem decI_typed (b : Nat → Bool) : fnTyB ⟨sgDec, true, b⟩ decFnI = true := by
  have h : fnTyB ⟨sgDec, true, fun _ => false⟩ decFnI = true := by decide +kernel
  exact h

/-- **The module's function `J` is the knot's `pg_dec` `D` with the inline path.** Both start with the blocks of the fast
    path and are typed. `X` is `D` under a name that `inlOK` accepts. -/
structure DecPair (D J X : MFunc) : Prop where
  name : J.name = "pg_dec"
  params : J.params = [.ptr]
  ret : J.ret = .ptr
  typedD : ∀ b, fnTyB ⟨sgDec, true, b⟩ D = true
  sizeD : D.params = [.ptr]
  typed : ∀ b, fnTyB ⟨sgDec, true, b⟩ J = true
  headD : DecHead D
  head : DecHead J
  ok : inlOK X = true
  blocksD : X.blocks = D.blocks
  blocks : (inlineDec X).blocks = J.blocks

/-- The `pg_dec` of the module, for the one that the knot runs. -/
class DecI [DecC] where
  code : MFunc
  x : MFunc
  pair : DecPair DecC.code code x

/-- Without another choice it is `decFnI`. -/
@[reducible] instance (priority := low) decINum : @DecI Arena.decCNum :=
  @DecI.mk Arena.decCNum decFnI decX
    ⟨rfl, rfl, rfl, RcMain.Free.CntLink.decN_typed, rfl, decI_typed, decHead_N, decHead_I, decX_ok, rfl, rfl⟩

theorem runFuncCFG_blocks {f g : MFunc} (h : f.blocks = g.blocks) (F : Nat) (a : Array RuntimeValue) (m : MemoryState) :
    runFuncCFG T c F f a m = runFuncCFG T c F g a m := by unfold runFuncCFG; rw [h]

variable [DecC] [DecI]

variable {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {fns : List (ByteArray × Nat × MFunc)}

theorem run_decI (hT : TOK T) (hc : Below M T fns c) (hsh : FuncShapedC M T tyPtrAll DecI.code) {fuel : Nat}
    {a : Array RuntimeValue} {m : MemoryState} {r : MemoryState × Array RuntimeValue} (ha : ConfL T [.ptr] a.toList)
    (h : runFuncCFG T c fuel DecI.code a m = .ok r) :
    interpretSym M (sym "pg_dec") a m = .ok r ∧ RsConform T .ptr r.2 := by
  have hp := DecI.pair
  have ha' : ConfL T DecI.code.params a.toList := by rw [hp.params]; exact ha
  obtain ⟨h1, h2⟩ := runFuncCFG_typed hT (below_maskD hc) (hp.typed _) ha' h
  have h3 := funcLinkMask_of_shaped hsh a m fuel r ha'.fit h1
  rw [hp.name] at h3
  rw [hp.ret] at h2
  exact ⟨h3, h2⟩

theorem decI_size {G : Nat} {a : Array RuntimeValue} {m : MemoryState} {r : MemoryState × Array RuntimeValue}
    (h : runFuncCFG T c G DecI.code a m = .ok r) : a.size = 1 := by
  rw [runFuncCFG_size (DecI.pair.typed fun _ => false) h, DecI.pair.params]; rfl

/-- **From the `pg_dec` of the knot to the one of the module.** -/
theorem dec_to_I (hdec : DecFast T (c (sym "pg_dec"))) (hbad : DecBad T (c (sym "pg_dec"))) (hc : OracleNLA c)
    {F : Nat} {a : Array RuntimeValue} {m : MemoryState} (hm : NLA m) {r : MemoryState × Array RuntimeValue}
    (hr : runFuncCFG T c F DecC.code a m = .ok r) : ∃ G, runFuncCFG T c G DecI.code a m = .ok r := by
  have hp := DecI.pair
  rw [← runFuncCFG_blocks hp.blocksD] at hr
  obtain ⟨G, hG⟩ := inlineDec_ret hp.ok hdec hbad hc hm hr
  exact ⟨G, by rw [← runFuncCFG_blocks hp.blocks]; exact hG⟩

/-! ## The start of the iterates -/

/-- The oracle that fails. -/
def fail0 : CallOracle := fun _ _ _ => .fail none

/-- An object with the count 1. -/
def CntOne (T : MTy → TypeAttr) (a : Array RuntimeValue) (m : MemoryState) : Prop :=
  ∃ p : Pointer, a = #[.addr (.val p)] ∧ p.address.toNat % 2 = 0 ∧
    m.llvmLoad p (T (.i 32)) = .ok (.int 32 (.val 1#32))

theorem cntOne_iff {p : Pointer} {m : MemoryState} : CntOne T #[.addr (.val p)] m ↔ p.address.toNat % 2 = 0 ∧
    m.llvmLoad p (T (.i 32)) = .ok (.int 32 (.val 1#32)) := by
  constructor
  · rintro ⟨q, h, h1, h2⟩
    simp only [Array.mk.injEq, List.cons.injEq, RuntimeValue.addr.injEq, LLVM.Ptr.val.injEq, and_true] at h
    subst h; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨p, rfl, h1, h2⟩

open Classical in
/-- **`pg_dec` where the inline path does not call it**: it fails at an object with the count 1. -/
noncomputable def fastD (T : MTy → TypeAttr) : AllocFn := fun a m =>
  if CntOne T a m then .fail none else runFuncCFG T fail0 6 DecC.code a m

theorem fastD_not {a : Array RuntimeValue} {m : MemoryState} (h : ¬ CntOne T a m) :
    fastD T a m = runFuncCFG T fail0 6 DecC.code a m := by unfold fastD; rw [ite_eq_right h]

theorem fastD_fast : DecFast T (fastD T) := by
  have hf : DecFast T (runFuncCFG T fail0 6 DecC.code) := decFast_head DecI.pair.headD 0
  refine ⟨fun m => ?_, fun a m h => ?_, fun a m o h hL => ?_, fun a m h hL => ?_, fun a m h hL => ?_,
    fun a m bv h h0 h1 hL => ?_⟩
  · rw [fastD_not (by rintro ⟨p, h, -⟩; simp at h)]; exact hf.ptr m
  · rw [fastD_not (by rw [cntOne_iff]; rintro ⟨h1, -⟩; omega)]; exact hf.box a m h
  · rw [fastD_not (by rw [cntOne_iff, hL]; rintro ⟨-, h1⟩; cases h1)]; exact hf.ub a m o h hL
  · rw [fastD_not (by rw [cntOne_iff, hL]; rintro ⟨-, h1⟩; simp at h1)]; exact hf.poison a m h hL
  · rw [fastD_not (by rw [cntOne_iff, hL]; rintro ⟨-, h1⟩; simp at h1)]; exact hf.zero a m h hL
  · rw [fastD_not (by
      rw [cntOne_iff, hL]; rintro ⟨-, h2⟩
      simp only [Interp.ok.injEq, RuntimeValue.int.injEq, heq_eq_eq, true_and, LLVM.Int.val.injEq] at h2
      exact h1 h2)]
    exact hf.decr a m bv h h0 h1 hL

theorem fastD_ok {a : Array RuntimeValue} {m : MemoryState} {r : MemoryState × Array RuntimeValue}
    (h : fastD T a m = .ok r) : ¬ CntOne T a m ∧ runFuncCFG T fail0 6 DecC.code a m = .ok r := by
  unfold fastD at h
  split at h
  · cases h
  · exact ⟨‹_›, h⟩

theorem fastD_bad : DecBad T (fastD T) := by
  have hb : DecBad T (runFuncCFG T fail0 6 DecC.code) := decBad_head DecI.pair.headD 0
  exact ⟨fun v m r hv h => hb.nonptr v m r hv (fastD_ok h).2, fun a m r h hL h1 => hb.load a m r h hL (fastD_ok h1).2⟩

/-- What `fastD` returns, the `pg_dec` of the module returns without a call. -/
theorem fastD_I {a : Array RuntimeValue} {m : MemoryState} {r : MemoryState × Array RuntimeValue}
    (h : fastD T a m = .ok r) : runFuncCFG T fail0 6 DecI.code a m = .ok r := by
  have hN : DecFast T (runFuncCFG T fail0 6 DecC.code) := decFast_head DecI.pair.headD 0
  have hb : DecBad T (runFuncCFG T fail0 6 DecC.code) := decBad_head DecI.pair.headD 0
  have hI : DecFast T (runFuncCFG T fail0 6 DecI.code) := decFast_head DecI.pair.head 0
  obtain ⟨h1, h2⟩ := fastD_ok h
  have hs : a.size = 1 := by
    rw [runFuncCFG_size (DecI.pair.typedD fun _ => false) h2, DecI.pair.sizeD]; rfl
  obtain ⟨l⟩ := a
  match l, hs with
  | [v], _ =>
  by_cases hv : ∃ x, v = .addr x
  case neg => exact absurd h2 (hb.nonptr v m r fun x hx => hv ⟨x, hx⟩)
  obtain ⟨x, rfl⟩ := hv
  cases x with
  | poison => exact absurd (h2.symm.trans (hN.ptr m)) (by simp)
  | val p =>
    by_cases ho : p.address.toNat % 2 = 1
    · exact (hI.box p m ho).trans ((hN.box p m ho).symm.trans h2)
    have he : p.address.toNat % 2 = 0 := by omega
    by_cases hL : ∃ x, m.llvmLoad p (T (.i 32)) = .ok (.int 32 x)
    case neg => exact absurd h2 (hb.load p m r he fun x hx => hL ⟨x, hx⟩)
    obtain ⟨x, hL⟩ := hL
    cases x with
    | poison => exact absurd (h2.symm.trans (hN.poison p m he hL)) (by simp)
    | val bv =>
      by_cases h0 : bv = 0#32
      · subst h0; exact (hI.zero p m he hL).trans ((hN.zero p m he hL).symm.trans h2)
      by_cases h3 : bv = 1#32
      · subst h3; exact absurd (cntOne_iff.2 ⟨he, hL⟩) h1
      · exact (hI.decr p m bv he h0 h3 hL).trans ((hN.decr p m bv he h0 h3 hL).symm.trans h2)

theorem fail0_nla : OracleNLA fail0 := fun _ _ _ _ h => by cases h

theorem fail0_below : Below M T fns fail0 :=
  ⟨fun _ _ _ _ _ _ _ _ h => (by cases h), fun _ _ _ _ _ _ h => (by cases h), fun _ _ _ _ _ _ _ h => (by cases h)⟩

/-- The first iterate. -/
noncomputable def start0 (T : MTy → TypeAttr) : CallOracle := fun s a m =>
  if s = sym "pg_dec" then fastD T a m else .fail none

/-! ## The iterates -/

/-- What the proof keeps of an iterate. -/
structure GoodD (M : ModuleEnv vctx) (T : MTy → TypeAttr) (fns : List (ByteArray × Nat × MFunc)) (c : CallOracle) :
    Prop where
  below : Below M T fns (nlaO c)
  nla : OracleNLA c
  fast : DecFast T (c (sym "pg_dec"))
  bad : DecBad T (c (sym "pg_dec"))

theorem start0_good (hT : TOK T) (hdec : FuncShapedC M T tyPtrAll DecI.code) : GoodD M T fns (start0 T) := by
  have hd : start0 T (sym "pg_dec") = fastD T := by funext a m; simp only [start0, ite_true]
  have get : ∀ {s a m r}, start0 T s a m = .ok r → s = sym "pg_dec" ∧ fastD T a m = .ok r := by
    intro s a m r h
    unfold start0 at h
    split at h
    · exact ⟨‹_›, h⟩
    · cases h
  have key : ∀ {s a m r}, start0 T s a m = .ok r → RtArgs T [.ptr] a →
      s = sym "pg_dec" ∧ interpretSym M s a m = .ok r ∧ RsConform T .ptr r.2 := by
    intro s a m r h ha
    obtain ⟨rfl, h1⟩ := get h
    have h2 := fastD_I h1
    exact ⟨rfl, run_decI (fns := fns) hT fail0_below hdec
      (ha.one (decI_size h2)) h2⟩
  have hsg : sgRt (sym "pg_dec") = some ([.ptr], .ptr) := by
    unfold sgRt; rw [ite_eq_right (sym_ne (by decide)), ite_eq_left rfl]
  refine ⟨⟨fun s ps rt a m r hs ha h => ?_, fun _ s v m r hv h => ?_, fun _ s a m r h3 ha h => ?_⟩,
    fun s a m r h hm => ?_, by rw [hd]; exact fastD_fast, by rw [hd]; exact fastD_bad⟩
  · have h := (nlaO_iff.1 h).2
    have hs' : sgRC fns s = some (ps, rt) := hs
    rw [(get h).1, sgRC_of_rt hsg] at hs'
    cases hs'
    exact (key h (.inl ha)).2
  · exact (key (nlaO_iff.1 h).2 (.inr (.inl ⟨v, hv, rfl⟩))).2
  · exact (key (nlaO_iff.1 h).2 (.inr (.inr (ptrN_three h3)))).2
  · exact runFuncCFG_nla fail0_nla (fastD_ok (get h).2).2 hm

/-- **What the proof needs of the functional of a knot**: `pg_dec` runs `decFnNLit`, `pg_inc` runs `incFnLit`, `pg_free` and
    `pg_alloc` return what the module returns and keep `NLA`, and `E` answers every other symbol. -/
structure DecStep (M : ModuleEnv vctx) (T : MTy → TypeAttr) (E : CallOracle) (F : CallOracle → CallOracle) (fd : Nat) :
    Prop where
  mono : ∀ {c₁ c₂}, OFLe c₁ c₂ → OFLe (F c₁) (F c₂)
  dec : ∀ c a m, F c (sym "pg_dec") a m = runFuncCFG T c (fd + 6) DecC.code a m
  inc : ∀ c a m, F c (sym "pg_inc") a m = runFuncCFG T c (fd + 4) incFnLit a m
  free : ∀ c a m r, F c (sym "pg_free") a m = .ok r →
    (interpretSym M (sym "pg_free") a m = .ok r ∧ RsConform T .ptr r.2) ∧ (NLA m → NLA r.1 ∧ r.1.depth = m.depth)
  alloc : ∀ c a m r, F c (sym "pg_alloc") a m = .ok r →
    (interpretSym M (sym "pg_alloc") a m = .ok r ∧ RsConform T .ptr r.2) ∧ (NLA m → NLA r.1 ∧ r.1.depth = m.depth)
  ext : ∀ c s a m, sgRt s = none → F c s a m = E s a m

variable {E : CallOracle} {F : CallOracle → CallOracle} {fd : Nat}

theorem DecStep.good (S : DecStep M T E F fd) (hT : TOK T) (hinc : FuncShapedC M T (tyFor fns incFnLit) incFnLit)
    (hdec : FuncShapedC M T tyPtrAll DecI.code) (hE : BelowE M T fns (nlaO E)) (hEn : OracleNLA E)
    (hc : GoodD M T fns c) : GoodD M T fns (F c) := by
  have hd : F c (sym "pg_dec") = runFuncCFG T c (fd + 6) DecC.code := by funext a m; exact S.dec c a m
  have key : ∀ s x a m r, sgRt s = some x → RtArgs T x.1 a → NLA m → F c s a m = .ok r →
      interpretSym M s a m = .ok r ∧ RsConform T .ptr r.2 := by
    intro s x a m r hs ha hm h
    unfold sgRt at hs
    split at hs
    · rename_i h1; cases hs; subst h1
      rw [S.inc] at h
      exact run_below hT hc.below (inc_typed fns) hinc (ha.one (runFuncCFG_size (inc_typed fns) h))
        (run_nlaO hc.nla hm h)
    split at hs
    · rename_i h2; cases hs; subst h2
      rw [S.dec] at h
      obtain ⟨G, hG⟩ := dec_to_I hc.fast hc.bad hc.nla hm h
      exact run_decI hT hc.below hdec (ha.one (decI_size hG))
        (run_nlaO hc.nla hm hG)
    split at hs
    · rename_i h3; cases hs; subst h3; exact (S.free c a m r h).1
    split at hs
    · rename_i h4; cases hs; subst h4; exact (S.alloc c a m r h).1
    · cases hs
  refine ⟨⟨fun s ps rt a m r hs ha h => ?_, fun _ s v m r hv h => ?_, fun _ s a m r h3 ha h => ?_⟩,
    fun s a m r h hm => ?_, by rw [hd]; exact decFast_head DecI.pair.headD fd,
      by rw [hd]; exact decBad_head DecI.pair.headD fd⟩
  · obtain ⟨hm, h⟩ := nlaO_iff.1 h
    cases hrt : sgRt s with
    | some x =>
      have hs' : sgRC fns s = some (ps, rt) := hs
      rw [sgRC_of_rt hrt] at hs'
      cases hs'
      have := key s _ a m r hrt (.inl ha) hm h
      rwa [sgRt_ret hrt]
    | none => rw [S.ext c s a m hrt] at h; exact hE.dir s ps rt a m r hrt hs ha (nlaO_iff.2 ⟨hm, h⟩)
  · obtain ⟨hm, h⟩ := nlaO_iff.1 h
    cases hrt : sgRt s with
    | some x => exact key s x _ m r hrt (.inr (.inl ⟨v, hv, rfl⟩)) hm h
    | none => rw [S.ext c s _ m hrt] at h; exact hE.ind s v m r hrt hv (nlaO_iff.2 ⟨hm, h⟩)
  · obtain ⟨hm, h⟩ := nlaO_iff.1 h
    cases hrt : sgRt s with
    | some x => exact key s x _ m r hrt (.inr (.inr (ptrN_three h3))) hm h
    | none => rw [S.ext c s _ m hrt] at h; exact hE.ind3 s a m r hrt h3 ha (nlaO_iff.2 ⟨hm, h⟩)
  · cases hrt : sgRt s with
    | none => rw [S.ext c s a m hrt] at h; exact hEn s a m r h hm
    | some x =>
      unfold sgRt at hrt
      split at hrt
      · rename_i h1; subst h1; rw [S.inc] at h; exact runFuncCFG_nla hc.nla h hm
      split at hrt
      · rename_i h1; subst h1; rw [S.dec] at h; exact runFuncCFG_nla hc.nla h hm
      split at hrt
      · rename_i h1; subst h1; exact (S.free c a m r h).2 hm
      split at hrt
      · rename_i h1; subst h1; exact (S.alloc c a m r h).2 hm
      · cases hrt

/-- A result of the limit is a result of an iterate. -/
theorem limF_ok {F : CallOracle → CallOracle} {s : ByteArray} {a : Array RuntimeValue} {m : MemoryState}
    {r : MemoryState × Array RuntimeValue} (h : limF F s a m = .ok r) : ∃ n, chainF F n s a m = .ok r := by
  unfold limF at h
  split at h
  · exact ⟨_, h⟩
  · cases h

/-- The iterates from `start0`. -/
noncomputable def chainS (T : MTy → TypeAttr) (F : CallOracle → CallOracle) : Nat → CallOracle
  | 0 => start0 T
  | n + 1 => F (chainS T F n)

/-- **The limit of the knot's functional is below VeIR's interpreter** in a module with `decFnI`, on the memories with
    `NLA`, and keeps `NLA`. -/
theorem limF_belowN (S : DecStep M T E F fd) (hT : TOK T) (hinc : FuncShapedC M T (tyFor fns incFnLit) incFnLit)
    (hdec : FuncShapedC M T tyPtrAll DecI.code) (hE : BelowE M T fns (nlaO E)) (hEn : OracleNLA E) :
    Below M T fns (nlaO (limF F)) ∧ OracleNLA (limF F) := by
  have hch : ∀ n, GoodD M T fns (chainS T F n) := by
    intro n
    induction n with
    | zero => exact start0_good hT hdec
    | succ n ih => exact S.good hT hinc hdec hE hEn ih
  have hle : ∀ n, OFLe (chainF F n) (chainS T F n) := by
    intro n
    induction n with
    | zero => exact fun _ _ _ => .inl rfl
    | succ n ih => exact S.mono ih
  have get : ∀ {s a m r}, limF F s a m = .ok r → ∃ n, chainS T F n s a m = .ok r := by
    intro s a m r h
    obtain ⟨n, hn⟩ := limF_ok h
    refine ⟨n, ?_⟩
    rcases hle n s a m with h1 | h1
    · rw [hn] at h1; cases h1
    · rw [← h1]; exact hn
  have get' : ∀ {s a m r}, nlaO (limF F) s a m = .ok r → ∃ n, nlaO (chainS T F n) s a m = .ok r := by
    intro s a m r h
    obtain ⟨hm, h⟩ := nlaO_iff.1 h
    obtain ⟨n, hn⟩ := get h
    exact ⟨n, nlaO_iff.2 ⟨hm, hn⟩⟩
  refine ⟨⟨fun s ps rt a m r hs ha h => ?_, fun hci s v m r hv h => ?_, fun hci s a m r h3 ha h => ?_⟩,
    fun s a m r h hm => ?_⟩
  · obtain ⟨n, hn⟩ := get' h; exact (hch n).below.dir s ps rt a m r hs ha hn
  · obtain ⟨n, hn⟩ := get' h; exact (hch n).below.ind hci s v m r hv hn
  · obtain ⟨n, hn⟩ := get' h; exact (hch n).below.ind3 hci s a m r h3 ha hn
  · obtain ⟨n, hn⟩ := get h; exact (hch n).nla s a m r hn hm

/-! ## The levels -/

/-- The outer oracle of level 0. -/
theorem fail_belowE : BelowE M T fns (nlaO fun _ _ _ => .fail none) ∧ OracleNLA fun _ _ _ => .fail none :=
  ⟨⟨fun _ _ _ _ _ _ _ _ _ h => (by cases (nlaO_iff.1 h).2), fun _ _ _ _ _ _ h => (by cases (nlaO_iff.1 h).2),
    fun _ _ _ _ _ _ _ h => (by cases (nlaO_iff.1 h).2)⟩, fun _ _ _ _ h => (by cases h)⟩

/-- **One level**: the functions of the table over a level `K` that is below the interpreter, and the runtime `rt`. -/
theorem tab_belowN (hT : TOK T) {rt K : CallOracle} (hb : BelowRt M T rt) (hrn : OracleNLA rt)
    (hty : typedRC fns = true) (hfn : ∀ q ∈ fns, FuncShapedC M T (tyFor fns q.2.2) q.2.2)
    (hK : Below M T fns (nlaO K) ∧ OracleNLA K)
    (hE : ∀ s a m, E s a m = match fns.find? (fun q => q.1 == s) with
      | some q => runFuncCFG T K q.2.1 q.2.2 a m
      | none => rt s a m) : BelowE M T fns (nlaO E) ∧ OracleNLA E := by
  have step : ∀ q ∈ fns, ∀ a m r, NLA m → ConfL T q.2.2.params a.toList →
      runFuncCFG T K q.2.1 q.2.2 a m = .ok r →
      interpretSym M q.1 a m = .ok r ∧ RsConform T q.2.2.ret r.2 := by
    intro q hq a m r hm ha h
    have h1 := List.all_eq_true.1 hty q hq
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    rw [← h1.1.2]
    exact run_below hT hK.1 h1.1.1 (hfn q hq) ha (run_nlaO hK.2 hm h)
  refine ⟨⟨fun s ps t a m r hrt hs ha h => ?_, fun s v m r hrt hv h => ?_, fun s a m r hrt h3 ha h => ?_⟩,
    fun s a m r h hm => ?_⟩
  · obtain ⟨hm, h⟩ := nlaO_iff.1 h
    rw [hE] at h
    split at h
    · rename_i q hq
      obtain ⟨hmem, hk⟩ := find?_some_mem hq
      simp only [beq_iff_eq] at hk
      simp only [sgRC, hrt, hq, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs
      rw [← hk]; exact step q hmem a m r hm ha h
    · rename_i hq
      refine hb.dir s ps t a m r ?_ h
      simpa only [sgRC, hrt, hq, sgExt] using hs
  · obtain ⟨hm, h⟩ := nlaO_iff.1 h
    rw [hE] at h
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
        exact step q hmem _ m r hm (by rw [h2]; exact ⟨hv, trivial⟩) h
    · exact hb.ind s v m r h
  · obtain ⟨hm, h⟩ := nlaO_iff.1 h
    rw [hE] at h
    split at h
    · rename_i q hq
      obtain ⟨hmem, hk⟩ := find?_some_mem hq
      simp only [beq_iff_eq] at hk
      have h1 := List.all_eq_true.1 hty q hmem
      simp only [Bool.and_eq_true] at h1
      obtain ⟨h4, h5⟩ := ptrN_sound hmem h3 (runFuncCFG_size h1.1.1 h) ha
      rw [← hk, ← h5]
      exact step q hmem _ m r hm h4 h
    · exact absurd h (hb.args3 s a m r (ptrN_three h3))
  · rw [hE] at h
    split at h
    · exact runFuncCFG_nla hK.2 h hm
    · exact hrn s a m r h hm

/-- The shapes of the parsed module: `pg_inc`, the `pg_dec` of the module and the functions of the table. -/
def RcShapedN (M : ModuleEnv vctx) (T : MTy → TypeAttr) (fns : List (ByteArray × Nat × MFunc)) : Prop :=
  FuncShapedC M T (tyFor fns incFnLit) incFnLit ∧ FuncShapedC M T (tyFor fns DecI.code) DecI.code ∧
    ∀ q ∈ fns, FuncShapedC M T (tyFor fns q.2.2) q.2.2

theorem RcShapedN.dec (h : RcShapedN M T fns) : FuncShapedC M T tyPtrAll DecI.code := by
  have h1 := h.2.1
  unfold tyFor at h1
  rwa [ite_eq_left (by rw [DecI.pair.name]; decide)] at h1

/-- **A knot is below VeIR's interpreter at every level**: `G E` is the functional of its runtime part over the outer
    oracle `E`, and the outer oracle of level `n + 1` runs the table over level `n`. -/
theorem knot_belowN {K : Nat → CallOracle} {G : CallOracle → CallOracle → CallOracle} (S : ∀ E, DecStep M T E (G E) fd)
    (hT : TOK T) {rt : CallOracle} (hb : BelowRt M T rt) (hrn : OracleNLA rt) (hty : typedRC fns = true)
    (hsh : RcShapedN M T fns) (h0 : K 0 = limF (G fun _ _ _ => .fail none))
    (hs : ∀ n, ∃ E, K (n + 1) = limF (G E) ∧ ∀ s a m, E s a m = match fns.find? (fun q => q.1 == s) with
      | some q => runFuncCFG T (K n) q.2.1 q.2.2 a m
      | none => rt s a m) : ∀ n, Below M T fns (nlaO (K n)) ∧ OracleNLA (K n)
  | 0 => by
    have h := fail_belowE (M := M) (T := T) (fns := fns)
    rw [h0]; exact limF_belowN (S _) hT hsh.1 hsh.dec h.1 h.2
  | n + 1 => by
    obtain ⟨E, hE, he⟩ := hs n
    have h := tab_belowN hT hb hrn hty hsh.2.2 (knot_belowN S hT hb hrn hty hsh h0 hs n) he
    rw [hE]; exact limF_belowN (S E) hT hsh.1 hsh.dec h.1 h.2

/-- What a level returns from a memory with `NLA` is the run of VeIR's interpreter. -/
theorem nlaO_interp (h : Below M T fns (nlaO c)) {s : ByteArray} {ps : List MTy} {rt : MTy}
    (hs : sgRC fns s = some (ps, rt)) {a : Array RuntimeValue} (ha : ConfL T ps a.toList) {m : MemoryState}
    (hm : NLA m) {r : MemoryState × Array RuntimeValue} (hr : c s a m = .ok r) :
    interpretSym M s a m = .ok r ∧ RsConform T rt r.2 := h.dir s ps rt a m r hs ha (nlaO_iff.2 ⟨hm, hr⟩)

/-- The runtime that answers only the product of machine words, by `mu`. -/
def mulRt (mu : AllocFn) : CallOracle := fun s a m =>
  if s = sym "lean_nat_overflow_mul" then mu a m else .fail none

theorem mulRt_below (hT : TOK T) {mu : AllocFn} (h : ∀ a m r, mu a m = .ok r →
      interpretSym M (sym "lean_nat_overflow_mul") a m = .ok r ∧ a.size = 2 ∧ ∃ p : Pointer, r.2 = #[.addr (.val p)]) :
    BelowRt M T (mulRt mu) := by
  have get : ∀ {s a m r}, mulRt mu s a m = .ok r →
      s = sym "lean_nat_overflow_mul" ∧ interpretSym M s a m = .ok r ∧ a.size = 2 ∧ RsConform T .ptr r.2 := by
    intro s a m r hr
    unfold mulRt at hr
    split at hr
    · rename_i hs; subst hs
      obtain ⟨h1, h2, p, h3⟩ := h a m r hr
      refine ⟨rfl, h1, h2, ?_⟩
      rw [h3]; intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      subst hx; exact conforms_addr hT.ptr _
    · cases hr
  refine ⟨fun s ps t a m r hs hr => ?_, fun s v m r hr => ?_, fun s m r hr => ?_, fun s a m r h3 hr => ?_⟩
  · obtain ⟨rfl, h1, -, h2⟩ := get hr
    exact ⟨h1, by rw [ovfMul_ret hs]; exact h2⟩
  · have := (get hr).2.2.1; simp at this
  · have := (get hr).2.2.1; simp at this
  · have := (get hr).2.2.1; omega

theorem mulRt_nla {mu : AllocFn} (h : ∀ a m r, mu a m = .ok r → NLA m → NLA r.1 ∧ r.1.depth = m.depth) :
    OracleNLA (mulRt mu) := by
  intro s a m r hr hm
  unfold mulRt at hr
  split at hr
  · exact h a m r hr hm
  · cases hr

end PureVeir.Proof.RcBlink
