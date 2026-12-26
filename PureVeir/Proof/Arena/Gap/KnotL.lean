module

public import PureVeir.Proof.Arena.Knot
public import PureVeir.Proof.Arena.Gap.Pad
import all Veir.Interpreter.Memory
import all Lean.Compiler.LCNF.Basic

/-!
# The counted knot of a world with a gap

`knotP`: the instance of `knotG` for a world with a gap; its facts have the names and the form of those of
`knotRC`; it answers `lean_nat_overflow_mul` by `ovfRt`, as `knotRC`. `knotGN`: `knotG` with the emitter's `pg_dec` (`decFnNLit`). `knotGN_ref`: it refines `knotG` when no
function of the table has the symbol `pg_free_big` (the text of `knotRCN_ref`).
-/

@[expose] public section

namespace PureVeir.Proof.Arena

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof.Ren PureVeir.Proof.RcMain Lean
open Lean.Compiler.LCNF

variable {T : MTy → TypeAttr}

/-- `rcG` with `decFnNLit` at `pg_dec`. -/
noncomputable def rcGN (al fr : AllocFn) (T : MTy → TypeAttr) (fi : Nat) (E : CallOracle) (c : CallOracle) :
    CallOracle := fun s a m =>
  if s = sym "pg_dec" then runFuncCFG T c (fi + 6) decFnNLit a m else rcG al fr T fi E c s a m

variable {al fr mu : AllocFn} {fi : Nat} {E : CallOracle}

theorem rcGN_mono {c₁ c₂ : CallOracle} (h : OFLe c₁ c₂) :
    OFLe (rcGN al fr T fi E c₁) (rcGN al fr T fi E c₂) := by
  intro s a m
  unfold rcGN
  split
  · exact runFuncCFG_fle h _ _ _ _
  · exact rcG_mono h s a m

/-- The knot `knotG` with the emitter's `pg_dec`. -/
noncomputable def knotGN (al fr mu : AllocFn) (ent : ByteArray → AllocFn → AllocFn) (T : MTy → TypeAttr) (fi : Nat)
    (fns : List (ByteArray × Nat × MFunc)) : Nat → CallOracle
  | 0 => limF (rcGN al fr T fi fun _ _ _ => .fail none)
  | n + 1 => limF (rcGN al fr T fi (tabE T mu ent fns (knotGN al fr mu ent T fi fns n)))

theorem knotG_rt (ent : ByteArray → AllocFn → AllocFn) (fi : Nat) (fns : List (ByteArray × Nat × MFunc)) (n : Nat) :
    (∀ args m, knotG al fr mu ent T fi fns n (sym "pg_inc") args m =
      runFuncCFG T (knotG al fr mu ent T fi fns n) (fi + 4) incFnLit args m) ∧
    (∀ args m, knotG al fr mu ent T fi fns n (sym "pg_dec") args m =
      runFuncCFG T (knotG al fr mu ent T fi fns n) (fi + 6) decFnLit args m) ∧
    (∀ args m, knotG al fr mu ent T fi fns n (sym "pg_free") args m = fr args m) ∧
    (∀ args m, knotG al fr mu ent T fi fns n (sym "pg_alloc") args m = al args m) := by
  refine ⟨fun a m => ?_, fun a m => ?_, fun a m => ?_, fun a m => ?_⟩
  all_goals refine (knotG_fix n _ a m).trans ?_
  · simp only [rcG, if_neg symdi.symm, if_true]
  · simp only [rcG, if_true]
  · simp only [rcG, if_neg symfd, if_neg symfi, if_true]
  · simp only [rcG, if_neg symad, if_neg symai, if_neg symaf, if_true]

theorem knotG_ext {ent : ByteArray → AllocFn → AllocFn} {fns : List (ByteArray × Nat × MFunc)} (n : Nat) {s : ByteArray}
    (hs1 : s ≠ sym "pg_inc") (hs2 : s ≠ sym "pg_dec") (hs3 : s ≠ sym "pg_free") (hs4 : s ≠ sym "pg_alloc")
    (a : Array RuntimeValue) (m : MemoryState) :
    knotG al fr mu ent T fi fns n s a m = extG al fr mu ent T fi fns n s a m := by
  rw [knotG_fix]
  simp only [rcG, if_neg hs1, if_neg hs2, if_neg hs3, if_neg hs4]

/-! ## `knotGN` refines `knotG` -/

theorem rcGN_big (hE : BigFail E) (c : CallOracle) : BigFail (rcGN al fr T fi E c) := by
  intro a m
  have h1 : sym "pg_free_big" ≠ sym "pg_dec" := sym_ne (by decide)
  have h2 : sym "pg_free_big" ≠ sym "pg_inc" := sym_ne (by decide)
  have h3 : sym "pg_free_big" ≠ sym "pg_free" := sym_ne (by decide)
  have h4 : sym "pg_free_big" ≠ sym "pg_alloc" := sym_ne (by decide)
  simp only [rcGN, if_neg h1]; rw [rcG_ext c h1 h2 h3 h4]
  exact hE a m

theorem chainG_ref {E' E : CallOracle} (hE : ORef E' E) (hb : BigFail E') :
    ∀ k, ORef (chainF (rcGN al fr T fi E') k) (chainF (rcG al fr T fi E) k) ∧
      BigFail (chainF (rcGN al fr T fi E') k)
  | 0 => ⟨fun _ _ _ => trivial, fun _ _ => ⟨none, rfl⟩⟩
  | k + 1 => by
    obtain ⟨ih, ihb⟩ := chainG_ref hE hb k
    refine ⟨fun s a m => ?_, rcGN_big hb _⟩
    show RefR Eq (rcGN al fr T fi E' (chainF (rcGN al fr T fi E') k) s a m)
      (rcG al fr T fi E (chainF (rcG al fr T fi E) k) s a m)
    by_cases hd : s = sym "pg_dec"
    · simp only [rcGN, rcG, if_pos hd]
      exact decFnNLit_ref ih ihb _ a m
    simp only [rcGN, rcG, if_neg hd]
    split
    · exact runFuncCFG_oref ih _ _ a m
    split
    · exact RefR.refl _
    split
    · exact RefR.refl _
    · exact hE s a m

theorem limG_ref {E' E : CallOracle} (hE : ORef E' E) (hb : BigFail E') :
    ORef (limF (rcGN al fr T fi E')) (limF (rcG al fr T fi E)) := by
  intro s a m
  by_cases hex : ∃ n, chainF (rcGN al fr T fi E') n s a m ≠ .fail none
  · obtain ⟨n, hn⟩ := hex
    rw [limF_eq rcGN_mono hn]
    have h := (chainG_ref (T := T) (fi := fi) (al := al) (fr := fr) hE hb n).1 s a m
    by_cases hr : chainF (rcG al fr T fi E) n s a m = .fail none
    · rw [hr] at h
      cases hx : chainF (rcGN al fr T fi E') n s a m with
      | fail e => exact trivial
      | ok r => rw [hx] at h; exact h.elim
      | ub e => rw [hx] at h; exact h.elim
    · rw [limF_eq rcG_mono hr]; exact h
  · unfold limF; rw [dif_neg hex]; exact trivial

/-- The change of the entry keeps refinement. -/
def EntRef (ent : ByteArray → AllocFn → AllocFn) : Prop :=
  ∀ s g g', (∀ a m, RefR Eq (g a m) (g' a m)) → ∀ a m, RefR Eq (ent s g a m) (ent s g' a m)

/-- **`knotGN` refines `knotG`**, at every level and on every memory. -/
theorem knotGN_ref {ent : ByteArray → AllocFn → AllocFn} (hent : EntRef ent) (fi : Nat)
    (fns : List (ByteArray × Nat × MFunc)) (hno : NoBig fns) :
    ∀ n, ORef (knotGN al fr mu ent T fi fns n) (knotG al fr mu ent T fi fns n)
  | 0 => limG_ref (fun _ _ _ => trivial) fun _ _ => ⟨none, rfl⟩
  | n + 1 => by
    refine limG_ref (fun s a m => ?_) fun a m => ?_
    · unfold tabE
      cases fns.find? (fun q => q.1 == s) with
      | none => exact RefR.refl _
      | some q => exact hent _ _ _ (fun a m => runFuncCFG_oref (knotGN_ref hent fi fns hno n) _ _ a m) a m
    · have h : fns.find? (fun q => q.1 == sym "pg_free_big") = none := by
        rw [List.find?_eq_none]
        intro q hq; simpa using hno q hq
      simp only [tabE, h, ite_eq_right (sym_ne (by decide) : sym "pg_free_big" ≠ ovfSym)]
      exact ⟨none, rfl⟩

theorem entGap_ref (c : Nat) : EntRef (entGap c) := by
  intro s g g' h a m
  unfold entGap
  split
  · unfold gapApp
    split
    · exact h _ _
    · exact RefR.refl _
  · exact h a m

/-! ## The knot of a world with a gap -/

variable [OvfRt] [PadC]

/-- The counted knot of the world with the gap of `PadC`. -/
noncomputable def knotP (T : MTy → TypeAttr) (fi : Nat) (fns : List (ByteArray × Nat × MFunc)) (n : Nat) :
    CallOracle := knotG (fun a m => pgAlloc a (pad m)) pgFreeModel ovfRt (entGap PadC.c) T fi fns n

theorem knotP_rt (T : MTy → TypeAttr) (fi : Nat) (fns : List (ByteArray × Nat × MFunc)) (n : Nat) :
    (∀ args m, knotP T fi fns n (sym "pg_inc") args m =
      runFuncCFG T (knotP T fi fns n) (fi + 4) incFnLit args m) ∧
    (∀ args m, knotP T fi fns n (sym "pg_dec") args m =
      runFuncCFG T (knotP T fi fns n) (fi + 6) decFnLit args m) ∧
    (∀ args m, knotP T fi fns n (sym "pg_free") args m = pgFreeModel args m) ∧
    (∀ args m, knotP T fi fns n (sym "pg_alloc") args m = pgAlloc args (pad m)) := knotG_rt _ fi fns n

variable {fns : List (ByteArray × Nat × MFunc)} {s : ByteArray}

theorem knotP_zero_fn (hs1 : s ≠ sym "pg_inc") (hs2 : s ≠ sym "pg_dec") (hs3 : s ≠ sym "pg_free")
    (hs4 : s ≠ sym "pg_alloc") (a : Array RuntimeValue) (m : MemoryState) :
    knotP T fi fns 0 s a m = .fail none := knotG_ext 0 hs1 hs2 hs3 hs4 a m

theorem knotP_succ_none {n : Nat} (hs1 : s ≠ sym "pg_inc") (hs2 : s ≠ sym "pg_dec") (hs3 : s ≠ sym "pg_free")
    (hs4 : s ≠ sym "pg_alloc") (hq : fns.find? (fun q => q.1 == s) = none)
    (a : Array RuntimeValue) (m : MemoryState) :
    knotP T fi fns (n + 1) s a m = if s = ovfSym then ovfRt a m else .fail none := by
  refine (knotG_ext (n + 1) hs1 hs2 hs3 hs4 a m).trans ?_
  simp only [extG, tabE, hq]

theorem knotP_succ_fn {n : Nat} {q : ByteArray × Nat × MFunc} (hs1 : s ≠ sym "pg_inc") (hs2 : s ≠ sym "pg_dec")
    (hs3 : s ≠ sym "pg_free") (hs4 : s ≠ sym "pg_alloc") (hs5 : s ≠ sym "pg_apply_1")
    (hq : fns.find? (fun q => q.1 == s) = some q) (a : Array RuntimeValue) (m : MemoryState) :
    knotP T fi fns (n + 1) s a m = runFuncCFG T (knotP T fi fns n) q.2.1 q.2.2 a m := by
  refine (knotG_ext (n + 1) hs1 hs2 hs3 hs4 a m).trans ?_
  simp only [extG, tabE, hq, entGap, if_neg hs5]
  rfl

theorem knotP_succ_app {n : Nat} {q : ByteArray × Nat × MFunc}
    (hq : fns.find? (fun q => q.1 == sym "pg_apply_1") = some q) (a : Array RuntimeValue) (m : MemoryState) :
    knotP T fi fns (n + 1) (sym "pg_apply_1") a m =
      gapApp PadC.c (runFuncCFG T (knotP T fi fns n) q.2.1 q.2.2) a m := by
  refine (knotG_ext (n + 1) (sym_ne (by decide)) (sym_ne (by decide)) (sym_ne (by decide))
    (sym_ne (by decide)) a m).trans ?_
  simp only [extG, tabE, hq, entGap, if_true]
  rfl

/-- The knot fails at the runtime entry points when it has no function of their symbols. -/
theorem rtBox_knotP (hrt : ∀ s ∈ rtNames, fns.find? (fun q => q.1 == sym s) = none) (n : Nat) :
    RtBox (knotP T fi fns n) := by
  have key : ∀ s ∈ rtNames, ∀ a m, (∃ e, knotP T fi fns n (sym s) a m = .fail e) ∨
      s = "lean_nat_overflow_mul" ∧ knotP T fi fns n (sym s) a m = ovfRt a m := by
    intro s hs a m
    have hne : ∀ t : String, t ∉ rtNames → sym s ≠ sym t := fun t ht h => ht (sym_inj h ▸ hs)
    have h1 := hne "pg_inc" (by simp [rtNames, rtExterns])
    have h2 := hne "pg_dec" (by simp [rtNames, rtExterns])
    have h3 := hne "pg_free" (by simp [rtNames, rtExterns])
    have h4 := hne "pg_alloc" (by simp [rtNames, rtExterns])
    cases n with
    | zero => exact .inl ⟨none, knotP_zero_fn h1 h2 h3 h4 a m⟩
    | succ n =>
      rw [knotP_succ_none h1 h2 h3 h4 (hrt s hs) a m]
      by_cases hm : sym s = ovfSym
      · exact .inr ⟨sym_inj hm, by rw [ite_eq_left hm]⟩
      · exact .inl ⟨none, by rw [ite_eq_right hm]⟩
  refine ⟨fun s hs hm a m => (key s hs a m).resolve_right fun h => hm h.1, fun a m => ?_⟩
  rcases key "lean_nat_overflow_mul" (by simp [rtNames, rtExterns]) a m with h | ⟨-, h⟩
  · exact .inl h
  · rw [h]; exact ovfRt_okOrFail a m

/-- **The builtins at every level of the knot**: the text of `primSpecC_knot`. -/
theorem primSpecC_knotP {R : RtCtx} (hnat : R.nat = NatRep.none) {Pg : IProg}
    (hrt : ∀ s ∈ rtNames, fns.find? (fun q => q.1 == sym s) = none) {f : Name}
    (hf : f ∈ natPrimsC) (hp : Pg.prim? f = impurePrims false f) {fuel : Nat}
    (hfn : ∀ fn, primLit f = some fn →
      fns.find? (fun q => q.1 == sym (mangle (nameStr f))) =
        some (sym (mangle (nameStr f)), fuel, fn))
    (hsy : mangle (nameStr f) ∉ ["pg_inc", "pg_dec", "pg_free", "pg_alloc"])
    (hsa : sym (mangle (nameStr f)) ≠ sym "pg_apply_1")
    {ps : List RTy} {rt : RTy} (hs : PrimSig Pg f ps rt) (n : Nat) :
    PrimSpecC R Pg (knotP T fi fns n) f ps rt := by
  intro m m₀ vs args w hrl hcall
  obtain ⟨k, hcall⟩ := hcall
  have hres := callDecl_prim hs.1 hp hcall
  have hne : ∀ t ∈ ["pg_inc", "pg_dec", "pg_free", "pg_alloc"],
      sym (mangle (nameStr f)) ≠ sym t := fun t ht h => hsy (sym_inj h ▸ ht)
  have h1 := hne "pg_inc" (by simp)
  have h2 := hne "pg_dec" (by simp)
  have h3 := hne "pg_free" (by simp)
  have h4 := hne "pg_alloc" (by simp)
  cases n with
  | zero => exact .inl ⟨none, knotP_zero_fn h1 h2 h3 h4 _ m⟩
  | succ n =>
    obtain ⟨fn, hl, hspec⟩ := primFnC_lit hnat T hf hs.2.2
    rw [knotP_succ_fn h1 h2 h3 h4 hsa (hfn fn hl)]
    exact hspec _ (rtBox_knotP hrt n) fuel m m₀ vs args w hrl hres

end PureVeir.Proof.Arena
