module

public import PureVeir.Proof.RcFront.Apply
public import PureVeir.Proof.Arena.Knot
public import PureVeir.Proof.RcFree.PrimKnot
import all Veir.Interpreter.Memory
import all Veir.Data.LLVM.Int.Basic
import all PureVeir.Compiler.Mlir
import all Lean.Compiler.LCNF.Basic

/-!
# The knot of a world over a runtime with number objects

`knotB rt w`: the knot `knotR` with the allocator, `pg_free` and `pg_apply_1` of the world `w`, for one world. Its
facts have the names and the form of those of `knotP` (`Arena/Gap/KnotL.lean`). `primSpecC_knotB`: the builtins at
every level (the text of `Free.primSpecC_knot`, with the runtime `rt`).
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Free.Bor

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF
open PureVeir.Proof.RcBig (enterF)
open PureVeir.Proof.RcBig.RcMain (rvList_nums)
open PureVeir.Proof.Arena (DecC W padO wAl wFree wEnt NumB knotR extR tabR rcGR knotR_fix al16 symdi symfd symfi symad
  symai symaf)

variable {T : MTy → TypeAttr} {fi : Nat} {fns : List (ByteArray × Nat × MFunc)} {s : ByteArray} [NumB] [DecC]

/-- The knot of the world `w` over the runtime `rt`. -/
noncomputable abbrev knotB (rt : CallOracle) (w : W) (T : MTy → TypeAttr) (fi : Nat)
    (fns : List (ByteArray × Nat × MFunc)) (n : Nat) : CallOracle :=
  knotR (wAl w) wFree rt (wEnt w) T fi fns n

variable {rt : CallOracle} {w : W}

theorem knotB_ext (n : Nat) (hs1 : s ≠ sym "pg_inc") (hs2 : s ≠ sym "pg_dec") (hs3 : s ≠ sym "pg_free")
    (hs4 : s ≠ sym "pg_alloc") (a : Array RuntimeValue) (m : MemoryState) :
    knotB rt w T fi fns n s a m = extR (wAl w) wFree rt (wEnt w) T fi fns n s a m := by
  rw [knotB, knotR_fix]
  simp only [rcGR, ite_eq_right hs1, ite_eq_right hs2, ite_eq_right hs3, ite_eq_right hs4]

theorem knotB_zero_fn (hs1 : s ≠ sym "pg_inc") (hs2 : s ≠ sym "pg_dec") (hs3 : s ≠ sym "pg_free")
    (hs4 : s ≠ sym "pg_alloc") (a : Array RuntimeValue) (m : MemoryState) :
    knotB rt w T fi fns 0 s a m = .fail none := knotB_ext 0 hs1 hs2 hs3 hs4 a m

theorem knotB_succ_none {n : Nat} (hs1 : s ≠ sym "pg_inc") (hs2 : s ≠ sym "pg_dec") (hs3 : s ≠ sym "pg_free")
    (hs4 : s ≠ sym "pg_alloc") (hq : fns.find? (fun q => q.1 == s) = none)
    (a : Array RuntimeValue) (m : MemoryState) : knotB rt w T fi fns (n + 1) s a m = rt s a m := by
  refine (knotB_ext (n + 1) hs1 hs2 hs3 hs4 a m).trans ?_
  simp only [extR, tabR, hq]

theorem knotB_succ_fn {n : Nat} {q : ByteArray × Nat × MFunc} (hs1 : s ≠ sym "pg_inc") (hs2 : s ≠ sym "pg_dec")
    (hs3 : s ≠ sym "pg_free") (hs4 : s ≠ sym "pg_alloc") (hs5 : s ≠ sym "pg_apply_1")
    (hq : fns.find? (fun q => q.1 == s) = some q) (a : Array RuntimeValue) (m : MemoryState) :
    knotB rt w T fi fns (n + 1) s a m = runFuncCFG T (knotB rt w T fi fns n) q.2.1 q.2.2 a m := by
  refine (knotB_ext (n + 1) hs1 hs2 hs3 hs4 a m).trans ?_
  simp only [extR, tabR, hq]
  cases w with
  | none => rfl
  | some c => simp only [wEnt, ite_eq_right hs5]; rfl

theorem knotB_succ_app {n : Nat} {q : ByteArray × Nat × MFunc}
    (hq : fns.find? (fun q => q.1 == sym "pg_apply_1") = some q) (a : Array RuntimeValue) (m : MemoryState) :
    knotB rt w T fi fns (n + 1) (sym "pg_apply_1") a m =
      wEnt w (sym "pg_apply_1") (runFuncCFG T (knotB rt w T fi fns n) q.2.1 q.2.2) a m := by
  refine (knotB_ext (n + 1) (sym_ne (by decide)) (sym_ne (by decide)) (sym_ne (by decide))
    (sym_ne (by decide)) a m).trans ?_
  simp only [extR, tabR, hq]

theorem wFree_eq [NumM] (hal : NumM.al) {args : Array RuntimeValue} (h : FreeArg args) (m : MemoryState) :
    wFree args m = pgFreeModel args m := by
  unfold wFree
  split
  · rfl
  · have : al16 args = true := by
      unfold al16
      split
      · rename_i p rest hp
        simpa using h hal p rest hp
      · rfl
    rw [ite_eq_left this]

/-- **What the world `w` needs of the addresses**: nothing in the plain world, which has no gap and whose `pg_free` is
    the model's; else the mode has aligned objects. -/
def AlW [NumM] (w : W) : Prop := (w = none ∧ NumB.k = none) ∨ NumM.al

theorem AlW.gap [NumM] (h : AlW w) (hw : w ≠ none) : NumM.al := h.resolve_left fun h => hw h.1

/-- `wFree_eq` for the worlds with `AlW`. -/
theorem wFree_eqW [NumM] (hal : AlW w) {args : Array RuntimeValue} (h : FreeArg args) (m : MemoryState) :
    wFree args m = pgFreeModel args m := by
  rcases hal with ⟨-, hk⟩ | hal
  · unfold wFree; rw [hk]
  · exact wFree_eq hal h m

omit [NumB] in
theorem wAl_eq (args : Array RuntimeValue) (m : MemoryState) : wAl w args m = pgAlloc args (padO w m) := by
  cases w <;> rfl

/-- **The knot runs the `pg_dec` of the mode.** -/
def DecMode [NumM] : Prop := DecC.code = decM

omit [NumB] [DecC] in
/-- Without arrays that is the `pg_dec` that frees numbers. -/
theorem decMode_new [NumM] [NoArr] (ho : NumM.old = false) : @DecMode Arena.decCNum _ := (decM_new ho).symm

/-- **The runtime symbols at every level**: `FreeOK` from the contract of `pg_free_big` of the runtime. -/
theorem knotB_rt [NumM] (hd : DecMode) (hal : AlW w) (hF : FreeBigOK (rt (sym "pg_free_big")))
    (hb : fns.find? (fun q => q.1 == sym "pg_free_big") = none) (n : Nat) :
    (∀ args m, knotB rt w T fi fns n (sym "pg_inc") args m =
      runFuncCFG T (knotB rt w T fi fns n) (fi + 4) incFnLit args m) ∧
    (∀ args m, knotB rt w T fi fns n (sym "pg_dec") args m =
      runFuncCFG T (knotB rt w T fi fns n) (fi + 6) decM args m) ∧
    FreeOK (knotB rt w T fi fns n) ∧
    (∀ args m, knotB rt w T fi fns n (sym "pg_alloc") args m = pgAlloc args (padO w m)) := by
  refine ⟨fun a m => ?_, fun a m => ?_, ⟨fun a m h => ?_, fun _ => ?_⟩, fun a m => ?_⟩
  · refine (knotR_fix n _ a m).trans ?_
    simp only [rcGR, ite_eq_right symdi.symm, ite_true]
  · refine (knotR_fix n _ a m).trans ?_
    simp only [rcGR, ite_true, show DecC.code = decM from hd]
  · refine (knotR_fix n _ a m).trans ?_
    simp only [rcGR, ite_eq_right symfd, ite_eq_right symfi, ite_true]
    exact wFree_eqW hal h m
  · have h1 : sym "pg_free_big" ≠ sym "pg_inc" := sym_ne (by decide)
    have h2 : sym "pg_free_big" ≠ sym "pg_dec" := sym_ne (by decide)
    have h3 : sym "pg_free_big" ≠ sym "pg_free" := sym_ne (by decide)
    have h4 : sym "pg_free_big" ≠ sym "pg_alloc" := sym_ne (by decide)
    intro m e k he
    cases n with
    | zero => rw [knotB_zero_fn h1 h2 h3 h4]; exact .inl ⟨none, rfl⟩
    | succ n => rw [knotB_succ_none h1 h2 h3 h4 hb]; exact hF m e k he
  · refine (knotR_fix n _ a m).trans ?_
    simp only [rcGR, ite_eq_right symad, ite_eq_right symai, ite_eq_right symaf, ite_true]
    exact wAl_eq a m

/-- The knot answers an entry point of the contract as `rt`, or fails (level 0). -/
theorem knotB_cntNames (hrt : ∀ s ∈ cntNames, fns.find? (fun q => q.1 == sym s) = none) (n : Nat) {s : String}
    (hs : s ∈ cntNames) (a : Array RuntimeValue) (m : MemoryState) :
    (∃ op, knotB rt w T fi fns n (sym s) a m = .fail op) ∨ knotB rt w T fi fns n (sym s) a m = rt (sym s) a m := by
  have hne : ∀ t : String, t ∉ cntNames → sym s ≠ sym t := fun t ht h => ht (sym_inj h ▸ hs)
  have h1 := hne "pg_inc" (by simp [cntNames])
  have h2 := hne "pg_dec" (by simp [cntNames])
  have h3 := hne "pg_free" (by simp [cntNames])
  have h4 := hne "pg_alloc" (by simp [cntNames])
  cases n with
  | zero => exact .inl ⟨_, knotB_zero_fn h1 h2 h3 h4 a m⟩
  | succ n => exact .inr (knotB_succ_none h1 h2 h3 h4 (hrt s hs) a m)

/-- **The builtins at every level of the knot**: the text of `Free.primSpecC_knot`. -/
theorem primSpecC_knotB [NumM] [LiveB] {R : RtCtx} (hR : R.nat = cntRep) (hC : RtCnt cntRep rt) {Pg : IProg}
    (hrt : ∀ s ∈ cntNames, fns.find? (fun q => q.1 == sym s) = none) {f : Name}
    (hf : f ∈ natPrimsC) (hp : Pg.prim? f = impurePrims false f) {fuel : Nat}
    (hfn : ∀ fn, primLit f = some fn →
      fns.find? (fun q => q.1 == sym (mangle (nameStr f))) =
        some (sym (mangle (nameStr f)), fuel, fn))
    (hsy : mangle (nameStr f) ∉ ["pg_inc", "pg_dec", "pg_free", "pg_alloc"])
    (hsa : sym (mangle (nameStr f)) ≠ sym "pg_apply_1")
    {ps : List RTy} {rty : RTy} (hs : PrimSig Pg f ps rty) (n : Nat) :
    PrimSpecC R Pg (knotB rt w T fi fns n) f ps rty := by
  intro U G Tk D m m₀ vs args v hv hinv hch hcl hbd hrl href hcall
  obtain ⟨k, hcall⟩ := hcall
  have hres := callDecl_prim hs.1 hp hcall
  have hne : ∀ t ∈ ["pg_inc", "pg_dec", "pg_free", "pg_alloc"],
      sym (mangle (nameStr f)) ≠ sym t := fun t ht h => hsy (sym_inj h ▸ ht)
  have h1 := hne "pg_inc" (by simp)
  have h2 := hne "pg_dec" (by simp)
  have h3 := hne "pg_free" (by simp)
  have h4 := hne "pg_alloc" (by simp)
  obtain ⟨fn, hl, hspec⟩ := builtinRun_lit (R := R) T hf hs.2.2
  cases n with
  | zero => exact .inl ⟨none, knotB_zero_fn h1 h2 h3 h4 _ m⟩
  | succ n =>
    rw [knotB_succ_fn h1 h2 h3 h4 hsa (hfn fn hl)]
    obtain ⟨ns, rfl⟩ := primRes_shape hf hres
    obtain ⟨hnum', hmv⟩ := rvList_nums hrl
    rw [hR] at hnum' hmv
    have hG : ∀ x : Nat, (x % 2 = 1 ∨ x ∈ Tk ++ G.flatMap CEnt.ws) → x % 2 = 1 ∨ x ∈ G.map CEnt.a :=
      fun x hx => hx.elim .inl (hcl x)
    have hrl' := hmv m fun p a hp h => hch.natObj hv (hG _ (href p hp)) h
    refine (hspec _ (hR ▸ hC.of_failOr fun s hs a m => knotB_cntNames hrt n hs a m) fuel m _ _ v
      (hv.heapInv hinv) hrl' (fun x hx => by
        obtain ⟨a, ha⟩ := hnum' x hx
        exact (hch.numArg hcl hv hbd (href x hx) ha).imp fun h => h.elim) (fun x y hx hy => by
        by_cases hxy : x = y
        · exact .inr (.inr (.inl hxy))
        · obtain ⟨a, ha⟩ := hnum' x hx
          obtain ⟨b, hb⟩ := hnum' y hy
          exact hch.numSep hcl hv (href x hx) (href y hy) ha hb) hres).mono ?_
    rintro r ⟨m', hr1, hcm, rv, hr2, hrv⟩
    have hchE : CHeap U (enterF m) G Tk := hch.frame (F := []) (DFrame.depth [] m _) (by simp) (by simp)
    have hvE : CountViewD (U.map CEnt.a) D m₀ (enterF m) := hv.depth _
    have hpop : ∀ {U' G' : List CEnt} {T' : List Nat}, CHeap U' m' G' T' → CHeap U' r.1 G' T' := fun h => by
      rw [hr1]; exact h.frame (F := []) (DFrame.popFrame [] m' _) (by simp) (by simp)
    obtain ⟨c, rfl⟩ := primRes_num hf hres
    cases rty with
    | obj =>
      match rv, hrv with
      | .addr (.val x), hrv =>
        have hrv' : NatObj cntRep m' x.address.toNat c := by
          rw [← hR]; simpa only [Rv, RObj] using hrv
        obtain ⟨U', D', m₀', G', hv', hinv₀', hext, hch', hcl', htot, hGG, hn'⟩ :=
          hchE.rtResult hcl hvE hinv (hbd rfl) hcm hr2 hrv' fun y hy => by
            have hy' : .addr (.val y) ∈ args := by simpa using hy
            exact ⟨href y hy', hnum' y hy'⟩
        refine ⟨U', D', m₀'.popFrame m.depth, G', _, hr2, by rw [hr1]; exact hv'.popFrame _,
          heapInv_popFrame hinv₀' _, hext.trans (extends_popFrame _ _), ?_, hGG,
          x.address.toNat, x.address.toNat_lt, by simp, hpop hch', hcl', htot⟩
        simp only [Rv, RObj]
        rw [hR]
        exact hn'.mono (extends_popFrame _ _)
    | u wd =>
      match rv, hrv with
      | .int bw (.val z), hrv =>
        obtain ⟨hinv', hq | ⟨y, hy, -⟩ | ⟨y, e, hy, -⟩⟩ := hcm
        · obtain ⟨hq, -⟩ := hq
          obtain ⟨m₀', D', hv', hinv₀', hext⟩ := hvE.grow hinv hinv' (hchE.ulim (hvE.heapInv hinv)) hq.grow
          exact ⟨U, D', m₀'.popFrame m.depth, G, _, hr2, by rw [hr1]; exact hv'.popFrame _,
            heapInv_popFrame hinv₀' _, hext.trans (extends_popFrame _ _), hrv, fun _ h => h,
            hpop (hchE.quiet hq), hcl, rfl⟩
        · rw [hr2] at hy; simp at hy
        · rw [hr2] at hy; simp at hy

end PureVeir.Proof.RcMain.Free.Bor
