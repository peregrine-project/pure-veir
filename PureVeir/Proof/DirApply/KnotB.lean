module

public import PureVeir.Proof.DirApply.Mod
public import PureVeir.Proof.DirApply.Spec
public import PureVeir.Proof.RcFront.RunB
public import PureVeir.Proof.RcBlink.LinkB
import all Veir.Interpreter.Memory
import all Lean.Compiler.LCNF.Basic

/-!
# The borrowing route with calls of closures on registers: specification and link

* `tableD pd`: `tableB` with the companions `cloD pd` and `applyDir pd applyRCLit`;
* `applySpecC_knotD`: `applySpecC_knotB` for such a table;
* `callSpecCB_of_checkD`: `callSpecCB_of_check`, with the same premises, for `tableD pd` and any `pd` with `k ≤ pd k`;
* `rcMainB_num_freedD`: `rcMainB_num_freedW` for `tableD pd`.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Free.Bor

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF
open PureVeir.Proof.RcBig (tagsNB)
open PureVeir.Proof.Dir (cloD dirCloN)
open PureVeir.Proof.RcMain.Live.Bor (BorB flagsB compCB compBB tableB tableB_fst ownProgB)
open PureVeir.Proof.Arena (W NumB knotR wAl wFree wEnt alStart)

/-- The knot's table with calls of closures on registers. -/
def tableD (pd : Nat → Nat) (ds : List (Decl .impure)) (S : RCB.Sig) (projB : Bool) (Cs Bs : List Name) :
    List (ByteArray × MFunc) :=
  ds.map (fun d => (sym (mangle (nameStr d.name)), (compCB (progC ds) S projB d).getD default)) ++
  (Cs.map (fun g => (sym (mangle (nameStr g) ++ "._clo"), cloD pd (mangle (nameStr g)) (arC ds g))) ++
  ((sym "pg_apply_1", applyDir pd applyRCLit) ::
  Bs.map (fun f => (sym (mangle (nameStr f)), (primLit f).getD default))))

theorem tableD_fst (pd : Nat → Nat) (ds : List (Decl .impure)) (S : RCB.Sig) (projB : Bool) (Cs Bs : List Name) :
    (tableD pd ds S projB Cs Bs).map (·.1) = (namesC ds Cs Bs).map sym := by
  simp [tableD, namesC, Function.comp_def]

section
variable {T : MTy → TypeAttr} [NumM] [LiveB] [NumB] {rt : CallOracle} {w : W} {pd : Nat → Nat}

/-- **`ApplySpecC` at level `n` of the knot**, with calls on registers: `applySpecC_knotB`. -/
theorem applySpecC_knotD {gs : List Name} [NoArr] (ho : NumM.old = false) (hal : NumM.al)
    (hFB : FreeBigOK (rt (sym "pg_free_big"))) {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    {R : RtCtx} {Pg : IProg} (fns : List (ByteArray × Nat × MFunc)) (Cs : List Name)
    (ar : Name → Nat) (fl : Name → List Bool) (Bf : Name → List IVal → Nat) (Pre : Name → List IVal → Prop)
    (hnb : fns.find? (fun q => q.1 == sym "pg_free_big") = none)
    (hPar : ∀ g ∈ Cs, Pg.arity? g = some (ar g))
    (hCs : ∀ g ∈ Cs, g ∈ gs) (hCfl : ∀ g ∈ Cs, fl g = List.replicate (ar g) true) (hpd : ∀ k, k ≤ pd k)
    (hfa : Cs ≠ [] → ∃ s F, fns.find? (fun q => q.1 == sym "pg_apply_1") = some (s, F, applyDir pd applyRCLit))
    (hclo : ∀ g ∈ Cs, ∃ s' Fw, fns.find? (fun q => q.1 == R.cloSym g) =
      some (s', Fw, cloD pd (mangle (nameStr g)) (ar g)))
    (hpos : ∀ g ∈ Cs, 0 < ar g) (hcs5 : ∀ g ∈ Cs, R.cloSym g ≠ sym "pg_apply_1")
    (hcs : ∀ g ∈ Cs, R.cloSym g ≠ sym "pg_inc" ∧ R.cloSym g ≠ sym "pg_dec" ∧
      R.cloSym g ≠ sym "pg_free" ∧ R.cloSym g ≠ sym "pg_alloc")
    (har : ∀ g ∈ Cs, R.arity g = ar g) (hbig : ∀ g ∈ Cs, ar g < 8190) (n : Nat)
    (hP : ∀ m < n, ∀ g ∈ gs, CallSpecCB R Pg (knotB rt w T fi fns m) g (fl g) (Bf g) (Pre g)) :
    ApplySpecC R Pg (knotB rt w T fi fns n) (PapBudget ar Bf) (PapPre Cs ar Pre) := by
  have hs1 : sym "pg_apply_1" ≠ sym "pg_inc" := sym_ne (by decide)
  have hs2 : sym "pg_apply_1" ≠ sym "pg_dec" := sym_ne (by decide)
  have hs3 : sym "pg_apply_1" ≠ sym "pg_free" := sym_ne (by decide)
  have hs4 : sym "pg_apply_1" ≠ sym "pg_alloc" := sym_ne (by decide)
  by_cases hC0 : Cs = []
  · exact ApplySpecC.of_local fun vc vx ⟨g, hg, _⟩ => by rw [hC0] at hg; cases hg
  obtain ⟨s, F, hfa⟩ := hfa hC0
  cases n with
  | zero => exact applySpecC_of_fail fun a m => ⟨none, knotB_zero_fn hs1 hs2 hs3 hs4 a m⟩
  | succ n =>
    obtain ⟨hi, hde, hfr, hall⟩ := knotB_rt (T := T) (fi := fi) (w := w) (decMode_new ho) (.inr hal) hFB hnb n
    refine applySpecC_dirProg hal hT8 hT hT16 hTp fi hi hde hfr hall (F := F)
      (fun a m => knotB_succ_app hfa a m) har hPar hbig hpd fun g hg => ?_
    obtain ⟨h1, h2, h3, h4⟩ := hcs g hg
    unfold CloSpecD
    cases n with
    | zero =>
      split
      · exact ⟨fun _ _ _ _ _ _ m _ _ _ _ _ _ _ _ _ _ _ _ _ => .inl ⟨none, knotB_zero_fn h1 h2 h3 h4 _ m⟩⟩
      · exact cloSpecNC_knotB_zero h1 h2 h3 h4
    | succ k =>
      haveI : BorB := ⟨[], [], []⟩
      obtain ⟨s', Fw, hfw⟩ := hclo g hg
      have hc : CallSpecC R Pg (knotB rt w T fi fns k) g (ar g) (Bf g) (Pre g) :=
        CallSpecCB.toC (by rw [← hCfl g hg]; exact hP k (by omega) g (hCs g hg))
      unfold cloD at hfw
      split
      · rename_i hd
        rw [ite_eq_left hd] at hfw
        exact cloSpecDC_of_callSpecC (Fw := Fw) (fun a m => knotB_succ_fn h1 h2 h3 h4 (hcs5 g hg) hfw a m) hc
      · rename_i hd
        rw [ite_eq_right hd] at hfw
        exact cloSpecNC_knotB_succ hTp (hpos g hg) hfw h1 h2 h3 h4 (hcs5 g hg) hc

/-- **`CallSpecCB` for every declaration of a checked program, with calls on registers**, at every level of the knot of a
    world. The premises are those of `callSpecCB_of_check`. -/
theorem callSpecCB_of_checkD (hpd : ∀ k, k ≤ pd k) [NoArr] (ho : NumM.old = false) (hal : NumM.al) (hC : RtCnt cntRep rt)
    (hFB : FreeBigOK (rt (sym "pg_free_big"))) {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi fuel : Nat)
    {ds : List (Decl .impure)} {S : RCB.Sig} {projB : Bool} {Cs Bs : List Name}
    (h : rcFragB ds Cs Bs = true) (hown : ownProgB ds S projB Cs Bs = true)
    (hcomp : compBB ds S projB = true) (htag : tagsNB ds = true) (hbig : "pg_free_big" ∉ namesC ds Cs Bs) :
    ∀ n, ∀ g ∈ ds.map (·.name), CallSpecCB (rtF ds) (RCB.rcProgB (progC ds) S true projB)
      (knotB rt w T fi (fueled fuel (tableD pd ds S projB Cs Bs)) n) g (flagsB (progC ds) S g)
      (costF (RCB.rcProgB (progC ds) S true projB) g)
      (PreE (RCB.rcProgB (progC ds) S true projB) Cs (arC ds) g) := by
  have hfst := tableD_fst pd ds S projB Cs Bs
  have hc : ∀ g ∈ Cs, _ := fun g hg => closB_of_check h hown hg
  refine callSpecCB_of_tab ho hal hC hFB hT8 hT hT16 hTp fi fuel h hown hcomp htag hbig hfst
    (fun d hd => List.mem_append_left _ (List.mem_map.2 ⟨d, hd, rfl⟩))
    (fun f hf => List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_of_mem _
      (List.mem_map.2 ⟨f, hf, rfl⟩)))) fun n hP => ?_
  exact applySpecC_knotD ho hal hFB hT8 hT hT16 hTp fi _ Cs (arC ds) (flagsB (progC ds) S) _ _
    (tab_none hfst hbig fuel) (fun g hg => (hc g hg).1) (fun g hg => (hc g hg).2.1) (fun g hg => (hc g hg).2.2.1) hpd
    (fun _ => ⟨_, _, tab_look h hfst fuel (List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self))⟩)
    (fun g hg => ⟨_, _, tab_look h hfst fuel
      (List.mem_append_right _ (List.mem_append_left _ (List.mem_map.2 ⟨g, hg, rfl⟩)))⟩)
    (fun g hg => (hc g hg).2.2.2.1) (fun g hg => (hc g hg).2.2.2.2.2.1) (fun g hg => (hc g hg).2.2.2.2.2.2)
    (fun _ _ => rfl) (fun g hg => (hc g hg).2.2.2.2.1) n hP

end

attribute [local instance] cntMode

/-- **The right number of any size, with calls on registers, in every world**: `rcMainB_num_freedW` for `tableD pd`. -/
theorem rcMainB_num_freedD [NumB] {rt : CallOracle} {w : W} {pd : Nat → Nat} (hpd : ∀ k, k ≤ pd k)
    (hC : letI : StartM := alStart; RtCnt cntRep rt)
    (hFB : letI : StartM := alStart; FreeBigOK (rt (sym "pg_free_big")))
    {sg8 sg : IntegerType.Signedness} {T : MTy → Veir.TypeAttr}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi fuel : Nat)
    {ds : List (Decl .impure)} {S : RCB.Sig} {projB : Bool} {Cs Bs : List Name}
    (h : rcFragB ds Cs Bs = true) (hown : ownProgB ds S projB Cs Bs = true)
    (hcomp : compBB ds S projB = true) (htag : tagsNB ds = true) (hbig : "pg_free_big" ∉ namesC ds Cs Bs)
    {root : Name} (hroot : root ∈ ds.map (·.name)) (har : arC ds root = 0)
    {n₀ k : Nat} (hrun : callDecl (progC ds) n₀ root [] = .ok (.num k))
    (hcost : costF (progC ds) root [] < 2 ^ 32) {m : MemoryState} (hinv : HeapInv m)
    (hgl : GlobalsOK m) (hdead : ∀ o ∈ m.objects, o.live = false ∧ o.frame = none) (n : Nat) :
    OkOrFail (knotR (wAl w) wFree rt (wEnt w) T fi (fueled fuel (tableD pd ds S projB Cs Bs)) n
        (sym (mangle (nameStr root))) #[] m) fun r =>
      (letI : StartM := alStart; RunFreed m.objects.size k r) ∧ ∀ (i : Nat) (o : MemoryObject),
        r.1.objects[i]? = some o → i < m.objects.size → o.frame = none → o.live = false :=
  letI : StartM := alStart
  rcMainB_num_freed_spec (call := knotB rt w T fi (fueled fuel (tableD pd ds S projB Cs Bs)) n) h
    (letI : LiveB := ⟨m.objects.size⟩
     callSpecCB_of_checkD (w := w) hpd rfl trivial hC hFB hT8 hT hT16 hTp fi fuel h hown hcomp htag hbig n root hroot)
    har hrun hcost hinv hgl hdead

end PureVeir.Proof.RcMain.Free.Bor
