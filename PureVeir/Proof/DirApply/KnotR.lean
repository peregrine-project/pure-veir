module

public import PureVeir.Proof.DirApply.Mod
public import PureVeir.Proof.DirApply.SpecR
public import PureVeir.Proof.RcFrontR.Run
import all Veir.Interpreter.Memory
import all Lean.Compiler.LCNF.Basic

/-!
# The route with reset and reuse with calls of closures on registers: the specification

* `tableRD pd`: `tableR` with the companions `cloD pd` and `applyDir pd applyRCLit`;
* `applySpecC_knotRD`: `applySpecC_knotB` beside the reuse tokens for such a table;
* `callSpecCB_of_checkRD`: `callSpecCB_of_checkR`, with the same premises, for `tableRD pd` and any `pd` with `k ≤ pd k`;
* `rcMainR_num_freedD`: `rcMainR_num_freedW` for `tableRD pd`.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Free.Reu

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF
open PureVeir.Proof.Dir (cloD dirCloN)
open PureVeir.Proof.RcMain.Live.Reu
open PureVeir.Proof.RcMain.Live.Reu.Gap (app_free)
open PureVeir.Proof.Arena (W NumB knotR wAl wFree wEnt alStart)
open PureVeir.Proof.Arena (DecC)
open PureVeir.Proof.RcMain.Free.Bor (DecMode decMode_new knotB knotB_zero_fn knotB_succ_fn knotB_succ_app knotB_rt
  AlW)

/-- The table of the route with reset and reuse, with calls of closures on registers. -/
def tableRD (pd : Nat → Nat) (dr : List (Decl .impure)) (ss : List Sk) (Cs Bs : List Name) : List (ByteArray × MFunc) :=
  dr.map (fun d => (sym (mangle (nameStr d.name)), (compCR dr ss d).getD default)) ++
  (Cs.map (fun g => (sym (mangle (nameStr g) ++ "._clo"), cloD pd (mangle (nameStr g)) (arR dr ss g))) ++
  ((sym "pg_apply_1", applyDir pd applyRCLit) ::
  (Bs.map (fun f => (sym (mangle (nameStr f)), (primLit f).getD default)) ++
  ss.map (fun s => (sym (mangle (nameStr (skName s))), skFn s)))))

theorem tableRD_fst (pd : Nat → Nat) (dr : List (Decl .impure)) (ss : List Sk) (Cs Bs : List Name) :
    (tableRD pd dr ss Cs Bs).map (·.1) = (namesR dr ss Cs Bs).map sym := by
  simp [tableRD, namesR, Function.comp_def]

section
attribute [local instance] rankAny
variable {T : MTy → TypeAttr} [NumM] [LiveB] [NumB] [CntBound] {rt : CallOracle} {w : W} {pd : Nat → Nat}

/-- **`ApplySpecC` at level `n` of the knot**, with calls on registers: `applySpecC_knotB`. -/
theorem applySpecC_knotRD {gs : List Name} [DecC] (hdm : DecMode) (hal : AlW w)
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
    obtain ⟨hi, hde, hfr, hall⟩ := knotB_rt (T := T) (fi := fi) (w := w) hdm hal hFB hnb n
    refine applySpecC_dirProg hal.gap hT8 hT hT16 hTp fi hi hde hfr hall (F := F)
      (fun a m => knotB_succ_app hfa a m) har hPar hbig hpd fun g hg => ?_
    obtain ⟨h1, h2, h3, h4⟩ := hcs g hg
    unfold CloSpecD
    cases n with
    | zero =>
      split
      · exact ⟨fun _ _ _ _ _ _ _ m _ _ _ _ _ _ _ _ _ _ _ _ _ => .inl ⟨none, knotB_zero_fn h1 h2 h3 h4 _ m⟩⟩
      · exact cloSpecNC_knotB_zero h1 h2 h3 h4
    | succ k =>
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

variable {dr : List (Decl .impure)} {ss : List Sk} {F : Name → List Bool} {Yv : Name → List FVarId} {Cs Bs : List Name}

/-- **`CallSpecCB` for every declaration of a checked program with reuse, with calls on registers**, at every level of the
    knot of a world. The premises are those of `callSpecCB_of_checkR`. -/
theorem callSpecCB_of_checkRD (hpd : ∀ k, k ≤ pd k) [NoArr] (ho : NumM.old = false) (hal : AlW w) (hC : RtCnt cntRep rt)
    (hFB : FreeBigOK (rt (sym "pg_free_big"))) {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi fuel : Nat)
    (h : rcFragR dr ss F Yv Cs Bs = true) (hcomp : compBR dr ss = true) (htag : tagsRB dr = true)
    (hbig : "pg_free_big" ∉ namesR dr ss Cs Bs) :
    ∀ n, ∀ g ∈ dr.map (·.name), CallSpecCB (rtRN dr ss) (progR dr ss)
      (knotB rt w T fi (fueled (fuel + 4) (tableRD pd dr ss Cs Bs)) n) g (F g) (costF (progR dr ss) g)
      (PreE (progR dr ss) Cs (arR dr ss) g) := by
  have hfr := rcFragR_sound h
  have hfst := tableRD_fst pd dr ss Cs Bs
  refine callSpecCB_of_tabR ho hal hC hFB hT8 hT hT16 hTp fi fuel h hcomp htag hbig hfst
    (fun d hd => List.mem_append_left _ (List.mem_map.2 ⟨d, hd, rfl⟩))
    (fun f hf => List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_of_mem _
      (List.mem_append_left _ (List.mem_map.2 ⟨f, hf, rfl⟩)))))
    (fun s hs => List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_of_mem _
      (List.mem_append_right _ (List.mem_map.2 ⟨s, hs, rfl⟩))))) ?_
  exact applySpecC_knotRD (decMode_new ho) hal hFB hT8 hT hT16 hTp fi _ Cs (arR dr ss) F _ _ (tabR_none hfst hbig _)
    (fun g hg => (cloR_of_check hfr hg).1) (fun g hg => (hfr.clo g hg).1) (fun g hg => (hfr.clo g hg).2.2.2) hpd
    (fun _ => ⟨_, _, tabR_look hfr hfst _ (List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self))⟩)
    (fun g hg => ⟨_, _, tabR_look hfr hfst _
      (List.mem_append_right _ (List.mem_append_left _ (List.mem_map.2 ⟨g, hg, rfl⟩)))⟩)
    (fun g hg => (hfr.clo g hg).2.1) (app_free hfr.nodup).2.1 (fun g hg => rcNames_sound (cloR_of_check hfr hg).2)
    (fun _ _ => rfl) (fun g hg => (hfr.clo g hg).2.2.1)

end

attribute [local instance] cntMode

/-- **The right number of any size, with reset and reuse and calls on registers, in every world**: `rcMainR_num_freedW`
    for `tableRD pd`. -/
theorem rcMainR_num_freedD [NumB] {rt : CallOracle} {w : W} {pd : Nat → Nat} (hpd : ∀ k, k ≤ pd k)
    (hC : letI : StartM := alStart; RtCnt cntRep rt)
    (hFB : letI : StartM := alStart; FreeBigOK (rt (sym "pg_free_big")))
    {sg8 sg : IntegerType.Signedness} {T : MTy → Veir.TypeAttr}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi fuel : Nat)
    {dr : List (Decl .impure)} {ss : List Sk} {F : Name → List Bool} {Yv : Name → List FVarId}
    {Cs Bs : List Name} (h : rcFragR dr ss F Yv Cs Bs = true) (hcomp : compBR dr ss = true)
    (htag : tagsRB dr = true) (hbig : "pg_free_big" ∉ namesR dr ss Cs Bs)
    {root : Name} (hroot : root ∈ dr.map (·.name)) (har : arR dr ss root = 0)
    {n₀ k : Nat} (hrun : callDecl (progR dr ss) n₀ root [] = .ok (.num k))
    {m : MemoryState} (hinv : HeapInv m)
    (hgl : GlobalsOK m) (hdead : ∀ o ∈ m.objects, o.live = false ∧ o.frame = none) (n : Nat) :
    OkOrFail (knotR (wAl w) wFree rt (wEnt w) T fi (fueled (fuel + 4) (tableRD pd dr ss Cs Bs)) n
        (sym (mangle (nameStr root))) #[] m) fun r =>
      (letI : StartM := alStart; RunFreed m.objects.size k r) ∧ ∀ (i : Nat) (o : MemoryObject),
        r.1.objects[i]? = some o → i < m.objects.size → o.frame = none → o.live = false :=
  letI : StartM := alStart
  letI : CntBound := ⟨costF (progR dr ss) root [] + 1⟩
  rcMainR_num_freed_spec (call := knotB rt w T fi (fueled (fuel + 4) (tableRD pd dr ss Cs Bs)) n) h hroot
    (letI : LiveB := ⟨m.objects.size⟩
     callSpecCB_of_checkRD (w := w) hpd rfl (.inr trivial) hC hFB hT8 hT hT16 hTp fi fuel h hcomp htag hbig n root hroot)
    har hrun (Nat.lt_succ_self _) hinv hgl hdead

end PureVeir.Proof.RcMain.Free.Reu
