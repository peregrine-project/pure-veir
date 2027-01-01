module

public import PureVeir.Proof.Arena.Gap.ReuPad
public import PureVeir.Proof.Arena.SoundF
public import PureVeir.Proof.RcReuse.ApplyProg
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory
import all Veir.Data.LLVM.Int.Basic
import all Lean.Compiler.LCNF.Basic
import all Veir.ForLean
import all Veir.Data.LLVM.Byte.Basic
import all Veir.Data.LLVM.Ptr.Basic
import all Veir.Data.Pointer.Basic
import all Veir.IR.Attribute
import all Std.Data.ByteSlice
import all Init.Data.ByteArray.Extra

/-!
# `pg_apply_1` in a world with a gap, over the heap with tokens

The text of `Gap/BorApply.lean` for the specifications of `RcReuse/Mem.lean`.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Live.Reu.Gap

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF PureVeir.Proof.Arena

variable {T : MTy → TypeAttr} {call : CallOracle} [LiveB] [PadC] [CntBound]

omit [LiveB] [CntBound] in
/-- The allocator of a world with a gap refuses `2^64 - 1` bytes too. -/
theorem maxFails_of_pad (hal : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a (pad m)) : MaxFails call :=
  fun m => by rw [hal]; exact pgAlloc_max_fail _ rfl

omit [LiveB] [PadC] [CntBound] in
theorem cCloPad {c Q : Nat} {m : MemoryState} {e : CEnt} {n : Nat} (h : CClo m e n) :
    CClo (padMem c Q m) e n :=
  ⟨h.even, h.ne0, h.lt, h.len, h.size, objAtPad h.obj, objUniqPad h.uniq, h.count, h.tag, h.nfix, h.fields,
    exclPad h.obj h.excl⟩

/-- **`pg_apply_1` on a closure that the application leaves unsaturated** (`nf + 1 < arity`):
    the emitted `pg_apply_1` satisfies `ApplySpecC` for the closures `pap f us` with
    `us.length = nf`; the result is the closure `pap f (us ++ [vx])`. The budget `nf` covers the
    captured references that the shared case increments. `pg_alloc` is the allocator. -/
theorem applySpecC_pap {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hinc : ∀ args m, call (sym "pg_inc") args m = runFuncCFG T call (fi + 4) incFnLit args m)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    (halloc : ∀ args m, call (sym "pg_alloc") args m = pgAlloc args (pad m))
    {call' : CallOracle} {F : Nat}
    (happ : ∀ args m, call' (sym "pg_apply_1") args m = runFuncCFG T call F applyRCLit args m)
    {R : RtCtx} {Pg : IProg} {f : Name} {nf ar : Nat} (hsz : 8 * nf + 32 < 2 ^ 16)
    (har : R.arity f = ar) (hPar : Pg.arity? f = some ar) (hlt : nf + 1 < ar) :
    ApplySpecC R Pg call' (fun _ _ => nf) (fun vc _ => ∃ us, vc = .pap f us ∧ us.length = nf) := by
  refine ⟨fun K U G c x Tx vc vx k m m₀ D hv hinv hgl hrc hrx hc hx hch hcl hbud hpre => ?_⟩
  obtain ⟨us, rfl, hus⟩ := hpre
  have hrc' := hrc
  simp only [RObj] at hrc'
  obtain ⟨hclo, hfs, -⟩ := hrc'
  obtain ⟨g, hg, rfl, hws, hcc, har', hnf'', hcnt, -, -, -, -⟩ := cloFactsN hv hch hcl hrc
  rw [hus] at hws hnf'' hclo
  rw [har] at har'
  have hlt2 : nf + 1 < R.arity f := by rw [har]; exact hlt
  have hlt' : us.length + 1 < ar := by rw [hus]; exact hlt
  have hgs := hcc.size
  have hglt := hcc.lt
  have hc0 := hcc.ne0
  have hgU := hch.sub g hg
  rw [hws] at hglt hgs
  have hfM : DFrame ([] : List CEnt) m ({ m with depth := m.depth + 1 } : MemoryState) :=
    DFrame.depth [] m _
  have hccM : CClo ({ m with depth := m.depth + 1 } : MemoryState) g (refs G (g.a :: x :: Tx) g.a) :=
    hfM.cClo hcc (by simp) (by simp)
  have hchM : CHeap K U ({ m with depth := m.depth + 1 } : MemoryState) G (g.a :: x :: Tx) :=
    hch.frame hfM (by simp) (by simp)
  obtain ⟨DM, hvM⟩ := hv.ofDFrame hfM (by simp)
  have hN1 := refs_cons_self G (x :: Tx) g.a
  rw [happ, applyRCLit_entry]
  refine OkOrFail.bind ?_ (fun a ha => OkOrFail.ok ha)
  refine okOrFail_runFrom (2 * nf + 6) (fun fu => ?_) F
  obtain ⟨r1, e0, e1, -, e7, e9, e10, e12, e16, ⟨b, e15, hb⟩, hrun1⟩ :=
    apEntry_partial (call := call) hT16 hT g.a (by omega) hc0 ({ m with depth := m.depth + 1 })
      (fu + 2 * nf + 5)
      (Regs.set (Regs.set (fun _ => none) "x1" (.addr (.val ⟨UInt64.ofNat x⟩))) "x0"
        (.addr (.val ⟨UInt64.ofNat g.a⟩))) (by simp [Regs.set]) har' hnf'' hcnt (by omega) hlt
  rw [show fu + (2 * nf + 6) = (fu + 2 * nf + 5) + 1 by omega, hrun1]
  -- the memory with the gap
  have hfold : (Regs.set (Regs.set (fun _ => none) "x1" (.addr (.val ⟨UInt64.ofNat x⟩))) "x0"
        (.addr (.val ⟨UInt64.ofNat g.a⟩)) : Regs) "x0" = some (.addr (.val ⟨UInt64.ofNat g.a⟩)) := by
    simp [Regs.set]
  have hvP : CountViewD (U.map CEnt.a) (DM.filter (· < m₀.objects.size)) (pad m₀)
      (pad ({ m with depth := m.depth + 1 } : MemoryState)) := viewPad hvM
  have hinvP : HeapInv (pad m₀) := heapInvPad hinv
  have hglP : GlobalsOK (pad m₀) := globalsOKPad hgl
  have hccP : CClo (pad ({ m with depth := m.depth + 1 } : MemoryState)) g (refs G (g.a :: x :: Tx) g.a) := cCloPad hccM
  have hchP : CHeap K U (pad ({ m with depth := m.depth + 1 } : MemoryState)) G (g.a :: x :: Tx) :=
    cHeapPad hchM
  rcases alloc_cases (pad ({ m with depth := m.depth + 1 } : MemoryState)) (UInt64.ofNat (8 * nf + 32))
      none with hal | ⟨⟨m1, P⟩, hal⟩
  · have hcallA : call (sym "pg_alloc") #[.int 64 (.val (BitVec.ofNat 64 (8 * nf + 32)))]
        ({ m with depth := m.depth + 1 } : MemoryState) = .fail none := by
      rw [halloc, pgAlloc_eq, hal] <;> rfl
    rw [show fu + 2 * nf + 5 = (fu + 2 * nf + 4) + 1 by omega,
      apPartial_allocFail nf _ (fu + 2 * nf + 4) r1 e9 e12 hcallA]
    exact .inl ⟨none, rfl⟩
  have hcallA : call (sym "pg_alloc") #[.int 64 (.val (BitVec.ofNat 64 (8 * nf + 32)))]
      ({ m with depth := m.depth + 1 } : MemoryState) = .ok (m1, #[.addr (.val P)]) := by
    rw [halloc, pgAlloc_eq, hal] <;> rfl
  obtain ⟨hm1, hlt64, hpast, h16P, h64k⟩ := alloc_ok hal
  have hsn : (UInt64.ofNat (8 * nf + 32)).toNat = 8 * nf + 32 :=
    UInt64.toNat_ofNat_of_lt' (show 8 * nf + 32 < UInt64.size by unfold UInt64.size; omega)
  rw [hsn] at hlt64
  obtain ⟨og, hog, hogl, -, hogb, hogs, hoglt⟩ := hccP.obj
  have hgP : g.a + g.s < P.address.toNat := by
    have := hpast og (Array.mem_of_getElem? hog); omega
  obtain ⟨m2, m3, m4, m5, hcp, hst1, hst2, hst3⟩ :=
    apPartial_mem_ok ⟨UInt64.ofNat x⟩ hccP hws hsz hal
  obtain ⟨hcc5, hm5⟩ := apPartial_cclo hccP hws hsz hx hal hcp hst1 hst2 hst3
  have hN := apPartial_newObj hccP hws hsz hal hcp hst1 hst2 hst3
  have hsrcm : LiveHolds (pad ({ m with depth := m.depth + 1 } : MemoryState)) g.a (8 * nf + 24) :=
    ⟨og, Array.mem_of_getElem? hog, hogl, by omega, by omega, by omega⟩
  have hsrc₀ : LiveHolds (pad m₀) g.a (8 * nf + 24) := by
    obtain ⟨o, ho, hl, -, h1, h2, h3⟩ := hclo.2.2.2.2
    unfold cloObjOff at h2
    exact ⟨o, Array.mem_push.mpr (.inl ho), hl, h1, by omega, h3⟩
  have hsC : ∀ i < 8 * nf + 24, (∀ c' ∈ U.map CEnt.a, g.a + i < c' ∨ c' + 6 ≤ g.a + i) ∨ i < 6 := by
    intro i hi
    by_cases h6 : i < 6
    · exact .inr h6
    · refine .inl fun c' hc' => ?_
      have := hch.udisj.rcAvoid hgU (b := g.a + i) (k := 1) (by omega) (by omega) c' hc'
      omega
  obtain ⟨m₀5, D5, hv5, hinv5, hextP, hgl5, hF5, hobjm5, -, hPl, hobj₀5, hcp5, hnf5, hx5⟩ :=
    apPartial_view hvP hinvP hglP hal hsz hcp hst1 hst2 hst3 hc0 (by omega) hx hsrc₀ hsrcm hsC
  have hext5 : Extends m₀ m₀5 := (extendsPad hinv).trans hextP
  have hfr : ∀ a, HeapHolds m₀ a 1 → a < P.address.toNat := fun a ha => by
    obtain ⟨o', ho', -, -, h1, h2, -⟩ := ha
    have := hvP.objs_past hpast o' (Array.mem_push.mpr (.inl ho')); omega
  have hst1' : m2.llvmStore P (.int 64 ((LLVM.Int.val 17654110539292344321#64).or
      ((LLVM.Int.val (BitVec.ofNat 64 (8 * nf + 32))).shl (LLVM.Int.val 32#64)))) = .ok m3 := by
    rw [partialHdr_eq (by omega)]; exact hst1
  have hr0 : r1 "x0" = some (.addr (.val ⟨UInt64.ofNat g.a⟩)) := by rw [e0]; simp [Regs.set]
  have hr1 : r1 "x1" = some (.addr (.val ⟨UInt64.ofNat x⟩)) := by rw [e1]; simp [Regs.set]
  have hUP : ∀ e ∈ U, e.a + e.s < P.address.toNat ∧
      e.i < (pad ({ m with depth := m.depth + 1 } : MemoryState)).objects.size := by
    intro e he
    obtain ⟨o, ho, hb', hs'⟩ := hchP.uobj e he
    have h := hpast o (Array.mem_of_getElem? ho)
    exact ⟨by omega, (Array.getElem?_eq_some_iff.mp ho).1⟩
  by_cases h1 : refs G (g.a :: x :: Tx) g.a = 1
  · have hb1 : b = 1#1 := hb.mpr h1
    subst hb1
    obtain ⟨r2, f0, f20, -, -, hrun2⟩ := apPartial_runu g.a nf (by omega) _ m1 m2 m3 m4 m5
      (fu + 2 * nf + 4) r1 hr0 hr1 e9 e10 e12 e15 (by omega) hcallA hcp hst1' hst2 hst3
    rw [show fu + 2 * nf + 5 = (fu + 2 * nf + 4) + 1 by omega, hrun2]
    obtain ⟨s, t, rfl⟩ := List.append_of_mem hg
    rw [show fu + 2 * nf + 4 = (fu + 2 * nf + 3) + 1 by omega]
    exact apPartial_tailU hfree hPar hlt' hchP hcl h1 hbud hN hcc5 hm5 hv5 hinv5 hext5 hgl5 hobj₀5
      hPl (by omega) (by omega) hfr hcp5 hnf5 hx5 hclo hfs hus hrx hlt2
      (fun _ h => (Keep.refl _ Tx m₀).ext hv (fun e he => ⟨_, hch.obj e he⟩) h) _ r2
      (by rw [f0]; exact hr0) f20
  · have hb1 : b ≠ 1#1 := fun h => h1 (hb.mp h)
    obtain ⟨k', hk'⟩ : ∃ k', refs G (g.a :: x :: Tx) g.a = k' + 2 :=
      ⟨refs G (g.a :: x :: Tx) g.a - 2, by omega⟩
    obtain ⟨r2, f0, f20, f7, f16, hrun2⟩ := apPartial_runs g.a nf (by omega) _ m1 m2 m3 m4 m5
      (fu + 2 * nf + 4) r1 hr0 hr1 e9 e10 e12 e15 hb1 (by omega) hcallA hcp hst1' hst2 hst3
    rw [show fu + 2 * nf + 5 = (fu + 2 * nf + 4) + 1 by omega, hrun2]
    have hd5 : m5.depth = m.depth + 1 := by
      obtain ⟨-, -, -, d3⟩ := MemoryState.llvmStore_objects hst1
      obtain ⟨-, -, -, d4⟩ := MemoryState.llvmStore_objects hst2
      obtain ⟨-, -, -, d5⟩ := MemoryState.llvmStore_objects hst3
      have hcP : (⟨UInt64.ofNat g.a⟩ : Pointer).address.toNat = g.a :=
        UInt64.toNat_ofNat_of_lt (show g.a < 2 ^ 64 by omega)
      have d2 := copyLoop_depth P ⟨UInt64.ofNat g.a⟩ _
        (by rw [memcpy_eq _ _ _ _ (by rw [hcP]; omega)] at hcp; exact hcp)
      rw [d5, d4, d3, d2, hm1]; rfl
    -- the new closure is the only new object
    have hnewP : ∀ (j : Nat) (o : MemoryObject), m5.objects[j]? = some o →
        (pad ({ m with depth := m.depth + 1 } : MemoryState)).objects.size ≤ j →
        o.frame = none → j ∈ [(pad ({ m with depth := m.depth + 1 } : MemoryState)).objects.size] := by
      intro j o hj hs _
      obtain ⟨on, hpush, -⟩ := hN.objects
      have h := (Array.getElem?_eq_some_iff.mp hj).1
      rw [hpush, Array.size_push] at h
      exact List.mem_singleton.mpr (Nat.le_antisymm (Nat.le_of_lt_succ h) hs)
    rw [show fu + 2 * nf + 4 = (fu + 1) + 2 * nf + 3 by omega]
    exact apPartial_tailS hT8 hT hT16 hTp (maxFails_of_pad halloc) fi hinc hdec hfree hPar hlt' hg hws (by omega)
      (hchP.freshX hF5 (fun _ h => nomatch h) (fun i hi => .inr (Nat.le_of_eq (List.mem_singleton.mp hi).symm)) hnewP) hcl hk' hbud hUP hobjm5 hcc5 (hF5.byteVal hccP.tag (by omega)) hd5 hm5 hv5
      hinv5 hext5 hgl5 hobj₀5 hPl (by omega) (by omega) hfr hcp5 hnf5 hx5 hclo hfs hus hrx hlt2
      (fun _ h => (Keep.refl _ Tx m₀).ext hv (fun e he => ⟨_, hch.obj e he⟩) h)
      (fu + 1) r2 (by rw [f0]; exact hr0) f20 (by rw [f7, e7]) (by rw [f16, e16])

/-- **`ApplySpecC` for the closures of a program, at one level**: an oracle `call'` whose
    `pg_apply_1` runs the emitted `applyRCLit` over `call` satisfies `ApplySpecC` for every
    closure `pap g us` of a declaration `g ∈ Cs` (`PapPre`, `PapBudget`) when `call` satisfies
    `CloSpecNC` of every `g ∈ Cs` with `ar g` words: the partial path, the saturating path without
    captured values, and the saturating path with captured values. -/
theorem applySpecC_prog0 {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hinc : ∀ args m, call (sym "pg_inc") args m = runFuncCFG T call (fi + 4) incFnLit args m)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    (halloc : ∀ args m, call (sym "pg_alloc") args m = pgAlloc args (pad m))
    {call' : CallOracle} {F : Nat}
    (happ : ∀ args m, call' (sym "pg_apply_1") args m = runFuncCFG T call F applyRCLit args m)
    {R : RtCtx} {Pg : IProg} {Cs : List Name} {ar : Name → Nat} {Bf : Name → List IVal → Nat}
    {Pre : Name → List IVal → Prop}
    (har : ∀ g ∈ Cs, R.arity g = ar g) (hPar : ∀ g ∈ Cs, Pg.arity? g = some (ar g))
    (hbig : ∀ g ∈ Cs, ar g < 8190)
    (hclo : ∀ g ∈ Cs, CloSpecNC R Pg call g (ar g) (Bf g) (Pre g)) :
    ApplySpecC R Pg call' (PapBudget ar Bf) (PapPre Cs ar Pre) := by
  refine ApplySpecC.of_local fun vc vx hp => ?_
  obtain ⟨g, hg, us, rfl, hlt, hsat⟩ := hp
  by_cases hpart : us.length + 1 < ar g
  · refine ⟨fun _ _ => us.length, fun vc _ => ∃ us', vc = .pap g us' ∧ us'.length = us.length,
      applySpecC_pap hT8 hT hT16 hTp fi hinc hdec hfree halloc happ
        (by have := hbig g hg; omega) (har g hg) (hPar g hg) hpart, ⟨us, rfl, rfl⟩, ?_⟩
    simp [PapBudget, hpart]
  · have hs : us.length + 1 = ar g := by omega
    have hpre := hsat hs
    have hle : PapBudget ar Bf (.pap g us) vx = Bf g (us ++ [vx]) + us.length := by
      simp [PapBudget, hpart]
    cases hus : us with
    | nil =>
      subst hus
      have h1 : ar g = 1 := by simpa using hs.symm
      have hspec := hclo g hg
      rw [h1] at hspec
      refine ⟨fun _ vx => Bf g [vx], fun vc vx => vc = .pap g [] ∧ Pre g [vx],
        applySpecC_clo1 hT8 hT hT16 hTp fi hdec hfree happ (by rw [har g hg, h1])
          (by rw [hPar g hg, h1]) (cloSpec1C_of_NC hspec), ⟨rfl, by simpa using hpre⟩, ?_⟩
      rw [hle]; simp
    | cons u us' =>
      subst hus
      have hspec := hclo g hg
      rw [← hs] at hspec
      refine ⟨cloBudget (Bf g), fun vc vx => ∃ us'', vc = .pap g us'' ∧ us''.length = (u :: us').length ∧
          Pre g (us'' ++ [vx]),
        applySpecC_cloN hT8 hT hT16 hTp (maxFails_of_pad halloc) fi hinc hdec hfree happ (by simp)
          (by have := hbig g hg; omega) (by rw [har g hg, hs]) (by rw [hPar g hg, hs]) hspec,
        ⟨u :: us', rfl, rfl, hpre⟩, ?_⟩
      rw [hle]; simp [cloBudget]


omit [PadC] in
/-- **`pg_apply_1` with the entry of the worlds.** If an oracle satisfies the specification, so does the
    oracle that first tests the tag of the closure and makes a gap. -/
theorem applySpecC_gap (c : Nat) {call₀ call' : CallOracle} {R : RtCtx} {Pg : IProg} {Bf : IVal → IVal → Nat}
    {Pre : IVal → IVal → Prop} (h : ApplySpecC R Pg call₀ Bf Pre)
    (happ : ∀ a m, call' (sym "pg_apply_1") a m = gapApp c (call₀ (sym "pg_apply_1")) a m)
    (hpap : ∀ vc vx, Pre vc vx → ∃ f us, vc = .pap f us) : ApplySpecC R Pg call' Bf Pre := by
  refine ⟨fun K U G c' x Tx vc vx k m m₀ D hv hinv hgl hrc hrx hc hx hch hcl hbud hpre => ?_⟩
  obtain ⟨f, us, hvc⟩ := hpap vc vx hpre
  have htag : tagOK #[.addr (.val ⟨UInt64.ofNat c'⟩), .addr (.val ⟨UInt64.ofNat x⟩)] m = true := by
    subst hvc
    obtain ⟨g, -, rfl, -, hcc, -⟩ := cloFactsN hv hch hcl hrc
    have h0 : BytesVal m (g.a + 7) 1 245 := hcc.tag; have h1 := h0.2 0 Nat.zero_lt_one
    have h2 : (UInt64.ofNat g.a).toNat = g.a := UInt64.toNat_ofNat_of_lt' hc
    simp only [Nat.add_zero, Nat.pow_zero, Nat.div_one] at h1
    simp only [tagOK, h2, h1]
    rfl
  rw [happ, gapApp, htag, if_pos rfl]
  have he := extendsPad (c := c) (Q := gapQ) hinv
  refine (h.spec K U G c' x Tx vc vx k (padMem c gapQ m) (padMem c gapQ m₀) _ (viewPad hv) (heapInvPad hinv)
    (globalsOKPad hgl) (RObj_mono_ext he _ _ hrc) (RObj_mono_ext he _ _ hrx) hc hx (cHeapPad hch) hcl hbud
    hpre).mono ?_
  rintro r ⟨w, hcd, hfc, p, hr2, hplt, U', m₀', D', G', hv', hinv', hext, hrw, hch', hcl', hbud'⟩
  exact ⟨w, hcd, hfc, p, hr2, hplt, U', m₀', D', G', hv', hinv', (keepPad hinv).trans hext (fun _ h => h), hrw, hch', hcl', hbud'⟩

/-- **`pg_apply_1` of a world with a gap for the closures of a program.** -/
theorem applySpecC_prog {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hinc : ∀ args m, call (sym "pg_inc") args m = runFuncCFG T call (fi + 4) incFnLit args m)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    (halloc : ∀ args m, call (sym "pg_alloc") args m = pgAlloc args (pad m))
    {call' : CallOracle} {F : Nat}
    (happ : ∀ args m, call' (sym "pg_apply_1") args m =
      gapApp PadC.c (runFuncCFG T call F applyRCLit) args m)
    {R : RtCtx} {Pg : IProg} {Cs : List Name} {ar : Name → Nat} {Bf : Name → List IVal → Nat}
    {Pre : Name → List IVal → Prop}
    (har : ∀ g ∈ Cs, R.arity g = ar g) (hPar : ∀ g ∈ Cs, Pg.arity? g = some (ar g))
    (hbig : ∀ g ∈ Cs, ar g < 8190)
    (hclo : ∀ g ∈ Cs, CloSpecNC R Pg call g (ar g) (Bf g) (Pre g)) :
    ApplySpecC R Pg call' (PapBudget ar Bf) (PapPre Cs ar Pre) := by
  refine applySpecC_gap PadC.c (call₀ := fun _ a m => runFuncCFG T call F applyRCLit a m)
    (applySpecC_prog0 hT8 hT hT16 hTp fi hinc hdec hfree halloc (F := F) (fun _ _ => rfl) har hPar hbig hclo)
    happ ?_
  rintro vc vx ⟨g, -, us, hu, -⟩
  exact ⟨g, us, hu⟩


end PureVeir.Proof.RcMain.Live.Reu.Gap
