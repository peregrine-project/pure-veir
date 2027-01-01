module

public import PureVeir.Proof.RcFree.ApplyBase
public import PureVeir.Proof.RcReuse.ApplyBase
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
# `pg_apply_1` on an application that leaves the closure unsaturated, without leaks

The text of `applySpecC_pap` and its lemmas (`RCApplyCnt`), over the heap of `RcFree/Heap.lean`.
New: between its allocation and the release of the old closure the new closure is an exception
(`X = [its index]`); in the unique case the old closure is one until `pg_free`.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Free

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {T : MTy → TypeAttr} {call : CallOracle} [NumM] [LiveB] {X : List Nat}

/-- **The increment loop of `pg_apply_1`'s shared partial path**: from iteration `k` with `j`
    iterations left, `pg_inc` on the captured words `k … nf − 1` of the closure `g`, then `fdone`;
    the references of the captured words are added to those held outside, the view is kept, and
    an object `iA` above the universe that the calls' frames do not kill (frame other than
    `d + 1`, such as the new closure, of frame `none`) stays live with its bytes. -/
theorem apLoopP [RankM] {sg : IntegerType.Signedness} (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hinc : ∀ args m, call (sym "pg_inc") args m = runFuncCFG T call (fi + 4) incFnLit args m)
    {U G : List CEnt} {m₀ : MemoryState} {g : CEnt} (hg : g ∈ G) {Tk0 : List Nat} {B d iA : Nat}
    {oA : MemoryObject} (hfA : oA.frame ≠ some (d + 1)) (hnf : g.ws.length < 65536)
    (hAbove : ∀ e ∈ U, e.a + 4 ≤ oA.base.toNat) :
    ∀ (j k : Nat) (regs : Regs) (Mk : MemoryState) (f : Nat), k + j = g.ws.length →
      (∃ D, CountViewD (U.map CEnt.a) D m₀ Mk) →
      CHeapX X U Mk G ((g.ws.take k).reverse ++ Tk0) → CClosed G ((g.ws.take k).reverse ++ Tk0) →
      total G ((g.ws.take k).reverse ++ Tk0) + (j + B) < 2 ^ 32 →
      BytesVal Mk (g.a + 7) 1 245 →
      Mk.objects[iA]? = some oA → Mk.depth = d →
      regs "k30" = some (.int 64 (.val (BitVec.ofNat 64 k))) →
      regs "v7" = some (.int 64 (.val (BitVec.ofNat 64 g.ws.length))) →
      regs "a16" = some (.addr (.val (ptrAt (g.a + 24)))) →
      ∃ regs' Mn, runFrom T call applyRCLit.blocks (f + 2 * j + 1) apPl.ops.toList apPl.term regs Mk =
          runFrom T call applyRCLit.blocks f apPdone.ops.toList apPdone.term regs' Mn ∧
        regs' "x0" = regs "x0" ∧ regs' "o20" = regs "o20" ∧ regs' "v44" = regs "v44" ∧
        (∃ D, CountViewD (U.map CEnt.a) D m₀ Mn) ∧
        CHeapX X U Mn G (g.ws.reverse ++ Tk0) ∧ CClosed G (g.ws.reverse ++ Tk0) ∧
        total G (g.ws.reverse ++ Tk0) + B < 2 ^ 32 ∧ BytesVal Mn (g.a + 7) 1 245 ∧
        Mn.objects[iA]? = some oA ∧ Mn.depth = d ∧
        (∀ b, b < 2 ^ 64 → oA.base.toNat ≤ b → Mn.byte (UInt64.ofNat b) = Mk.byte (UInt64.ofNat b)) ∧
        DFrame G Mk Mn
  | 0, k, regs, Mk, f, hkj, hv, hch, hcl, hb, htag, hoA, hd, hk, h7, h16 => by
    obtain rfl : k = g.ws.length := by omega
    rw [List.take_of_length_le (Nat.le_refl _)] at hch hcl hb
    obtain ⟨regs', e0, e41, e44, hrun⟩ := apPl_exit (T := T) (call := call) f regs Mk hnf hk h7
    exact ⟨regs', Mk, by rw [Nat.mul_zero, Nat.add_zero]; exact hrun, e0, e41, e44, hv, hch, hcl,
      by omega, htag, hoA, hd, fun _ _ _ => rfl, DFrame.refl G Mk⟩
  | j + 1, k, regs, Mk, f, hkj, ⟨D, hv⟩, hch, hcl, hb, htag, hoA, hd, hk, h7, h16 => by
    have hkl : k < g.ws.length := by omega
    have hgU := hch.sub g hg
    have hcc := (hch.obj g hg).cClo_of_tag htag
    have hgs := hcc.size
    have hglt := hcc.lt
    have hfld := hcc.fields k hkl
    have hw : PtrAt Mk (g.a + 24 + 8 * k) g.ws[k] := by
      have h8 := hcc.obj.scalarAt (b := g.a + 24 + 8 * k) (k := 8) (by omega) (by omega)
        (by unfold cloObjOff at hfld; rwa [show g.a + (24 + 8 * k) = g.a + 24 + 8 * k by omega] at hfld)
      exact h8
    have hwlt : g.ws[k] < 2 ^ 64 := by have := hfld.1; simpa using this
    have hp : g.ws[k] % 2 = 1 ∨ g.ws[k] ∈ ((g.ws.take k).reverse ++ Tk0) ++ G.flatMap CEnt.ws :=
      .inr (List.mem_append_right _ (List.mem_flatMap.mpr ⟨g, hg, List.getElem_mem hkl⟩))
    obtain ⟨Mk', hrun, hch', hfr, hobj', hd', hby'⟩ :=
      incCall_frames hT fi hinc hch hcl hp (by omega) hwlt
    obtain ⟨D', hv'⟩ := hfr.view hv hch.sub
    have hpG : g.ws[k] % 2 = 1 ∨ g.ws[k] ∈ G.map CEnt.a :=
      hcl _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨g, hg, List.getElem_mem hkl⟩))
    -- bytes away from the count words are kept
    have hkeep : ∀ b, b < 2 ^ 64 → (∀ e ∈ U, b < e.a ∨ e.a + 4 ≤ b) →
        Mk'.byte (UInt64.ofNat b) = Mk.byte (UInt64.ofNat b) := by
      intro b hb64 hbU
      apply hby' b hb64
      rcases hpG with hodd | hmem
      · exact .inl hodd
      · obtain ⟨e, he, hea⟩ := List.mem_map.mp hmem
        rw [← hea]; exact .inr (hbU e (hch.sub e he))
    have hgav : ∀ b, g.a + 6 ≤ b → b < g.a + g.s → ∀ e ∈ U, b < e.a ∨ e.a + 4 ≤ b := by
      intro b h1 h2 e he
      have := hch.udisj.rcAvoid hgU (b := b) (k := 1) h1 (by omega) e.a (List.mem_map.mpr ⟨e, he, rfl⟩)
      omega
    have htag' : BytesVal Mk' (g.a + 7) 1 245 :=
      htag.congr fun i hi => hkeep _ (by omega) (hgav _ (by omega) (by simp at hi; omega))
    have hoA' : Mk'.objects[iA]? = some oA := by
      rw [hobj', Array.getElem?_map, hoA, hd]; simp [hfA]
    obtain ⟨regs1, f0, f41, f44, f7, f16, fk, hstep⟩ :=
      apPl_step (T := T) hTp (f + 2 * j + 1) regs Mk Mk' (c := g.a) (by omega) hkl hnf hk h7 h16 hw hrun
    have hch1 : CHeapX X U Mk' G ((g.ws.take (k + 1)).reverse ++ Tk0) := by
      rw [take_succ_reverse hkl]; exact hch'
    have hcl1 : CClosed G ((g.ws.take (k + 1)).reverse ++ Tk0) := by
      rw [take_succ_reverse hkl]; exact hcl.cons hpG
    have hb1 : total G ((g.ws.take (k + 1)).reverse ++ Tk0) + (j + B) < 2 ^ 32 := by
      rw [take_succ_reverse hkl]
      simp only [total, List.cons_append, List.length_cons, List.length_append] at hb ⊢; omega
    obtain ⟨regs', Mn, hrun', e0, e41, e44, hvn, hchn, hcln, hbn, htagn, hoAn, hdn, hbyn, hfrn⟩ :=
      apLoopP hT hTp fi hinc hg hfA hnf hAbove j (k + 1) regs1 Mk' f (by omega) ⟨D', hv'⟩ hch1 hcl1 hb1
        htag' hoA' (by rw [hd', hd]) fk (by rw [f7]; exact h7) (by rw [f16]; exact h16)
    refine ⟨regs', Mn, ?_, by rw [e0, f0], by rw [e41, f41], by rw [e44, f44], hvn, hchn, hcln, hbn,
      htagn, hoAn, hdn, fun b hb64 hbA => ?_, hfr.trans hfrn (fun e he => he)⟩
    · rw [show f + 2 * (j + 1) + 1 = (f + 2 * j + 1) + 2 by omega, hstep]; exact hrun'
    · rw [hbyn b hb64 hbA, hkeep b hb64 fun e he => .inr (by have := hAbove e he; omega)]

/-- **`apLoopP` with no bound on the references**: the loop fails, where a `pg_inc` fails, or does as in
    `apLoopP`. The bound `W` of the budget is any number. -/
theorem apLoopP_chk [RankM] {sg : IntegerType.Signedness} (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (hmx : MaxFails call) (fi : Nat)
    (hinc : ∀ args m, call (sym "pg_inc") args m = runFuncCFG T call (fi + 4) incFnLit args m)
    {U G : List CEnt} {m₀ : MemoryState} {g : CEnt} (hg : g ∈ G) {Tk0 : List Nat} {B d iA W : Nat}
    {oA : MemoryObject} (hfA : oA.frame ≠ some (d + 1)) (hnf : g.ws.length < 65536)
    (hAbove : ∀ e ∈ U, e.a + 4 ≤ oA.base.toNat) :
    ∀ (j k : Nat) (regs : Regs) (Mk : MemoryState) (f : Nat), k + j = g.ws.length →
      (∃ D, CountViewD (U.map CEnt.a) D m₀ Mk) →
      CHeapX X U Mk G ((g.ws.take k).reverse ++ Tk0) → CClosed G ((g.ws.take k).reverse ++ Tk0) →
      total G ((g.ws.take k).reverse ++ Tk0) + (j + B) < W →
      BytesVal Mk (g.a + 7) 1 245 →
      Mk.objects[iA]? = some oA → Mk.depth = d →
      regs "k30" = some (.int 64 (.val (BitVec.ofNat 64 k))) →
      regs "v7" = some (.int 64 (.val (BitVec.ofNat 64 g.ws.length))) →
      regs "a16" = some (.addr (.val (ptrAt (g.a + 24)))) →
      (∃ op, runFrom T call applyRCLit.blocks (f + 2 * j + 1) apPl.ops.toList apPl.term regs Mk = .fail op) ∨
      ∃ regs' Mn, runFrom T call applyRCLit.blocks (f + 2 * j + 1) apPl.ops.toList apPl.term regs Mk =
          runFrom T call applyRCLit.blocks f apPdone.ops.toList apPdone.term regs' Mn ∧
        regs' "x0" = regs "x0" ∧ regs' "o20" = regs "o20" ∧ regs' "v44" = regs "v44" ∧
        (∃ D, CountViewD (U.map CEnt.a) D m₀ Mn) ∧
        CHeapX X U Mn G (g.ws.reverse ++ Tk0) ∧ CClosed G (g.ws.reverse ++ Tk0) ∧
        total G (g.ws.reverse ++ Tk0) + B < W ∧ BytesVal Mn (g.a + 7) 1 245 ∧
        Mn.objects[iA]? = some oA ∧ Mn.depth = d ∧
        (∀ b, b < 2 ^ 64 → oA.base.toNat ≤ b → Mn.byte (UInt64.ofNat b) = Mk.byte (UInt64.ofNat b)) ∧
        DFrame G Mk Mn
  | 0, k, regs, Mk, f, hkj, hv, hch, hcl, hb, htag, hoA, hd, hk, h7, h16 => by
    obtain rfl : k = g.ws.length := by omega
    rw [List.take_of_length_le (Nat.le_refl _)] at hch hcl hb
    obtain ⟨regs', e0, e41, e44, hrun⟩ := apPl_exit (T := T) (call := call) f regs Mk hnf hk h7
    exact .inr ⟨regs', Mk, by rw [Nat.mul_zero, Nat.add_zero]; exact hrun, e0, e41, e44, hv, hch, hcl,
      by omega, htag, hoA, hd, fun _ _ _ => rfl, DFrame.refl G Mk⟩
  | j + 1, k, regs, Mk, f, hkj, ⟨D, hv⟩, hch, hcl, hb, htag, hoA, hd, hk, h7, h16 => by
    have hkl : k < g.ws.length := by omega
    have hgU := hch.sub g hg
    have hcc := (hch.obj g hg).cClo_of_tag htag
    have hgs := hcc.size
    have hglt := hcc.lt
    have hfld := hcc.fields k hkl
    have hw : PtrAt Mk (g.a + 24 + 8 * k) g.ws[k] := by
      have h8 := hcc.obj.scalarAt (b := g.a + 24 + 8 * k) (k := 8) (by omega) (by omega)
        (by unfold cloObjOff at hfld; rwa [show g.a + (24 + 8 * k) = g.a + 24 + 8 * k by omega] at hfld)
      exact h8
    have hwlt : g.ws[k] < 2 ^ 64 := by have := hfld.1; simpa using this
    have hp : g.ws[k] % 2 = 1 ∨ g.ws[k] ∈ ((g.ws.take k).reverse ++ Tk0) ++ G.flatMap CEnt.ws :=
      .inr (List.mem_append_right _ (List.mem_flatMap.mpr ⟨g, hg, List.getElem_mem hkl⟩))
    rcases incCall_frames_chk hT hmx fi hinc hch hcl hp hwlt with
      ⟨op, hop⟩ | ⟨Mk', hrun, hch', hfr, hobj', hd', hby'⟩
    · refine .inl ⟨op, ?_⟩
      rw [show f + 2 * (j + 1) + 1 = (f + 2 * j + 1) + 2 by omega]
      exact apPl_fail hTp _ regs Mk (c := g.a) (by omega) hkl hnf hk h7 h16 hw hop
    obtain ⟨D', hv'⟩ := hfr.view hv hch.sub
    have hpG : g.ws[k] % 2 = 1 ∨ g.ws[k] ∈ G.map CEnt.a :=
      hcl _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨g, hg, List.getElem_mem hkl⟩))
    -- bytes away from the count words are kept
    have hkeep : ∀ b, b < 2 ^ 64 → (∀ e ∈ U, b < e.a ∨ e.a + 4 ≤ b) →
        Mk'.byte (UInt64.ofNat b) = Mk.byte (UInt64.ofNat b) := by
      intro b hb64 hbU
      apply hby' b hb64
      rcases hpG with hodd | hmem
      · exact .inl hodd
      · obtain ⟨e, he, hea⟩ := List.mem_map.mp hmem
        rw [← hea]; exact .inr (hbU e (hch.sub e he))
    have hgav : ∀ b, g.a + 6 ≤ b → b < g.a + g.s → ∀ e ∈ U, b < e.a ∨ e.a + 4 ≤ b := by
      intro b h1 h2 e he
      have := hch.udisj.rcAvoid hgU (b := b) (k := 1) h1 (by omega) e.a (List.mem_map.mpr ⟨e, he, rfl⟩)
      omega
    have htag' : BytesVal Mk' (g.a + 7) 1 245 :=
      htag.congr fun i hi => hkeep _ (by omega) (hgav _ (by omega) (by simp at hi; omega))
    have hoA' : Mk'.objects[iA]? = some oA := by
      rw [hobj', Array.getElem?_map, hoA, hd]; simp [hfA]
    obtain ⟨regs1, f0, f41, f44, f7, f16, fk, hstep⟩ :=
      apPl_step (T := T) hTp (f + 2 * j + 1) regs Mk Mk' (c := g.a) (by omega) hkl hnf hk h7 h16 hw hrun
    have hch1 : CHeapX X U Mk' G ((g.ws.take (k + 1)).reverse ++ Tk0) := by
      rw [take_succ_reverse hkl]; exact hch'
    have hcl1 : CClosed G ((g.ws.take (k + 1)).reverse ++ Tk0) := by
      rw [take_succ_reverse hkl]; exact hcl.cons hpG
    have hb1 : total G ((g.ws.take (k + 1)).reverse ++ Tk0) + (j + B) < W := by
      rw [take_succ_reverse hkl]
      simp only [total, List.cons_append, List.length_cons, List.length_append] at hb ⊢; omega
    rcases apLoopP_chk hT hTp hmx fi hinc hg hfA hnf hAbove j (k + 1) regs1 Mk' f (by omega) ⟨D', hv'⟩ hch1 hcl1
        hb1 htag' hoA' (by rw [hd', hd]) fk (by rw [f7]; exact h7) (by rw [f16]; exact h16) with
      ⟨op, hop⟩ | ⟨regs', Mn, hrun', e0, e41, e44, hvn, hchn, hcln, hbn, htagn, hoAn, hdn, hbyn, hfrn⟩
    · exact .inl ⟨op, by rw [show f + 2 * (j + 1) + 1 = (f + 2 * j + 1) + 2 by omega, hstep]; exact hop⟩
    refine .inr ⟨regs', Mn, ?_, by rw [e0, f0], by rw [e41, f41], by rw [e44, f44], hvn, hchn, hcln, hbn,
      htagn, hoAn, hdn, fun b hb64 hbA => ?_, hfr.trans hfrn (fun e he => he)⟩
    · rw [show f + 2 * (j + 1) + 1 = (f + 2 * j + 1) + 2 by omega, hstep]; exact hrun'
    · rw [hbyn b hb64 hbA, hkeep b hb64 fun e he => .inr (by have := hAbove e he; omega)]

/-- **`pg_dec` at count `k + 2` with its heap facts**: `decCall_decr_frames` together with
    `decCall_spec`'s counted heap and frame for the same result. -/
theorem decCall_decr_full [RankM] {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decM args m)
    (hfree : FreeOK call)
    {U G : List CEnt} {Tk : List Nat} {m : MemoryState} {c k : Nat} (h : CHeapX X U m G (c :: Tk))
    (hc : c < 2 ^ 64) (he : c % 2 = 0) (hc0 : c ≠ 0) (hs : ScalarAt m c 4 (k + 2)) :
    ∃ m', call (sym "pg_dec") #[.addr (.val ⟨UInt64.ofNat c⟩)] m =
        .ok (m', #[.addr (.val ⟨UInt64.ofNat c⟩)]) ∧
      m'.objects = m.objects.map (fun o => if o.frame = some (m.depth + 1) then { o with live := false } else o) ∧
      (∀ b, b < 2 ^ 64 → (b < c ∨ c + 4 ≤ b) → m'.byte (UInt64.ofNat b) = m.byte (UInt64.ofNat b)) ∧
      ∃ G', G'.Sublist G ∧ CHeapX X U m' G' Tk ∧ DFrame G m m' := by
  obtain ⟨m', hcall, hobjs, -, -, hbytes, -⟩ := decCall_decr_frames hT8 hT hT16 hTp fi hdec hc he hc0 hs
  have hspec := decCall_spec hT8 hT hT16 hTp fi hdec hfree h hc
  rw [hcall] at hspec
  rcases hspec with ⟨op, hop⟩ | ⟨r, hr, -, G', hsub, hch', hfr⟩
  · cases hop
  cases hr
  exact ⟨m', hcall, hobjs, hbytes, G', hsub, hch', hfr⟩

/-- **The counted heap after the shared release of the partial path**: after the increment loop
    (`DFrame G Mk Mn`), the old closure's reference `c` is at count `k + 2`; `pg_dec` releases it,
    and the new closure `e` (count 1 at `Mk`, above the universe `U`) carries its facts through
    the loop and the call and enters the counted heap with its words `Lf` taken from the
    references. -/
theorem apPartial_heapShared {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decM args m)
    (hfree : FreeOK call)
    {U G : List CEnt} {Tr Lf Tk : List Nat} {Mk Mn : MemoryState} {c k : Nat} {e : CEnt}
    (hch : CHeapX (e.i :: X) U Mn G (c :: Tr)) (hcl : CClosed G (c :: Tr)) (hp : Tr.Perm (Lf ++ Tk))
    (hc : c < 2 ^ 64) (he : c % 2 = 0) (hc0 : c ≠ 0) (hs : ScalarAt Mn c 4 (k + 2))
    (hfr : DFrame G Mk Mn) (hws : e.ws = Lf) (hcc : CAny Mk e 1)
    (hU : ∀ g ∈ U, g.a + g.s < e.a ∧ ∀ i ∈ idxs g, i < e.i) (hn : arrI e = none)
    (h16 : NumM.al → e.a % 16 = 0)
    (huo : ∃ o : MemoryObject, Mk.objects[e.i]? = some o ∧ o.base.toNat = e.a ∧ o.size = e.s) :
    ∃ m', call (sym "pg_dec") #[.addr (.val ⟨UInt64.ofNat c⟩)] Mn =
        .ok (m', #[.addr (.val ⟨UInt64.ofNat c⟩)]) ∧
      m'.objects = Mn.objects.map (fun o => if o.frame = some (Mn.depth + 1) then { o with live := false } else o) ∧
      (∀ b, b < 2 ^ 64 → (b < c ∨ c + 4 ≤ b) → m'.byte (UInt64.ofNat b) = Mn.byte (UInt64.ofNat b)) ∧
      ∃ G', G'.Sublist G ∧ CHeapX X (e :: U) m' (e :: G') (e.a :: Tk) ∧
        CClosed (e :: G') (e.a :: Tk) ∧ total (e :: G') (e.a :: Tk) = total G' (Lf ++ Tk) + 1 ∧
        DFrame G Mk m' := by
  obtain ⟨m', hcall, hobjs, hbytes, G', hsub, hch', hfr'⟩ :=
    decCall_decr_full hT8 hT hT16 hTp fi hdec hfree hch hc he hc0 hs
  have hGU : ∀ g ∈ G, g ∈ U := hch.sub
  have hG8 : ∀ g ∈ G, 4 ≤ g.s := fun g hg => by have := (hch.obj g hg).size; omega
  have hF : DFrame G Mk m' := hfr.trans hfr' (fun _ h => h)
  have hcc' : CAny m' e 1 := hF.cAny hcc (fun g hg => ⟨fun i hi hi' => by
      rw [idxs_of_none hn, List.mem_singleton] at hi
      rw [hi] at hi'; exact Nat.lt_irrefl _ ((hU g (hGU g hg)).2 _ hi'),
    Or.inr (by have := (hU g (hGU g hg)).1; omega)⟩) hG8
  have huo' : ∃ o : MemoryObject, m'.objects[e.i]? = some o ∧ o.base.toNat = e.a ∧
      o.size = e.s := by
    obtain ⟨o, ho, hb, hsz⟩ := huo
    obtain ⟨o', h', b', s', -, -⟩ := hF.kill e.i o ho
    exact ⟨o', h', by rw [b']; exact hb, by rw [s']; exact hsz⟩
  have hcl' : CClosed G' (Lf ++ Tk) := (CClosed.after hcl hsub hch' hGU).perm hp
  obtain ⟨h1, h2, h3⟩ := (hch'.perm hp).addAny hcl' hws hcc' hU hn h16
  exact ⟨m', hcall, hobjs, hbytes, G', hsub, h1, h2, h3, hF⟩

/-- **The counted heap after the unique release of the partial path**: the old closure `g` has
    count 1; its words move into the new closure `e` (followed by the words `Lx` taken from the
    references), which enters the counted heap at the memory after the block, and `pg_free`
    kills `g`. -/
theorem apPartial_heapUnique {U s t : List CEnt} {m m5 : MemoryState} {g e : CEnt}
    {Lx Tk : List Nat} (hch : CHeap U m (s ++ g :: t) (g.a :: (Lx ++ Tk)))
    (hcl : CClosed (s ++ g :: t) (g.a :: (Lx ++ Tk)))
    (h1 : refs (s ++ g :: t) (g.a :: (Lx ++ Tk)) g.a = 1)
    (hN : NewObj m m5 e) (hws : e.ws = g.ws ++ Lx) (hc : CAny m5 e 1)
    (hng : arrI g = none) (hn : arrI e = none) (h16 : NumM.al → e.a % 16 = 0) :
    pgFreeModel #[.addr (.val ⟨UInt64.ofNat g.a⟩)] m5 =
        .ok ({ m5 with objects := m5.objects.modify g.i fun o => { o with live := false } },
          #[.addr (.val ⟨UInt64.ofNat g.a⟩)]) ∧
      CHeap (e :: U) ({ m5 with objects := m5.objects.modify g.i fun o => { o with live := false } })
        (e :: (s ++ t)) (e.a :: Tk) ∧
      CClosed (e :: (s ++ t)) (e.a :: Tk) ∧
      total (e :: (s ++ t)) (e.a :: Tk) = total (s ++ g :: t) (g.a :: (Lx ++ Tk)) := by
  have hgG : g ∈ s ++ g :: t := by simp
  have hgU : g ∈ U := hch.sub g hgG
  have hcg : CAny m5 g 1 := by have := (hch.obj g hgG).newObj hN (by have := hc.lt; omega); rwa [h1] at this
  have hgs := hcg.size
  have hpf := pgFree_at hcg.obj (by omega) hcg.uniq
  obtain ⟨hchd, hT0, hwsd, hne⟩ := hch.detach h1 hng
  have hcld := hcl.detach hT0 hwsd
  rw [← List.append_assoc] at hchd hcld
  obtain ⟨h2, h3, h4⟩ := hchd.allocAny hcld hN hws hc hn h16
  have hge : g.a ≠ e.a := by
    obtain ⟨o, ho, hb, hs⟩ := hch.uobj g hgU
    have := hN.past o (Array.mem_of_getElem? ho); omega
  refine ⟨hpf, h2.kill (by simp [hgU]) ?_, h3, ?_⟩
  · intro e' he'
    rcases List.mem_cons.mp he' with h | h
    · rw [h]; exact hge.symm
    · exact hne e' h
  · have := wlen_of_none hng
    rw [h4]
    simp only [total, List.length_cons, List.length_append, List.map_append, List.map_cons,
      List.sum_append, List.sum_cons]
    omega

set_option maxHeartbeats 1000000 in
/-- **The tail of the unique case of the partial path**: from the block `pu` (the old closure `g`
    at count 1; the new closure at `P` built by the block `partial`, with the view through the
    block), `pg_free` on `g` and the return of `P` give `ApplySpecC`'s postcondition after the
    callee's `popFrame`. -/
theorem apPartial_tailU (hfree : FreeOK call)
    {R : RtCtx} {Pg : IProg} {f : Name} {us : List IVal} {vx : IVal} {ar : Nat}
    (hPar : Pg.arity? f = some ar) (hlt' : us.length + 1 < ar)
    {U s t : List CEnt} {g : CEnt} {x : Nat} {Tx : List Nat} {k nf d : Nat}
    {M m5 m₀ m₀5 : MemoryState} {D5 : List Nat} {P : Pointer}
    (hch : CHeap U M (s ++ g :: t) (g.a :: x :: Tx)) (hcl : CClosed (s ++ g :: t) (g.a :: x :: Tx))
    (h1 : refs (s ++ g :: t) (g.a :: x :: Tx) g.a = 1) (hng : arrI g = none)
    (hbud : total (s ++ g :: t) (g.a :: x :: Tx) + (nf + k) < 2 ^ 32)
    (hN : NewObj M m5
      { a := P.address.toNat, ws := g.ws ++ [x], i := M.objects.size, s := 8 * nf + 32 })
    (hcc5 : CClo m5
      { a := P.address.toNat, ws := g.ws ++ [x], i := M.objects.size, s := 8 * nf + 32 } 1)
    (hm5 : BytesVal m5 P.address.toNat 8 (RC.initWord cloTag 0 (8 * nf + 32)))
    (hv5 : CountViewD (U.map CEnt.a) D5 m₀5 m5) (hinv5 : HeapInv m₀5) (hext5 : Extends m₀ m₀5)
    (hgl5 : GlobalsOK m₀5) {iA : Nat}
    (hobj5 : m₀5.objects[iA]? = some { base := P.address, size := 8 * nf + 32, frame := none })
    (hPl : P.address.toNat + (8 * nf + 32) < 2 ^ 64) (hP2 : P.address.toNat % 2 = 0)
    (hP0 : P.address.toNat ≠ 0) (hPal : NumM.al → P.address.toNat % 16 = 0)
    (hfr : ∀ a, HeapHolds m₀ a 1 → a < P.address.toNat)
    (hcp5 : ∀ i, 8 ≤ i → i < 8 * nf + 24 → (i < 18 ∨ 20 ≤ i) → ∀ v,
      m₀.byte (UInt64.ofNat (g.a + i)) = ⟨v, 0⟩ →
        m₀5.byte (UInt64.ofNat (P.address.toNat + i)) = ⟨v, 0⟩)
    (hnf5 : BytesVal m₀5 (P.address.toNat + 18) 2 (nf + 1))
    (hx5 : BytesVal m₀5 (P.address.toNat + (8 * nf + 24)) 8 x)
    (hclo : ClosureAt m₀ g.a (R.cloSym f) (R.arity f) nf)
    (hfs : RFields R m₀ us (g.a + cloObjOff 0))
    (hus : us.length = nf) (hrx : RObj R m₀ vx x) (hlt : nf + 1 < R.arity f)
    (fb : Nat) (regs : Regs)
    (h0 : regs "x0" = some (.addr (.val ⟨UInt64.ofNat g.a⟩)))
    (h20 : regs "o20" = some (.addr (.val P))) :
    OkOrFail (runFrom T call applyRCLit.blocks (fb + 1) apPu.ops.toList apPu.term regs m5)
      (fun a => ∃ w, (∃ n, applyVal Pg n (.pap f us) [vx] = .ok w) ∧ IVal.FirstClass w ∧ ∃ p,
        #[a.1] = #[.addr (.val ⟨UInt64.ofNat p⟩)] ∧ p < 2 ^ 64 ∧
        ∃ (U' : List CEnt) (m₀' : MemoryState) (D' : List Nat) (G' : List CEnt),
          CountViewD (U'.map CEnt.a) D' m₀' (a.2.popFrame d) ∧ HeapInv m₀' ∧ Extends m₀ m₀' ∧
          RObj R m₀' w p ∧ CHeap U' (a.2.popFrame d) G' (p :: Tx) ∧ CClosed G' (p :: Tx) ∧
          total G' (p :: Tx) + k < 2 ^ 32) := by
  have hgG : g ∈ s ++ g :: t := by simp
  have hgU : g ∈ U := hch.sub g hgG
  have hgs : 8 ≤ g.s := (hch.obj g hgG).size
  have hgP : g.a + g.s < P.address.toNat := by
    obtain ⟨o, ho, hb, hs⟩ := hch.uobj g hgU
    have h := hN.past o (Array.mem_of_getElem? ho)
    change o.base.toNat + o.size < P.address.toNat at h
    omega
  obtain ⟨hpf, hchU, hclU, htotU⟩ := apPartial_heapUnique (Lx := [x]) (Tk := Tx) hch hcl h1 hN rfl
    (Or.inr (Or.inl hcc5)) hng (cClo_arrI hcc5) hPal
  have hfr' := hpf
  rw [← hfree.free (by omega) fun ha => hch.udisj.al ha g hgU hng] at hfr'
  rw [apPu_run fb regs m5 _ h0 h20 hfr']
  refine OkOrFail.ok ?_
  obtain ⟨i6, hv6⟩ := hv5.free hpf
  obtain ⟨D7, hv7⟩ := hv6.ofDFrame (DFrame.popFrame ([] : List CEnt) _ d) (by simp [ext])
  have hm7 : BytesVal (({ m5 with objects := m5.objects.modify g.i fun o => { o with live := false } } :
      MemoryState).popFrame d) P.address.toNat 8 (RC.initWord cloTag 0 (8 * nf + 32)) :=
    ((DFrame.kill_at g).trans (DFrame.popFrame [] _ d) (by simp)).byteVal hm5 (by omega)
      (fun e' he' => by
        rw [List.mem_singleton] at he'
        rw [he']; exact .inr (by omega))
  obtain ⟨m₀6, hv8, hinv6, hext6, -, hrobj⟩ := apPartial_robj' hv7 hinv5 hext5 hgl5 hobj5 hPl hP2 hP0
    hfr hcp5 hnf5 hx5 hm7 hclo hfs hus hrx hlt
  obtain ⟨e, he⟩ : ∃ e : CEnt,
      e = { a := P.address.toNat, ws := g.ws ++ [x], i := M.objects.size, s := 8 * nf + 32 } :=
    ⟨_, rfl⟩
  rw [← he] at hchU hclU htotU
  have hea : e.a = P.address.toNat := by rw [he]
  rw [hea] at hchU hclU htotU
  refine ⟨.pap f (us ++ [vx]), ⟨0 + 1, applyVal_pap_partial hPar hlt'⟩, trivial, P.address.toNat,
    ?_, by omega, e :: U, m₀6, D7, e :: (s ++ t), by rw [List.map_cons, hea]; exact hv8, hinv6,
    hext6, hrobj, hchU.frame (DFrame.popFrame [] _ d) (by simp) (by simp), hclU, ?_⟩
  · show #[RuntimeValue.addr (.val P)] = #[.addr (.val (ptrAt P.address.toNat))]
    rw [ptrAt_toNat]
  · rw [htotU, List.singleton_append]; omega

set_option maxHeartbeats 1000000 in
/-- **The tail of the shared case of the partial path**: from the block `ps` (the old closure `g`
    at count `k' + 2`; the new closure at `P` built by the block `partial`, outside the counted
    heap, with the view through the block), `pg_inc` on the captured words, `pg_dec` on `g` and the
    return of `P` give `ApplySpecC`'s postcondition after the callee's `popFrame`. -/
theorem apPartial_tailS {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hinc : ∀ args m, call (sym "pg_inc") args m = runFuncCFG T call (fi + 4) incFnLit args m)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decM args m)
    (hfree : FreeOK call)
    {R : RtCtx} {Pg : IProg} {f : Name} {us : List IVal} {vx : IVal} {ar : Nat}
    (hPar : Pg.arity? f = some ar) (hlt' : us.length + 1 < ar)
    {U G : List CEnt} {g : CEnt} (hg : g ∈ G) {x : Nat} {Tx : List Nat} {k k' nf d : Nat}
    {M m5 m₀ m₀5 : MemoryState} {D5 : List Nat} {P : Pointer}
    (hnfw : g.ws.length = nf) (hnf16 : nf < 65536)
    (hch5 : CHeapX [M.objects.size] U m5 G (g.a :: x :: Tx)) (hcl : CClosed G (g.a :: x :: Tx))
    (hk' : refs G (g.a :: x :: Tx) g.a = k' + 2) (hng : arrI g = none)
    (hbud : total G (g.a :: x :: Tx) + (nf + k) < 2 ^ 32)
    (hU : ∀ e ∈ U, e.a + e.s < P.address.toNat ∧ ∀ i ∈ idxs e, i < M.objects.size)
    (huo : m5.objects[M.objects.size]? =
      some { base := P.address, size := 8 * nf + 32, frame := none })
    (hcc5 : CClo m5
      { a := P.address.toNat, ws := g.ws ++ [x], i := M.objects.size, s := 8 * nf + 32 } 1)
    (htag5 : BytesVal m5 (g.a + 7) 1 245) (hd5 : m5.depth = d + 1)
    (hm5 : BytesVal m5 P.address.toNat 8 (RC.initWord cloTag 0 (8 * nf + 32)))
    (hv5 : CountViewD (U.map CEnt.a) D5 m₀5 m5) (hinv5 : HeapInv m₀5) (hext5 : Extends m₀ m₀5)
    (hgl5 : GlobalsOK m₀5) {iA : Nat}
    (hobj5 : m₀5.objects[iA]? = some { base := P.address, size := 8 * nf + 32, frame := none })
    (hPl : P.address.toNat + (8 * nf + 32) < 2 ^ 64) (hP2 : P.address.toNat % 2 = 0)
    (hP0 : P.address.toNat ≠ 0) (hPal : NumM.al → P.address.toNat % 16 = 0)
    (hfr : ∀ a, HeapHolds m₀ a 1 → a < P.address.toNat)
    (hcp5 : ∀ i, 8 ≤ i → i < 8 * nf + 24 → (i < 18 ∨ 20 ≤ i) → ∀ v,
      m₀.byte (UInt64.ofNat (g.a + i)) = ⟨v, 0⟩ →
        m₀5.byte (UInt64.ofNat (P.address.toNat + i)) = ⟨v, 0⟩)
    (hnf5 : BytesVal m₀5 (P.address.toNat + 18) 2 (nf + 1))
    (hx5 : BytesVal m₀5 (P.address.toNat + (8 * nf + 24)) 8 x)
    (hclo : ClosureAt m₀ g.a (R.cloSym f) (R.arity f) nf)
    (hfs : RFields R m₀ us (g.a + cloObjOff 0))
    (hus : us.length = nf) (hrx : RObj R m₀ vx x) (hlt : nf + 1 < R.arity f)
    (fb : Nat) (regs : Regs)
    (h0 : regs "x0" = some (.addr (.val ⟨UInt64.ofNat g.a⟩)))
    (h20 : regs "o20" = some (.addr (.val P)))
    (h7 : regs "v7" = some (.int 64 (.val (BitVec.ofNat 64 nf))))
    (h16 : regs "a16" = some (.addr (.val (ptrAt (g.a + 24))))) :
    OkOrFail (runFrom T call applyRCLit.blocks (fb + 2 * nf + 3) apPs.ops.toList apPs.term regs m5)
      (fun a => ∃ w, (∃ n, applyVal Pg n (.pap f us) [vx] = .ok w) ∧ IVal.FirstClass w ∧ ∃ p,
        #[a.1] = #[.addr (.val ⟨UInt64.ofNat p⟩)] ∧ p < 2 ^ 64 ∧
        ∃ (U' : List CEnt) (m₀' : MemoryState) (D' : List Nat) (G' : List CEnt),
          CountViewD (U'.map CEnt.a) D' m₀' (a.2.popFrame d) ∧ HeapInv m₀' ∧ Extends m₀ m₀' ∧
          RObj R m₀' w p ∧ CHeap U' (a.2.popFrame d) G' (p :: Tx) ∧ CClosed G' (p :: Tx) ∧
          total G' (p :: Tx) + k < 2 ^ 32) := by
  have hgA := hch5.obj g hg
  have hgs := hgA.size
  have hglt := hgA.lt
  have heven := hgA.even
  have hc0 := hgA.ne0
  have hUs := hch5.udisj.size
  obtain ⟨regs3, g0, g20, -, g7, g16, gk, hrun3⟩ :=
    apPs_enter (T := T) (call := call) (fb + 2 * nf + 2) regs m5
  rw [hrun3]
  have hchL : CHeapX [M.objects.size] U m5 G ((g.ws.take 0).reverse ++ g.a :: x :: Tx) := by simpa using hch5
  have hclL : CClosed G ((g.ws.take 0).reverse ++ g.a :: x :: Tx) := by simpa using hcl
  have hbL : total G ((g.ws.take 0).reverse ++ g.a :: x :: Tx) + (nf + k) < 2 ^ 32 := by
    simp only [List.take_zero, List.reverse_nil, List.nil_append]; omega
  obtain ⟨regs4, Mn, hrun4, h0', h20', -, ⟨Dn, -⟩, hchn, hcln, hbn, -, -, -, -, hfrn⟩ :=
    apLoopP (B := k) hT hTp fi hinc hg
      (oA := { base := P.address, size := 8 * nf + 32, frame := none }) (iA := M.objects.size)
      (d := d + 1) (by simp) (by omega)
      (fun e he => by have := (hU e he).1; have := hUs e he; show e.a + 4 ≤ P.address.toNat; omega)
      nf 0 regs3 m5 (fb + 1) (by omega) ⟨D5, hv5⟩ hchL hclL hbL htag5 huo hd5 gk
      (by rw [g7, h7, hnfw]) (by rw [g16, h16])
  rw [show fb + 2 * nf + 2 = (fb + 1) + 2 * nf + 1 by omega, hrun4]
  have hcn : refs G (g.ws.reverse ++ g.a :: x :: Tx) g.a =
      refs G (g.a :: x :: Tx) g.a + g.ws.reverse.count g.a := by
    simp only [refs, List.count_append]; omega
  have hcntn : ScalarAt Mn g.a 4 ((k' + g.ws.reverse.count g.a) + 2) := by
    have hcA := hchn.obj g hg
    have := hcA.obj.scalarAt (by omega) (by have := hcA.size; omega) (hcA.count (.inr hng))
    rw [hcn, hk'] at this
    rwa [show k' + 2 + g.ws.reverse.count g.a = (k' + g.ws.reverse.count g.a) + 2 by omega] at this
  have hpermA : (g.ws.reverse ++ g.a :: x :: Tx).Perm (g.a :: (g.ws.reverse ++ x :: Tx)) :=
    List.perm_middle
  have hp : (g.ws.reverse ++ x :: Tx).Perm ((g.ws ++ [x]) ++ Tx) := by
    rw [List.append_assoc, List.singleton_append]
    exact (List.reverse_perm g.ws).append_right _
  obtain ⟨m', hcall, -, -, G', hsub, hchE, hclE, htotE, hfrE⟩ :=
    apPartial_heapShared hT8 hT hT16 hTp fi hdec hfree (hchn.perm hpermA) (hcln.perm hpermA) hp
      (by omega) heven hc0 hcntn hfrn rfl (Or.inr (Or.inl hcc5)) (fun e he => hU e he) (cClo_arrI hcc5) hPal ⟨_, huo, rfl, rfl⟩
  rw [apPdone_run fb regs4 Mn m' (by rw [h0', g0]; exact h0) (by rw [h20', g20]; exact h20) hcall]
  refine OkOrFail.ok ?_
  obtain ⟨D6, hv6⟩ := hfrE.view hv5 (fun e he => hch5.sub e he)
  obtain ⟨D7, hv7⟩ := hv6.ofDFrame (DFrame.popFrame ([] : List CEnt) _ d) (by simp [ext])
  have hm7 : BytesVal (m'.popFrame d) P.address.toNat 8 (RC.initWord cloTag 0 (8 * nf + 32)) :=
    (hfrE.trans (DFrame.popFrame [] _ d) (by simp)).byteVal hm5 (by omega)
      (fun e' he' => .inr (by
        have := (hU e' (hch5.sub e' he')).1; have := hUs e' (hch5.sub e' he'); omega))
  obtain ⟨m₀6, hv8, hinv6, hext6, -, hrobj⟩ := apPartial_robj' hv7 hinv5 hext5 hgl5 hobj5 hPl hP2 hP0
    hfr hcp5 hnf5 hx5 hm7 hclo hfs hus hrx hlt
  obtain ⟨e, he⟩ : ∃ e : CEnt,
      e = { a := P.address.toNat, ws := g.ws ++ [x], i := M.objects.size, s := 8 * nf + 32 } :=
    ⟨_, rfl⟩
  rw [← he] at hchE hclE htotE
  have hea : e.a = P.address.toNat := by rw [he]
  rw [hea] at hchE hclE htotE
  refine ⟨.pap f (us ++ [vx]), ⟨0 + 1, applyVal_pap_partial hPar hlt'⟩, trivial, P.address.toNat,
    ?_, by omega, e :: U, m₀6, D7, e :: G', by rw [List.map_cons, hea]; exact hv8, hinv6,
    hext6, hrobj, hchE.frame (DFrame.popFrame [] _ d) (by simp) (by simp), hclE, ?_⟩
  · show #[RuntimeValue.addr (.val P)] = #[.addr (.val (ptrAt P.address.toNat))]
    rw [ptrAt_toNat]
  · rw [htotE]
    have := sum_length_sublist hsub
    simp only [total, List.length_append, List.length_cons, List.length_reverse,
      List.length_nil] at hbn ⊢
    omega

set_option maxHeartbeats 2000000 in
/-- **`pg_apply_1` on a closure that the application leaves unsaturated** (`nf + 1 < arity`):
    the emitted `pg_apply_1` satisfies `ApplySpecC` for the closures `pap f us` with
    `us.length = nf`; the result is the closure `pap f (us ++ [vx])`. The budget `nf` covers the
    captured references that the shared case increments. `pg_alloc` is the allocator. -/
theorem applySpecC_pap {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hinc : ∀ args m, call (sym "pg_inc") args m = runFuncCFG T call (fi + 4) incFnLit args m)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decM args m)
    (hfree : FreeOK call)
    (halloc : ∀ args m, call (sym "pg_alloc") args m = pgAlloc args m)
    {call' : CallOracle} {F : Nat}
    (happ : ∀ args m, call' (sym "pg_apply_1") args m = runFuncCFG T call F applyRCLit args m)
    {R : RtCtx} {Pg : IProg} {f : Name} {nf ar : Nat} (hsz : 8 * nf + 32 < 2 ^ 16)
    (har : R.arity f = ar) (hPar : Pg.arity? f = some ar) (hlt : nf + 1 < ar) :
    ApplySpecC R Pg call' (fun _ _ => nf) (fun vc _ => ∃ us, vc = .pap f us ∧ us.length = nf) := by
  refine ⟨fun U G c x Tx vc vx k m m₀ D hv hinv hgl hrc hrx hc hx hch hcl hbud hpre => ?_⟩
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
  have hchM : CHeap U ({ m with depth := m.depth + 1 } : MemoryState) G (g.a :: x :: Tx) :=
    hch.frame hfM (by simp) (by simp)
  obtain ⟨DM, hvM⟩ := hfM.view hv (by simp)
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
  rcases alloc_cases ({ m with depth := m.depth + 1 } : MemoryState) (UInt64.ofNat (8 * nf + 32))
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
  obtain ⟨og, hog, hogl, -, hogb, hogs, hoglt⟩ := hcc.obj
  have hgP : g.a + g.s < P.address.toNat := by
    have := hpast og (Array.mem_of_getElem? hog); omega
  obtain ⟨m2, m3, m4, m5, hcp, hst1, hst2, hst3⟩ :=
    apPartial_mem_ok ⟨UInt64.ofNat x⟩ hccM hws hsz hal
  obtain ⟨hcc5, hm5⟩ := apPartial_cclo hccM hws hsz hx hal hcp hst1 hst2 hst3
  have hN := apPartial_newObj hccM hws hsz hal hcp hst1 hst2 hst3
  have hsrcm : LiveHolds ({ m with depth := m.depth + 1 } : MemoryState) g.a (8 * nf + 24) :=
    ⟨og, Array.mem_of_getElem? hog, hogl, by omega, by omega, by omega⟩
  have hsrc₀ : LiveHolds m₀ g.a (8 * nf + 24) := by
    obtain ⟨o, ho, hl, -, h1, h2, h3⟩ := hclo.2.2.2.2
    unfold cloObjOff at h2
    exact ⟨o, ho, hl, h1, by omega, h3⟩
  have hsC : ∀ i < 8 * nf + 24, (∀ c' ∈ U.map CEnt.a, g.a + i < c' ∨ c' + 6 ≤ g.a + i) ∨ i < 6 := by
    intro i hi
    by_cases h6 : i < 6
    · exact .inr h6
    · refine .inl fun c' hc' => ?_
      have := hch.udisj.rcAvoid hgU (b := g.a + i) (k := 1) (by omega) (by omega) c' hc'
      omega
  obtain ⟨m₀5, D5, hv5, hinv5, hext5, hgl5, hF5, hobjm5, -, hPl, hobj₀5, hcp5, hnf5, hx5⟩ :=
    apPartial_view hvM hinv hgl hal hsz hcp hst1 hst2 hst3 hc0 (by omega) hx hsrc₀ hsrcm hsC
  have hfr : ∀ a, HeapHolds m₀ a 1 → a < P.address.toNat := fun a ha => by
    obtain ⟨o', ho', -, -, h1, h2, -⟩ := ha
    have := hv.objs_past hpast o' ho'; omega
  have hst1' : m2.llvmStore P (.int 64 ((LLVM.Int.val 17654110539292344321#64).or
      ((LLVM.Int.val (BitVec.ofNat 64 (8 * nf + 32))).shl (LLVM.Int.val 32#64)))) = .ok m3 := by
    rw [partialHdr_eq (by omega)]; exact hst1
  have hr0 : r1 "x0" = some (.addr (.val ⟨UInt64.ofNat g.a⟩)) := by rw [e0]; simp [Regs.set]
  have hr1 : r1 "x1" = some (.addr (.val ⟨UInt64.ofNat x⟩)) := by rw [e1]; simp [Regs.set]
  have hUP : ∀ e ∈ U, e.a + e.s < P.address.toNat ∧ ∀ i ∈ idxs e, i < m.objects.size := by
    intro e he
    obtain ⟨o, ho, hb', hs'⟩ := hch.uobj e he
    have h := hpast o (Array.mem_of_getElem? ho)
    exact ⟨by omega, hch.uidx e he⟩
  by_cases h1 : refs G (g.a :: x :: Tx) g.a = 1
  · have hb1 : b = 1#1 := hb.mpr h1
    subst hb1
    obtain ⟨r2, f0, f20, -, -, hrun2⟩ := apPartial_runu g.a nf (by omega) _ m1 m2 m3 m4 m5
      (fu + 2 * nf + 4) r1 hr0 hr1 e9 e10 e12 e15 (by omega) hcallA hcp hst1' hst2 hst3
    rw [show fu + 2 * nf + 5 = (fu + 2 * nf + 4) + 1 by omega, hrun2]
    obtain ⟨s, t, rfl⟩ := List.append_of_mem hg
    rw [show fu + 2 * nf + 4 = (fu + 2 * nf + 3) + 1 by omega]
    exact apPartial_tailU hfree hPar hlt' hchM hcl h1 (cClo_arrI hcc) hbud hN hcc5 hm5 hv5 hinv5 hext5 hgl5 hobj₀5
      hPl (by omega) (by omega) (fun _ => h16P) hfr hcp5 hnf5 hx5 hclo hfs hus hrx hlt2 _ r2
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
      rw [d5, d4, d3, d2, hm1]
    -- the new closure is the only new object
    have hnewP : ∀ (j : Nat) (o : MemoryObject), m5.objects[j]? = some o → m.objects.size ≤ j →
        o.frame = none → j ∈ [m.objects.size] := by
      intro j o hj hs _
      obtain ⟨on, hpush, -⟩ := hN.objects
      have h := (Array.getElem?_eq_some_iff.mp hj).1
      rw [hpush, Array.size_push] at h
      exact List.mem_singleton.mpr (Nat.le_antisymm (Nat.le_of_lt_succ h) hs)
    rw [show fu + 2 * nf + 4 = (fu + 1) + 2 * nf + 3 by omega]
    exact apPartial_tailS hT8 hT hT16 hTp fi hinc hdec hfree hPar hlt' hg hws (by omega)
      (hchM.freshX hF5 (fun _ h => nomatch h) fun j o h1 h2 h3 _ => hnewP j o h1 h2 h3) hcl hk' (cClo_arrI hcc) hbud hUP hobjm5 hcc5 (hF5.byteVal hccM.tag (by omega)) hd5 hm5 hv5
      hinv5 hext5 hgl5 hobj₀5 hPl (by omega) (by omega) (fun _ => h16P) hfr hcp5 hnf5 hx5 hclo hfs hus hrx hlt2
      (fu + 1) r2 (by rw [f0]; exact hr0) f20 (by rw [f7, e7]) (by rw [f16, e16])

end PureVeir.Proof.RcMain.Free
