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
# `pg_apply_1` on a saturating application, without leaks

The text of `applySpecC_clo1` and `applySpecC_cloN` (`RCApplyCnt`), over the heap of
`RcFree/Heap.lean`. New: the stack array is no heap object (the premise of `CHeapX.fresh`), and
`pg_free` removes the closure from the exceptions (`CHeapX.kill`).
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Free

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {T : MTy → TypeAttr} {call : CallOracle} [NumM] [LiveB]

set_option maxHeartbeats 4000000 in
/-- **The block `call` of `pg_apply_1` and its return** under `CloSpec1C`: on a memory `m3` with
    the counted heap of the argument `x` and the remaining references, the argument array at `Ap`
    and the code pointer naming the companion symbol in the view, the indirect call and the
    return (`popFrame`) give the postcondition of `ApplySpecC` for `pap f []`. -/
theorem apCall_tail {R : RtCtx} {Pg : IProg} {f : Name} {Bf : IVal → Nat} {Pre : IVal → Prop}
    (hspec : CloSpec1C R Pg call f Bf Pre) (hPar : Pg.arity? f = some 1)
    {U G : List CEnt} {Tx : List Nat} {x : Nat} {vx : IVal} {k : Nat} {m₀ m₀' m3 : MemoryState}
    {D : List Nat} {fp : Nat} {Ap : Pointer} {regs : Regs} (fu dd : Nat)
    (hv : CountViewD (U.map CEnt.a) D m₀' m3) (hinv : HeapInv m₀') (hgl : GlobalsOK m₀')
    (hext : Extends m₀ m₀') (hrx : RObj R m₀' vx x) (hx : x < 2 ^ 64)
    (hch : CHeap U m3 G (x :: Tx)) (hcl : CClosed G (x :: Tx))
    (hbud : total G (x :: Tx) + (Bf vx + k) < 2 ^ 32) (hpre : Pre vx)
    (hlive : LiveHolds m3 Ap.address.toNat 8)
    (hbytes : ∀ j < 8, m3.byte (UInt64.ofNat (Ap.address.toNat + j)) =
      ⟨UInt8.ofNat (x / 2 ^ (8 * j)), 0⟩)
    (hglob : m₀'.globalAt? ⟨UInt64.ofNat fp⟩ = some (R.cloSym f))
    (h44 : regs "v44" = some (.addr (.val ⟨UInt64.ofNat fp⟩)))
    (h41 : regs "a41" = some (.addr (.val Ap))) :
    OkOrFail (runFrom T call applyRCLit.blocks (fu + 1) apCall.ops.toList apCall.term regs m3)
      fun a => ∃ w, (∃ n, applyVal Pg n (.pap f []) [vx] = .ok w) ∧ IVal.FirstClass w ∧ ∃ p,
        (#[a.1] : Array RuntimeValue) = #[.addr (.val ⟨UInt64.ofNat p⟩)] ∧ p < 2 ^ 64 ∧
        ∃ (U' : List CEnt) (m₀'' : MemoryState) (D' : List Nat) (G' : List CEnt),
          CountViewD (U'.map CEnt.a) D' m₀'' (a.2.popFrame dd) ∧ HeapInv m₀'' ∧ Extends m₀ m₀'' ∧
          RObj R m₀'' w p ∧ CHeap U' (a.2.popFrame dd) G' (p :: Tx) ∧ CClosed G' (p :: Tx) ∧
          total G' (p :: Tx) + k < 2 ^ 32 := by
  have hga : m3.globalAt? ⟨UInt64.ofNat fp⟩ = some (R.cloSym f) := by
    rw [hv.globalAt hinv.1]; exact hglob
  rcases hspec.spec U G Ap x Tx vx k m3 m₀' D hv hinv hgl hlive hbytes hrx hx hch hcl hbud hpre with
    ⟨op, hop⟩ | ⟨⟨m4, rs⟩, hr, w, hcd, hfc, p, hr2, hplt, U', m₀'', D', G', hv', hinv', hext', hrw,
      hch', hcl', hb'⟩
  · exact .inl ⟨op, apCall_fail fu regs m3 h44 h41 hga hop⟩
  · simp only at hr2 hv' hch'
    subst hr2
    rw [apCall_run fu regs m3 m4 h44 h41 hga hr]
    obtain ⟨n, hn⟩ := hcd
    cases n with
    | zero => rw [callDecl_zero] at hn; cases hn
    | succ n =>
      refine OkOrFail.ok ⟨w, ⟨n + 2, ?_⟩, hfc, p, rfl, hplt, U', m₀''.popFrame dd, D', G',
        hv'.popFrame _, heapInv_popFrame hinv' _, hext.trans (hext'.trans (extends_popFrame _ _)),
        RObj_mono_ext (extends_popFrame _ _) w p hrw,
        hch'.frame (DFrame.popFrame [] _ _) (by simp) (by simp), hcl', hb'⟩
      rw [applyVal_pap_exact (P := Pg) (n := n) f [] [vx] 1 (by simp) hPar rfl, List.nil_append]
      exact hn

set_option maxHeartbeats 16000000 in
/-- **`ApplySpecC` for the emitted `pg_apply_1` on the closures of a declaration of arity `1`
    without captured arguments**: an oracle `call'` that runs `applyRCLit` (with the runtime
    functions of `call`) satisfies `ApplySpecC` for `pap f []` under `CloSpec1C` for `call` at the
    companion symbol of `f`. The run reads the closure, stores the argument in a stack array of
    one word, releases the closure (`pg_free` at count `1`, `pg_dec` otherwise), calls the code
    pointer on the array and returns its result. -/
theorem applySpecC_clo1 {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decM args m)
    (hfree : FreeOK call)
    {call' : CallOracle} {F : Nat}
    (happ : ∀ args m, call' (sym "pg_apply_1") args m = runFuncCFG T call F applyRCLit args m)
    {R : RtCtx} {Pg : IProg} {f : Name} {Bf : IVal → Nat} {Pre : IVal → Prop}
    (har : R.arity f = 1) (hPar : Pg.arity? f = some 1) (hspec : CloSpec1C R Pg call f Bf Pre) :
    ApplySpecC R Pg call' (fun _ vx => Bf vx) (fun vc vx => vc = .pap f [] ∧ Pre vx) := by
  refine ⟨fun U G c x Tx vc vx k m m₀ D hv hinv hgl hrc hrx hc hx hch hcl hbud hpre => ?_⟩
  obtain ⟨rfl, hpre⟩ := hpre
  obtain ⟨g, hg, rfl, hws, hcc, har', hnf', hcnt, fp, hfp, hglob⟩ := cloFacts0 hv hch hcl hrc
  rw [har] at har'
  have hgs := hcc.size
  have hglt := hcc.lt
  have hc0 := hcc.ne0
  have heven := hcc.even
  have hgU := hch.sub g hg
  rw [hws] at hglt hgs
  simp only [List.length_nil, Nat.mul_zero, Nat.add_zero] at hglt hgs
  obtain ⟨og, hog, -, -, hogb, hogs, -⟩ := hcc.obj
  have hgi : g.i < m.objects.size := (Array.getElem?_eq_some_iff.mp hog).1
  have hxP : (⟨UInt64.ofNat x⟩ : Pointer).address.toNat = x := UInt64.toNat_ofNat_of_lt hx
  rw [happ, applyRCLit_entry]
  refine OkOrFail.bind ?_ (fun a ha => OkOrFail.ok ha)
  refine okOrFail_runFrom 6 (fun fu => ?_) F
  obtain ⟨r1, e0, e1, e6, e7, e9, e12, e16, ⟨b, e15, hb⟩, hrun1⟩ :=
    apEntry_full (call := call) hT16 hT g.a (by omega) hc0 ({ m with depth := m.depth + 1 }) (fu + 5)
      (Regs.set (Regs.set (fun _ => none) "x1" (.addr (.val ⟨UInt64.ofNat x⟩))) "x0"
        (.addr (.val ⟨UInt64.ofNat g.a⟩))) (by simp [Regs.set]) har' hnf' hcnt (by decide) (by decide)
  rw [show fu + 6 = (fu + 5) + 1 from rfl, hrun1]
  rcases alloc_cases ({ m with depth := m.depth + 1 } : MemoryState) 8 (some (m.depth + 1)) with
    hal | ⟨⟨m1, Ap⟩, hal⟩
  · rw [show fu + 5 = (fu + 4) + 1 from rfl, apFull_allocFail _ (fu + 4) r1 e6 e9 hal]
    exact .inl ⟨none, rfl⟩
  obtain ⟨hm1, hlt, hpast, -, h64k⟩ := alloc_ok hal
  have h8 : (8 : UInt64).toNat = 8 := rfl
  rw [h8] at hlt
  have hlive1 : LiveHolds m1 Ap.address.toNat 8 := by
    refine ⟨{ base := Ap.address, size := 8, frame := some (m.depth + 1) }, ?_, rfl, Nat.le_refl _,
      Nat.le_refl _, by simp; omega⟩
    rw [hm1]; exact Array.mem_push_self
  obtain ⟨m2, hst⟩ := llvmStore_ptr_ok hlive1 (by omega) ⟨UInt64.ofNat x⟩
  obtain ⟨m₀2, D2, hv2, hinv2, hext2, hgl2, hfr, hlive2, hbytes2, hglob2⟩ :=
    apArray_view (d := m.depth + 1) hv hinv hgl hal hst
  obtain ⟨hobj2, hd2⟩ := apArray_obj (d := m.depth + 1) hal hst
  rw [hxP] at hbytes2
  have hgA : g.a + 24 ≤ Ap.address.toNat := by
    have := hpast og (Array.mem_of_getElem? hog); omega
  have hfp2 : PtrAt m2 (g.a + 8) fp := hfr.scalarAt hfp (by omega)
  have hst' : m1.llvmStore ⟨UInt64.ofInt ↑Ap.address.toNat + UInt64.ofInt 0⟩
      (.addr (.val ⟨UInt64.ofNat x⟩)) = .ok m2 := by
    rw [gep0_eq]; exact hst
  have hx1 : r1 "x1" = some (.addr (.val ⟨UInt64.ofNat x⟩)) := by rw [e1]; simp [Regs.set]
  have hx0 : r1 "x0" = some (.addr (.val ⟨UInt64.ofNat g.a⟩)) := by rw [e0]; simp [Regs.set]
  have hglob2' : m₀2.globalAt? ⟨UInt64.ofNat fp⟩ = some (R.cloSym f) := hext2.globalAt _ _ hglob
  have hrx2 : RObj R m₀2 vx x := RObj_mono_ext hext2 vx x hrx
  have hch2 : CHeap U m2 G (g.a :: x :: Tx) := hch.fresh hfr fun j o hj hs => by
    rw [(MemoryState.llvmStore_objects hst).1, hm1, Array.getElem?_push] at hj
    split at hj
    · cases hj; simp
    · have h := (Array.getElem?_eq_some_iff.mp hj).1
      exact absurd h (Nat.not_lt.mpr hs)
  have hN := refs_cons_self G (x :: Tx) g.a
  by_cases h1 : refs G (g.a :: x :: Tx) g.a = 1
  · -- a unique closure: `pg_free`
    have hb1 : b = 1#1 := hb.mpr h1
    subst hb1
    obtain ⟨r2, f0, f41, f44, hrun2⟩ := apFull_run0u hTp g.a (by omega) _ m1 m2 (fu + 4) r1 hx0 hx1
      e6 e9 e12 e16 e15 hal hst' hfp2
    rw [show fu + 5 = (fu + 4) + 1 from rfl, hrun2]
    have hobj2' : ObjAt m2 g.i g.a g.s := hfr.objAt hcc.obj
    have hpf := pgFree_at hobj2' (by omega) (hfr.objUniq hcc.obj hcc.uniq)
    have hfr' := hpf
    rw [← hfree.free (by have := hcc.lt; omega) fun ha => hch.udisj.al ha g (hch.sub g hg) (cClo_arrI hcc)] at hfr'
    rw [show fu + 4 = (fu + 3) + 1 from rfl, apFu_run (fu + 3) r2 m2 _ (by rw [f0]; exact hx0) hfr']
    obtain ⟨s, t, rfl⟩ := List.append_of_mem hg
    obtain ⟨hchd, -, -, hne⟩ := hch2.detach h1 (cClo_arrI hcc)
    rw [hws, List.nil_append] at hchd
    have hch3 := hchd.kill hgU hne
    obtain ⟨i3, hv3⟩ := hv2.free hpf
    have hsub : (s ++ t).Sublist (s ++ g :: t) :=
      List.Sublist.append_left (List.sublist_cons_self g t) s
    have hcl3 := CClosed.after hcl hsub hch3 hch.sub
    have hbud3 : total (s ++ t) (x :: Tx) + (Bf vx + k) < 2 ^ 32 := by
      have := sum_length_sublist hsub
      simp only [total, List.length_cons] at hbud ⊢; omega
    have hlive3 : LiveHolds ({ m2 with objects := m2.objects.modify g.i fun o => { o with live := false } } :
        MemoryState) Ap.address.toNat 8 := by
      refine ⟨{ base := Ap.address, size := 8, frame := some (m.depth + 1) }, ?_, rfl, Nat.le_refl _,
        Nat.le_refl _, by simp; omega⟩
      apply Array.mem_of_getElem? (i := m.objects.size)
      simp only [Array.getElem?_modify, show g.i ≠ m.objects.size by omega, ite_false]
      exact hobj2
    exact apCall_tail hspec hPar (fu + 2) m.depth hv3 hinv2 hgl2 hext2 hrx2 hx hch3 hcl3 hbud3 hpre
      hlive3 hbytes2 hglob2' (by simp [Regs.set, f44]) (by simp [Regs.set, f41])
  · -- a shared closure: `pg_dec`
    obtain ⟨k', hk'⟩ : ∃ k', refs G (g.a :: x :: Tx) g.a = k' + 2 := ⟨refs G (g.a :: x :: Tx) g.a - 2, by omega⟩
    have hb1 : b ≠ 1#1 := fun h => h1 (hb.mp h)
    obtain ⟨r2, f0, f41, f44, f7, hrun2⟩ := apFull_run0s hTp g.a (by omega) _ m1 m2 (fu + 4) r1 hx0 hx1
      e6 e9 e12 e16 e15 hb1 hal hst' hfp2
    rw [show fu + 5 = (fu + 4) + 1 from rfl, hrun2]
    obtain ⟨r3, g0, g41, g44, hrun3⟩ := apFs_run0 (call := call) (T := T) (fu + 2) r2 m2 (by rw [f7]; exact e7)
    rw [show fu + 4 = (fu + 2) + 2 from rfl, hrun3]
    have hcnt2 : ScalarAt m2 g.a 4 (k' + 2) := by
      rw [← hk']; exact hfr.scalarAt hcnt (by omega)
    obtain ⟨m3, hcall3, hobjs3, -, -, hbytes3, -⟩ :=
      decCall_decr_frames hT8 hT hT16 hTp fi hdec (by omega) heven hc0 hcnt2
    rw [show fu + 2 = (fu + 1) + 1 from rfl,
      apFdone_run (fu + 1) r3 m2 m3 (by rw [g0, f0]; exact hx0) hcall3]
    let P : MemoryState → Prop := fun m₀' => GlobalsOK m₀' ∧ Extends m₀ m₀' ∧ RObj R m₀' vx x ∧
      m₀'.globalAt? ⟨UInt64.ofNat fp⟩ = some (R.cloSym f)
    have hcm2 : CMem U P (g.a :: x :: Tx) [] (Bf vx + k) m2 :=
      ⟨m₀2, D2, G, hv2, hinv2, ⟨hgl2, hext2, hrx2, hglob2'⟩, hch2, hcl, hbud, fun _ h => by cases h⟩
    have hdecm := CMem.dec hT8 hT hT16 hTp fi hdec hfree hcm2 (by omega)
    rw [hcall3] at hdecm
    rcases hdecm with ⟨op, hop⟩ | ⟨r, hr, -, hcm3⟩
    · cases hop
    cases hr
    obtain ⟨m₀3, D3, G3, hv3, hinv3, ⟨hgl3, hext3, hrx3, hglob3⟩, hch3, hcl3, hb3, -⟩ := hcm3
    have hlive3 : LiveHolds m3 Ap.address.toNat 8 := by
      refine ⟨{ base := Ap.address, size := 8, frame := some (m.depth + 1) }, ?_, rfl, Nat.le_refl _,
        Nat.le_refl _, by simp; omega⟩
      apply Array.mem_of_getElem? (i := m.objects.size)
      rw [hobjs3, Array.getElem?_map, hobj2, hd2]
      simp
    have hbytes3' : ∀ j < 8, m3.byte (UInt64.ofNat (Ap.address.toNat + j)) =
        ⟨UInt8.ofNat (x / 2 ^ (8 * j)), 0⟩ := fun j hj => by
      rw [hbytes3 _ (by omega) (by omega)]; exact hbytes2 j hj
    exact apCall_tail hspec hPar fu m.depth hv3 hinv3 hgl3 hext3 hrx3 hx hch3 hcl3 (by omega) hpre
      hlive3 hbytes3' hglob3 (by simp [Regs.set, g44, f44]) (by simp [Regs.set, g41, f41])

/-- **The increment loop of `pg_apply_1`'s shared full path**: from iteration `k` with `j`
    iterations left, `pg_inc` on the captured words `k … nf − 1` of the closure `g`, then `fdone`;
    the references of the captured words are added to those held outside, the view is kept, the
    argument array (object `iA` of the caller's frame `d`) stays live with its bytes. -/
theorem apLoop {sg : IntegerType.Signedness} (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hinc : ∀ args m, call (sym "pg_inc") args m = runFuncCFG T call (fi + 4) incFnLit args m)
    {U G : List CEnt} {m₀ : MemoryState} {g : CEnt} (hg : g ∈ G) {Tk0 : List Nat} {B d iA : Nat}
    {oA : MemoryObject} (hfA : oA.frame = some d) (hnf : g.ws.length < 65536)
    (hAbove : ∀ e ∈ U, e.a + 4 ≤ oA.base.toNat) :
    ∀ (j k : Nat) (regs : Regs) (Mk : MemoryState) (f : Nat), k + j = g.ws.length →
      (∃ D, CountViewD (U.map CEnt.a) D m₀ Mk) →
      CHeap U Mk G ((g.ws.take k).reverse ++ Tk0) → CClosed G ((g.ws.take k).reverse ++ Tk0) →
      total G ((g.ws.take k).reverse ++ Tk0) + (j + B) < 2 ^ 32 →
      BytesVal Mk (g.a + 7) 1 245 →
      Mk.objects[iA]? = some oA → Mk.depth = d →
      regs "k47" = some (.int 64 (.val (BitVec.ofNat 64 k))) →
      regs "v7" = some (.int 64 (.val (BitVec.ofNat 64 g.ws.length))) →
      regs "a16" = some (.addr (.val (ptrAt (g.a + 24)))) →
      ∃ regs' Mn, runFrom T call applyRCLit.blocks (f + 2 * j + 1) apFl.ops.toList apFl.term regs Mk =
          runFrom T call applyRCLit.blocks f apFdone.ops.toList apFdone.term regs' Mn ∧
        regs' "x0" = regs "x0" ∧ regs' "a41" = regs "a41" ∧ regs' "v44" = regs "v44" ∧
        (∃ D, CountViewD (U.map CEnt.a) D m₀ Mn) ∧
        CHeap U Mn G (g.ws.reverse ++ Tk0) ∧ CClosed G (g.ws.reverse ++ Tk0) ∧
        total G (g.ws.reverse ++ Tk0) + B < 2 ^ 32 ∧ BytesVal Mn (g.a + 7) 1 245 ∧
        Mn.objects[iA]? = some oA ∧ Mn.depth = d ∧
        (∀ b, b < 2 ^ 64 → oA.base.toNat ≤ b → Mn.byte (UInt64.ofNat b) = Mk.byte (UInt64.ofNat b))
  | 0, k, regs, Mk, f, hkj, hv, hch, hcl, hb, htag, hoA, hd, hk, h7, h16 => by
    obtain rfl : k = g.ws.length := by omega
    rw [List.take_of_length_le (Nat.le_refl _)] at hch hcl hb
    obtain ⟨regs', e0, e41, e44, hrun⟩ := apFl_exit (T := T) (call := call) f regs Mk hnf hk h7
    exact ⟨regs', Mk, by rw [Nat.mul_zero, Nat.add_zero]; exact hrun, e0, e41, e44, hv, hch, hcl,
      by omega, htag, hoA, hd, fun _ _ _ => rfl⟩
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
      apFl_step (T := T) hTp (f + 2 * j + 1) regs Mk Mk' (c := g.a) (by omega) hkl hnf hk h7 h16 hw hrun
    have hch1 : CHeap U Mk' G ((g.ws.take (k + 1)).reverse ++ Tk0) := by
      rw [take_succ_reverse hkl]; exact hch'
    have hcl1 : CClosed G ((g.ws.take (k + 1)).reverse ++ Tk0) := by
      rw [take_succ_reverse hkl]; exact hcl.cons hpG
    have hb1 : total G ((g.ws.take (k + 1)).reverse ++ Tk0) + (j + B) < 2 ^ 32 := by
      rw [take_succ_reverse hkl]
      simp only [total, List.cons_append, List.length_cons, List.length_append] at hb ⊢; omega
    obtain ⟨regs', Mn, hrun', e0, e41, e44, hvn, hchn, hcln, hbn, htagn, hoAn, hdn, hbyn⟩ :=
      apLoop hT hTp fi hinc hg hfA hnf hAbove j (k + 1) regs1 Mk' f (by omega) ⟨D', hv'⟩ hch1 hcl1 hb1
        htag' hoA' (by rw [hd', hd]) fk (by rw [f7]; exact h7) (by rw [f16]; exact h16)
    refine ⟨regs', Mn, ?_, by rw [e0, f0], by rw [e41, f41], by rw [e44, f44], hvn, hchn, hcln, hbn,
      htagn, hoAn, hdn, fun b hb64 hbA => ?_⟩
    · rw [show f + 2 * (j + 1) + 1 = (f + 2 * j + 1) + 2 by omega, hstep]; exact hrun'
    · rw [hbyn b hb64 hbA, hkeep b hb64 fun e he => .inr (by have := hAbove e he; omega)]

/-- **`apLoop` with no bound on the references**: the loop fails, where a `pg_inc` fails, or does as in
    `apLoop`. The bound `W` of the budget is any number. -/
theorem apLoop_chk {sg : IntegerType.Signedness} (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (hmx : MaxFails call) (fi : Nat)
    (hinc : ∀ args m, call (sym "pg_inc") args m = runFuncCFG T call (fi + 4) incFnLit args m)
    {U G : List CEnt} {m₀ : MemoryState} {g : CEnt} (hg : g ∈ G) {Tk0 : List Nat} {B d iA W : Nat}
    {oA : MemoryObject} (hfA : oA.frame = some d) (hnf : g.ws.length < 65536)
    (hAbove : ∀ e ∈ U, e.a + 4 ≤ oA.base.toNat) :
    ∀ (j k : Nat) (regs : Regs) (Mk : MemoryState) (f : Nat), k + j = g.ws.length →
      (∃ D, CountViewD (U.map CEnt.a) D m₀ Mk) →
      CHeap U Mk G ((g.ws.take k).reverse ++ Tk0) → CClosed G ((g.ws.take k).reverse ++ Tk0) →
      total G ((g.ws.take k).reverse ++ Tk0) + (j + B) < W →
      BytesVal Mk (g.a + 7) 1 245 →
      Mk.objects[iA]? = some oA → Mk.depth = d →
      regs "k47" = some (.int 64 (.val (BitVec.ofNat 64 k))) →
      regs "v7" = some (.int 64 (.val (BitVec.ofNat 64 g.ws.length))) →
      regs "a16" = some (.addr (.val (ptrAt (g.a + 24)))) →
      (∃ op, runFrom T call applyRCLit.blocks (f + 2 * j + 1) apFl.ops.toList apFl.term regs Mk = .fail op) ∨
      ∃ regs' Mn, runFrom T call applyRCLit.blocks (f + 2 * j + 1) apFl.ops.toList apFl.term regs Mk =
          runFrom T call applyRCLit.blocks f apFdone.ops.toList apFdone.term regs' Mn ∧
        regs' "x0" = regs "x0" ∧ regs' "a41" = regs "a41" ∧ regs' "v44" = regs "v44" ∧
        (∃ D, CountViewD (U.map CEnt.a) D m₀ Mn) ∧
        CHeap U Mn G (g.ws.reverse ++ Tk0) ∧ CClosed G (g.ws.reverse ++ Tk0) ∧
        total G (g.ws.reverse ++ Tk0) + B < W ∧ BytesVal Mn (g.a + 7) 1 245 ∧
        Mn.objects[iA]? = some oA ∧ Mn.depth = d ∧
        (∀ b, b < 2 ^ 64 → oA.base.toNat ≤ b → Mn.byte (UInt64.ofNat b) = Mk.byte (UInt64.ofNat b))
  | 0, k, regs, Mk, f, hkj, hv, hch, hcl, hb, htag, hoA, hd, hk, h7, h16 => by
    obtain rfl : k = g.ws.length := by omega
    rw [List.take_of_length_le (Nat.le_refl _)] at hch hcl hb
    obtain ⟨regs', e0, e41, e44, hrun⟩ := apFl_exit (T := T) (call := call) f regs Mk hnf hk h7
    exact .inr ⟨regs', Mk, by rw [Nat.mul_zero, Nat.add_zero]; exact hrun, e0, e41, e44, hv, hch, hcl,
      by omega, htag, hoA, hd, fun _ _ _ => rfl⟩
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
      exact apFl_fail hTp _ regs Mk (c := g.a) (by omega) hkl hnf hk h7 h16 hw hop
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
      apFl_step (T := T) hTp (f + 2 * j + 1) regs Mk Mk' (c := g.a) (by omega) hkl hnf hk h7 h16 hw hrun
    have hch1 : CHeap U Mk' G ((g.ws.take (k + 1)).reverse ++ Tk0) := by
      rw [take_succ_reverse hkl]; exact hch'
    have hcl1 : CClosed G ((g.ws.take (k + 1)).reverse ++ Tk0) := by
      rw [take_succ_reverse hkl]; exact hcl.cons hpG
    have hb1 : total G ((g.ws.take (k + 1)).reverse ++ Tk0) + (j + B) < W := by
      rw [take_succ_reverse hkl]
      simp only [total, List.cons_append, List.length_cons, List.length_append] at hb ⊢; omega
    rcases apLoop_chk hT hTp hmx fi hinc hg hfA hnf hAbove j (k + 1) regs1 Mk' f (by omega) ⟨D', hv'⟩ hch1 hcl1
        hb1 htag' hoA' (by rw [hd', hd]) fk (by rw [f7]; exact h7) (by rw [f16]; exact h16) with
      ⟨op, hop⟩ | ⟨regs', Mn, hrun', e0, e41, e44, hvn, hchn, hcln, hbn, htagn, hoAn, hdn, hbyn⟩
    · exact .inl ⟨op, by rw [show f + 2 * (j + 1) + 1 = (f + 2 * j + 1) + 2 by omega, hstep]; exact hop⟩
    refine .inr ⟨regs', Mn, ?_, by rw [e0, f0], by rw [e41, f41], by rw [e44, f44], hvn, hchn, hcln, hbn,
      htagn, hoAn, hdn, fun b hb64 hbA => ?_⟩
    · rw [show f + 2 * (j + 1) + 1 = (f + 2 * j + 1) + 2 by omega, hstep]; exact hrun'
    · rw [hbyn b hb64 hbA, hkeep b hb64 fun e he => .inr (by have := hAbove e he; omega)]

set_option maxHeartbeats 4000000 in
/-- **The block `call` and the return for a closure with captured arguments** under `CloSpecNC`:
    as `apCall_tail`, the array holding the captured words `ws` and the argument `x`. -/
theorem apCall_tailN {R : RtCtx} {Pg : IProg} {f : Name} {n : Nat} {Bf : List IVal → Nat}
    {Pre : List IVal → Prop} (hspec : CloSpecNC R Pg call f (n + 1) Bf Pre)
    (hPar : Pg.arity? f = some (n + 1))
    {U G : List CEnt} {Tx ws : List Nat} {x : Nat} {us : List IVal} {vx : IVal} {k : Nat}
    {m₀ m₀' m3 : MemoryState} {D : List Nat} {fp : Nat} {Ap : Pointer} {regs : Regs} (fu dd : Nat)
    (hlw : ws.length = n) (hlu : us.length = n)
    (hv : CountViewD (U.map CEnt.a) D m₀' m3) (hinv : HeapInv m₀') (hgl : GlobalsOK m₀')
    (hext : Extends m₀ m₀')
    (hrel : ∀ j (h1 : j < (us ++ [vx]).length) (h2 : j < (ws ++ [x]).length),
      RObj R m₀' (us ++ [vx])[j] (ws ++ [x])[j])
    (has : ∀ a ∈ ws ++ [x], a < 2 ^ 64)
    (hch : CHeap U m3 G (ws ++ x :: Tx)) (hcl : CClosed G (ws ++ x :: Tx))
    (hbud : total G (ws ++ x :: Tx) + (Bf (us ++ [vx]) + k) < 2 ^ 32) (hpre : Pre (us ++ [vx]))
    (hlive : LiveHolds m3 Ap.address.toNat (8 * (n + 1)))
    (hbytes : ∀ i (hi : i < (ws ++ [x]).length), ∀ j < 8,
      m3.byte (UInt64.ofNat (Ap.address.toNat + 8 * i + j)) = ⟨UInt8.ofNat ((ws ++ [x])[i] / 2 ^ (8 * j)), 0⟩)
    (hglob : m₀'.globalAt? ⟨UInt64.ofNat fp⟩ = some (R.cloSym f))
    (h44 : regs "v44" = some (.addr (.val ⟨UInt64.ofNat fp⟩)))
    (h41 : regs "a41" = some (.addr (.val Ap))) :
    OkOrFail (runFrom T call applyRCLit.blocks (fu + 1) apCall.ops.toList apCall.term regs m3)
      fun a => ∃ w, (∃ n, applyVal Pg n (.pap f us) [vx] = .ok w) ∧ IVal.FirstClass w ∧ ∃ p,
        (#[a.1] : Array RuntimeValue) = #[.addr (.val ⟨UInt64.ofNat p⟩)] ∧ p < 2 ^ 64 ∧
        ∃ (U' : List CEnt) (m₀'' : MemoryState) (D' : List Nat) (G' : List CEnt),
          CountViewD (U'.map CEnt.a) D' m₀'' (a.2.popFrame dd) ∧ HeapInv m₀'' ∧ Extends m₀ m₀'' ∧
          RObj R m₀'' w p ∧ CHeap U' (a.2.popFrame dd) G' (p :: Tx) ∧ CClosed G' (p :: Tx) ∧
          total G' (p :: Tx) + k < 2 ^ 32 := by
  have hga : m3.globalAt? ⟨UInt64.ofNat fp⟩ = some (R.cloSym f) := by
    rw [hv.globalAt hinv.1]; exact hglob
  have hch' : CHeap U m3 G ((ws ++ [x]) ++ Tx) := by simpa using hch
  have hcl' : CClosed G ((ws ++ [x]) ++ Tx) := by simpa using hcl
  have hbud' : total G ((ws ++ [x]) ++ Tx) + (Bf (us ++ [vx]) + k) < 2 ^ 32 := by simpa using hbud
  rcases hspec.spec U G Ap (ws ++ [x]) Tx (us ++ [vx]) k m3 m₀' D hv hinv hgl (by simp [hlw, hlu])
      (by simp [hlw]) hlive hbytes hrel has hch' hcl' hbud' hpre with
    ⟨op, hop⟩ | ⟨⟨m4, rs⟩, hr, w, hcd, hfc, p, hr2, hplt, U', m₀'', D', G', hv', hinv', hext', hrw,
      hch'', hcl'', hb'⟩
  · exact .inl ⟨op, apCall_fail fu regs m3 h44 h41 hga hop⟩
  · simp only at hr2 hv' hch''
    subst hr2
    rw [apCall_run fu regs m3 m4 h44 h41 hga hr]
    obtain ⟨n', hn⟩ := hcd
    cases n' with
    | zero => rw [callDecl_zero] at hn; cases hn
    | succ n' =>
      refine OkOrFail.ok ⟨w, ⟨n' + 2, ?_⟩, hfc, p, rfl, hplt, U', m₀''.popFrame dd, D', G',
        hv'.popFrame _, heapInv_popFrame hinv' _, hext.trans (hext'.trans (extends_popFrame _ _)),
        RObj_mono_ext (extends_popFrame _ _) w p hrw,
        hch''.frame (DFrame.popFrame [] _ _) (by simp) (by simp), hcl'', hb'⟩
      rw [applyVal_pap_exact (P := Pg) (n := n') f us [vx] (n + 1) (by simp) hPar (by simp [hlu])]
      exact hn

set_option maxHeartbeats 32000000 in
/-- **`ApplySpecC` for the emitted `pg_apply_1` on closures with captured arguments**: closures
    `pap f us` with `us.length = nf ≥ 1` and `R.arity f = nf + 1` (the application saturates),
    under `CloSpecNC` for `f` with `nf + 1` words. The run copies the captured words into the
    stack array, stores the argument after them, releases the closure (`pg_free` at count `1`:
    the captured references move into the array; otherwise `pg_inc` on each captured word, then
    `pg_dec` of the closure), and calls the code pointer on the array. -/
theorem applySpecC_cloN {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hinc : ∀ args m, call (sym "pg_inc") args m = runFuncCFG T call (fi + 4) incFnLit args m)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decM args m)
    (hfree : FreeOK call)
    {call' : CallOracle} {F : Nat}
    (happ : ∀ args m, call' (sym "pg_apply_1") args m = runFuncCFG T call F applyRCLit args m)
    {R : RtCtx} {Pg : IProg} {f : Name} {nf : Nat} (hnf : 0 < nf) (hnf' : nf + 1 < 65536)
    {Bf : List IVal → Nat} {Pre : List IVal → Prop}
    (har : R.arity f = nf + 1) (hPar : Pg.arity? f = some (nf + 1))
    (hspec : CloSpecNC R Pg call f (nf + 1) Bf Pre) :
    ApplySpecC R Pg call' (cloBudget Bf)
      (fun vc vx => ∃ us, vc = .pap f us ∧ us.length = nf ∧ Pre (us ++ [vx])) := by
  refine ⟨fun U G c x Tx vc vx k m m₀ D hv hinv hgl hrc hrx hc hx hch hcl hbud hpre => ?_⟩
  obtain ⟨us, rfl, hus, hpre⟩ := hpre
  simp only [cloBudget, hus] at hbud
  obtain ⟨g, hg, rfl, hws, hcc, har', hnf'', hcnt, hrus, hsrc₀, -, fp, hfp, hglob⟩ :=
    cloFactsN hv hch hcl hrc
  rw [har] at har'
  rw [hus] at hnf'' hsrc₀ hws
  have hgs := hcc.size
  have hglt := hcc.lt
  have hc0 := hcc.ne0
  have heven := hcc.even
  have hgU := hch.sub g hg
  rw [hws] at hglt hgs
  have hgobj := hcc.obj
  obtain ⟨og, hog, hogl, hogf, hogb, hogs, -⟩ := hgobj
  have hgi : g.i < m.objects.size := (Array.getElem?_eq_some_iff.mp hog).1
  have hxP : (⟨UInt64.ofNat x⟩ : Pointer).address.toNat = x := UInt64.toNat_ofNat_of_lt hx
  have hwlt : ∀ i (hi : i < g.ws.length), g.ws[i] < 2 ^ 64 := fun i hi => by
    have := (hcc.fields i hi).1; simpa using this
  rw [happ, applyRCLit_entry]
  refine OkOrFail.bind ?_ (fun a ha => OkOrFail.ok ha)
  refine okOrFail_runFrom (2 * nf + 6) (fun fu => ?_) F
  obtain ⟨r1, e0, e1, e6, e7, e9, e12, e16, ⟨b, e15, hb⟩, hrun1⟩ :=
    apEntry_full (call := call) hT16 hT g.a (by omega) hc0 ({ m with depth := m.depth + 1 })
      (fu + 2 * nf + 5)
      (Regs.set (Regs.set (fun _ => none) "x1" (.addr (.val ⟨UInt64.ofNat x⟩))) "x0"
        (.addr (.val ⟨UInt64.ofNat g.a⟩))) (by simp [Regs.set]) har' hnf'' hcnt hnf' (Nat.le_refl _)
  rw [show fu + (2 * nf + 6) = (fu + 2 * nf + 5) + 1 by omega, hrun1]
  rcases alloc_cases ({ m with depth := m.depth + 1 } : MemoryState) (UInt64.ofNat (8 * (nf + 1)))
      (some (m.depth + 1)) with hal | ⟨⟨m1, Ap⟩, hal⟩
  · rw [show fu + 2 * nf + 5 = (fu + 2 * nf + 4) + 1 by omega,
      apFull_allocFailN _ (fu + 2 * nf + 4) r1 hnf' e6 e9 hal]
    exact .inl ⟨none, rfl⟩
  have hsz : 8 * (nf + 1) < 2 ^ 64 := by omega
  obtain ⟨hm1, hlt, hpast, -, h64k⟩ := alloc_ok hal
  have hsn : (UInt64.ofNat (8 * (nf + 1))).toNat = 8 * (nf + 1) := UInt64.toNat_ofNat_of_lt' hsz
  rw [hsn] at hlt
  have hgA : g.a + g.s < Ap.address.toNat := by
    have := hpast og (Array.mem_of_getElem? hog); omega
  -- the copy succeeds
  obtain ⟨oA, hoA⟩ : ∃ oA : MemoryObject,
      oA = { base := Ap.address, size := 8 * (nf + 1), frame := some (m.depth + 1) } := ⟨_, rfl⟩
  have hm1o : m1.objects = m.objects.push oA := by rw [hm1, hsn, hoA]
  obtain ⟨m1', hcp⟩ : ∃ m1', m1.memcpy Ap (ptrAt (g.a + 24)) (8 * nf) = .ok m1' := by
    have hpc : (ptrAt (g.a + 24)).address.toNat = g.a + 24 := ptrAt_address (by omega)
    rw [memcpy_eq _ _ _ _ (by rw [hpc]; omega)]
    apply copyLoop_ok
    intro i hi
    simp [List.mem_range'] at hi
    rw [hpc]
    refine ⟨⟨oA, by rw [hm1o]; exact Array.mem_push_self, by rw [hoA], by simp [hoA],
      by simp [hoA]; omega, by simp [hoA]; omega⟩,
      ⟨og, by rw [hm1o]; exact Array.mem_push_of_mem _ (Array.mem_of_getElem? hog), hogl, by omega,
        by omega, by omega⟩, by omega, by omega⟩
  have hov' : ¬(Ap.address.toNat ≠ (ptrAt (g.a + 24)).address.toNat ∧
      Ap.address.toNat < (ptrAt (g.a + 24)).address.toNat + 8 * nf ∧
      (ptrAt (g.a + 24)).address.toNat < Ap.address.toNat + 8 * nf) := by
    rw [ptrAt_address (by omega)]; omega
  have ho1' : m1'.objects = m1.objects := (copyLoop_spec Ap (ptrAt (g.a + 24)) _
    (by rw [memcpy_eq _ _ _ _ hov'] at hcp; exact hcp) List.nodup_range'
    (fun i hi => by simp [List.mem_range'] at hi; rw [ptrAt_address (by omega)]; omega)
    (fun i hi j hj => by
      simp [List.mem_range'] at hi hj; rw [ptrAt_address (by omega)]; omega)).1
  have hlive1 : LiveHolds m1' (Ap.address.toNat + 8 * nf) 8 :=
    ⟨oA, by rw [ho1', hm1o]; exact Array.mem_push_self, by rw [hoA], by simp [hoA],
      by simp [hoA]; omega, by simp [hoA]; omega⟩
  obtain ⟨m2, hst⟩ := llvmStore_ptr_ok hlive1 (by omega) ⟨UInt64.ofNat x⟩
  have hU : ∀ c' ∈ U.map CEnt.a, ∃ o ∈ m.objects, o.base.toNat = c' ∧ 6 ≤ o.size := by
    intro c' hc'
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc'
    obtain ⟨o, ho, hb', hs'⟩ := hch.uobj e he
    have := hch.udisj.size e he
    exact ⟨o, Array.mem_of_getElem? ho, hb', by omega⟩
  have hwsb : ∀ k (hk : k < g.ws.length), ∀ j < 8,
      m.byte (UInt64.ofNat (g.a + 24 + 8 * k + j)) = ⟨UInt8.ofNat (g.ws[k] / 2 ^ (8 * j)), 0⟩ := by
    intro k hk j hj
    have := (hcc.fields k hk).2 j (by simp; omega)
    rw [leBytes_getElem] at this
    unfold cloObjOff at this
    rwa [show g.a + (24 + 8 * k) + j = g.a + 24 + 8 * k + j by omega] at this
  obtain ⟨m₀2, D2, hv2, hinv2, hext2, hgl2, hfr, hlive2, hobj2, hd2, -, hsrcm, hbw, hbx⟩ :=
    apArrayN_view (d := m.depth + 1) hv hinv hgl hws hnf hal hsz hcp hst (by omega) (by omega) hsrc₀ hwsb
      (fun i hi c' hc' => by
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc'
        have := hch.udisj.rcAvoid hgU (b := g.a + 24 + i) (k := 1) (by omega) (by omega) e.a
          (List.mem_map.mpr ⟨e, he, rfl⟩)
        omega) hU
  rw [hxP] at hbx
  have hfp2 : PtrAt m2 (g.a + 8) fp := hfr.scalarAt hfp (by omega)
  have hx1 : r1 "x1" = some (.addr (.val ⟨UInt64.ofNat x⟩)) := by rw [e1]; simp [Regs.set]
  have hx0 : r1 "x0" = some (.addr (.val ⟨UInt64.ofNat g.a⟩)) := by rw [e0]; simp [Regs.set]
  have hglob2' : m₀2.globalAt? ⟨UInt64.ofNat fp⟩ = some (R.cloSym f) := hext2.globalAt _ _ hglob
  have hrel2 : ∀ j (h1 : j < (us ++ [vx]).length) (h2 : j < (g.ws ++ [x]).length),
      RObj R m₀2 (us ++ [vx])[j] (g.ws ++ [x])[j] := by
    intro j h1 h2
    rw [getElem_append_single h1, getElem_append_single h2]
    by_cases hj : j < nf
    · simp only [show j < us.length by omega, show j < g.ws.length by omega, ↓reduceDIte]
      exact RObj_mono_ext hext2 _ _ (hrus j (by omega) (by omega))
    · simp only [show ¬ j < us.length by omega, show ¬ j < g.ws.length by omega, ↓reduceDIte]
      exact RObj_mono_ext hext2 _ _ hrx
  have has : ∀ a ∈ g.ws ++ [x], a < 2 ^ 64 := by
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      exact hwlt i hi
    · rw [List.mem_singleton.mp ha]; exact hx
  have hch2 : CHeap U m2 G (g.a :: x :: Tx) := hch.fresh hfr fun j o hj hs => by
    rw [(MemoryState.llvmStore_objects hst).1, ho1', hm1o, Array.getElem?_push] at hj
    split at hj
    · cases hj; rw [hoA]; simp
    · have h := (Array.getElem?_eq_some_iff.mp hj).1
      exact absurd h (Nat.not_lt.mpr hs)
  have hN := refs_cons_self G (x :: Tx) g.a
  have hbytesA : ∀ M : MemoryState, (∀ b, b < 2 ^ 64 → Ap.address.toNat ≤ b →
      M.byte (UInt64.ofNat b) = m2.byte (UInt64.ofNat b)) →
      ∀ i (hi : i < (g.ws ++ [x]).length), ∀ j < 8,
        M.byte (UInt64.ofNat (Ap.address.toNat + 8 * i + j)) =
          ⟨UInt8.ofNat ((g.ws ++ [x])[i] / 2 ^ (8 * j)), 0⟩ := by
    intro M hM i hi j hj
    have hil : i < nf + 1 := by simp [hws] at hi; omega
    rw [hM _ (by omega) (by omega), getElem_append_single hi]
    by_cases hin : i < g.ws.length
    · simp only [hin, ↓reduceDIte]; exact hbw i hin j hj
    · have hi' : i = nf := by omega
      simp only [hin, ↓reduceDIte]
      rw [hi']; exact hbx j hj
  by_cases h1 : refs G (g.a :: x :: Tx) g.a = 1
  · -- a unique closure: `pg_free`; the captured references move into the array
    have hb1 : b = 1#1 := hb.mpr h1
    subst hb1
    obtain ⟨r2, f0, f41, f44, f7, hrun2⟩ := apFull_runNu hTp g.a nf (by omega) hnf hnf' _ m1 m1' m2
      (fu + 2 * nf + 4) r1 hx0 hx1 e6 e9 e12 e16 e15 hal hcp hst hfp2
    rw [show fu + 2 * nf + 5 = (fu + 2 * nf + 4) + 1 by omega, hrun2]
    have hobj2' : ObjAt m2 g.i g.a g.s := hfr.objAt hcc.obj
    have hpf := pgFree_at hobj2' (by omega) (hfr.objUniq hcc.obj hcc.uniq)
    have hfr' := hpf
    rw [← hfree.free (by have := hcc.lt; omega) fun ha => hch.udisj.al ha g (hch.sub g hg) (cClo_arrI hcc)] at hfr'
    rw [show fu + 2 * nf + 4 = (fu + 2 * nf + 3) + 1 by omega,
      apFu_run (fu + 2 * nf + 3) r2 m2 _ (by rw [f0]; exact hx0) hfr']
    obtain ⟨s, t, rfl⟩ := List.append_of_mem hg
    obtain ⟨hchd, hT0, hwsd, hne⟩ := hch2.detach h1 (cClo_arrI hcc)
    have hch3 := hchd.kill hgU hne
    obtain ⟨i3, hv3⟩ := hv2.free hpf
    have hcl3 : CClosed (s ++ t) (g.ws ++ x :: Tx) := hcl.detach hT0 hwsd
    have hbud3 : total (s ++ t) (g.ws ++ x :: Tx) + (Bf (us ++ [vx]) + k) < 2 ^ 32 := by
      simp only [total, List.length_cons, List.length_append, List.map_append, List.map_cons,
        List.sum_append, List.sum_cons] at hbud ⊢
      omega
    have hlive3 : LiveHolds ({ m2 with objects := m2.objects.modify g.i fun o => { o with live := false } } :
        MemoryState) Ap.address.toNat (8 * (nf + 1)) := by
      refine ⟨oA, ?_, by rw [hoA], by simp [hoA], by simp [hoA], by simp [hoA]; omega⟩
      apply Array.mem_of_getElem? (i := m.objects.size)
      simp only [Array.getElem?_modify, show g.i ≠ m.objects.size by omega, ite_false]
      rw [hobj2, hoA]
    exact apCall_tailN hspec hPar (fu + 2 * nf + 2) m.depth hws hus hv3 hinv2 hgl2 hext2 hrel2 has hch3
      hcl3 hbud3 hpre hlive3 (hbytesA _ (fun _ _ _ => rfl)) hglob2' (by simp [Regs.set, f44])
      (by simp [Regs.set, f41])
  · -- a shared closure: `pg_inc` on the captured words, then `pg_dec`
    obtain ⟨k', hk'⟩ : ∃ k', refs G (g.a :: x :: Tx) g.a = k' + 2 :=
      ⟨refs G (g.a :: x :: Tx) g.a - 2, by omega⟩
    have hb1 : b ≠ 1#1 := fun h => h1 (hb.mp h)
    obtain ⟨r2, f0, f41, f44, f7, f16, hrun2⟩ := apFull_runNs hTp g.a nf (by omega) hnf hnf' _ m1 m1'
      m2 (fu + 2 * nf + 4) r1 hx0 hx1 e6 e9 e12 e16 e15 hb1 hal hcp hst hfp2
    rw [show fu + 2 * nf + 5 = (fu + 2 * nf + 4) + 1 by omega, hrun2]
    obtain ⟨r3, g0, g41, g44, g7, g16, gk, hrun3⟩ :=
      apFs_enter (T := T) (call := call) (fu + 2 * nf + 3) r2 m2
    rw [show fu + 2 * nf + 4 = (fu + 2 * nf + 3) + 1 by omega, hrun3]
    have htag2 : BytesVal m2 (g.a + 7) 1 245 := hfr.byteVal hcc.tag (by omega)
    have hAbove : ∀ e ∈ U, e.a + 4 ≤ oA.base.toNat := by
      intro e he
      obtain ⟨o, ho, hb', hs'⟩ := hch.uobj e he
      have := hch.udisj.size e he
      have := hpast o (Array.mem_of_getElem? ho)
      rw [hoA]; simp; omega
    have hchL : CHeap U m2 G ((g.ws.take 0).reverse ++ g.a :: x :: Tx) := by simpa using hch2
    have hclL : CClosed G ((g.ws.take 0).reverse ++ g.a :: x :: Tx) := by simpa using hcl
    have hbL : total G ((g.ws.take 0).reverse ++ g.a :: x :: Tx) + (nf + (Bf (us ++ [vx]) + k)) <
        2 ^ 32 := by simp only [List.take_zero, List.reverse_nil, List.nil_append]; omega
    obtain ⟨r4, Mn, hrun4, h0', h41', h44', ⟨Dn, hvn⟩, hchn, hcln, hbn, -, hoAn, hdn, hbyn⟩ :=
      apLoop (B := Bf (us ++ [vx]) + k) hT hTp fi hinc hg (oA := oA) (iA := m.objects.size)
        (d := m.depth + 1) (by rw [hoA]) (by omega) hAbove nf 0 r3 m2 (fu + 2) (by omega) ⟨D2, hv2⟩
        hchL hclL hbL htag2 (by rw [hobj2, hoA]) hd2 gk (by rw [g7, f7, e7, hws])
        (by rw [g16, f16, e16])
    rw [show fu + 2 * nf + 3 = (fu + 2) + 2 * nf + 1 by omega, hrun4]
    have hcn : refs G (g.ws.reverse ++ g.a :: x :: Tx) g.a =
        refs G (g.a :: x :: Tx) g.a + g.ws.reverse.count g.a := by
      simp only [refs, List.count_append]; omega
    have hcntn : ScalarAt Mn g.a 4 ((k' + g.ws.reverse.count g.a) + 2) := by
      have hcA := hchn.obj g hg
      have := hcA.obj.scalarAt (by omega) (by have := hcA.size; omega) (hcA.count (.inr (cClo_arrI hcc)))
      rw [hcn, hk'] at this
      rwa [show k' + 2 + g.ws.reverse.count g.a = (k' + g.ws.reverse.count g.a) + 2 by omega] at this
    obtain ⟨m3, hcall3, hobjs3, -, -, hbytes3, -⟩ :=
      decCall_decr_frames hT8 hT hT16 hTp fi hdec (by omega) heven hc0 hcntn
    rw [show fu + 2 = (fu + 1) + 1 by omega,
      apFdone_run (fu + 1) r4 Mn m3 (by rw [h0', g0, f0]; exact hx0) hcall3]
    let P : MemoryState → Prop := fun m₀' => GlobalsOK m₀' ∧ Extends m₀ m₀' ∧
      (∀ j (h1 : j < (us ++ [vx]).length) (h2 : j < (g.ws ++ [x]).length),
        RObj R m₀' (us ++ [vx])[j] (g.ws ++ [x])[j]) ∧
      m₀'.globalAt? ⟨UInt64.ofNat fp⟩ = some (R.cloSym f)
    have hpermA : (g.ws.reverse ++ g.a :: x :: Tx).Perm (g.a :: (g.ws.reverse ++ x :: Tx)) :=
      List.perm_middle
    have hcmn : CMem U P (g.a :: (g.ws.reverse ++ x :: Tx)) [] (Bf (us ++ [vx]) + k) Mn := by
      refine ⟨m₀2, Dn, G, hvn, hinv2, ⟨hgl2, hext2, hrel2, hglob2'⟩, hchn.perm hpermA,
        hcln.perm hpermA, ?_, fun _ h => by cases h⟩
      have := hpermA.length_eq
      simp only [total] at hbn ⊢; omega
    have hdecm := CMem.dec hT8 hT hT16 hTp fi hdec hfree hcmn (by omega)
    rw [hcall3] at hdecm
    rcases hdecm with ⟨op, hop⟩ | ⟨r, hr, -, hcm3⟩
    · cases hop
    cases hr
    obtain ⟨m₀3, D3, G3, hv3, hinv3, ⟨hgl3, hext3, hrel3, hglob3⟩, hch3, hcl3, hb3, -⟩ := hcm3
    have hpermB : (g.ws.reverse ++ x :: Tx).Perm (g.ws ++ x :: Tx) :=
      (List.reverse_perm g.ws).append_right _
    have hlive3 : LiveHolds m3 Ap.address.toNat (8 * (nf + 1)) := by
      refine ⟨oA, ?_, by rw [hoA], by simp [hoA], by simp [hoA], by simp [hoA]; omega⟩
      apply Array.mem_of_getElem? (i := m.objects.size)
      rw [hobjs3, Array.getElem?_map, hoAn, hdn, hoA]
      simp
    exact apCall_tailN hspec hPar fu m.depth hws hus hv3 hinv3 hgl3 hext3 hrel3 has (hch3.perm hpermB)
      (hcl3.perm hpermB) (by have := hpermB.length_eq; simp only [total] at hb3 ⊢; omega) hpre hlive3
      (hbytesA _ (fun b hb64 hbA => by
        rw [hbytes3 b hb64 (.inr (by omega)), hbyn b hb64 (by rw [hoA]; exact hbA)]))
      hglob3 (by simp [Regs.set, h44', g44, f44]) (by simp [Regs.set, h41', g41, f41])

end PureVeir.Proof.RcMain.Free
