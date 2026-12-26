module

public import PureVeir.Proof.RcLive.Mem
public import PureVeir.Proof.RcFree.ApplyProg
public import PureVeir.Proof.RcMain.PrimRule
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
import all Init.Data.Repr

/-!
# The closures of a program at one level of the knot, without leaks

The theorems on the code of `pg_apply_1` are those of `RcFree` in the mode `liveM` (`RcLive/Dec.lean`):
`ApplySpecC.ofFree`, `CloSpecNC.toFree` and `CloSpec1C.toFree` carry the specifications from one heap to the
other. The rest is the text of parts of `RCCloN`, `RCKnotJ` and `RCProgKnot`, over the heap of
`RcLive/Heap.lean`.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Live

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {T : MTy → TypeAttr} {call : CallOracle} [LiveB]

/-! ## `pg_apply_1`, from `RcFree` -/

section

attribute [local instance] liveM liveF

theorem ApplySpecC.ofFree {R : RtCtx} {Pg : IProg} {Bf : IVal → IVal → Nat} {Pre : IVal → IVal → Prop}
    (h : Free.ApplySpecC R Pg call Bf Pre) : ApplySpecC R Pg call Bf Pre := by
  refine ⟨fun U G c x Tx vc vx k m m₀ D hv hinv hgl hrc hrx hc hx hch hcl hbud hpre => ?_⟩
  refine (h.spec (U.map cl) G c x Tx vc vx k m m₀ D (by rw [map_cl_a]; exact hv) hinv hgl hrc hrx hc hx
    hch.toFree hcl (by rw [total_none hch.arrI]; exact hbud) hpre).mono ?_
  rintro r ⟨w, hcd, hfc, p, hr2, hplt, U', m₀', D', G', hv', hinv', hext, hrw, hch', hcl', hb⟩
  have hL := CHeapX.ofFree hch'
  exact ⟨w, hcd, hfc, p, hr2, hplt, U', m₀', D', G', hv', hinv', hext, hrw, hL, hcl',
    by rw [← total_none hL.arrI]; exact hb⟩

theorem CloSpec1C.toFree {R : RtCtx} {Pg : IProg} {f : Name} {Bf : IVal → Nat} {Pre : IVal → Prop}
    (h : CloSpec1C R Pg call f Bf Pre) : Free.CloSpec1C R Pg call f Bf Pre := by
  refine ⟨fun U G Ap x Tx vx k m m₀ D hv hinv hgl hlive hbytes hrx hx hch hcl hbud hpre => ?_⟩
  have hL := CHeapX.ofFree hch
  refine (h.spec U G Ap x Tx vx k m m₀ D hv hinv hgl hlive hbytes hrx hx hL hcl
    (by rw [← total_none hL.arrI]; exact hbud) hpre).mono ?_
  rintro r ⟨w, hcd, hfc, p, hr2, hplt, U', m₀', D', G', hv', hinv', hext, hrw, hch', hcl', hb⟩
  exact ⟨w, hcd, hfc, p, hr2, hplt, U'.map cl, m₀', D', G', by rw [map_cl_a]; exact hv', hinv', hext, hrw,
    hch'.toFree, hcl', by rw [total_none hch'.arrI]; exact hb⟩

theorem CloSpecNC.toFree {R : RtCtx} {Pg : IProg} {f : Name} {n : Nat} {Bf : List IVal → Nat}
    {Pre : List IVal → Prop} (h : CloSpecNC R Pg call f n Bf Pre) : Free.CloSpecNC R Pg call f n Bf Pre := by
  refine ⟨fun U G Ap as Tx vs k m m₀ D hv hinv hgl hlv hlen hlive hbytes hrel has hch hcl hbud hpre => ?_⟩
  have hL := CHeapX.ofFree hch
  refine (h.spec U G Ap as Tx vs k m m₀ D hv hinv hgl hlv hlen hlive hbytes hrel has hL hcl
    (by rw [← total_none hL.arrI]; exact hbud) hpre).mono ?_
  rintro r ⟨w, hcd, hfc, p, hr2, hplt, U', m₀', D', G', hv', hinv', hext, hrw, hch', hcl', hb⟩
  exact ⟨w, hcd, hfc, p, hr2, hplt, U'.map cl, m₀', D', G', by rw [map_cl_a]; exact hv', hinv', hext, hrw,
    hch'.toFree, hcl', by rw [total_none hch'.arrI]; exact hb⟩

/-- **The closure facts with captured arguments**, for a closure `pap f us` held by the reference `c` at
    the head of the counted heap: its header, count and code pointer are in the memory, the closure's
    captured words `g.ws` realise `us` in the view, and its fields are live in the view. -/
theorem cloFactsN {R : RtCtx} {U G : List CEnt} {D : List Nat} {m₀ m : MemoryState} {c : Nat}
    {Tk : List Nat} {f : Name} {us : List IVal} (hv : CountViewD (U.map CEnt.a) D m₀ m)
    (hch : CHeap U m G (c :: Tk)) (hcl : CClosed G (c :: Tk)) (hrc : RObj R m₀ (.pap f us) c) :
    ∃ g ∈ G, g.a = c ∧ g.ws.length = us.length ∧ CClo m g (refs G (c :: Tk) c) ∧
      HalfAt m (c + 16) (R.arity f) ∧ HalfAt m (c + 18) us.length ∧
      ScalarAt m c 4 (refs G (c :: Tk) c) ∧
      (∀ k (h1 : k < us.length) (h2 : k < g.ws.length), RObj R m₀ us[k] g.ws[k]) ∧
      LiveHolds m₀ (c + 24) (8 * us.length) ∧ us.length < R.arity f ∧
      ∃ fp, PtrAt m (c + 8) fp ∧ m₀.globalAt? ⟨UInt64.ofNat fp⟩ = some (R.cloSym f) :=
  Free.cloFactsN (by rw [map_cl_a]; exact hv) hch.toFree hcl hrc

/-- **`ApplySpecC` for the emitted `pg_apply_1` on the closures of a declaration of arity `1`
    without captured arguments**: an oracle `call'` that runs `applyRCLit` (with the runtime
    functions of `call`) satisfies `ApplySpecC` for `pap f []` under `CloSpec1C` for `call` at the
    companion symbol of `f`. -/
theorem applySpecC_clo1 {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    {call' : CallOracle} {F : Nat}
    (happ : ∀ args m, call' (sym "pg_apply_1") args m = runFuncCFG T call F applyRCLit args m)
    {R : RtCtx} {Pg : IProg} {f : Name} {Bf : IVal → Nat} {Pre : IVal → Prop}
    (har : R.arity f = 1) (hPar : Pg.arity? f = some 1) (hspec : CloSpec1C R Pg call f Bf Pre) :
    ApplySpecC R Pg call' (fun _ vx => Bf vx) (fun vc vx => vc = .pap f [] ∧ Pre vx) :=
  .ofFree (Free.applySpecC_clo1 hT8 hT hT16 hTp fi hdec (freeOK_live hfree) happ har hPar hspec.toFree)

/-- **`ApplySpecC` for the emitted `pg_apply_1` on closures with captured arguments**: closures
    `pap f us` with `us.length = nf ≥ 1` and `R.arity f = nf + 1` (the application saturates),
    under `CloSpecNC` for `f` with `nf + 1` words. -/
theorem applySpecC_cloN {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hinc : ∀ args m, call (sym "pg_inc") args m = runFuncCFG T call (fi + 4) incFnLit args m)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    {call' : CallOracle} {F : Nat}
    (happ : ∀ args m, call' (sym "pg_apply_1") args m = runFuncCFG T call F applyRCLit args m)
    {R : RtCtx} {Pg : IProg} {f : Name} {nf : Nat} (hnf : 0 < nf) (hnf' : nf + 1 < 65536)
    {Bf : List IVal → Nat} {Pre : List IVal → Prop}
    (har : R.arity f = nf + 1) (hPar : Pg.arity? f = some (nf + 1))
    (hspec : CloSpecNC R Pg call f (nf + 1) Bf Pre) :
    ApplySpecC R Pg call' (cloBudget Bf)
      (fun vc vx => ∃ us, vc = .pap f us ∧ us.length = nf ∧ Pre (us ++ [vx])) :=
  .ofFree (Free.applySpecC_cloN hT8 hT hT16 hTp fi hinc hdec (freeOK_live hfree) happ hnf hnf' har hPar
    hspec.toFree)

/-- **The tail of the unique case of the partial path**: from the block `pu` (the old closure `g`
    at count 1; the new closure at `P` built by the block `partial`, with the view through the
    block), `pg_free` on `g` and the return of `P` give `ApplySpecC`'s postcondition after the
    callee's `popFrame`. -/
theorem apPartial_tailU (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    {R : RtCtx} {Pg : IProg} {f : Name} {us : List IVal} {vx : IVal} {ar : Nat}
    (hPar : Pg.arity? f = some ar) (hlt' : us.length + 1 < ar)
    {U s t : List CEnt} {g : CEnt} {x : Nat} {Tx : List Nat} {k nf d : Nat}
    {M m5 m₀ m₀5 : MemoryState} {D5 : List Nat} {P : Pointer}
    (hch : CHeap U M (s ++ g :: t) (g.a :: x :: Tx)) (hcl : CClosed (s ++ g :: t) (g.a :: x :: Tx))
    (h1 : refs (s ++ g :: t) (g.a :: x :: Tx) g.a = 1)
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
    (hP0 : P.address.toNat ≠ 0)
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
  refine (Free.apPartial_tailU (d := d) (freeOK_live hfree) hPar hlt' hch.toFree hcl h1 (hch.arrI g (by simp))
    (by rw [total_none hch.arrI]; exact hbud) hN hcc5 hm5 (by rw [map_cl_a]; exact hv5) hinv5 hext5 hgl5 hobj5
    hPl hP2 hP0 (fun h => h.elim) hfr hcp5 hnf5 hx5 hclo hfs hus hrx hlt fb regs h0 h20).mono ?_
  rintro r ⟨w, hcd, hfc, p, hr2, hplt, U', m₀', D', G', hv', hinv', hext, hrw, hch', hcl', hb⟩
  have hL := CHeapX.ofFree hch'
  exact ⟨w, hcd, hfc, p, hr2, hplt, U', m₀', D', G', hv', hinv', hext, hrw, hL, hcl',
    by rw [← total_none hL.arrI]; exact hb⟩

/-- **The tail of the shared case of the partial path**: from the block `ps` (the old closure `g`
    at count `k' + 2`; the new closure at `P` built by the block `partial`, outside the counted
    heap, with the view through the block), `pg_inc` on the captured words, `pg_dec` on `g` and the
    return of `P` give `ApplySpecC`'s postcondition after the callee's `popFrame`. -/
theorem apPartial_tailS {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hinc : ∀ args m, call (sym "pg_inc") args m = runFuncCFG T call (fi + 4) incFnLit args m)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    {R : RtCtx} {Pg : IProg} {f : Name} {us : List IVal} {vx : IVal} {ar : Nat}
    (hPar : Pg.arity? f = some ar) (hlt' : us.length + 1 < ar)
    {U G : List CEnt} {g : CEnt} (hg : g ∈ G) {x : Nat} {Tx : List Nat} {k k' nf d : Nat}
    {M m5 m₀ m₀5 : MemoryState} {D5 : List Nat} {P : Pointer}
    (hnfw : g.ws.length = nf) (hnf16 : nf < 65536)
    (hch5 : CHeapX [M.objects.size] U m5 G (g.a :: x :: Tx)) (hcl : CClosed G (g.a :: x :: Tx))
    (hk' : refs G (g.a :: x :: Tx) g.a = k' + 2)
    (hbud : total G (g.a :: x :: Tx) + (nf + k) < 2 ^ 32)
    (hU : ∀ e ∈ U, e.a + e.s < P.address.toNat ∧ e.i < M.objects.size)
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
    (hP0 : P.address.toNat ≠ 0)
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
  refine (Free.apPartial_tailS hT8 hT hT16 hTp fi hinc hdec (freeOK_live hfree) hPar hlt' hg hnfw hnf16
    hch5.toFree hcl hk' (hch5.arrI g hg) (by rw [total_none hch5.arrI]; exact hbud) (fun e he => ?_) huo hcc5
    htag5 hd5 hm5 (by rw [map_cl_a]; exact hv5) hinv5 hext5 hgl5 hobj5 hPl hP2 hP0 (fun h => h.elim) hfr hcp5 hnf5 hx5
    hclo hfs hus hrx hlt fb regs h0 h20 h7 h16).mono ?_
  · obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
    rw [cl_a, cl_s, idxs_cl]
    exact ⟨(hU e0 he0).1, fun i hi => by rw [List.mem_singleton.mp hi]; exact (hU e0 he0).2⟩
  rintro r ⟨w, hcd, hfc, p, hr2, hplt, U', m₀', D', G', hv', hinv', hext, hrw, hch', hcl', hb⟩
  have hL := CHeapX.ofFree hch'
  exact ⟨w, hcd, hfc, p, hr2, hplt, U', m₀', D', G', hv', hinv', hext, hrw, hL, hcl',
    by rw [← total_none hL.arrI]; exact hb⟩

end

/-! ## The specifications of closures -/

/-- **`CloSpecNC` for `n` words from the companion and the declaration**: an oracle whose
    companion symbol of `f` runs `cloLitN` with the runtime of `call` satisfies `CloSpecNC … n`
    when `call` satisfies `CallSpecC` of `f` with `n` parameters. -/
theorem cloSpecNC_of_callSpecC {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa)
    {R : RtCtx} {Pg : IProg} {f : Name} {n : Nat} {Bf : List IVal → Nat} {Pre : List IVal → Prop}
    {call' : CallOracle} {Fw : Nat} (hn : 0 < n)
    (hw : ∀ a m, call' (R.cloSym f) a m = runFuncCFG T call Fw (cloLitN (mangle (nameStr f)) n) a m)
    (hcs : CallSpecC R Pg call f n Bf Pre) : CloSpecNC R Pg call' f n Bf Pre := by
  refine ⟨fun U G Ap as Tx vs k m m₀ D hv hinv hgl hlv hlen hlive hbytes hrel has hch hcl hbud hpre => ?_⟩
  rw [hw]
  subst hlen
  cases Fw with
  | zero => exact .inl ⟨none, by simp [runFuncCFG, cloLitN, cloBlockN, bindArgs, runFrom]⟩
  | succ fw =>
    have ha := hv.live_ne0 hinv hlive (by omega)
    rw [cloLitN_run hTp _ fw m has hlive hbytes ha]
    have hv1 := hv.depth (m.depth + 1)
    have hch1 : CHeap U ({ m with depth := m.depth + 1 } : MemoryState) G (as ++ Tx) :=
      hch.frame (DFrame.depth [] m _) (by simp) (by simp)
    rcases hcs.spec U G as Tx vs k _ m₀ D hv1 hinv hgl hlv rfl hrel has hch1 hcl hbud hpre with
      ⟨op, hop⟩ | ⟨⟨m4, rs⟩, hr, w, hcd, hfc, p, hr2, hplt, U', m₀', D', G', hv', hinv', hext', hrw,
        hch', hcl', hb'⟩
    · refine .inl ⟨op, ?_⟩
      rw [hop]; rfl
    · simp only at hr2 hv' hch'
      subst hr2
      rw [hr]
      exact OkOrFail.ok ⟨w, hcd, hfc, p, rfl, hplt, U', m₀'.popFrame m.depth, D', G', hv'.popFrame _,
        heapInv_popFrame hinv' _, hext'.trans (extends_popFrame _ _),
        RObj_mono_ext (extends_popFrame _ _) w p hrw,
        hch'.frame (DFrame.popFrame [] _ _) (by simp) (by simp), hcl', hb'⟩

/-- **`ApplySpecC` of an oracle that fails at `pg_apply_1`** (partial correctness: a run that calls
    it fails). -/
theorem applySpecC_of_fail {R : RtCtx} {Pg : IProg} {Bf : IVal → IVal → Nat}
    {Pre : IVal → IVal → Prop} (h : ∀ a m, ∃ op, call (sym "pg_apply_1") a m = .fail op) :
    ApplySpecC R Pg call Bf Pre :=
  ⟨fun _ _ c x _ _ _ _ m _ _ _ _ _ _ _ _ _ _ _ _ _ => .inl (h _ m)⟩

/-- **`ApplySpecC` from specifications by cases**: when every closure and argument satisfying `P`
    satisfy the precondition of some specification whose budget is at most `Bf` there. -/
theorem ApplySpecC.of_local {R : RtCtx} {Pg : IProg} {Bf : IVal → IVal → Nat}
    {P : IVal → IVal → Prop}
    (h : ∀ vc vx, P vc vx → ∃ (Bf₀ : IVal → IVal → Nat) (Pre₀ : IVal → IVal → Prop),
      ApplySpecC R Pg call Bf₀ Pre₀ ∧ Pre₀ vc vx ∧ Bf₀ vc vx ≤ Bf vc vx) :
    ApplySpecC R Pg call Bf P := by
  refine ⟨fun U G c x Tx vc vx k m m₀ D hv hinv hgl hrc hrx hc hx hch hcl hbud hpre => ?_⟩
  obtain ⟨Bf₀, Pre₀, hs, hp, hle⟩ := h vc vx hpre
  refine (hs.spec U G c x Tx vc vx (k + (Bf vc vx - Bf₀ vc vx)) m m₀ D hv hinv hgl hrc hrx hc hx hch
    hcl (by omega) hp).mono ?_
  rintro r ⟨w, hcd, hfc, p, hr2, hplt, U', m₀', D', G', hv', hinv', hext, hrw, hch', hcl', hbud'⟩
  exact ⟨w, hcd, hfc, p, hr2, hplt, U', m₀', D', G', hv', hinv', hext, hrw, hch', hcl', by omega⟩

/-- The one-word case of `CloSpecNC` is `CloSpec1C`. -/
theorem cloSpec1C_of_NC {R : RtCtx} {Pg : IProg} {f : Name} {Bf : List IVal → Nat}
    {Pre : List IVal → Prop} (h : CloSpecNC R Pg call f 1 Bf Pre) :
    CloSpec1C R Pg call f (fun vx => Bf [vx]) (fun vx => Pre [vx]) :=
  ⟨fun U G Ap x Tx vx k m m₀ D hv hinv hgl hlive hbytes hrx hx hch hcl hbud hpre =>
    h.spec U G Ap [x] Tx [vx] k m m₀ D hv hinv hgl rfl rfl (by simpa using hlive)
      (fun i hi j hj => by
        have : i = 0 := by simp at hi; omega
        subst this; simpa using hbytes j hj)
      (fun j h1 h2 => by
        have : j = 0 := by simp at h1; omega
        subst this; simpa using hrx)
      (by simpa using hx) hch hcl hbud hpre⟩

/-- **`ApplySpecC` for the closures of a program, at one level**: an oracle `call'` whose
    `pg_apply_1` runs the emitted `applyRCLit` over `call` satisfies `ApplySpecC` for every
    closure `pap g us` of a declaration `g ∈ Cs` (`PapPre`, `PapBudget`) when `call` satisfies
    `CloSpecNC` of every `g ∈ Cs` with `ar g` words: the partial path, the saturating path without
    captured values, and the saturating path with captured values. -/
theorem applySpecC_prog {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hinc : ∀ args m, call (sym "pg_inc") args m = runFuncCFG T call (fi + 4) incFnLit args m)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    (halloc : ∀ args m, call (sym "pg_alloc") args m = pgAlloc args m)
    {call' : CallOracle} {F : Nat}
    (happ : ∀ args m, call' (sym "pg_apply_1") args m = runFuncCFG T call F applyRCLit args m)
    {R : RtCtx} {Pg : IProg} {Cs : List Name} {ar : Name → Nat} {Bf : Name → List IVal → Nat}
    {Pre : Name → List IVal → Prop}
    (har : ∀ g ∈ Cs, R.arity g = ar g) (hPar : ∀ g ∈ Cs, Pg.arity? g = some (ar g))
    (hbig : ∀ g ∈ Cs, ar g < 8190)
    (hclo : ∀ g ∈ Cs, CloSpecNC R Pg call g (ar g) (Bf g) (Pre g)) :
    ApplySpecC R Pg call' (PapBudget ar Bf) (PapPre Cs ar Pre) :=
  letI := liveM
  letI := liveF
  .ofFree (Free.applySpecC_prog hT8 hT hT16 hTp fi hinc hdec (freeOK_live hfree) halloc happ har hPar hbig
    fun g hg => (hclo g hg).toFree)

/-- **What the derivations of a program may use of the oracle** besides the declarations'
    specifications: `ApplySpecC` for the closures of the declarations `Cs`, and `PrimSpecC` for the
    builtins `Bs`. -/
def ProgAx (R : RtCtx) (Pg : IProg) (Cs Bs : List Name) (ar : Name → Nat)
    (Bf : Name → List IVal → Nat) (Pre : Name → List IVal → Prop) (c : CallOracle) : Prop :=
  ApplySpecC R Pg c (PapBudget ar Bf) (PapPre Cs ar Pre) ∧
    ∀ f ∈ Bs, ∀ ps rt, PrimSig Pg f ps rt → PrimSpecC R Pg c f ps rt

/-! ## The levels of the knot -/

/-- `CloSpecNC` at level `0` of the knot (it fails at every companion symbol). -/
theorem cloSpecNC_knot_zero [OvfRt] {fi : Nat} {fns : List (ByteArray × Nat × MFunc)} {R : RtCtx} {Pg : IProg}
    {f : Name} {n : Nat} {Bf : List IVal → Nat} {Pre : List IVal → Prop}
    (hs1 : R.cloSym f ≠ sym "pg_inc") (hs2 : R.cloSym f ≠ sym "pg_dec")
    (hs3 : R.cloSym f ≠ sym "pg_free") (hs4 : R.cloSym f ≠ sym "pg_alloc") :
    CloSpecNC R Pg (knotRC T fi fns 0) f n Bf Pre :=
  ⟨fun _ _ _ _ _ _ _ m _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => .inl ⟨none, knotRC_zero_fn hs1 hs2 hs3 hs4 _ m⟩⟩

/-- `CloSpecNC` at level `k + 1` of the knot from `CallSpecC` at level `k`, when the knot holds the
    companion `cloLitN` at `f`'s companion symbol. -/
theorem cloSpecNC_knot_succ [OvfRt] {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa)
    {fi : Nat} {fns : List (ByteArray × Nat × MFunc)} {R : RtCtx} {Pg : IProg} {f : Name} {n : Nat}
    {Bf : List IVal → Nat} {Pre : List IVal → Prop} {s : ByteArray} {Fw : Nat} (hn : 0 < n)
    (hfw : fns.find? (fun q => q.1 == R.cloSym f) = some (s, Fw, cloLitN (mangle (nameStr f)) n))
    (hs1 : R.cloSym f ≠ sym "pg_inc") (hs2 : R.cloSym f ≠ sym "pg_dec")
    (hs3 : R.cloSym f ≠ sym "pg_free") (hs4 : R.cloSym f ≠ sym "pg_alloc") {k : Nat}
    (hcs : CallSpecC R Pg (knotRC T fi fns k) f n Bf Pre) :
    CloSpecNC R Pg (knotRC T fi fns (k + 1)) f n Bf Pre := by
  refine cloSpecNC_of_callSpecC hTp (Fw := Fw) hn (fun a m => ?_) hcs
  show rcLim T fi [] _ (R.cloSym f) a m = _
  rw [rcLim_other hs1 hs2 hs3 hs4]
  simp only [hfw]

/-- **The companions of a program in the knot, level by level**: for every `g ∈ Cs`, `CallSpecC`
    of `g` at level `k` gives `CloSpecNC` of `g` at level `k + 1` (the knot's companion entry calls
    `g` one level down). It holds for the companion literal `cloLitN` (`cloStep_lit`) and for the
    output of `compileClo` (`cloStep_compileClo`). -/
def CloStep [OvfRt] (T : MTy → TypeAttr) (R : RtCtx) (Pg : IProg) (fi : Nat)
    (fns : List (ByteArray × Nat × MFunc)) (Cs : List Name) (ar : Name → Nat)
    (Bf : Name → List IVal → Nat) (Pre : Name → List IVal → Prop) : Prop :=
  ∀ g ∈ Cs, ∀ k, CallSpecC R Pg (knotRC T fi fns k) g (ar g) (Bf g) (Pre g) →
    CloSpecNC R Pg (knotRC T fi fns (k + 1)) g (ar g) (Bf g) (Pre g)

/-- `CloStep` for a knot holding the literal `cloLitN` at each companion symbol. -/
theorem cloStep_lit [OvfRt] {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) {fi : Nat}
    {fns : List (ByteArray × Nat × MFunc)} {R : RtCtx} {Pg : IProg} {Cs : List Name} {ar : Name → Nat}
    {Bf : Name → List IVal → Nat} {Pre : Name → List IVal → Prop}
    (hclo : ∀ g ∈ Cs, ∃ s' Fw, fns.find? (fun q => q.1 == R.cloSym g) =
      some (s', Fw, cloLitN (mangle (nameStr g)) (ar g)))
    (hcs : ∀ g ∈ Cs, R.cloSym g ≠ sym "pg_inc" ∧ R.cloSym g ≠ sym "pg_dec" ∧
      R.cloSym g ≠ sym "pg_free" ∧ R.cloSym g ≠ sym "pg_alloc")
    (hpos : ∀ g ∈ Cs, 0 < ar g) : CloStep T R Pg fi fns Cs ar Bf Pre := by
  intro g hg k hk
  obtain ⟨h1, h2, h3, h4⟩ := hcs g hg
  obtain ⟨s', Fw, hfw⟩ := hclo g hg
  exact cloSpecNC_knot_succ hTp (hpos g hg) hfw h1 h2 h3 h4 hk

end PureVeir.Proof.RcMain.Live
