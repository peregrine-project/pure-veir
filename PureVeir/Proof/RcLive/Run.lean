module

public import PureVeir.Proof.RcMain.RunP
public import PureVeir.Proof.RcMain.ErasedP
public import PureVeir.Proof.RcLive.ApplyProg
public import PureVeir.Proof.RcFree.Joint

/-!
# Every object that the run allocates is freed

Corollaries of the theorem of `RcFree`.

`rcMain_live`: the run of `rcMain_num` with the final counted heap of `RcLive/Heap.lean`, for every
choice of the switch and the bound `b` of `LiveB`; from `Free.rcMain_num_run` in the mode `liveM`.

`rcMain_num_freed`: under the premises of `rcMain_num`, every successful run returns the number
`k`, and every heap object that the run allocated is freed at the end; it is `Free.live_num_freed`.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Live

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler Veir Veir.Data

theorem rcMain_live [OvfRt] [LiveB] {sg8 sg : IntegerType.Signedness} {T : MTy → Veir.TypeAttr}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi fuel : Nat)
    {ds : List (Decl .impure)} {Cs Bs : List Name} (h : rcFragB ds Cs Bs = true)
    (hcomp : compB ds = true) {root : Name} (hroot : root ∈ ds.map (·.name)) (har : arC ds root = 0)
    {n₀ k : Nat} (hrun : callDecl (progC ds) n₀ root [] = .ok (.num k))
    (hcost : costF (progC ds) root [] < 2 ^ 32) {m : MemoryState} (hinv : HeapInv m)
    (hgl : GlobalsOK m) (hb : LiveB.on → m.objects.size ≤ LiveB.b) (n : Nat) :
    OkOrFail (knotRC T fi (fueled fuel (tableC ds Cs Bs)) n (sym (mangle (nameStr root))) #[] m)
      (fun r => k < 2 ^ 63 ∧ r.2 = #[.addr (.val ⟨UInt64.ofNat (2 * k + 1)⟩)] ∧
        ∃ U G, CHeap U r.1 G [2 * k + 1] ∧ CClosed G [2 * k + 1]) := by
  letI := liveM
  letI := liveF
  letI : Free.NumRt := .ofModel ovfE
  rw [← Free.knotRC_live (show Free.NumM.old = true from rfl)]
  refine (Free.rcMain_num_run hT8 hT hT16 hT64 hTp fi fuel h hcomp (fun h => absurd rfl h)
    (fun h => nomatch h) (rtCnt_ovfE _) hroot har hrun hcost hinv hgl hb n).mono ?_
  rintro r ⟨p, hp, hr, -, hn, U, G, hch, hcl, hbig⟩
  rcases hn with ⟨hk, hpk⟩ | ⟨hk, -⟩
  · have hpk : p = 2 * k + 1 := hpk
    subst hpk
    exact ⟨hk, hr, U, G, .ofFree hch, hcl⟩
  · obtain ⟨e, -, -, c, -, hc⟩ := hbig hk
    exact hc.elim

/-- **Every object that the run allocates is freed.** Under the premises of `rcMain_num`: a
    successful run returns the number `k`, and every heap object (`frame = none`) with an index
    from the size of the start memory on is dead in the final memory. As in `rcMain_num`, a run may
    fail (allocation fails, the call depth `n` or the fuel is exhausted, or a number of `2^63` or
    more is needed); nothing is stated about the memory of a failed run. -/
theorem rcMain_num_freed [OvfRt] {sg8 sg : IntegerType.Signedness} {T : MTy → Veir.TypeAttr}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi fuel : Nat)
    {ds : List (Decl .impure)} {Cs Bs : List Name} (h : rcFragB ds Cs Bs = true)
    (hcomp : compB ds = true) {root : Name} (hroot : root ∈ ds.map (·.name)) (har : arC ds root = 0)
    {n₀ k : Nat} (hrun : callDecl (progC ds) n₀ root [] = .ok (.num k))
    (hcost : costF (progC ds) root [] < 2 ^ 32) {m : MemoryState} (hinv : HeapInv m)
    (hgl : GlobalsOK m) (n : Nat) :
    OkOrFail (knotRC T fi (fueled fuel (tableC ds Cs Bs)) n (sym (mangle (nameStr root))) #[] m)
      (fun r => RunNum k r ∧ ∀ (i : Nat) (o : MemoryObject), r.1.objects[i]? = some o →
        m.objects.size ≤ i → o.frame = none → o.live = false) :=
  Free.live_num_freed hT8 hT hT16 hT64 hTp fi fuel h hcomp hroot har hrun hcost hinv hgl n

/-- **The same for programs with erased arguments** (the premises of `rcMainE_num`): the check and
    the emitter are on `ds.map (subD e)`. -/
theorem rcMainE_num_freed [OvfRt] {e : FVarId} {sg8 sg : IntegerType.Signedness} {T : MTy → Veir.TypeAttr}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi fuel : Nat)
    {ds : List (Decl .impure)} {Cs Bs : List Name} (hok : ds.all (okD e) = true)
    (h : rcFragB (ds.map (subD e)) Cs Bs = true) (hcomp : compB (ds.map (subD e)) = true)
    {root : Name} (hroot : root ∈ (ds.map (subD e)).map (·.name))
    (har : arC (ds.map (subD e)) root = 0)
    {n₀ k : Nat} (hrun : callDecl (progC ds) n₀ root [] = .ok (.num k))
    (hcost : costF (progC (ds.map (subD e))) root [] < 2 ^ 32) {m : MemoryState} (hinv : HeapInv m)
    (hgl : GlobalsOK m) (n : Nat) :
    OkOrFail (knotRC T fi (fueled fuel (tableC (ds.map (subD e)) Cs Bs)) n
        (sym (mangle (nameStr root))) #[] m)
      (fun r => RunNum k r ∧ ∀ (i : Nat) (o : MemoryObject), r.1.objects[i]? = some o →
        m.objects.size ≤ i → o.frame = none → o.live = false) :=
  Free.liveE_num_freed hT8 hT hT16 hT64 hTp fi fuel hok h hcomp hroot har hrun hcost hinv hgl n

end PureVeir.Proof.RcMain.Live
