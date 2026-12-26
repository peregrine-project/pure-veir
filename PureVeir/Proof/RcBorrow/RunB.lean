module

public import PureVeir.Proof.RcBorrow.Unerase
public import PureVeir.Proof.RcLive.Run
public import PureVeir.Proof.InlineDec.Knot
public import PureVeir.Compiler.RCBorrowEmit

/-!
# Borrowed parameters: the right number, and every object that the run allocates is freed

`rcMainB_num_freed`: the statement of the leak-freedom `rcMain_num_freed` for the output of the pass with
borrowed parameters `RCB.rcProgB`, for every borrow signature `S` and both values of `projB`; the
additional premises are the computed ownership check `ownProgB` and the emitter's success `compBB`.
`rcMainB_num_freed_inl`: the same for the functions with the inline fast path of `pg_dec`.
`…E…`: the same for programs with erased arguments.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Live.Bor

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler Veir Veir.Data

/-- The run of a checked program with borrowed parameters, with the final counted heap. -/
theorem rcMainB_live [OvfRt] [LiveB] {sg8 sg : IntegerType.Signedness} {T : MTy → Veir.TypeAttr}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi fuel : Nat)
    {ds : List (Decl .impure)} {S : RCB.Sig} {projB : Bool} {Cs Bs : List Name}
    (h : rcFragB ds Cs Bs = true) (hown : ownProgB ds S projB Cs Bs = true)
    (hcomp : compBB ds S projB = true) {root : Name} (hroot : root ∈ ds.map (·.name))
    (har : arC ds root = 0)
    {n₀ k : Nat} (hrun : callDecl (progC ds) n₀ root [] = .ok (.num k))
    (hcost : costF (progC ds) root [] < 2 ^ 32) {m : MemoryState} (hinv : HeapInv m)
    (hgl : GlobalsOK m) (hb : LiveB.on → m.objects.size ≤ LiveB.b) (n : Nat) :
    OkOrFail (knotRC T fi (fueled fuel (tableB ds S projB Cs Bs)) n (sym (mangle (nameStr root))) #[] m)
      (fun r => k < 2 ^ 63 ∧ r.2 = #[.addr (.val ⟨UInt64.ofNat (2 * k + 1)⟩)] ∧
        ∃ U G, CHeap U r.1 G [2 * k + 1] ∧ CClosed G [2 * k + 1]) := by
  have hno := noRC_progC h
  obtain ⟨n₁, hrun1⟩ := callDecl_rcProgB_of_src (S := S) (projB := projB) hno hrun
  -- the root has no parameter
  have hfl : (flagsB (progC ds) S root).length = 0 := by
    unfold flagsB RCB.paramFlagsB
    cases hd : (progC ds).decl? root with
    | none => rfl
    | some d =>
      have : d.params.size = 0 := by simpa [arC, IProg.arity?, hd] using har
      simp [this]
  have hS := callSpecCB_of_check hT8 hT hT16 hT64 hTp fi fuel h hown hcomp n root hroot
  have hfl' : flagsB (progC ds) S root = [] := List.eq_nil_of_length_eq_zero hfl
  rw [hfl'] at hS
  have hs := hS.spec [] [] [] [] [] 0 m m [] (CountView.refl _ m).toD hinv hgl rfl rfl
    (fun j h1 _ => absurd h1 (Nat.not_lt_zero j)) (fun _ h => by cases h) (fun _ h => by cases h)
    (cHeap_init m hb) cClosed_init
    (by rw [costF_rcProgB hno hrun]; simpa [total, selT] using hcost) ⟨⟨n₁, _, hrun1⟩, by simp⟩
  refine OkOrFail.mono hs ?_
  rintro r ⟨w, ⟨n', hw⟩, -, p, hr, hp, U, m₀', D', G, -, -, -, hrel, hch, hcl, -⟩
  obtain rfl := callDecl_det hrun1 hw
  have hno' : NatObj NatRep.none m₀' p k := by simpa [RObj, rtC] using hrel
  rcases hno' with ⟨hk, rfl⟩ | ⟨-, hf⟩
  · exact ⟨hk, hr, U, G, hch, hcl⟩
  · exact hf.elim

/-- **With borrowed parameters the run returns the right number and frees every object that it
    allocates.** `S` is any borrow signature (`RCB.inferBorrow` in the emitter), `projB` either value.
    The premises are those of `rcMain_num_freed` for the source program, the ownership check
    `ownProgB` of the pass's output, and `compBB` in place of `compB`. A successful run returns the
    number `k`, and every heap object (`frame = none`) with an index from the size of the start
    memory on is dead in the final memory. As there, a run may fail (allocation fails, the call
    depth `n` or the fuel is exhausted, or a number of `2^63` or more is needed), and nothing is
    stated about the memory of a failed run. -/
theorem rcMainB_num_freed [OvfRt] {sg8 sg : IntegerType.Signedness} {T : MTy → Veir.TypeAttr}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi fuel : Nat)
    {ds : List (Decl .impure)} {S : RCB.Sig} {projB : Bool} {Cs Bs : List Name}
    (h : rcFragB ds Cs Bs = true) (hown : ownProgB ds S projB Cs Bs = true)
    (hcomp : compBB ds S projB = true) {root : Name} (hroot : root ∈ ds.map (·.name))
    (har : arC ds root = 0)
    {n₀ k : Nat} (hrun : callDecl (progC ds) n₀ root [] = .ok (.num k))
    (hcost : costF (progC ds) root [] < 2 ^ 32) {m : MemoryState} (hinv : HeapInv m)
    (hgl : GlobalsOK m) (n : Nat) :
    OkOrFail (knotRC T fi (fueled fuel (tableB ds S projB Cs Bs)) n (sym (mangle (nameStr root))) #[] m)
      (fun r => RunNum k r ∧ ∀ (i : Nat) (o : MemoryObject), r.1.objects[i]? = some o →
        m.objects.size ≤ i → o.frame = none → o.live = false) := by
  letI : LiveB := ⟨True, m.objects.size⟩
  refine OkOrFail.mono (rcMainB_live hT8 hT hT16 hT64 hTp fi fuel h hown hcomp hroot har hrun hcost
    hinv hgl (fun _ => Nat.le_refl _) n) ?_
  rintro r ⟨hk, hr, U, G, hch, hcl⟩
  exact ⟨⟨hk, hr, U, G, hch.toCHeap, hcl⟩, rcMain_freed hch.toCHeap (hch.live trivial).toCLive⟩

/-- Every function of the table passes the check of the inline fast path of `pg_dec`. -/
def inlOKB (ds : List (Decl .impure)) (S : RCB.Sig) (projB : Bool) (Cs Bs : List Name) : Bool :=
  (tableB ds S projB Cs Bs).all fun q => inlOK q.2

/-- **The same with the inline fast path of `pg_dec`**, on start memories without a live
    frame object (`NLA`), when every function of the table passes `inlOK`. -/
theorem rcMainB_num_freed_inl [OvfRt] {sg8 sg : IntegerType.Signedness} {T : MTy → Veir.TypeAttr}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi fuel : Nat)
    {ds : List (Decl .impure)} {S : RCB.Sig} {projB : Bool} {Cs Bs : List Name}
    (h : rcFragB ds Cs Bs = true) (hown : ownProgB ds S projB Cs Bs = true)
    (hcomp : compBB ds S projB = true) (hinl : inlOKB ds S projB Cs Bs = true)
    {root : Name} (hroot : root ∈ ds.map (·.name)) (har : arC ds root = 0)
    {n₀ k : Nat} (hrun : callDecl (progC ds) n₀ root [] = .ok (.num k))
    (hcost : costF (progC ds) root [] < 2 ^ 32) {m : MemoryState} (hinv : HeapInv m)
    (hgl : GlobalsOK m) (hnla : NLA m) (n : Nat) :
    OkOrFail (knotRC T fi (inlFns (fueled fuel (tableB ds S projB Cs Bs))) n
        (sym (mangle (nameStr root))) #[] m)
      (fun r => RunNum k r ∧ ∀ (i : Nat) (o : MemoryObject), r.1.objects[i]? = some o →
        m.objects.size ≤ i → o.frame = none → o.live = false) := by
  refine knotRC_inl_okOrFail fi _ (fun q hq => ?_) n hnla
    (rcMainB_num_freed hT8 hT hT16 hT64 hTp fi fuel h hown hcomp hroot har hrun hcost hinv hgl n)
  obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
  exact List.all_eq_true.1 hinl q' hq'

/-- **The same for programs with erased arguments** (the premises of `rcMainE_num_freed`): the
    checks and the emitter are on `ds.map (subD e)`, the evaluation is of `ds`. -/
theorem rcMainBE_num_freed_inl [OvfRt] {e : FVarId} {sg8 sg : IntegerType.Signedness} {T : MTy → Veir.TypeAttr}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi fuel : Nat)
    {ds : List (Decl .impure)} {S : RCB.Sig} {projB : Bool} {Cs Bs : List Name}
    (hok : ds.all (okD e) = true) (h : rcFragB (ds.map (subD e)) Cs Bs = true)
    (hown : ownProgB (ds.map (subD e)) S projB Cs Bs = true)
    (hcomp : compBB (ds.map (subD e)) S projB = true)
    (hinl : inlOKB (ds.map (subD e)) S projB Cs Bs = true)
    {root : Name} (hroot : root ∈ (ds.map (subD e)).map (·.name)) (har : arC (ds.map (subD e)) root = 0)
    {n₀ k : Nat} (hrun : callDecl (progC ds) n₀ root [] = .ok (.num k))
    (hcost : costF (progC (ds.map (subD e))) root [] < 2 ^ 32) {m : MemoryState} (hinv : HeapInv m)
    (hgl : GlobalsOK m) (hnla : NLA m) (n : Nat) :
    OkOrFail (knotRC T fi (inlFns (fueled fuel (tableB (ds.map (subD e)) S projB Cs Bs))) n
        (sym (mangle (nameStr root))) #[] m)
      (fun r => RunNum k r ∧ ∀ (i : Nat) (o : MemoryObject), r.1.objects[i]? = some o →
        m.objects.size ≤ i → o.frame = none → o.live = false) :=
  rcMainB_num_freed_inl hT8 hT hT16 hT64 hTp fi fuel h hown hcomp hinl hroot har
    (callDecl_subD hok hrun) hcost hinv hgl hnla n

end PureVeir.Proof.RcMain.Live.Bor
