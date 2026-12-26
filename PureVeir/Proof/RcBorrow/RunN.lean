module

public import PureVeir.Proof.RcBorrow.RunB
public import PureVeir.Proof.RcBorrow.DecN

/-!
# The memory theorem for the functions that `compileProgRCB` emits

`rcMainB_num_freed_emit`, `rcMainBE_num_freed_emit`: `rcMainB_num_freed_inl` and
`rcMainBE_num_freed_inl` over the knot `knotRCN`, which runs the emitter's `pg_dec` (`decFnNLit`).
The functions of this knot are those of the module of `compileProgRCB` (tested on the 30 dumps in
`PureVeirTest/RcBorrow/Premises.lean`). The additional premise `noBigB` is that no function of the
program has the symbol of the external `pg_free_big`, whose calls fail in the model.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Live.Bor

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler Veir Veir.Data PureVeir.Proof.Ren

/-- No function of the table has the symbol `pg_free_big`. -/
def noBigB (ds : List (Decl .impure)) (S : RCB.Sig) (projB : Bool) (Cs Bs : List Name) : Bool :=
  (tableB ds S projB Cs Bs).all fun q => q.1 != sym "pg_free_big"

theorem noBig_of_B {ds : List (Decl .impure)} {S : RCB.Sig} {projB : Bool} {Cs Bs : List Name}
    (h : noBigB ds S projB Cs Bs = true) (fuel : Nat) :
    NoBig (inlFns (fueled fuel (tableB ds S projB Cs Bs))) := by
  intro q hq
  obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
  obtain ⟨q'', hq'', rfl⟩ := List.mem_map.1 hq'
  simpa using List.all_eq_true.1 h q'' hq''

/-- **The run of the emitted program returns the right number and frees every object that it
    allocates**: `rcMainB_num_freed_inl` with the emitter's `pg_dec`. -/
theorem rcMainB_num_freed_emit [OvfRt] {sg8 sg : IntegerType.Signedness} {T : MTy → Veir.TypeAttr}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi fuel : Nat)
    {ds : List (Decl .impure)} {S : RCB.Sig} {projB : Bool} {Cs Bs : List Name}
    (h : rcFragB ds Cs Bs = true) (hown : ownProgB ds S projB Cs Bs = true)
    (hcomp : compBB ds S projB = true) (hinl : inlOKB ds S projB Cs Bs = true)
    (hbig : noBigB ds S projB Cs Bs = true)
    {root : Name} (hroot : root ∈ ds.map (·.name)) (har : arC ds root = 0)
    {n₀ k : Nat} (hrun : callDecl (progC ds) n₀ root [] = .ok (.num k))
    (hcost : costF (progC ds) root [] < 2 ^ 32) {m : MemoryState} (hinv : HeapInv m)
    (hgl : GlobalsOK m) (hnla : NLA m) (n : Nat) :
    OkOrFail (knotRCN T fi (inlFns (fueled fuel (tableB ds S projB Cs Bs))) n
        (sym (mangle (nameStr root))) #[] m)
      (fun r => RunNum k r ∧ ∀ (i : Nat) (o : MemoryObject), r.1.objects[i]? = some o →
        m.objects.size ≤ i → o.frame = none → o.live = false) :=
  knotRCN_okOrFail (noBig_of_B hbig fuel) (rcMainB_num_freed_inl hT8 hT hT16 hT64 hTp fi fuel h hown
    hcomp hinl hroot har hrun hcost hinv hgl hnla n)

/-- **The same for programs with erased arguments**: `rcMainBE_num_freed_inl` with the emitter's
    `pg_dec`. -/
theorem rcMainBE_num_freed_emit [OvfRt] {e : FVarId} {sg8 sg : IntegerType.Signedness} {T : MTy → Veir.TypeAttr}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi fuel : Nat)
    {ds : List (Decl .impure)} {S : RCB.Sig} {projB : Bool} {Cs Bs : List Name}
    (hok : ds.all (okD e) = true) (h : rcFragB (ds.map (subD e)) Cs Bs = true)
    (hown : ownProgB (ds.map (subD e)) S projB Cs Bs = true)
    (hcomp : compBB (ds.map (subD e)) S projB = true)
    (hinl : inlOKB (ds.map (subD e)) S projB Cs Bs = true)
    (hbig : noBigB (ds.map (subD e)) S projB Cs Bs = true)
    {root : Name} (hroot : root ∈ (ds.map (subD e)).map (·.name)) (har : arC (ds.map (subD e)) root = 0)
    {n₀ k : Nat} (hrun : callDecl (progC ds) n₀ root [] = .ok (.num k))
    (hcost : costF (progC (ds.map (subD e))) root [] < 2 ^ 32) {m : MemoryState} (hinv : HeapInv m)
    (hgl : GlobalsOK m) (hnla : NLA m) (n : Nat) :
    OkOrFail (knotRCN T fi (inlFns (fueled fuel (tableB (ds.map (subD e)) S projB Cs Bs))) n
        (sym (mangle (nameStr root))) #[] m)
      (fun r => RunNum k r ∧ ∀ (i : Nat) (o : MemoryObject), r.1.objects[i]? = some o →
        m.objects.size ≤ i → o.frame = none → o.live = false) :=
  knotRCN_okOrFail (noBig_of_B hbig fuel) (rcMainBE_num_freed_inl hT8 hT hT16 hT64 hTp fi fuel hok h
    hown hcomp hinl hroot har hrun hcost hinv hgl hnla n)

end PureVeir.Proof.RcMain.Live.Bor
