module

public import PureVeir.Proof.RcReuse.RunR
public import PureVeir.Proof.RcReuse.LinkB

/-!
# Reset and reuse from the source program: the right number, and every object is freed

`rcMainRS_num_freed_emit`: `rcMainR_num_freed_emit` with the evaluation premise on the source: the source
`ds` evaluates to `k`; `simProgB` holds for the source and the counted program `dr`; and the counted
program returns some value (`hret`). `rcMainRSE_num_freed_emit`: the same for a source before the
substitution `subD` of erased arguments.

`hret` cannot be omitted (`PureVeirTest/RcReuse/LinkEx.lean`). The bound `hcost` is on the counted program.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Live.Reu

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler Veir Veir.Data PureVeir.Proof.Ren

/-- **From the source: the run of the emitted functions returns the number of the source and frees every
    object that it allocates.** -/
theorem rcMainRS_num_freed_emit [OvfRt] {sg8 sg : IntegerType.Signedness} {T : MTy → Veir.TypeAttr}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi fuel fl : Nat)
    {ds dr : List (Decl .impure)} {ss : List Sk} {F : Name → List Bool} {Yv : Name → List FVarId}
    {Cs Bs : List Name} (hsim : simProgB fl ds dr ss = true)
    (h : rcFragR dr ss F Yv Cs Bs = true) (hcomp : compBR dr ss = true)
    (hinl : inlOKR dr ss Cs Bs = true) (hbig : noBigR dr ss Cs Bs = true)
    {root : Name} (hrs : root ∈ ds.map (·.name)) (hroot : root ∈ dr.map (·.name))
    (har : arR dr ss root = 0)
    {n₀ k : Nat} (hsrc : callDecl (progC ds) n₀ root [] = .ok (.num k))
    (hret : ∃ n₁ w, callDecl (progR dr ss) n₁ root [] = .ok w)
    (hcost : costF (progR dr ss) root [] < 2 ^ 32) {m : MemoryState} (hinv : HeapInv m)
    (hgl : GlobalsOK m) (hnla : NLA m) (n : Nat) :
    OkOrFail (knotRCN T fi (inlFns (fueled (fuel + 4) (tableR dr ss Cs Bs))) n
        (sym (mangle (nameStr root))) #[] m)
      (fun r => RunNum k r ∧ ∀ (i : Nat) (o : MemoryObject), r.1.objects[i]? = some o →
        m.objects.size ≤ i → o.frame = none → o.live = false) := by
  obtain ⟨n₁, w, hw⟩ := hret
  exact rcMainR_num_freed_emit hT8 hT hT16 hT64 hTp fi fuel h hcomp hinl hbig hroot har
    (callDecl_link (simProgB_sound hsim) hrs hsrc hw) hcost hinv hgl hnla n

/-- **The same for a source with erased arguments** (`subD`). -/
theorem rcMainRSE_num_freed_emit [OvfRt] {e : FVarId} {sg8 sg : IntegerType.Signedness} {T : MTy → Veir.TypeAttr}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi fuel fl : Nat)
    {ds dr : List (Decl .impure)} {ss : List Sk} {F : Name → List Bool} {Yv : Name → List FVarId}
    {Cs Bs : List Name} (hok : ds.all (okD e) = true)
    (hsim : simProgB fl (ds.map (subD e)) dr ss = true)
    (h : rcFragR dr ss F Yv Cs Bs = true) (hcomp : compBR dr ss = true)
    (hinl : inlOKR dr ss Cs Bs = true) (hbig : noBigR dr ss Cs Bs = true)
    {root : Name} (hrs : root ∈ (ds.map (subD e)).map (·.name)) (hroot : root ∈ dr.map (·.name))
    (har : arR dr ss root = 0)
    {n₀ k : Nat} (hsrc : callDecl (progC ds) n₀ root [] = .ok (.num k))
    (hret : ∃ n₁ w, callDecl (progR dr ss) n₁ root [] = .ok w)
    (hcost : costF (progR dr ss) root [] < 2 ^ 32) {m : MemoryState} (hinv : HeapInv m)
    (hgl : GlobalsOK m) (hnla : NLA m) (n : Nat) :
    OkOrFail (knotRCN T fi (inlFns (fueled (fuel + 4) (tableR dr ss Cs Bs))) n
        (sym (mangle (nameStr root))) #[] m)
      (fun r => RunNum k r ∧ ∀ (i : Nat) (o : MemoryObject), r.1.objects[i]? = some o →
        m.objects.size ≤ i → o.frame = none → o.live = false) :=
  rcMainRS_num_freed_emit hT8 hT hT16 hT64 hTp fi fuel fl hsim h hcomp hinl hbig hrs hroot har
    (callDecl_subD hok hsrc) hret hcost hinv hgl hnla n

end PureVeir.Proof.RcMain.Live.Reu
