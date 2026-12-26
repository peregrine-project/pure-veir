module

public import PureVeir.Proof.RcTag.Knot
public import PureVeir.Proof.RcBlink.FrontB
public import PureVeir.Proof.RcReuse.RunS

/-!
# The counted run theorems with the flag `natTag`

The statements of `rcMain_num_freed` (owned), `rcMainBE_num_freed_emit` (borrowing) and
`rcMainRSE_num_freed_emit` (reuse) for the functions that `natTag on` leaves in the module, for both values
of `on`: with `on = false` the table is the one of the present theorem (`tagT_off`). The one additional
premise is the computed check `tagOKT` of the table, which holds by definition for `on = false`.
-/

@[expose] public section

namespace PureVeir.Proof.RcTag

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler Veir Veir.Data
open PureVeir.Proof.Ren PureVeir.Proof.RcMain PureVeir.Proof.RcMain.Live.Bor PureVeir.Proof.RcBlink

/-- The functions of a table after the inline fast path of `pg_dec`. -/
def inlT (t : List (ByteArray × MFunc)) : List (ByteArray × MFunc) := t.map fun q => (q.1, inlineDec q.2)

theorem noBig_inlT {t : List (ByteArray × MFunc)} (h : (t.all fun q => q.1 != sym "pg_free_big") = true)
    (fuel : Nat) : NoBig (fueled fuel (inlT t)) := by
  intro q hq
  obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
  obtain ⟨q'', hq'', rfl⟩ := List.mem_map.1 hq'
  simpa using List.all_eq_true.1 h q'' hq''

/-- **The owned chain with the flag** (`Live.rcMain_num_freed`). -/
theorem rcMain_num_freed_tag [OvfRt] (on : Bool) {sg8 sg : IntegerType.Signedness} {T : MTy → Veir.TypeAttr}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi fuel : Nat)
    {ds : List (Decl .impure)} {Cs Bs : List Name} (h : rcFragB ds Cs Bs = true)
    (hcomp : compB ds = true) (htag : tagOKT on (tableC ds Cs Bs) = true)
    {root : Name} (hroot : root ∈ ds.map (·.name)) (har : arC ds root = 0)
    {n₀ k : Nat} (hrun : callDecl (progC ds) n₀ root [] = .ok (.num k))
    (hcost : costF (progC ds) root [] < 2 ^ 32) {m : MemoryState} (hinv : HeapInv m)
    (hgl : GlobalsOK m) (n : Nat) :
    OkOrFail (knotRC T fi (fueled fuel (tagT on (tableC ds Cs Bs))) n (sym (mangle (nameStr root))) #[] m)
      (fun r => RunNum k r ∧ ∀ (i : Nat) (o : MemoryObject), r.1.objects[i]? = some o →
        m.objects.size ≤ i → o.frame = none → o.live = false) :=
  knotRC_tag_okOrFail htag
    (Live.rcMain_num_freed hT8 hT hT16 hT64 hTp fi fuel h hcomp hroot har hrun hcost hinv hgl n)

/-- **The borrowing chain with the flag**: `rcMainBE_num_freed_emit` with the `Nat` functions on the tagged
    words. -/
theorem rcMainBE_num_freed_emit_tag [OvfRt] (on : Bool) {e : FVarId} {sg8 sg : IntegerType.Signedness}
    {T : MTy → Veir.TypeAttr}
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
    (htag : tagOKT on (inlT (tableB (ds.map (subD e)) S projB Cs Bs)) = true)
    {root : Name} (hroot : root ∈ (ds.map (subD e)).map (·.name)) (har : arC (ds.map (subD e)) root = 0)
    {n₀ k : Nat} (hrun : callDecl (progC ds) n₀ root [] = .ok (.num k))
    (hcost : costF (progC (ds.map (subD e))) root [] < 2 ^ 32) {m : MemoryState} (hinv : HeapInv m)
    (hgl : GlobalsOK m) (hnla : NLA m) (n : Nat) :
    OkOrFail (knotRCN T fi (fueled fuel (tagT on (inlT (tableB (ds.map (subD e)) S projB Cs Bs)))) n
        (sym (mangle (nameStr root))) #[] m)
      (fun r => RunNum k r ∧ ∀ (i : Nat) (o : MemoryObject), r.1.objects[i]? = some o →
        m.objects.size ≤ i → o.frame = none → o.live = false) := by
  refine knotRCN_tag_okOrFail htag (noBig_inlT hbig fuel) ?_
  have := rcMainBE_num_freed_inl hT8 hT hT16 hT64 hTp fi fuel hok h hown hcomp hinl hroot har hrun hcost
    hinv hgl hnla n
  rwa [inlFns_fueled] at this

/-- **The reuse chain with the flag**: `rcMainRSE_num_freed_emit` with the `Nat` functions on the tagged
    words. -/
theorem rcMainRSE_num_freed_emit_tag [OvfRt] (on : Bool) {e : FVarId} {sg8 sg : IntegerType.Signedness}
    {T : MTy → Veir.TypeAttr}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi fuel fl : Nat)
    {ds dr : List (Decl .impure)} {ss : List Live.Reu.Sk} {F : Name → List Bool}
    {Yv : Name → List FVarId} {Cs Bs : List Name} (hok : ds.all (okD e) = true)
    (hsim : Live.Reu.simProgB fl (ds.map (subD e)) dr ss = true)
    (h : Live.Reu.rcFragR dr ss F Yv Cs Bs = true) (hcomp : Live.Reu.compBR dr ss = true)
    (hinl : Live.Reu.inlOKR dr ss Cs Bs = true) (hbig : Live.Reu.noBigR dr ss Cs Bs = true)
    (htag : tagOKT on (inlT (Live.Reu.tableR dr ss Cs Bs)) = true)
    {root : Name} (hrs : root ∈ (ds.map (subD e)).map (·.name)) (hroot : root ∈ dr.map (·.name))
    (har : Live.Reu.arR dr ss root = 0)
    {n₀ k : Nat} (hsrc : callDecl (progC ds) n₀ root [] = .ok (.num k))
    (hret : ∃ n₁ w, callDecl (Live.Reu.progR dr ss) n₁ root [] = .ok w)
    (hcost : costF (Live.Reu.progR dr ss) root [] < 2 ^ 32) {m : MemoryState} (hinv : HeapInv m)
    (hgl : GlobalsOK m) (hnla : NLA m) (n : Nat) :
    OkOrFail (knotRCN T fi (fueled (fuel + 4) (tagT on (inlT (Live.Reu.tableR dr ss Cs Bs)))) n
        (sym (mangle (nameStr root))) #[] m)
      (fun r => RunNum k r ∧ ∀ (i : Nat) (o : MemoryObject), r.1.objects[i]? = some o →
        m.objects.size ≤ i → o.frame = none → o.live = false) := by
  refine knotRCN_tag_okOrFail htag (noBig_inlT hbig (fuel + 4)) ?_
  obtain ⟨n₁, w, hw⟩ := hret
  have := Live.Reu.rcMainR_num_freed_inl hT8 hT hT16 hT64 hTp fi fuel h hcomp hinl hroot har
    (Live.Reu.callDecl_link (Live.Reu.simProgB_sound hsim) hrs (callDecl_subD hok hsrc) hw) hcost hinv hgl
    hnla n
  rwa [inlFns_fueled] at this

end PureVeir.Proof.RcTag
