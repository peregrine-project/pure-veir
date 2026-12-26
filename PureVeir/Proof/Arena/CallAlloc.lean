module

public import PureVeir.Proof.Arena.ReuArena
import all Veir.Interpreter.Memory
import all Lean.Compiler.LCNF.Basic

/-!
# The memory theorems for modules that call `pg_alloc`

The runtime `pg_rt_rcb.c` of the benchmarks keeps its free lists in a static array, so a module that is linked
with it calls `pg_alloc` and has only the inline path of `pg_dec` (`inlFns`). `knotAN_okOrFailD` is
`knotAN_okOrFail` for this table. The theorems `…_arena_freed_call` are the theorems `…_arena_freed_emit` with
`inlFns` in place of `inlFnsA`, without the premise on the inline path of `pg_alloc`.
-/

@[expose] public section

namespace PureVeir.Proof.Arena

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof.Ren PureVeir.Proof.RcMain

variable {T : MTy → TypeAttr}

/-- **The arena's knot over the functions with the inline path of `pg_dec` refines the knot over the functions
    without it**, on memories with `NLA`. -/
theorem knotA_inlD [OvfRt] (fns : List (ByteArray × Nat × MFunc)) (hD : ∀ q ∈ fns, inlOK q.2.2 = true) :
    ∀ n, OracleRef (knotA T fi (inlFns fns) n) (knotA T fi fns n)
  | 0 => fun s a m _ => RefR.refl _
  | n + 1 => by
    intro s a m hm
    by_cases hs : RtSym s
    · show RefR Eq (limF (rcG _ _ T fi _) s a m) (limF (rcG _ _ T fi _) s a m)
      rw [limA_rt _ (tabE T arMul (fun _ g => g) fns (knotA T fi fns n)) hs]
      exact RefR.refl _
    · have hs1 : s ≠ sym "pg_inc" := fun h => hs (.inl h)
      have hs2 : s ≠ sym "pg_dec" := fun h => hs (.inr (.inl h))
      have hs3 : s ≠ sym "pg_free" := fun h => hs (.inr (.inr (.inl h)))
      have hs4 : s ≠ sym "pg_alloc" := fun h => hs (.inr (.inr (.inr h)))
      have e1 : knotA T fi (inlFns fns) (n + 1) s a m =
          tabE T arMul (fun _ g => g) (inlFns fns) (knotA T fi (inlFns fns) n) s a m :=
        knotG_ext (n + 1) hs1 hs2 hs3 hs4 a m
      have e2 : knotA T fi fns (n + 1) s a m = tabE T arMul (fun _ g => g) fns (knotA T fi fns n) s a m :=
        knotG_ext (n + 1) hs1 hs2 hs3 hs4 a m
      rw [e1, e2]
      simp only [tabE, find_inlFns]
      cases hq : fns.find? (fun q => q.1 == s) with
      | none => exact RefR.refl _
      | some q =>
        simp only [Option.map_some]
        have hqm : q ∈ fns := List.mem_of_find?_eq_some hq
        have hrt := knotG_rt (T := T) (al := raAlloc T slowFail) (fr := raFree T) (mu := arMul) (fun _ g => g) fi fns n
        exact RefR.trans_eq (runFuncCFG_refR (knotA_inlD fns hD n) (knotA_nla fns n) q.2.1 _ a hm)
          (inlineDec_refines (hD q hqm) fi hrt.2.1 (knotA_nla fns n) q.2.1 a hm)

/-- A specification of `knotA` holds of the knot with the emitter's `pg_dec` over the functions with the inline
    path of `pg_dec`. -/
theorem knotAN_okOrFailD [OvfRt] {fns : List (ByteArray × Nat × MFunc)} (hD : ∀ q ∈ fns, inlOK q.2.2 = true)
    (hno : NoBig fns) {n : Nat} {s : ByteArray}
    {a : Array RuntimeValue} {m : MemoryState} (hm : NLA m) {Q : MemoryState × Array RuntimeValue → Prop}
    (h : OkOrFail (knotA T fi fns n s a m) Q) : OkOrFail (knotAN T fi (inlFns fns) n s a m) Q := by
  have hno' : NoBig (inlFns fns) := by
    intro q hq
    obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
    exact hno q' hq'
  exact (knotGN_ref (fun _ _ _ h a m => h a m) fi _ hno' n s a m).okOrFail
    ((knotA_inlD fns hD n s a m hm).okOrFail h)

end PureVeir.Proof.Arena

namespace PureVeir.Proof.RcMain.Live.Bor

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler Veir Veir.Data PureVeir.Proof.Ren
open PureVeir.Proof.Arena

/-- **Borrowing with the arena, for modules that call `pg_alloc`**: with the inline path of `pg_dec` and the
    emitter's `pg_dec`. -/
theorem rcMainB_arena_freed_call [OvfRt] {sg8 sg : IntegerType.Signedness} {T : MTy → Veir.TypeAttr}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi fuel : Nat)
    {ds : List (Decl .impure)} {S : RCB.Sig} {projB : Bool} {Cs Bs : List Name}
    (h : rcFragB ds Cs Bs = true) (hown : ownProgB ds S projB Cs Bs = true)
    (hcomp : compBB ds S projB = true) (hinl : inlOKB ds S projB Cs Bs = true)
    (hbig : noBigB ds S projB Cs Bs = true)
    {root : Name} (hck : arCheckB ds S projB Cs Bs root = true)
    (hroot : root ∈ ds.map (·.name)) (har : arC ds root = 0)
    {n₀ k : Nat} (hrun : callDecl (progC ds) n₀ root [] = .ok (.num k))
    (hcost : costF (progC ds) root [] < 2 ^ 32) {lo hi : Nat} {m : MemoryState} (hst : ArStart lo hi m)
    (n : Nat)
    (hm : ∃ fi₁ fuel₁ n₁ r, @knotRC OvfRt.model T fi₁ (fueled fuel₁ (tableB ds S projB Cs Bs)) n₁ (sym (mangle (nameStr root))) #[]
      (modelMem (2 ^ 62) m) = .ok r) :
    OkOrFail (knotAN T fi (inlFns (fueled fuel (tableB ds S projB Cs Bs))) n
        (sym (mangle (nameStr root))) #[] m)
      (RunArena lo hi k) := by
  refine knotAN_okOrFailD (fun q hq => ?_) (noBig_of_fueled hbig fuel) (ArStart.nla hst)
    (rcMainB_arena_freed hT8 hT hT16 hT64 hTp fi fuel h hown hcomp hck hroot har hrun hcost hst n hm)
  · obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
    exact List.all_eq_true.1 hinl q' hq'

/-- **The same for programs with erased arguments** (the premises of `rcMainBE_num_freed_emit`). -/
theorem rcMainBE_arena_freed_call [OvfRt] {e : FVarId} {sg8 sg : IntegerType.Signedness} {T : MTy → Veir.TypeAttr}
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
    {root : Name} (hck : arCheckB (ds.map (subD e)) S projB Cs Bs root = true)
    (hroot : root ∈ (ds.map (subD e)).map (·.name)) (har : arC (ds.map (subD e)) root = 0)
    {n₀ k : Nat} (hrun : callDecl (progC ds) n₀ root [] = .ok (.num k))
    (hcost : costF (progC (ds.map (subD e))) root [] < 2 ^ 32) {lo hi : Nat} {m : MemoryState}
    (hst : ArStart lo hi m) (n : Nat)
    (hm : ∃ fi₁ fuel₁ n₁ r, @knotRC OvfRt.model T fi₁ (fueled fuel₁ (tableB (ds.map (subD e)) S projB Cs Bs)) n₁
      (sym (mangle (nameStr root))) #[] (modelMem (2 ^ 62) m) = .ok r) :
    OkOrFail (knotAN T fi (inlFns (fueled fuel (tableB (ds.map (subD e)) S projB Cs Bs))) n
        (sym (mangle (nameStr root))) #[] m)
      (RunArena lo hi k) :=
  rcMainB_arena_freed_call hT8 hT hT16 hT64 hTp fi fuel h hown hcomp hinl hbig hck hroot har
    (callDecl_subD hok hrun) hcost hst n hm

end PureVeir.Proof.RcMain.Live.Bor

namespace PureVeir.Proof.RcMain.Live.Reu

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler Veir Veir.Data PureVeir.Proof.Ren
open PureVeir.Proof.Arena
open PureVeir.Proof.RcMain.Live.Bor (compSyms RunArena)

/-- **Reset and reuse with the arena, for modules that call `pg_alloc`**: with the inline path of `pg_dec` and
    the emitter's `pg_dec`. -/
theorem rcMainR_arena_freed_call [OvfRt] {sg8 sg : IntegerType.Signedness} {T : MTy → Veir.TypeAttr}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi fuel : Nat)
    {dr : List (Decl .impure)} {ss : List Sk} {F : Name → List Bool} {Yv : Name → List FVarId}
    {Cs Bs : List Name} (h : rcFragR dr ss F Yv Cs Bs = true) (hcomp : compBR dr ss = true)
    (hinl : inlOKR dr ss Cs Bs = true)
    (hbig : noBigR dr ss Cs Bs = true)
    {root : Name} (hck : arCheckR dr ss Cs Bs root = true)
    (hroot : root ∈ dr.map (·.name)) (har : arR dr ss root = 0)
    {n₀ k : Nat} (hrun : callDecl (progR dr ss) n₀ root [] = .ok (.num k))
    (hcost : costF (progR dr ss) root [] < 2 ^ 32) {lo hi : Nat} {m : MemoryState} (hst : ArStart lo hi m)
    (n : Nat)
    (hm : ∃ fi₁ fuel₁ n₁ r, @knotRC OvfRt.model T fi₁ (fueled (fuel₁ + 4) (tableR dr ss Cs Bs)) n₁ (sym (mangle (nameStr root))) #[]
      (modelMem (2 ^ 62) m) = .ok r) :
    OkOrFail (knotAN T fi (inlFns (fueled (fuel + 4) (tableR dr ss Cs Bs))) n
        (sym (mangle (nameStr root))) #[] m)
      (RunArena lo hi k) := by
  refine knotAN_okOrFailD (fun q hq => ?_) (noBig_of_fueled hbig (fuel + 4))
    (Bor.ArStart.nla hst)
    (rcMainR_arena_freed hT8 hT hT16 hT64 hTp fi fuel h hcomp hck hroot har hrun hcost hst n hm)
  · obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
    exact List.all_eq_true.1 hinl q' hq'

/-- **From the source** (the premises of `rcMainRS_num_freed_emit`). -/
theorem rcMainRS_arena_freed_call [OvfRt] {sg8 sg : IntegerType.Signedness} {T : MTy → Veir.TypeAttr}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi fuel fl : Nat)
    {ds dr : List (Decl .impure)} {ss : List Sk} {F : Name → List Bool} {Yv : Name → List FVarId}
    {Cs Bs : List Name} (hsim : simProgB fl ds dr ss = true)
    (h : rcFragR dr ss F Yv Cs Bs = true) (hcomp : compBR dr ss = true)
    (hinl : inlOKR dr ss Cs Bs = true)
    (hbig : noBigR dr ss Cs Bs = true)
    {root : Name} (hck : arCheckR dr ss Cs Bs root = true)
    (hrs : root ∈ ds.map (·.name)) (hroot : root ∈ dr.map (·.name)) (har : arR dr ss root = 0)
    {n₀ k : Nat} (hsrc : callDecl (progC ds) n₀ root [] = .ok (.num k))
    (hret : ∃ n₁ w, callDecl (progR dr ss) n₁ root [] = .ok w)
    (hcost : costF (progR dr ss) root [] < 2 ^ 32) {lo hi : Nat} {m : MemoryState} (hst : ArStart lo hi m)
    (n : Nat)
    (hm : ∃ fi₁ fuel₁ n₁ r, @knotRC OvfRt.model T fi₁ (fueled (fuel₁ + 4) (tableR dr ss Cs Bs)) n₁ (sym (mangle (nameStr root))) #[]
      (modelMem (2 ^ 62) m) = .ok r) :
    OkOrFail (knotAN T fi (inlFns (fueled (fuel + 4) (tableR dr ss Cs Bs))) n
        (sym (mangle (nameStr root))) #[] m)
      (RunArena lo hi k) := by
  obtain ⟨n₁, w, hw⟩ := hret
  exact rcMainR_arena_freed_call hT8 hT hT16 hT64 hTp fi fuel h hcomp hinl hbig hck hroot har
    (callDecl_link (simProgB_sound hsim) hrs hsrc hw) hcost hst n hm

/-- **The same for a source with erased arguments** (the premises of `rcMainRSE_num_freed_emit`). -/
theorem rcMainRSE_arena_freed_call [OvfRt] {e : FVarId} {sg8 sg : IntegerType.Signedness} {T : MTy → Veir.TypeAttr}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi fuel fl : Nat)
    {ds dr : List (Decl .impure)} {ss : List Sk} {F : Name → List Bool} {Yv : Name → List FVarId}
    {Cs Bs : List Name} (hok : ds.all (okD e) = true)
    (hsim : simProgB fl (ds.map (subD e)) dr ss = true)
    (h : rcFragR dr ss F Yv Cs Bs = true) (hcomp : compBR dr ss = true)
    (hinl : inlOKR dr ss Cs Bs = true)
    (hbig : noBigR dr ss Cs Bs = true)
    {root : Name} (hck : arCheckR dr ss Cs Bs root = true)
    (hrs : root ∈ (ds.map (subD e)).map (·.name)) (hroot : root ∈ dr.map (·.name))
    (har : arR dr ss root = 0)
    {n₀ k : Nat} (hsrc : callDecl (progC ds) n₀ root [] = .ok (.num k))
    (hret : ∃ n₁ w, callDecl (progR dr ss) n₁ root [] = .ok w)
    (hcost : costF (progR dr ss) root [] < 2 ^ 32) {lo hi : Nat} {m : MemoryState} (hst : ArStart lo hi m)
    (n : Nat)
    (hm : ∃ fi₁ fuel₁ n₁ r, @knotRC OvfRt.model T fi₁ (fueled (fuel₁ + 4) (tableR dr ss Cs Bs)) n₁ (sym (mangle (nameStr root))) #[]
      (modelMem (2 ^ 62) m) = .ok r) :
    OkOrFail (knotAN T fi (inlFns (fueled (fuel + 4) (tableR dr ss Cs Bs))) n
        (sym (mangle (nameStr root))) #[] m)
      (RunArena lo hi k) :=
  rcMainRS_arena_freed_call hT8 hT hT16 hT64 hTp fi fuel fl hsim h hcomp hinl hbig hck hrs hroot har
    (callDecl_subD hok hsrc) hret hcost hst n hm

end PureVeir.Proof.RcMain.Live.Reu
