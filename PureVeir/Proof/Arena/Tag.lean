module

public import PureVeir.Proof.Arena.CallAlloc
public import PureVeir.Proof.RcTag.Main
import all Veir.Interpreter.Memory
import all PureVeir.Compiler.Mlir

/-!
# The arena theorems with the flag `natTag`

`natTag on` replaces the `Nat` functions of a module by their forms on the tagged words (`RcTag/Fn.lean`).
`knotAN_tag`: every level of the arena's knot over the table with the flag refines the level without it, on
every memory, as `knotRC_tag` for the model. So the end theorems hold with the flag, with the one additional
premise `tagOKT` on the table after the inline paths, a computed check that is true for `on = false`.

* `inlAT`: a table with both inline paths; `inlT` (`RcTag/Main.lean`): with the path of `pg_dec` only.
* `…_emit_tag`: modules with the inline path of `pg_alloc`; `…_call_tag`: modules that call `pg_alloc`.
-/

@[expose] public section

namespace PureVeir.Proof.Arena

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof.Ren PureVeir.Proof.RcMain
open PureVeir.Proof.RcTag

variable {T : MTy → TypeAttr} {al fr mu : AllocFn} {fi : Nat}

/-- A table with the inline paths of `pg_dec` and `pg_alloc`. -/
def inlAT (t : List (ByteArray × MFunc)) : List (ByteArray × MFunc) := t.map fun q => (q.1, inlineAlloc (inlineDec q.2))

theorem inlFnsA_fueled (fuel : Nat) (t : List (ByteArray × MFunc)) :
    inlFnsA (fueled fuel t) = fueled fuel (inlAT t) := by
  simp [inlFnsA, inlAT, fueled]

theorem inlFnsD_fueled (fuel : Nat) (t : List (ByteArray × MFunc)) :
    inlFns (fueled fuel t) = fueled fuel (inlT t) := by
  simp [inlFns, inlT, fueled]

theorem chainGN_oref {E' E : CallOracle} (hE : ORef E' E) :
    ∀ k, ORef (chainF (rcGN al fr T fi E') k) (chainF (rcGN al fr T fi E) k)
  | 0 => fun _ _ _ => RefR.refl _
  | k + 1 => fun s a m => by
    have ih := chainGN_oref hE k
    show RefR Eq (rcGN al fr T fi E' (chainF (rcGN al fr T fi E') k) s a m)
      (rcGN al fr T fi E (chainF (rcGN al fr T fi E) k) s a m)
    unfold rcGN rcG
    split
    · exact runFuncCFG_oref ih _ _ a m
    split
    · exact runFuncCFG_oref ih _ _ a m
    split
    · exact RefR.refl _
    split
    · exact RefR.refl _
    · exact hE s a m

/-- The limit refines the limit when its outer oracle does. -/
theorem limGN_oref {E' E : CallOracle} (hE : ORef E' E) :
    ORef (limF (rcGN al fr T fi E')) (limF (rcGN al fr T fi E)) := by
  intro s a m
  by_cases hex : ∃ n, chainF (rcGN al fr T fi E') n s a m ≠ .fail none
  · obtain ⟨n, hn⟩ := hex
    rw [limF_eq rcGN_mono hn]
    have h := chainGN_oref (T := T) (fi := fi) (al := al) (fr := fr) hE n s a m
    by_cases hr : chainF (rcGN al fr T fi E) n s a m = .fail none
    · rw [hr] at h
      cases hx : chainF (rcGN al fr T fi E') n s a m with
      | fail e => exact trivial
      | ok r => rw [hx] at h; exact h.elim
      | ub e => rw [hx] at h; exact h.elim
    · rw [limF_eq rcGN_mono hr]; exact h
  · unfold limF; rw [dif_neg hex]; exact trivial

/-- **Every level of the arena's knot with the flag refines the level without it.** -/
theorem knotAN_tag [OvfRt] (fi : Nat) {on : Bool} {fns : List (ByteArray × Nat × MFunc)}
    (h : on = true → ∀ q ∈ fns, PureVeir.Proof.RcTag.tagOK q.2.2 = true) :
    ∀ n, ORef (knotAN T fi (tagFns on fns) n) (knotAN T fi fns n)
  | 0 => fun _ _ _ => RefR.refl _
  | n + 1 => by
    refine limGN_oref fun s a m => ?_
    have hf : (tagFns on fns).find? (fun q => q.1 == s) =
        (fns.find? fun q => q.1 == s).map fun q => (q.1, q.2.1, PureVeir.Proof.RcTag.tagFn on q.2.2) := by
      unfold tagFns; rw [List.find?_map]; rfl
    unfold tabE
    rw [hf]
    cases hq : fns.find? fun q => q.1 == s with
    | none => exact RefR.refl _
    | some q =>
      exact refR_trans (tagFn_ref T _ (fun ho => h ho q (List.mem_of_find?_eq_some hq)) _ a m)
        (runFuncCFG_oref (knotAN_tag fi h n) _ _ a m)

/-- **Every `OkOrFail` theorem on the arena's knot holds with the flag.** -/
theorem knotAN_tag_okOrFail [OvfRt] {fuel n : Nat} {on : Bool} {t : List (ByteArray × MFunc)}
    (h : tagOKT on t = true) {s : ByteArray} {a : Array RuntimeValue} {m : MemoryState}
    {Q : MemoryState × Array RuntimeValue → Prop} (hk : OkOrFail (knotAN T fi (fueled fuel t) n s a m) Q) :
    OkOrFail (knotAN T fi (fueled fuel (tagT on t)) n s a m) Q := by
  rw [← tagFns_fueled]
  exact (knotAN_tag fi (tagOKT_sound h fuel) n s a m).okOrFail hk

end PureVeir.Proof.Arena

namespace PureVeir.Proof.RcMain.Live.Bor

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler Veir Veir.Data PureVeir.Proof.Ren
open PureVeir.Proof.Arena PureVeir.Proof.RcTag

section
variable [OvfRt] (on : Bool) {e : FVarId} {sg8 sg : IntegerType.Signedness} {T : MTy → Veir.TypeAttr}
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
      (sym (mangle (nameStr root))) #[] (modelMem (2 ^ 62) m) = .ok r)
include hT8 hT hT16 hT64 hTp hok h hown hcomp hinl hbig hck hroot har hrun hcost hst hm

/-- **Borrowing with the arena and the flag `natTag`**, with both inline paths. -/
theorem rcMainBE_arena_freed_emit_tag (halc : allocOKB (ds.map (subD e)) S projB Cs Bs = true)
    (htag : tagOKT on (inlAT (tableB (ds.map (subD e)) S projB Cs Bs)) = true) :
    OkOrFail (knotAN T fi (fueled fuel (tagT on (inlAT (tableB (ds.map (subD e)) S projB Cs Bs)))) n
        (sym (mangle (nameStr root))) #[] m)
      (RunArena lo hi k) := by
  have := rcMainBE_arena_freed_emit hT8 hT hT16 hT64 hTp fi fuel hok h hown hcomp hinl halc hbig hck hroot
    har hrun hcost hst n hm
  rw [inlFnsA_fueled] at this
  exact knotAN_tag_okOrFail htag this

/-- **Borrowing with the arena and the flag `natTag`**, for modules that call `pg_alloc`. -/
theorem rcMainBE_arena_freed_call_tag
    (htag : tagOKT on (inlT (tableB (ds.map (subD e)) S projB Cs Bs)) = true) :
    OkOrFail (knotAN T fi (fueled fuel (tagT on (inlT (tableB (ds.map (subD e)) S projB Cs Bs)))) n
        (sym (mangle (nameStr root))) #[] m)
      (RunArena lo hi k) := by
  have := rcMainBE_arena_freed_call hT8 hT hT16 hT64 hTp fi fuel hok h hown hcomp hinl hbig hck hroot
    har hrun hcost hst n hm
  rw [inlFnsD_fueled] at this
  exact knotAN_tag_okOrFail htag this
end

end PureVeir.Proof.RcMain.Live.Bor

namespace PureVeir.Proof.RcMain.Live.Reu

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler Veir Veir.Data PureVeir.Proof.Ren
open PureVeir.Proof.Arena PureVeir.Proof.RcTag
open PureVeir.Proof.RcMain.Live.Bor (compSyms RunArena)

section
variable [OvfRt] (on : Bool) {e : FVarId} {sg8 sg : IntegerType.Signedness} {T : MTy → Veir.TypeAttr}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi fuel fl : Nat)
    {ds dr : List (Decl .impure)} {ss : List Sk} {F : Name → List Bool} {Yv : Name → List FVarId}
    {Cs Bs : List Name} (hok : ds.all (okD e) = true)
    (hsim : simProgB fl (ds.map (subD e)) dr ss = true)
    (h : rcFragR dr ss F Yv Cs Bs = true) (hcomp : compBR dr ss = true)
    (hinl : inlOKR dr ss Cs Bs = true) (hbig : noBigR dr ss Cs Bs = true)
    {root : Name} (hck : arCheckR dr ss Cs Bs root = true)
    (hrs : root ∈ (ds.map (subD e)).map (·.name)) (hroot : root ∈ dr.map (·.name))
    (har : arR dr ss root = 0)
    {n₀ k : Nat} (hsrc : callDecl (progC ds) n₀ root [] = .ok (.num k))
    (hret : ∃ n₁ w, callDecl (progR dr ss) n₁ root [] = .ok w)
    (hcost : costF (progR dr ss) root [] < 2 ^ 32) {lo hi : Nat} {m : MemoryState} (hst : ArStart lo hi m)
    (n : Nat)
    (hm : ∃ fi₁ fuel₁ n₁ r, @knotRC OvfRt.model T fi₁ (fueled (fuel₁ + 4) (tableR dr ss Cs Bs)) n₁
      (sym (mangle (nameStr root))) #[] (modelMem (2 ^ 62) m) = .ok r)
include hT8 hT hT16 hT64 hTp hok hsim h hcomp hinl hbig hck hrs hroot har hsrc hret hcost hst hm

/-- **Reset and reuse with the arena and the flag `natTag`**, with both inline paths. -/
theorem rcMainRSE_arena_freed_emit_tag (halc : allocOKR dr ss Cs Bs = true)
    (htag : tagOKT on (inlAT (tableR dr ss Cs Bs)) = true) :
    OkOrFail (knotAN T fi (fueled (fuel + 4) (tagT on (inlAT (tableR dr ss Cs Bs)))) n
        (sym (mangle (nameStr root))) #[] m)
      (RunArena lo hi k) := by
  have := rcMainRSE_arena_freed_emit hT8 hT hT16 hT64 hTp fi fuel fl hok hsim h hcomp hinl halc hbig hck hrs
    hroot har hsrc hret hcost hst n hm
  rw [inlFnsA_fueled] at this
  exact knotAN_tag_okOrFail htag this

/-- **Reset and reuse with the arena and the flag `natTag`**, for modules that call `pg_alloc`. -/
theorem rcMainRSE_arena_freed_call_tag (htag : tagOKT on (inlT (tableR dr ss Cs Bs)) = true) :
    OkOrFail (knotAN T fi (fueled (fuel + 4) (tagT on (inlT (tableR dr ss Cs Bs)))) n
        (sym (mangle (nameStr root))) #[] m)
      (RunArena lo hi k) := by
  have := rcMainRSE_arena_freed_call hT8 hT hT16 hT64 hTp fi fuel fl hok hsim h hcomp hinl hbig hck hrs
    hroot har hsrc hret hcost hst n hm
  rw [inlFnsD_fueled] at this
  exact knotAN_tag_okOrFail htag this
end

end PureVeir.Proof.RcMain.Live.Reu
