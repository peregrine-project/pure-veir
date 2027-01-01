import PureVeirTest.Gate.Lib
import PureVeir.Proof.Gate.EndSrc

/-!
# The class of source programs on programs of Lean's compiler

`src_class f ..`: the declarations of `f` that Lean's compiler makes, with those of the library, are in `classT`, before all passes.
With the run in `lib_class` (file `Lib`) these are all premises on the program of `source_start_text`. A part that refuses is printed.
-/

open Lean Meta Elab Command Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain
open PureVeir.Proof.RcRlink PureVeirTest.RcMain PureVeir.Proof.ArrFront PureVeir.Compiler.Uniq PureVeirTest.ArrFront
open PureVeirTest.StrFront PureVeirTest.RcNumR.ModRuns PureVeir.Proof.StrFront

namespace PureVeirTest.Gate

/-- The declarations and the conditions that refuse. -/
def whyT (root : Name) (ds : List (Decl .impure)) : List String :=
  let K := Gate.srcKeep root ds
  let L := litsD (strKeep ds)
  (if strOK ds && uszOK (strDs ds) then [] else ["new names"]) ++
  (K.filter fun d => !Gate.declT K d).map (s!"typing: {·.name}") ++
  (if Gate.symT (Gate.namesT (strKeep ds) L) then [] else ["symbols"]) ++
  (if Gate.sizeT K L < 500000000000 then [] else ["size"]) ++
  (if Gate.classT root ds then [] else ["class"])

elab "src_class " ns:ident* : command => liftTermElabM do
  for n in ns do
    let f ← realizeGlobalConstNoOverload n
    let l := whyT f (← allDecls f)
    unless l.isEmpty do logError m!"{f}: {l}"

src_class ArrFront.forT foldLT foldRT mapLT mapSharedT breakT nestT mapBigT mapRepT wrapT
src_class sumT sortT unionT sieveT closT rowsT bigT popT boundsT rangeT ArrFront.foldT ArrFront.mapT
src_class byteT joinT eqT charsT pushT lenT StrFront.foldT toNatT reprT StrFront.splitT
src_class upperT trimT startsT interT dropT anyT StrFront.mapT replT StrFront.forT interpT showListT
src_class join10 joinSh10 wordsT parseT litsT randRoot
src_class hashNat hashErase hashStr hashNum orderT

/-- The program is not in the class, because of a declaration that is not typed. -/
elab "src_not " ns:ident* : command => liftTermElabM do
  for n in ns do
    let f ← realizeGlobalConstNoOverload n
    let l := whyT f (← allDecls f)
    unless l.contains "class" && l.any (·.startsWith "typing") && !l.contains "symbols" do logError m!"{f}: {l}"

-- `Array.toList` and `getObjTagNat` have no code in the runtime.
src_not splitCT cmpT

end PureVeirTest.Gate
