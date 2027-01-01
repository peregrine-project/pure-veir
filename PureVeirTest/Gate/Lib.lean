import PureVeirTest.Gate.Opq
import PureVeirTest.StrFront.Texts
import PureVeirTest.StrFront.LibStr
import PureVeirTest.StrFront.HashProgs
import PureVeir.Proof.Gate.EndStr
import PureVeirTest.ArrFront.LibLoops

/-!
# The class on programs of Lean's compiler

`lib_class f ..`: the declarations of `f` that Lean's compiler makes, with those of the library, after the passes for strings and
for `USize`, and after `apP`, are in the class `classA`, with the conditions `tagsS`, `jarS`, `natS` and `namesO`; the names that the
passes add are new; and the run of the source over opaque arrays gives the number that Lean gives. So all premises on the
program of `class_str_start_text` hold. A part that refuses is printed.
-/

open Lean Meta Elab Command Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain
open PureVeir.Proof.RcRlink PureVeirTest.RcMain PureVeir.Proof.ArrFront PureVeir.Compiler.Uniq PureVeirTest.ArrFront
open PureVeirTest.StrFront PureVeirTest.RcNumR.ModRuns PureVeir.Proof.StrFront

namespace PureVeirTest.Gate

/-- What refuses. -/
def whyC (root : Name) (ds : List (Decl .impure)) : List String :=
  let R := reachD root ds
  let Ks := keep R ds
  let Es := PureVeir.Proof.RcMain.ArrF.arrMem
  let Bs := (bsOf R ds).filter fun f => !(Es.any fun e => e.name == f)
  let Cs := Gate.cloN Ks
  (if (ds.map (·.name)).eraseDups.length = ds.length then [] else ["names twice"]) ++
  (Bs.filter fun f => !(natPrimsC.contains f)).map (s!"no builtin: {·}") ++
  (Ks.filter fun d => !Gate.tyD (Gate.tP Es ds) natPrimsC d).map (s!"typing: {·.name}") ++
  (Ks.filter fun d => !Gate.lblD d).map (s!"labels: {·.name}") ++
  (Cs.filter fun g => !(Ks.map (·.name)).contains g).map (s!"closure of a builtin: {·}") ++
  (if Gate.classA root ds then [] else ["class"]) ++ (if Gate.tagsS root ds then [] else ["tags"]) ++
  (if Gate.jarS root ds then [] else ["jumps"]) ++ (if namesO ds then [] else ["names"]) ++
  (if Gate.natS true root ds then [] else ["builtins on Nat"])

/-- The premises on the source of `class_str_start_text`, and the run over opaque arrays, which gives the number `k`. -/
def whyS (root : Name) (ds : List (Decl .impure)) (k : Nat) : List String :=
  (if strOK ds && uszOK (strDs ds) && (srcPrimsS root).isNone then [] else ["new names"]) ++
  (if srcIs (progStrO ds) root k then [] else ["run"])

elab "lib_class " ns:ident* : command => liftTermElabM do
  for n in ns do
    let f ← realizeGlobalConstNoOverload n
    let ds ← allDecls f
    let l := whyC f (apP (uszDs (strDs ds))) ++ whyS f ds (← natOf f)
    unless l.isEmpty do logError m!"{f}: {l}"

lib_class ArrFront.forT foldLT foldRT mapLT mapSharedT breakT nestT mapBigT mapRepT wrapT
lib_class sumT sortT unionT sieveT closT rowsT bigT popT boundsT rangeT ArrFront.foldT ArrFront.mapT
lib_class byteT joinT eqT charsT pushT lenT StrFront.foldT toNatT reprT StrFront.splitT
lib_class upperT trimT startsT interT dropT anyT StrFront.mapT replT StrFront.forT interpT showListT
lib_class join10 joinSh10 wordsT parseT litsT randRoot
lib_class hashNat hashErase hashStr hashNum orderT

/-- The program is not in the class; `s` is the first reason. The declarations that call the function are then not typed. -/
elab "lib_not " n:ident s:str : command => liftTermElabM do
  let f ← realizeGlobalConstNoOverload n
  let l := whyC f (apP (uszDs (strDs (← allDecls f))))
  unless l.head? == some s.getString && l.contains "class" do logError m!"{f}: {l}"

-- `Array.toList` and `getObjTagNat` have no code in the runtime.
lib_not splitCT "no builtin: Array.toList"
lib_not cmpT "no builtin: getObjTagNat"

end PureVeirTest.Gate
