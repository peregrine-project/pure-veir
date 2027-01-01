module

public import PureVeir.Proof.ArrFront.RunA
public import PureVeir.Proof.RcRlink.EmitR
import all PureVeir.Compiler.RC
import all PureVeir.Compiler.RCBorrow
import all PureVeir.Compiler.RCReuse
import all PureVeir.Compiler.ArrMain
import all Lean.Compiler.LCNF.Basic

/-!
# The emitter for programs with arrays

The passes of `compileProgRCBR` for a program that calls the array functions `arrMem`:

* `progPA`: for the passes an array function is a declaration without code, so its arguments are owned or borrowed as its
  flags say. A builtin on numbers has no declaration, so its arguments are borrowed;
* `inferA`: the borrow inference `RCB.inferBorrow` that starts with the flags of the array functions. A round changes only
  declarations with code, so they stay;
* `cntOfA`: the counted program as data, `RcRlink.cntOf` with these two changes;
* `emitA`: the module: the functions of the table `tableA` after the passes, `pg_inc`, the `pg_dec` with arrays, the
  runtime of the numbers.

No theorem needs a fact about these definitions: the program theorem takes the counted program and the parsed module, and
checks both.
-/

@[expose] public section

namespace PureVeir.Proof.ArrFront

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof.RcMain PureVeir.Proof.RcMain.ArrF
open PureVeir.Proof.RcMain.Free.Reu.ArrS PureVeir.Proof.RcRlink
open PureVeir.Proof.RcMain.Live.Reu (Sk skName)

/-- An array function for the passes: a declaration without code. -/
def arrDecl (e : MemCall) : Decl .impure :=
  { name := e.name, levelParams := [], type := RCB.objTy,
    params := ((List.range e.ps.length).map fun i =>
      ({ fvarId := ⟨.num (e.name ++ `p) i⟩, binderName := `p, type := RCB.objTy, borrow := false } : Param .impure)).toArray,
    safe := true, inlineAttr? := none, value := .extern { entries := [] } }

/-- The program that the passes get. -/
def progPA (ds : List (Decl .impure)) : IProg :=
  { progC ds with decl? := fun f => match (progC ds).decl? f with
      | some d => some d
      | none => (arrMem.find? (·.name == f)).map arrDecl }

/-- **Borrow inference with array functions.** -/
def inferA (P : IProg) (roots : List Name) (projB : Bool) : RCB.Sig :=
  let fs := RCB.reach P roots
  let bodies := fs.filterMap fun f => (RCB.bodyOf P f).map fun p => (f, p)
  let keep := roots ++ bodies.flatMap fun q => RCB.papNames q.2.2
  let S0 : RCB.Sig := bodies.map fun q => (q.1, q.2.1.params.toList.map fun _ => keep.contains q.1)
  let n := (bodies.map fun q => q.2.1.params.size).sum
  RCB.inferBorrow.go P projB (RCB.parts P fs (n + 2) []) fs keep (n + 2) (S0 ++ arrMem.map fun e => (e.name, e.fl))

/-- **The counted program of a program with arrays**, for the declarations that `root` reaches, after `subD e`. -/
def cntOfA (e : FVarId) (root : Name) (ds : List (Decl .impure)) (K : Kd) : Cnt :=
  let Ds := dsOf e (reachD root ds) ds
  let r1 := RCB.rrProg (progPA Ds) [root] false K.rrd
  let P1 := r1.1
  let roots := [root] ++ r1.2.map shNm
  let S := inferA P1 roots K.projB
  let P2 := RCB.rcProgB P1 S true K.projB
  let r3 := if K.mask && !K.rrd then RCB.rmProg P2 (RCB.reach P1 roots) else (P2, [])
  let r3 := (RCB.tailProg r3.1, r3.2)
  let dr := Ds.filterMap fun d => r3.1.decl? d.name
  let used := dr.flatMap refsD
  let sk := skL K.rrd r1.2 r3.2
  let ss := sk.filter fun s => used.contains (skName s)
  { dr, rd := ss.filterMap fun s => r3.1.decl? (skName s), ss, sk
    mok := r3.2.all fun q => q.2 != 0
    no := (used.filter fun f => (r3.1.decl? f).isNone).eraseDups
    fl := (Ds.filterMap fun d => (P1.decl? d.name).map fun _ =>
        (d.name, (RCB.paramFlagsB P1 S d.name).getD [])) ++
      (ss.filterMap fun | .reuseD t n => some (RCB.reuseName t n, List.replicate (n + 1) true) | _ => none) ++
      arrMem.map fun e => (e.name, e.fl)
    ys := Ds.filterMap fun d => (P1.decl? d.name).map fun d1 =>
        (d.name, match d1.value with | .code b => RCB.borVars K.projB S d.name d1 b | _ => []) }

/-- The companions of closures. -/
def csA (root : Name) (ds : List (Decl .impure)) : List Name := csOf (reachD root ds) ds

/-- The builtins on numbers. -/
def bsA (root : Name) (ds : List (Decl .impure)) : List Name :=
  (bsOf (reachD root ds) ds).filter fun f => !(arrMem.any fun e => e.name == f)

/-- The table of the counted program `X`. -/
def tabOfA (root : Name) (ds : List (Decl .impure)) (X : Cnt) : List (ByteArray × MFunc) :=
  tableA X.dr X.ss (csA root ds) (bsA root ds)

/-- **The module**, by the flags for tagged words and for loops. -/
def modA (on lp : Bool) (t : List (ByteArray × MFunc)) : MModule :=
  NumAlloc.linkOwn { funcs := (finA on lp t).map (·.2) ++ [incFnLit, decFnAI,
    { name := "pg_alloc", params := [.i 64], ret := .ptr, blocks := [] }, freeExtern, freeBigExtern] }

/-- **The emitter of a program with arrays.** It refuses a program whose counted program does not pass the checks. -/
def emitA (e : FVarId) (root : Name) (ds : List (Decl .impure)) (K : Kd) (on lp : Bool) : Option MModule :=
  let X := cntOfA e root ds K
  if rcFragA X.dr X.ss X.F X.Yv (csA root ds) (bsA root ds) && outA on lp X.dr X.ss (csA root ds) (bsA root ds) then
    some (modA on lp (tabOfA root ds X)) else none

end PureVeir.Proof.ArrFront
