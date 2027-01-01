import PureVeirTest.MainNonVacuity
import PureVeir.Proof.ReuseInv.ResetTEq
import PureVeir.Proof.ReuseInv.HeaderD

/-!
# The routes with the reset to a token and with the releasing reuse

`compileProgRCBR … (chk := true)` on the whole-program `dsRec` (`More.add` has a `cases` on `LN.s` followed by
the constructor `LN.s`): `rrProg` inserts the reset to a token and the checked reuse, the module
contains `_rcb_resett.1` and `_rcb_reuse.1.1`, and these are `inlineDec` of the literals that
`resetTLit_callSpecV` and `reuseLitC_callSpecV` are about. The λpure value of the program with
reset/reuse is that of the program without it up to the constructor information of the reused
objects (`RCB.reuseCI`). After the RC pass the two declarations still return the token and the
constructor of the fields. Every register name of the two literals is defined once.

With `rrd` (the reuse that releases the old fields) the module contains `_rcb_reuse.1.1`, equal to
`inlineDec (reuseLitDH 1 1)` (the reuse that compares the number of fields in the header), and no reset; the λpure value is again that of the program without
reset/reuse up to the constructor information.
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof
open PureVeirTest.MainNonVacuity

namespace PureVeirTest.ResetTokenRoute

/-- The route with `chk` on `dsRec`. -/
def chkC : Except CompileError Compiled :=
  compileProgRCBR (IProg.ofDecls dsRec) [rootRec] true false false (chk := true)

/-- The function of the compiled module named `s`. -/
def fnOf (s : String) : Option MFunc :=
  match chkC with
  | .ok C => C.module.funcs.find? fun (f : MFunc) => f.name == s
  | .error _ => none

#guard (RCB.rrProg (IProg.ofDecls dsRec) [rootRec] true).2 == [(1, none), (1, some 1)]
#guard (fnOf (mangle (nameStr (RCB.resetTName 1)))).map (· == inlineDec (resetTLit 1)) == some true
#guard (fnOf (mangle (nameStr (RCB.reuseName 1 1)))).map (· == inlineDec (reuseLitC 1 1)) == some true

/-- Constructor values with the constructor information forgotten. -/
partial def shapeOf : IVal → String
  | .ctor i os _ => s!"({i.cidx} {os.map shapeOf})"
  | .num n => s!"{n}"
  | _ => "_"

#guard (match evalDecl (RCB.rrProg (IProg.ofDecls dsRec) [rootRec] true).1 100 rootRec,
    evalDecl (IProg.ofDecls dsRec) 100 rootRec with
  | .ok v, .ok w => shapeOf v == shapeOf w
  | _, _ => false)

/-- The λpure program after the RC pass of the route with `chk` (as in `compileProgRCBR`). -/
def postRC : IProg :=
  let P1 := (RCB.rrProg (IProg.ofDecls dsRec) [rootRec] true).1
  let keep : List Name := [RCB.resetTName 1, RCB.reuseName 1 1]
  RCB.rcProgB P1 (RCB.inferBorrow P1 ([rootRec] ++ keep) true) true true

/-- `true` when the call returns a constructor with the given tag and fields. -/
def isCtor (r : PureVeir.Res IVal) (t : Nat) (vs : List IVal) : Bool :=
  match r with
  | .ok (.ctor i os []) => i.cidx == t && shapeOf (.ctor i os []) == shapeOf (.ctor i vs [])
  | _ => false

-- After the RC pass the declarations still return the token and the constructor of the fields
-- (the hypotheses `hdecl` of `RCFragLV.resetG` and `RCFragLV.reuseG`, at one argument each).
#guard isCtor (callDecl postRC 10 (RCB.resetTName 1) [tokVal 1, .erased]) 0 [.erased]
#guard isCtor (callDecl postRC 10 (RCB.reuseName 1 1) [tokVal 1, .num 7]) 1 [.num 7]
#guard ((postRC.decl? (RCB.resetTName 1)).map fun d =>
  match d.params.toList.mapM (fun p => rtyOf p.type) with
  | .ok ps => ps.length == 2 && ps.all (· matches .obj)
  | .error _ => false) == some true

/-- The names that the operations and block arguments of a function define. -/
def defsOf (f : MFunc) : List String :=
  let defOf : MOp → Option String
    | .const r .. | .binop r .. | .icmp r .. | .cast r .. | .gep r .. | .gepDyn r .. | .load r ..
    | .call r .. | .callInd r .. | .addressof r .. | .alloca r .. => some r
    | _ => none
  (f.blocks.flatMap fun b => b.args.map (·.1)) ++ f.blocks.flatMap fun b => b.ops.toList.filterMap defOf

-- Every name is defined once (the emitted MLIR is in SSA form), before and after `inlineDec`.
#guard (List.range 9).all fun n => (defsOf (resetTLit n)).Nodup && (defsOf (inlineDec (resetTLit n))).Nodup
#guard (List.range 4).all fun t => (List.range 9).all fun n =>
  (defsOf (reuseLitC t n)).Nodup && (defsOf (inlineDec (reuseLitC t n))).Nodup

/-- The route with `rrd` on `dsRec`. -/
def rrdC : Except CompileError Compiled :=
  compileProgRCBR (IProg.ofDecls dsRec) [rootRec] true false false (rrd := true)

/-- The function of the module of the route with `rrd` named `s`. -/
def fnOfD (s : String) : Option MFunc :=
  match rrdC with
  | .ok C => C.module.funcs.find? fun (f : MFunc) => f.name == s
  | .error _ => none

#guard (RCB.rrProg (IProg.ofDecls dsRec) [rootRec] false true).2 == [(1, some 1)]
#guard (fnOfD (mangle (nameStr (RCB.reuseName 1 1)))).map (· == inlineDec (reuseLitDH 1 1)) == some true
#guard (fnOfD (mangle (nameStr (RCB.resetTName 1)))).isNone
#guard (fnOfD (mangle (nameStr (RCB.resetName 1)))).isNone

#guard (match evalDecl (RCB.rrProg (IProg.ofDecls dsRec) [rootRec] false true).1 100 rootRec,
    evalDecl (IProg.ofDecls dsRec) 100 rootRec with
  | .ok v, .ok w => shapeOf v == shapeOf w
  | _, _ => false)

#guard (List.range 4).all fun t => (List.range 9).all fun n =>
  (defsOf (reuseLitDH t n)).Nodup && (defsOf (inlineDec (reuseLitDH t n))).Nodup

end PureVeirTest.ResetTokenRoute
