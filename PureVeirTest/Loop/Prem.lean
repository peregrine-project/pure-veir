import PureVeirTest.RcNumAlloc.ChecksR
import PureVeirTest.RcNumRt.Link
import PureVeir.Proof.Loop.Front
import PureVeir.Proof.Loop.Cnt

/-!
# The premises of the program theorems with loops, evaluated

`premB`, `premS`, `premC`: the computed premises of `rcFrontB_num_loop_start`, `rcFrontS_num_loop_start` and
`rcCnt_module_loop`, by name. `okB`, `okS`, `okC`: they hold, the source returns `k`, and VeIR's run of the parsed module
returns `k` and leaves nothing allocated. These are evaluations, not proofs.

`stepDs k`: `go k t 0` for `go n t c := if n = 0 then c else go (n - 1) t t.1`: the self call stands behind the `inc` of
the field and the `dec` of the old `c`, and a step allocates nothing.
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain
open PureVeir.Proof.RcBlink PureVeir.Proof.RcRlink PureVeir.Proof.Arena PureVeir.Proof.ArenaHm PureVeir.Proof.NumAlloc
open PureVeir.Proof.Mpn (kernelNames)
open Veir Veir.Data PureVeirTest.VeirCheck PureVeirTest.SimNonVacuity
open PureVeirTest.RcMain hiding mainN
open PureVeirTest.RcNumAlloc PureVeir.Proof.Loop

namespace PureVeirTest.Loop

/-! ## Programs -/

def stepD : Decl .impure := decl goN [72, 73, 71] <| onZero 74 72
  (.let (lt 82 (nat 1)) <| .let (lt 83 (app2 ``Nat.sub 72 82)) <| .let (lt 89 (.oproj 1 (v 73))) <|
   .let (lt 90 (.fap goN #[.fvar (v 83), .fvar (v 73), .fvar (v 89)])) <| go 80 90)
  (go 80 71)

def stepDs (k : Nat) : List (Decl .impure) :=
  [stepD, decl mainN [] (.let (lt 1 (nat 5)) <| .let (lt 2 (.ctor cNode #[.fvar (v 1), .fvar (v 1), .fvar (v 1)])) <|
    .let (lt 3 (nat k)) <| .let (lt 4 (nat 0)) <| .let (lt 5 (.fap goN #[.fvar (v 3), .fvar (v 2), .fvar (v 4)])) <|
    .return (v 5))]

def srcIs (P : IProg) (root : Name) (k : Nat) : Bool :=
  match callDecl P 100000 root [] with | .ok (.num j) => j == k | _ => false

/-- The names of what does not hold. -/
def bad (x : Except String (List (String × Bool))) : List String :=
  match x with | .ok l => (l.filter (!·.2)).map (·.1) | .error e => [e]

/-! ## The borrowing emitter -/

def linkL (lp alc on : Bool) (C : Compiled) : Compiled :=
  let C' := arMod alc on (loopMod lp C); { C' with module := linkOwn C'.module }

def premB (ds : List (Decl .impure)) (projB lp alc on : Bool) (k : Nat) : Except String (List (String × Bool)) := do
  let C ← match emitRCB0 eN mainN ds projB with | .ok C => pure C | .error e => throw s!"emitter: {e}"
  let (ctx, mop) ← parseModule (linkL lp alc on C).module.print
  let M := envOwn ctx mop
  let t := tableGB eN mainN ds projB
  let r ← runMod (linkL lp alc on C) mainN
  return [("gate", rcCheckBB eN mainN ds projB), ("loop", loopChk lp t), ("out", rcOutL alc on lp t),
    ("parsed", rcParsedL M Tm alc on lp t (arMod alc on (loopMod lp C))),
    ("ar", arCheckL lp t (csOf (reachD mainN ds) ds) mainN), ("runtime", ownShapesB M Tm),
    ("hev", (evalM 304 (loopT lp t) 100 (mangle (nameStr mainN)) [] (startK arNext)).isSome),
    ("exts", ("pg_alloc" :: "pg_free" :: "pg_num_alloc" :: "pg_num_free" :: kernelNames).all fun n =>
      (M.functions[PureVeir.Compiler.sym n]?).isNone),
    ("start", decide ((MemoryState.ofModule M heapLimit).nextBase ≤ 2 ^ 20)),
    ("source", srcIs (progFull ds) mainN k),
    ("run", r.num == k && r.used == r.onLists && r.live == 0 && r.behind)]

/-! ## The emitter with reset and reuse -/

def premS (ds : List (Decl .impure)) (K : Kd) (lp alc on : Bool) (k : Nat) : Except String (List (String × Bool)) := do
  let C ← match emitR eN mainN ds K with | .ok C => pure C | .error e => throw s!"emitter: {e}"
  let (ctx, mop) ← parseModule (linkL lp alc on C).module.print
  let M := envOwn ctx mop
  let X := cntOf eN mainN ds K
  let t := tableGR mainN X
  let r ← runMod (linkL lp alc on C) mainN
  return [("gate", rcCheckR 1000 eN mainN ds X), ("loop", loopChk lp t), ("out", rcOutL alc on lp t),
    ("parsed", rcParsedL M Tm alc on lp t (arMod alc on (loopMod lp C))),
    ("ar", arCheckL lp t (X.Cs mainN) mainN), ("runtime", ownShapesB M Tm),
    ("budget", budgetB 100000 eN mainN ds),
    ("hev", (evalM 304 (loopT lp t) 100 (mangle (nameStr mainN)) [] (startK arNext)).isSome),
    ("exts", ("pg_alloc" :: "pg_free" :: "pg_num_alloc" :: "pg_num_free" :: kernelNames).all fun n =>
      (M.functions[PureVeir.Compiler.sym n]?).isNone),
    ("start", decide ((MemoryState.ofModule M heapLimit).nextBase ≤ 2 ^ 20)),
    ("source", srcIs (progFull ds) mainN k),
    ("run", r.num == k && r.used == r.onLists && r.live == 0 && r.behind)]

/-! ## The counted emitter with its number runtime -/

open PureVeirTest.RcBig PureVeir.Proof.RcMain.Free.CntLink PureVeir.Proof.Mpn PureVeir.Proof.Mpn.Cnt in
def premC (ds : List (Decl .impure)) (Bs : List Name) (root : Name) (lp : Bool) (k : Nat) :
    Except String (List (String × Bool)) := do
  let C ← match compileProgRCN (progC ds) [root] with | .ok C => pure C | .error e => throw (toString e)
  let (ctx, mop) ← parseModule (loopMod lp C).module.print
  let M := envBig ctx mop
  let m := MemoryState.ofModule M heapLimit
  let t := tableC ds [] Bs
  let live := fun m1 => (PureVeirTest.RcFree.liveO 0 m1).length - (PureVeirTest.RcFree.liveO 0 m).length
  let (m1, r1) ← BigCheck.okOf "VeIR" (interpretSym M (sym (mangle (nameStr root))) #[] m)
  return [("rcFragB", rcFragB ds [] Bs), ("compB", compB ds), ("tagsNB", PureVeir.Proof.RcBig.tagsNB ds),
    ("no pg_free_big", !(namesC ds [] Bs).contains "pg_free_big"), ("loop", loopOKT lp t),
    ("typed", PureVeir.Proof.RcLink.typedRC (fueled 0 (loopT lp t))), ("mod", modNL lp t C),
    ("shapes", numShapesL M Tm lp t C), ("root", (ds.map (·.name)).contains root && arC ds root == 0),
    ("exts", ("pg_alloc" :: "pg_free" :: kernelNames).all fun n => (M.functions[sym n]?).isNone),
    ("nextBase", decide (m.nextBase < 2 ^ 64)), ("source", srcIs (progC ds) root k),
    ("run", (← BigCheck.rdNat m1 r1) == k && live m1 == if k < 2 ^ 63 then 0 else 2)]

/-- The functions of a table that the pass changes. -/
def loops (t : List (ByteArray × MFunc)) : List String := (t.filter fun q => loopFn q.2 != q.2).map (·.2.name)

end PureVeirTest.Loop
