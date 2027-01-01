import PureVeirTest.RcNumR.Progs
import PureVeirTest.RcLive.ModelRun
import PureVeirTest.Harness
import PureVeir.Proof.DirApply.FrontS
import PureVeir.Proof.RcNumR.Front

/-!
# The premises of `rcFrontP_big_start` and VeIR's run, without the dumps

`Prem.lean` evaluates the same premises, but its imports read the dumps of `lean-to-lambdabox`, which are not beside every
checkout. The definitions here are those of `Prem.lean`, `Loop/Prem.lean` and `RcFront2/RunDefs.lean`, as far as `premP` needs them.

`prem_ok f`: the λpure of `f : Nat` by a replay of Lean's compiler; then for the three kinds of the emitter, with loops
and with calls, with and without tagged words and calls on registers (24 modules): the module is printed and parsed, all
computed premises hold, the source returns the value of `f`, and VeIR's run of the module returns it and frees everything
but the result. So each run executes the `pg_dec` and `pg_inc` of the module. The command fails if one of these fails.

The commands run in `ModRunsA.lean` to `ModRunsD.lean`, with `compiler.extract_closed false` as in `Prem.lean`.

These are evaluations, not proofs.
-/

open Lean Meta Elab Command Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain
open PureVeir.Proof.RcBlink PureVeir.Proof.RcRlink PureVeir.Proof.Arena PureVeir.Proof.NumAlloc PureVeir.Proof.Loop
open PureVeir.Proof.Mpn (kernelNames kernelOracle)
open Veir Veir.Data PureVeirTest.VeirCheck PureVeirTest.SimNonVacuity PureVeirTest.RcMain
open PureVeirTest.RcLive (rd)

namespace PureVeirTest.RcNumR.ModRuns

def eN : FVarId := ⟨`rcErased⟩

def linkL (lp alc on : Bool) (C : Compiled) : Compiled :=
  let C' := arMod alc on (loopMod lp C); { C' with module := linkOwn C'.module }

def srcIs (P : IProg) (root : Name) (k : Nat) : Bool :=
  match callDecl P 100000 root [] with | .ok (.num j) => j == k | _ => false

/-- The names of what does not hold. -/
def bad (x : Except String (List (String × Bool))) : List String :=
  match x with | .ok l => (l.filter (!·.2)).map (·.1) | .error e => [e]

/-- The number of `n` limbs at `a`. -/
def limbsVal (m : MemoryState) (a : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => rd m a 8 + 2 ^ 64 * limbsVal m (a + 8) n

/-- The environment with the plain allocator, also for the numbers. -/
def envP (ctx : WfIRContext OpCode) (mop : OperationPtr) : ModuleEnv ctx :=
  { moduleEnv ctx mop with externals := fun s =>
      if s = PureVeir.Compiler.sym "pg_alloc" ∨ s = PureVeir.Compiler.sym "pg_num_alloc" then some pgAlloc
      else if s = PureVeir.Compiler.sym "pg_free" ∨ s = PureVeir.Compiler.sym "pg_num_free" then some pgFreeModel
      else if s ∈ kernelNames.map PureVeir.Compiler.sym then some (kernelOracle s)
      else none }

/-- VeIR's run of a module: it returns `k`, with the count 1 if it is an object, and the live new heap objects are the
    header and the digits of the result. -/
def runP (C : Compiled) (root : Name) (k : Nat) : Except String Bool := do
  let (ctx, mop) ← parseModule C.module.print
  let M := envP ctx mop
  let m := MemoryState.ofModule M heapLimit
  match interpretSym M (PureVeir.Compiler.sym (mangle (nameStr root))) #[] m with
  | .ok (m', #[.addr (.val p)]) =>
    let a := p.address.toNat
    let live := ((m'.objects.toList.drop m.objects.size).filter fun o => o.frame.isNone && o.live).map (·.base.toNat)
    if a % 2 == 1 then return a / 2 == k && live.isEmpty
    if rd m' (a + 7) 1 != 250 then throw "the result is no number"
    return limbsVal m' (rd m' (a + 24) 8) (rd m' (a + 16) 8) == k && rd m' a 4 == 1 && live.length == 2 &&
      [a, rd m' (a + 24) 8].all live.contains
  | .ok _ => throw "the result is no address"
  | .ub _ => throw "undefined behaviour"
  | .fail _ => throw "the run fails"

def premP (ds : List (Decl .impure)) (root : Name) (K : Kd) (lp on d : Bool) (k : Nat) :
    Except String (List (String × Bool)) := do
  let C ← match emitR eN root ds K with | .ok C => pure C | .error e => throw s!"emitter: {e}"
  let ap ← match applyFnRC (progC ds) with | .ok ap => pure ap | .error e => throw s!"pg_apply_1: {e}"
  let D := dirMod d ap inlineDec C
  let (ctx, mop) ← parseModule (linkL lp false on D).module.print
  let M := envP ctx mop
  let X := cntOf eN root ds K
  let t := tableSD d C root X
  return [("gate", rcCheckR 1000 eN root ds X), ("loop", loopChk lp t), ("out", rcOutL false on lp t),
    ("parsed", rcParsedL M Tm false on lp t (arMod false on (loopMod lp D))),
    ("tags", PureVeir.Proof.RcMain.Free.Reu.tagsRB X.dr), ("runtime", ownShapesB M Tm),
    ("budget", budgetB 100000 eN root ds),
    ("exts", ("pg_alloc" :: "pg_free" :: "pg_num_alloc" :: "pg_num_free" :: kernelNames).all fun n =>
      (M.functions[PureVeir.Compiler.sym n]?).isNone),
    ("start", decide ((MemoryState.ofModule M heapLimit).nextBase < 2 ^ 64)),
    ("source", srcIs (progFull ds) root k), ("run", ← runP (linkL lp false on D) root k)]

/-- What fails, for all 24 settings. -/
def badP (ds : List (Decl .impure)) (root : Name) (k : Nat) : List String :=
  [Kd.br, .brn, .brd].flatMap fun K => [true, false].flatMap fun lp => [true, false].flatMap fun on =>
    [true, false].flatMap fun d => bad (premP ds root K lp on d k)

/-- The declarations of `f`. -/
def declsOf (f : Name) : TermElabM (List (Decl .impure)) := do
  let (ds, m, bad) ← lambdaPureOf f
  let miss := m.foldl (fun l k _ => if ds.any (·.name == k) then l else k :: l) []
  unless bad.isEmpty && miss.isEmpty do throwError "missing declarations: {miss}, {bad.size}"
  return ds.toList.map fun d => { d with levelParams := [], inlineAttr? := none }

unsafe def natImpl (f : Name) : TermElabM Nat := evalConst Nat f
@[implemented_by natImpl] opaque natOf (f : Name) : TermElabM Nat

elab "prem_ok " n:ident : command => liftTermElabM do
  let f ← realizeGlobalConstNoOverload n
  let l := badP (← declsOf f) f (← natOf f)
  unless l.isEmpty do throwError "{f}: {l.eraseDups}"

/-- Another number is refused: `source` and `run` fail, the premises on the module hold. -/
elab "prem_control " n:ident : command => liftTermElabM do
  let f ← realizeGlobalConstNoOverload n
  let l := (badP (← declsOf f) f ((← natOf f) + 1)).eraseDups
  unless l == ["source", "run"] do throwError "{f}: {l}"

/-- The function `g` of the module without its stores: a `pg_inc` or `pg_dec` that leaves the count as it is. -/
def noStore (g : String) (C : Compiled) : Compiled :=
  { C with module := { C.module with funcs := C.module.funcs.map fun f =>
      if f.name == g then { f with blocks := f.blocks.map fun b => { b with ops := b.ops.filter fun o =>
        match o with | .store .. => false | _ => true } } else f } }

/-- The run of the module with a damaged function `g` is refused, and the run of the undamaged module is not. -/
elab "run_control " n:ident g:str : command => liftTermElabM do
  let f ← realizeGlobalConstNoOverload n
  let k ← natOf f
  match emitR eN f (← declsOf f) .br with
  | .error e => throwError "{toString e}"
  | .ok C =>
    let C := linkL true false true C
    let ok (x : Except String Bool) := match x with | .ok b => b | .error _ => false
    unless ok (runP C f k) do throwError "{f}: the run of the module is refused"
    if ok (runP (noStore g.getString C) f k) then throwError "{f}: the damaged {g.getString} is not found"

/-- The names of what fails, exactly. -/
elab "prem_fails " n:ident s:str : command => liftTermElabM do
  let f ← realizeGlobalConstNoOverload n
  let l := (badP (← declsOf f) f (← natOf f)).eraseDups
  unless l == [s.getString] do throwError "{f}: {l}"

/-! ## Programs with shared objects and with the short ways -/

set_option compiler.extract_closed false

inductive Tr where
  | leaf
  | node (l : Tr) (x : Nat) (r : Tr)

/-- Both children are the same object, so `pg_dec` meets a child with the count 2 and then with the count 1. -/
@[noinline] def dag : Nat → Tr
  | 0 => .node .leaf 1 .leaf
  | n + 1 => let t := dag n; .node t n t
@[noinline] def top : Tr → Nat
  | .leaf => 0
  | .node _ x _ => x
/-- The whole tree is dropped at once. -/
def dagT : Nat := top (dag 6)

@[noinline] def left : Tr → Tr
  | .leaf => .leaf
  | .node l _ _ => l
@[noinline] def count : Tr → Nat
  | .leaf => 0
  | .node l _ r => count l + count r + 1
/-- A subtree lives on when its parent is dropped. -/
def subT : Nat := let t := dag 4; let l := left t; count l + top l

@[noinline] def upto : Nat → List Nat → List Nat
  | 0, l => l
  | n + 1, l => upto n (n :: l)
@[noinline] def hd : List Nat → Nat
  | [] => 7
  | x :: _ => x
/-- Many lists with one common tail. -/
@[noinline] def tails : Nat → List Nat → List (List Nat)
  | 0, _ => []
  | n + 1, l => (n :: l) :: tails n l
@[noinline] def sumH : List (List Nat) → Nat
  | [] => 0
  | l :: ls => hd l + sumH ls
def tailsT : Nat := sumH (tails 5 (upto 4 []))

/-- The hash of the calendar kind: each product is below `2^63`, with a factor above `2^31`. -/
@[noinline] def hash : List Nat → Nat → Nat
  | [], a => a
  | c :: l, a => hash l ((a * 31 + c) % 288230376151711744)
def hashT : Nat := hash (upto 20 []) 288230376151711743

@[noinline] def shlN (a b : Nat) : Nat := a <<< b
/-- Shifts on both sides of `2^63`, and a shift of 64 and more. -/
def shlT : Nat := shlN 1 62 + shlN 1 63 + shlN 3 61 + shlN 5 70 + shlN 0 200 + shlN 4611686018427387904 1

end PureVeirTest.RcNumR.ModRuns
