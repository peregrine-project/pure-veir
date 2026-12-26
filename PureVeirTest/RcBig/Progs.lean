import PureVeirTest.RcLink.Ex
import PureVeir.Proof.RcBig.RunBig
import PureVeir.Proof.Mpn.GLMod

/-!
# Programs on numbers of `2^63` and more, and their link with VeIR's number runtime

`bigDs e`: one declaration `main` whose body is the chain `e` of operations. `factDs`: the factorial, a
recursion that holds a number object while it calls itself, and `main := fact 25`.

`linkBig`: the module that `compileProgRC` emits, with the functions of `glMod` (`Mpn/GLMod.lean`) in
place of the declarations of the runtime's entry points; printed, parsed and verified by VeIR.
`bigCheck` evaluates on it every hypothesis of `rcBig_module` that is a computation, VeIR's run, and the
run of the counted knot. The kernels are the stand-in `kernelOracle` of the runtime's own checks.
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain
open PureVeir.Proof.RcLink Veir Veir.Data PureVeirTest.VeirCheck PureVeirTest.SimNonVacuity
open PureVeirTest.RcMain PureVeir.Proof.Mpn

namespace PureVeirTest.RcBig

local notation "u8" => PureVeirTest.RcMain.u8

def bigN : Name := `PureVeirTest.RcBig.main
def factN : Name := `PureVeirTest.RcBig.fact

/-- All the builtins of `natPrimsC` used here. -/
def bigBs : List Name :=
  [``Nat.beq, ``Nat.blt, ``Nat.ble, ``Nat.add, ``Nat.sub, ``Nat.mul, ``Nat.div, ``Nat.mod, ``Nat.pow,
    ``Nat.shiftLeft]

/-- `main` with `v 1 = 2^62`, `v 2 = 1`, `v 3 = 2^62 + 2^62 = 2^63`, then `k`. -/
def bigDs (k : Code .impure) : List (Decl .impure) :=
  [decl bigN [] (.let (lt 1 (nat (2 ^ 62))) <| .let (lt 2 (nat 1)) <| .let (lt 3 (app2 ``Nat.add 1 1)) k)]

def ret (n : Nat) : Code .impure := .return (v n)

/-- `2^63` -/
def addDs := bigDs (ret 3)
/-- `2^63 * 2^63 = 2^126` -/
def mulDs := bigDs (.let (lt 4 (app2 ``Nat.mul 3 3)) (ret 4))
/-- `2^62 * 2^62 = 2^124`, on two boxes -/
def ovfDs := bigDs (.let (lt 4 (app2 ``Nat.mul 1 1)) (ret 4))
/-- `2^126 / 2^63 - 1 = 2^63 - 1`, a box again -/
def divDs := bigDs (.let (lt 4 (app2 ``Nat.mul 3 3)) <| .let (lt 5 (app2 ``Nat.div 4 3)) <|
  .let (lt 6 (app2 ``Nat.sub 5 2)) (ret 6))
/-- `(2^126 + 1) % 2^63 = 1` -/
def modDs := bigDs (.let (lt 4 (app2 ``Nat.mul 3 3)) <| .let (lt 5 (app2 ``Nat.add 4 2)) <|
  .let (lt 6 (app2 ``Nat.mod 5 3)) (ret 6))
/-- `(2^62)^3 = 2^186` -/
def powDs := bigDs (.let (lt 4 (nat 3)) <| .let (lt 5 (app2 ``Nat.pow 1 4)) (ret 5))
/-- `2^63 <<< 70 = 2^133` -/
def shlDs := bigDs (.let (lt 4 (nat 70)) <| .let (lt 5 (app2 ``Nat.shiftLeft 3 4)) (ret 5))
/-- `if 2^63 < 2^126 then 2^126 else 0` -/
def ltDs := bigDs (.let (lt 4 (app2 ``Nat.mul 3 3)) <| .let (lt 5 (app2 ``Nat.blt 3 4) u8) <|
  ite' 5 (.let (lt 6 (nat 0)) (ret 6)) (ret 4))
/-- `if 2^126 ≤ 2^63 then 7 else if 2^63 = 2^63 then 2^63 else 0` -/
def leDs := bigDs (.let (lt 4 (app2 ``Nat.mul 3 3)) <| .let (lt 5 (app2 ``Nat.ble 4 3) u8) <|
  ite' 5 (.let (lt 6 (app2 ``Nat.div 4 3)) <| .let (lt 7 (app2 ``Nat.beq 6 3) u8) <|
      ite' 7 (.let (lt 8 (nat 0)) (ret 8)) (ret 3))
    (.let (lt 9 (nat 7)) (ret 9)))

/-- `fact 0 = 1`, `fact n = n * fact (n - 1)`. -/
def factD : Decl .impure := decl factN [50]
  (.let (lt 51 (nat 0)) <| .let (lt 52 (app2 ``Nat.beq 50 51) u8) <|
    ite' 52 (.let (lt 53 (nat 1)) <| .let (lt 54 (app2 ``Nat.sub 50 53)) <|
        .let (lt 55 (.fap factN #[.fvar (v 54)])) <| .let (lt 56 (app2 ``Nat.mul 50 55)) (ret 56))
      (.let (lt 57 (nat 1)) (ret 57)))
def factDs : List (Decl .impure) :=
  [factD, decl bigN [] (.let (lt 60 (nat 25)) <| .let (lt 61 (.fap factN #[.fvar (v 60)])) (ret 61))]

/-! ## The link -/

/-- The emitted module with the functions of the runtime in place of their declarations. -/
def linkBig (P : MModule) : MModule :=
  let rt := GLMod.glMod.funcs
  { P with funcs := (P.funcs.filter fun f => !(f.blocks.isEmpty && rt.any fun g => g.name == f.name)) ++ rt }

/-- The environment: the two handlers, and the stand-in for the kernels. -/
def envBig (ctx : WfIRContext OpCode) (op : OperationPtr) : ModuleEnv ctx :=
  let M := moduleEnvRC ctx op
  { M with externals := fun s =>
      if s ∈ kernelNames.map sym then some (kernelOracle s) else M.externals s }

structure BigR where
  frag : Bool
  comp : Bool
  tags : Bool
  typed : Bool
  module : Bool
  shapes : Bool
  /-- The shapes of the runtime's functions. -/
  runtime : Bool
  /-- `pg_alloc`, `pg_free` and the kernels have no body in the parsed module. -/
  exts : Bool
  start : Bool
  deriving DecidableEq, Repr

def BigR.ok (r : BigR) : Bool := decide (r = ⟨true, true, true, true, true, true, true, true, true⟩)

/-- The iterates of `rcChain T fi [] E`, compiled (that definition is `noncomputable`). -/
def chainE (T : MTy → TypeAttr) (fi : Nat) (E : CallOracle) : Nat → CallOracle
  | 0 => fun _ _ _ => .fail none
  | n + 1 => fun s a m =>
    if s = sym "pg_inc" then runFuncCFG T (chainE T fi E n) (fi + 4) incFnLit a m
    else if s = sym "pg_dec" then runFuncCFG T (chainE T fi E n) (fi + 6) decFnLit a m
    else if s = sym "pg_free" then pgFreeModel a m
    else if s = sym "pg_alloc" then pgAlloc a m
    else E s a m

theorem chainE_eq (T : MTy → TypeAttr) (fi : Nat) (E : CallOracle) :
    ∀ n, chainE T fi E n = rcChain T fi [] E n
  | 0 => rfl
  | n + 1 => by
    funext s a m
    simp only [chainE, rcChain, rcF, chainE_eq T fi E n, List.find?_nil]

/-- The knot of the theorem in executable form: the iterate 20 of `rcChain` for its limit `rcLim`, and
    the runtime's runs without the check of their types. -/
def knotE (E : CallOracle) (T : MTy → TypeAttr) (fi : Nat)
    (fns : List (ByteArray × Nat × MFunc)) : Nat → CallOracle
  | 0 => chainE T fi (fun _ _ _ => .fail none) 20
  | n + 1 => chainE T fi (fun s a m => match fns.find? (fun q => q.1 == s) with
      | some q => runFuncCFG T (knotE E T fi fns n) q.2.1 q.2.2 a m
      | none => E s a m) 20

/-- The hypotheses, the number of VeIR's run, and the number of the knot's run. -/
def bigCheck (ds : List (Decl .impure)) (root : Name) (Bs : List Name) :
    Except String (BigR × Nat × Nat) := do
  let C ← match compileProgRC (progC ds) [root] with
    | .ok C => pure C | .error e => throw (toString e)
  let (ctx, mop) ← parseModule (linkBig C.module).print
  let M := envBig ctx mop
  let r : BigR :=
    { frag := rcFragB ds [] Bs, comp := compB ds, tags := PureVeir.Proof.RcBig.tagsNB ds,
      typed := rcTypB ds [] Bs, module := rcModB ds [] Bs C, shapes := modShapesB M Tm ds [] Bs C,
      runtime := runtimeShapesB M Tm && glShapesB M Tm,
      exts := ("pg_alloc" :: "pg_free" :: kernelNames).all fun n => (M.functions[sym n]?).isNone,
      start := decide ((MemoryState.ofModule M heapLimit).nextBase < 2 ^ 64) }
  let m := MemoryState.ofModule M heapLimit
  let s := sym (mangle (nameStr root))
  let (m1, r1) ← BigCheck.okOf "VeIR" (interpretSym M s #[] m)
  let E := fullRuntime plainRun Tm 10000 (interpretSym M)
  let (m2, r2) ← BigCheck.okOf "knot" (knotE E Tm 10000 (fueled 10000 (tableC ds [] Bs)) 100 s #[] m)
  return (r, ← BigCheck.rdNat m1 r1, ← BigCheck.rdNat m2 r2)

/-- Every hypothesis holds, and both runs return `k`. -/
def bigOk (ds : List (Decl .impure)) (Bs : List Name) (k : Nat) : Bool :=
  match bigCheck ds bigN Bs with
  | .ok (r, a, b) => r.ok && a == k && b == k
  | .error _ => false

end PureVeirTest.RcBig
