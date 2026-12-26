import PureVeirTest.RcNumRt.Entry
import PureVeirTest.RcBig.Progs
import PureVeir.Compiler.EmitRCNum

/-!
# Whole programs in VeIR with the counted number runtime

The module that `compileProgRCN` emits, which contains the functions of `cntFns` (among them `pg_free_big`), is
printed, parsed and verified by VeIR, and run by `interpretSym`. Only
`pg_alloc`, `pg_free` and the kernels are handlers. `runCnt` gives the value of the result, the number of
objects that the run allocated, and the number of live heap objects at the end (two for a number of `2^63`
or more, none for a box). These are evaluations, not proofs.
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain
open PureVeir.Proof.RcLink Veir Veir.Data PureVeirTest.VeirCheck PureVeirTest.SimNonVacuity
open PureVeirTest.RcMain PureVeirTest.RcBig PureVeir.Proof.Mpn PureVeir.Proof.Mpn.BigCheck

namespace PureVeirTest.RcNumRt

local notation "u8" => PureVeirTest.RcMain.u8

/-- Value, allocated objects, live heap objects at the end. -/
def runCnt (ds : List (Decl .impure)) (root : Name) : Except String (Nat × Nat × Nat) := do
  let C ← match compileProgRCN (progC ds) [root] with
    | .ok C => pure C | .error e => throw (toString e)
  let (ctx, mop) ← parseModule C.module.print
  let M := envC ctx mop
  let m := MemoryState.ofModule M heapLimit
  let (m1, r1) ← okOf "VeIR" (interpretSym M (sym (mangle (nameStr root))) #[] m)
  return (← rdNat m1 r1, m1.objects.size - m.objects.size,
    (PureVeirTest.RcFree.liveO 0 m1).length - (PureVeirTest.RcFree.liveO 0 m).length)

def showRun (r : Except String (Nat × Nat × Nat)) : String :=
  match r with
  | .ok (v, a, l) => s!"value {v}, allocated {a}, live {l}"
  | .error e => s!"error {e}"

/-- `2^63 + 2^63 = 2^64` -/
def two64Ds := bigDs (.let (lt 4 (app2 ``Nat.add 3 3)) (ret 4))

def dropN : Name := `PureVeirTest.RcNumRt.drop

/-- `drop 0 acc = acc`; `drop n acc` makes the number `x = (2^63 - 1) + n ≥ 2^63`, compares it with `n`, drops
    it, and continues with `drop (n-1) (acc+1)` as `x ≤ n` is false. One big number in each round. -/
def dropD : Decl .impure := decl dropN [70, 71]
  (.let (lt 72 (nat 0)) <| .let (lt 73 (app2 ``Nat.beq 70 72) u8) <|
    ite' 73 (.let (lt 74 (nat 1)) <| .let (lt 75 (app2 ``Nat.sub 70 74)) <|
        .let (lt 76 (nat (2 ^ 63 - 1))) <| .let (lt 77 (app2 ``Nat.add 76 70)) <|
        .let (lt 78 (app2 ``Nat.ble 77 70) u8) <|
        ite' 78 (.let (lt 79 (app2 ``Nat.add 71 74)) <|
            .let (lt 80 (.fap dropN #[.fvar (v 75), .fvar (v 79)])) (ret 80))
          (ret 72))
      (ret 71))

/-- `drop n 0 = n`: the number of rounds in which the comparison was right. -/
def dropDs (n : Nat) : List (Decl .impure) :=
  [dropD, decl bigN [] (.let (lt 60 (nat n)) <| .let (lt 61 (nat 0)) <|
    .let (lt 62 (.fap dropN #[.fvar (v 60), .fvar (v 61)])) (ret 62))]

end PureVeirTest.RcNumRt
