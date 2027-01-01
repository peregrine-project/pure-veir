import PureVeirTest.RcBig.Progs
import PureVeir.Proof.RcFree.DecLit
import PureVeir.Proof.RcFree.Rt

/-!
# Counted number objects on runs of the model

`runN` evaluates the counted knot with the emitted `pg_dec` that frees numbers (`decFnNLit`), the model
of `pg_free_big` and the runtime `cntRt (fullRuntime …)`, with a finite number of levels. `rep` gives
the number that the run returns, the numbers of allocated and of live objects at the end, and the checks:
`cnt`: every live object that is not a digits array has a count equal to the number of references to it
(the result is one reference); `arr`: every other live object is the digits array of one live number.
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain
open Veir Veir.Data PureVeirTest.SimNonVacuity PureVeirTest.RcMain PureVeirTest.RcBig
open PureVeir.Proof.Mpn PureVeir.Proof.RcMain.Free

namespace PureVeirTest.RcFree

/-- One level of the oracle. `dec` is the code of `pg_dec`, `E` the runtime. -/
def stepN (dec : MFunc) (E : CallOracle) (fns : List (ByteArray × MFunc)) (c : CallOracle) : CallOracle :=
  fun s a m =>
    if s = sym "pg_inc" then runFuncCFG Tm c 40 incFnLit a m
    else if s = sym "pg_dec" then runFuncCFG Tm c 4000 dec a m
    else if s = sym "pg_free" then pgFreeModel a m
    else if s = sym "pg_free_big" then pgFreeBigModel a m
    else if s = sym "pg_alloc" then pgAlloc a m
    else match fns.find? (fun q => q.1 == s) with
      | some q => runFuncCFG Tm c 4000 q.2 a m
      | none => E s a m

def runN (dec : MFunc) (E : CallOracle) (fns : List (ByteArray × MFunc)) : Nat → CallOracle
  | 0 => fun _ _ _ => .fail none
  | n + 1 => fun s a m => stepN dec E fns (runN dec E fns n) s a m

/-- The runtime with counted numbers, and the one of the full number-runtime development as it is. -/
def Ec : CallOracle := cntRt (fullRuntime plainRun Tm 10000 kernelOracle)
def E0 : CallOracle := fullRuntime plainRun Tm 10000 kernelOracle

/-- The live heap objects from index `b` on: address and size. -/
def liveO (b : Nat) (m : MemoryState) : List (Nat × Nat) :=
  (List.range m.objects.size).filterMap fun i => match m.objects[i]? with
    | some o => if b ≤ i ∧ o.live ∧ o.frame.isNone then some (o.base.toNat, o.size) else none
    | none => none

def tagN (m : MemoryState) (a : Nat) : Nat := rd m (a + 7) 1

/-- The digits arrays of the live numbers. A number object is 32 bytes long. -/
def arrs (L : List (Nat × Nat)) (m : MemoryState) : List Nat :=
  L.filterMap fun e => if e.2 = 32 ∧ tagN m e.1 = 250 then some (rd m (e.1 + 24) 8) else none

def kidsN (m : MemoryState) (a : Nat) : List Nat :=
  if tagN m a = 245 then (List.range (rd m (a + 18) 2)).map fun k => rd m (a + 24 + 8 * k) 8
  else if tagN m a = 250 then []
  else (List.range (rd m (a + 6) 1)).map fun k => rd m (a + 8 + 8 * k) 8

/-- The number at the word `p`: a box, or a number object. -/
def valN (m : MemoryState) (p : Nat) : Nat :=
  if p % 2 = 1 then p / 2
  else (List.range (rd m (p + 16) 8)).foldl
    (fun s j => s + rd m (rd m (p + 24) 8 + 8 * j) 8 * 2 ^ (64 * j)) 0

structure Rep where
  val : Nat
  allocated : Nat
  live : Nat
  cnt : Bool
  arr : Bool
  deriving DecidableEq, Repr

def rep (dec : MFunc) (E : CallOracle) (ds : List (Decl .impure)) (Cs Bs : List Name) (f : Name) :
    Except String Rep :=
  let m₀ := (tableC ds Cs Bs).foldl (fun m q => m.addSymbol q.1 1) MemoryState.empty
  let b := m₀.objects.size
  match runN dec E (tableC ds Cs Bs) 80 (sym (mangle (nameStr f))) #[] m₀ with
  | .ok (m, #[.addr (.val p)]) =>
    let p := p.address.toNat
    let L := liveO b m
    let A := arrs L m
    let inA := fun (e : Nat × Nat) => A.filter fun d => decide (e.1 ≤ d ∧ d < e.1 + e.2)
    let O := L.filter fun e => (inA e).isEmpty
    let fs := p :: O.flatMap fun e => kidsN m e.1
    .ok { val := valN m p, allocated := m.objects.size - b, live := L.length,
          cnt := O.all fun e => rd m e.1 4 == fs.count e.1 && 0 < rd m e.1 4,
          arr := L.all fun e => (inA e).length ≤ 1 }
  | .ok _ => .error "other result"
  | .ub _ => .error "ub"
  | .fail _ => .error "fail"

def loopN : Name := `PureVeirTest.RcFree.loop

/-- `loop 0 acc = acc`, `loop (n+1) acc = loop n (acc * acc % (2^62 + 2^62 + 1))`. -/
def loopD : Decl .impure := decl loopN [70, 71]
  (.let (lt 72 (nat 0)) <| .let (lt 73 (app2 ``Nat.beq 70 72) (.const ``UInt8 [])) <|
    ite' 73 (.let (lt 74 (nat 1)) <| .let (lt 75 (app2 ``Nat.sub 70 74)) <|
        .let (lt 76 (app2 ``Nat.mul 71 71)) <| .let (lt 77 (nat (2 ^ 62))) <|
        .let (lt 78 (app2 ``Nat.add 77 77)) <| .let (lt 79 (app2 ``Nat.add 78 74)) <|
        .let (lt 80 (app2 ``Nat.mod 76 79)) <|
        .let (lt 81 (.fap loopN #[.fvar (v 75), .fvar (v 80)])) (ret 81))
      (ret 71))

def loopDs : List (Decl .impure) :=
  [loopD, decl bigN [] (.let (lt 60 (nat 12)) <| .let (lt 61 (nat (2 ^ 62 + 12345))) <|
    .let (lt 62 (.fap loopN #[.fvar (v 60), .fvar (v 61)])) (ret 62))]

def loopVal : Nat := (List.range 12).foldl (fun a _ => a * a % (2 ^ 63 + 1)) (2 ^ 62 + 12345)

/-- `2^63 % 0`: the runtime returns its argument. -/
def modZDs := bigDs (.let (lt 4 (nat 0)) <| .let (lt 5 (app2 ``Nat.mod 3 4)) (ret 5))
/-- `2^63 % 2^126`: the remainder is the first argument's value. -/
def modLDs := bigDs (.let (lt 4 (app2 ``Nat.mul 3 3)) <| .let (lt 5 (app2 ``Nat.mod 3 4)) (ret 5))
/-- As `modZDs`, with the argument and the result both used after the call. -/
def modZ2Ds := bigDs (.let (lt 4 (nat 0)) <| .let (lt 5 (app2 ``Nat.mod 3 4)) <|
  .let (lt 6 (app2 ``Nat.add 5 3)) (ret 6))

def new (ds : List (Decl .impure)) := rep decFnNLit Ec ds [] bigBs bigN

def isRep (r : Except String Rep) (val allocated live : Nat) (cnt : Bool := true) : Bool :=
  match r with
  | .ok r => decide (r = ⟨val, allocated, live, cnt, true⟩)
  | .error _ => false

/-! A big result: two live objects, the number and its digits. A box: none. -/

#guard isRep (new addDs) (2 ^ 63) 2 2
#guard isRep (new mulDs) (2 ^ 126) 5 2
#guard isRep (new divDs) (2 ^ 63 - 1) 8 0
#guard isRep (new modDs) 1 8 0
#guard isRep (new powDs) (2 ^ 186) 10 2
#guard isRep (new shlDs) (2 ^ 133) 4 2
#guard isRep (new ltDs) (2 ^ 126) 5 2
#guard isRep (new leDs) (2 ^ 63) 7 2
/- `25!`: the products up to `20!` are below `2^63` and allocate nothing. -/
#guard isRep (new factDs) 15511210043330985984000000 15 2
#guard isRep (new loopDs) loopVal 96 0

/-! The result of the runtime is its argument (`a % 0`). -/

#guard isRep (new modZDs) (2 ^ 63) 2 2
#guard isRep (new modLDs) (2 ^ 63) 5 2
#guard isRep (new modZ2Ds) (2 ^ 64) 4 2

/-! The runtime of the full number-runtime development as it is, with the new `pg_dec`: the numbers have count 0, nothing is freed. -/

#guard isRep (rep decFnNLit E0 factDs [] bigBs bigN) 15511210043330985984000000 15 15 false

/-! The runtime with counted numbers and the `pg_dec` of `compileProgRC`: the numbers are not freed. -/

#guard isRep (rep decFnLit Ec factDs [] bigBs bigN) 15511210043330985984000000 15 10 false

end PureVeirTest.RcFree
