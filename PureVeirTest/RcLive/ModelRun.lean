import PureVeirTest.RcMain.FibEx
import PureVeirTest.RcMain.TreeEx
import PureVeirTest.SimNonVacuity

/-!
# `CLive` on runs of the model

`runM` evaluates the counted knot with a finite number of levels (`rcF` iterated from the oracle that
fails everywhere, without the limit). `chk b m T` recomputes the counted heap from the memory (all live
heap objects from index `b` on) and reports the violations of each clause: `cnt` (count word = number
of references), `pos`, `ord` (fields are older), `closed` (a field is a box or a live object).
The oracle `mon` also checks `ord` and `pos` at every call of `pg_dec` (the calls nested in a running
`pg_dec` included): it fails at the first violation.
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain
open Veir Veir.Data

namespace PureVeirTest.RcLive

open PureVeirTest.RcMain PureVeirTest.SimNonVacuity

def rd (m : MemoryState) (b k : Nat) : Nat :=
  (List.range k).foldl (fun s j => s + (m.byte (UInt64.ofNat (b + j))).value.toNat * 2 ^ (8 * j)) 0

/-- The object fields of the object at `a`, read as `pg_dec` reads them. -/
def kids (m : MemoryState) (a : Nat) : List Nat :=
  if rd m (a + 7) 1 = 245 then (List.range (rd m (a + 18) 2)).map fun k => rd m (a + 24 + 8 * k) 8
  else (List.range (rd m (a + 6) 1)).map fun k => rd m (a + 8 + 8 * k) 8

/-- The live heap objects from index `b` on: index, address, count word, fields. -/
def liveL (b : Nat) (m : MemoryState) : List (Nat × Nat × Nat × List Nat) :=
  (List.range m.objects.size).filterMap fun i => match m.objects[i]? with
    | some o => if b ≤ i ∧ o.live ∧ o.frame.isNone then
        let a := o.base.toNat; some (i, a, rd m a 4, kids m a) else none
    | none => none

def posB (b : Nat) (m : MemoryState) : Bool := (liveL b m).all fun e => 0 < e.2.2.1

def ordB (b : Nat) (m : MemoryState) : Bool :=
  let L := liveL b m
  L.all fun e => e.2.2.2.all fun p => p % 2 == 1 || L.all fun e' => e'.2.1 != p || e'.1 < e.1

def cntB (b : Nat) (m : MemoryState) (T : List Nat) : Bool :=
  let L := liveL b m
  let fs := T ++ L.flatMap (·.2.2.2)
  L.all fun e => e.2.2.1 == fs.count e.2.1

def closedB (b : Nat) (m : MemoryState) (T : List Nat) : Bool :=
  let L := liveL b m
  (T ++ L.flatMap (·.2.2.2)).all fun p => p % 2 == 1 || L.any fun e => e.2.1 == p

/-- One level of the oracle, with a check `mon` of the memory at each call of `pg_dec`. -/
def stepO (mon : MemoryState → Bool) (fns : List (ByteArray × MFunc)) (c : CallOracle) : CallOracle :=
  fun s a m =>
    if s = sym "pg_inc" then runFuncCFG Tm c 40 incFnLit a m
    else if s = sym "pg_dec" then if mon m then runFuncCFG Tm c 4000 decFnLit a m else .fail none
    else if s = sym "pg_free" then pgFreeModel a m
    else if s = sym "pg_alloc" then pgAlloc a m
    else match fns.find? (fun q => q.1 == s) with
      | some q => runFuncCFG Tm c 4000 q.2 a m
      | none => .fail none

def runO (mon : MemoryState → Bool) (fns : List (ByteArray × MFunc)) : Nat → CallOracle
  | 0 => fun _ _ _ => .fail none
  | n + 1 => fun s a m => stepO mon fns (runO mon fns n) s a m

def box (n : Nat) : RuntimeValue := .addr (.val ⟨UInt64.ofNat (2 * n + 1)⟩)

/-- The result, the numbers of allocated and of live objects, and the clauses at the end. -/
def report (mon : MemoryState → Bool) (ds : List (Decl .impure)) (Cs : List Name) (f : Name)
    (as : Array RuntimeValue) : String :=
  -- the start memory: one object per symbol of the table (the companions' symbols must resolve)
  let m₀ := (tableC ds Cs fibBs).foldl (fun m q => m.addSymbol q.1 1) MemoryState.empty
  let b := m₀.objects.size
  match runO mon (tableC ds Cs fibBs) 60 (sym (mangle (nameStr f))) as m₀ with
  | .ok (m, #[.addr (.val p)]) =>
    let T := [p.address.toNat]
    s!"odd result {p.address.toNat % 2 == 1}, box {p.address.toNat / 2 * (p.address.toNat % 2)}, allocated {m.objects.size - b}, live {(liveL b m).length}, cnt {cntB b m T}, pos {posB b m}, ord {ordB b m}, closed {closedB b m T}"
  | .ok _ => "other result"
  | .ub _ => "ub"
  | .fail _ => "fail"

/-- The start memory has less than 20 objects, whose fields the monitor must not read. -/
def monOP (ds : List (Decl .impure)) (Cs : List Name) (m : MemoryState) : Bool :=
  let b := (tableC ds Cs fibBs).length + 1
  ordB b m && posB b m

#eval report (fun _ => true) fibDs [] mainN #[]
#eval report (fun _ => true) fibCloDs [fibN] mainCN #[]
#eval report (fun _ => true) treeDs treeCs mainTN #[]
#eval report (fun _ => true) treeDs treeCs makeN #[box 3]
#eval report (fun _ => true) treeDs treeCs addFN #[box 3]
#eval report (monOP fibCloDs [fibN]) fibCloDs [fibN] mainCN #[]
#eval report (monOP treeDs treeCs) treeDs treeCs mainTN #[]

end PureVeirTest.RcLive
