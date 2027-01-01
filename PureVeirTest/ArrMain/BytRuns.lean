import PureVeirTest.ArrMain.Runs

/-!
# The byte array functions in VeIR's interpreter

The random runs of `Runs.lean` with the entries on arrays and on byte arrays at once: an array can hold byte arrays, and a
shared byte array is an element of several objects. Each result is compared with `primRes`; after each step all values, all
counts and the set of live objects are checked. These are evaluations, not proofs.
-/

open Lean Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof

namespace PureVeirTest.ArrMain

def bothTab : List MemCall := memCalls
def bothFns : List MFunc := memFns

/-- Every entry is called at least 15 times; the updates run in place and on shared byte arrays, and `push` also moves. -/
def coveredB (r : Except String (List (Name × List Nat))) : Bool :=
  match r with
  | .error _ => false
  | .ok l => l.all (fun x => 15 ≤ x.2.headD 0) &&
    l.all fun x => !([``ByteArray.set!, ``ByteArray.push, ``ByteArray.append].contains x.1) ||
      (0 < x.2.getD 1 0 && 0 < x.2.getD 3 0 && (x.1 != ``ByteArray.push || 0 < x.2.getD 2 0))

#guard coveredB (table (runs decFnNA bothFns (List.range 60) 80 bothTab) bothTab)

/-! ## Negative controls: a wrong function is found -/

def mutateB (f l : String) (g : MBlock → MBlock) : List MFunc :=
  bothFns.map fun F => if F.name == f then { F with blocks := F.blocks.map fun b => if b.label == l then g b else b } else F

def noCopy (b : MBlock) : MBlock := { b with ops := b.ops.filter fun | .memcpy .. => false | _ => true }

def msg (fs : List MFunc) : String :=
  match runs decFnNA fs (List.range 20) 80 bothTab with | .ok _ => "ok" | .error e => e

-- a shared byte array is written in place
#guard msg (mutateB "pg_bytes_excl" "copy" fun b => { b with term := .br "same" [] }) == "seed 4: step 55: b[] ≠ b[44]"
-- the bytes are not copied
#guard msg (mutateB "pg_bytes_excl" "new" noCopy) == "seed 4: step 62: b[44] ≠ b[0]"
-- the byte array that moved is not freed
#guard msg (mutateB "pg_bytes_excl" "move" fun b => { b with ops := #[] }) == "seed 3: step 67: count 1, references 0"
-- the shared one keeps the reference that was consumed
#guard msg (mutateB "pg_bytes_excl" "drop" fun b => { b with ops := #[] }) == "seed 2: step 44: count 2, references 1"
-- `decEq` compares the lengths only
#guard msg (mutateB (mangle (nameStr ``ByteArray.decEq)) "body" fun b => { b with term := .br "next" [] }) ==
  "seed 8: step 58: 0 ≠ 1"
-- `append` does not copy
#guard msg (mutateB (mangle (nameStr ``ByteArray.append)) "entry" noCopy) == "seed 13: step 67: b[137] ≠ b[0]"

end PureVeirTest.ArrMain
