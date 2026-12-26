module

/-!
# The table of the bitwise operations on numbers

`BitOp` has one constructor per operation. The contracts of the runtimes have one field for all of them, and the
proofs on the runtimes are for every `BitOp`. A further operation whose kernel works word by word is a further
constructor: its names and the facts below, and its kernel and its function in the runtime (`Mpn/BitOp.lean`). The lists
of functions and names (`bigFnsC`, `cntNames`, `twoNames`) get an entry, and proofs that look into them by `cases o` a case.
-/

@[expose] public section

namespace PureVeir.Proof

/-- The operations. -/
inductive BitOp where
  | land
  | lor
  | xor
deriving DecidableEq

namespace BitOp

/-- The meaning. -/
def sem : BitOp → Nat → Nat → Nat
  | land => (· &&& ·)
  | lor => (· ||| ·)
  | xor => (· ^^^ ·)

/-- The builtin of Lean. -/
def prim : BitOp → Lean.Name
  | land => ``Nat.land
  | lor => ``Nat.lor
  | xor => ``Nat.xor

/-- The operation on machine words. -/
def word : BitOp → String
  | land => "and"
  | lor => "or"
  | xor => "xor"

/-- The entry point of the runtime for numbers that are not both boxes. -/
def big : BitOp → String
  | land => "lean_nat_big_land"
  | lor => "lean_nat_big_lor"
  | xor => "lean_nat_big_xor"

theorem comm (o : BitOp) (a b : Nat) : o.sem a b = o.sem b a := by
  cases o
  · exact Nat.and_comm a b
  · exact Nat.or_comm a b
  · exact Nat.xor_comm a b

theorem sem_lt (o : BitOp) {a b k : Nat} (ha : a < 2 ^ k) (hb : b < 2 ^ k) : o.sem a b < 2 ^ k := by
  cases o
  · exact Nat.and_lt_two_pow a hb
  · exact Nat.or_lt_two_pow ha hb
  · exact Nat.xor_lt_two_pow ha hb

end BitOp

end PureVeir.Proof
