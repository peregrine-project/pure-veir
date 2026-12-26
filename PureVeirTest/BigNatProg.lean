import PureVeirTest.VeirHarness

/-!
# A program with a `Nat` result of `2^64` or more

`pw n acc` doubles `acc` `n` times (a self tail call, a loop); `big70 = pw 70 1 = 2^70`. The sum
`acc + acc` overflows `2^63` at `acc = 2^62` (the emitted `Nat.add` calls
`lean_big_usize_to_nat`), and from then on its arguments are runtime number objects (the emitted
`Nat.add` calls `lean_nat_big_add`).
-/

namespace PureVeirTest.BigNat

/-- `acc * 2 ^ n`, by doubling. -/
@[noinline] def pw (n acc : Nat) : Nat := match n with
  | 0 => acc
  | n + 1 => pw n (acc + acc)

def big70 : Nat := pw 70 1

end PureVeirTest.BigNat

namespace PureVeirTest.BigNat

/-- `x + x`, at the boundary: `dbl (2^62)` is `2^63`, the first number that is not a box. -/
@[noinline] def dbl (x : Nat) : Nat := x + x

def ovf : Nat := dbl 4611686018427387904

end PureVeirTest.BigNat
