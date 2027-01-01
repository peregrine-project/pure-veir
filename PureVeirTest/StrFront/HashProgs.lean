import PureVeirTest.StrFront.Texts
import Std.Data.HashMap

/-!
# `Std.HashMap` with numbers and strings as keys

The compiled code of Lean's library for `insert`, `getD`, `contains`, `erase`, `size`, `fold`. `hashNum` returns the hash of
strings and `orderT` depends on the order of the buckets, so both depend on the hash function (`HashEq.lean`).
-/

namespace PureVeirTest.StrFront

set_option compiler.extract_closed false

@[noinline] def insN : Nat → Std.HashMap Nat Nat → Std.HashMap Nat Nat
  | 0, m => m
  | n + 1, m => insN n (m.insert (n * 7) (n + 1))
@[noinline] def sumM (m : Std.HashMap Nat Nat) : Nat → Nat
  | 0 => m.size
  | n + 1 => (sumM m n * 3 + m.getD n 5) % 1000003
/-- 20 keys: the map grows twice. -/
def hashNat : Nat := sumM (insN 20 {}) 40
@[noinline] def eraseN (m : Std.HashMap Nat Nat) (k : Nat) : Std.HashMap Nat Nat := m.erase k
def hashErase : Nat := let m := insN 6 {}; sumM (eraseN m 14) 20 * 1000003 + sumM m 20

/-- The number of times each word occurs. -/
@[noinline] def cntS : List String → Std.HashMap String Nat → Std.HashMap String Nat
  | [], m => m
  | w :: l, m => cntS l (m.insert w (m.getD w 0 + 1))
@[noinline] def askS (m : Std.HashMap String Nat) (k : String) : Nat := m.getD k 7 * 2 + (if m.contains k then 1 else 0)
def hashStr : Nat :=
  let m := cntS ["der", "Hund", "und", "der", "Bär", "", "der", "😀", "Öl", "und", "a", "b"] {}
  askS m "der" * 100000 + askS m "und" * 10000 + askS m "Bär" * 1000 + askS m "" * 100 + askS m "x" * 10 + m.size

@[noinline] def hashS (s : String) : Nat := (hash s).toNat
def hashNum : Nat := hashS "" + hashS "abc" * 3 + hashS "aé€😀 and more" * 7 + hashS "12345678" * 11
def orderT : Nat := (cntS ["der", "Hund", "und", "Bär", "", "Straße"] {}).fold (fun r k n => r * 31 + k.utf8ByteSize + n) 0

end PureVeirTest.StrFront
