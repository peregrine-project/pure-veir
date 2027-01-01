/-!
# Programs with strings and byte arrays

Lean programs as a user writes them. The functions are not inlined or specialised, so they run in the module.
-/

namespace PureVeirTest.StrFront

set_option compiler.extract_closed false

/-! ## Byte arrays -/

@[noinline] def fillB : Nat → ByteArray → ByteArray
  | 0, a => a
  | n + 1, a => fillB n (a.push (UInt8.ofNat (n * 37)))
@[noinline] def sumB (a : ByteArray) : Nat → Nat
  | 0 => 0
  | n + 1 => (sumB a n * 3 + (a.get! n).toNat) % 1000003
def byteT : Nat := let a := fillB 12 .empty; sumB a a.size

/-! ## Joins and comparison -/

/-- The join of `n` pieces, built from the left. -/
@[noinline] def joinN (p : String) : Nat → String → String
  | 0, s => s
  | n + 1, s => joinN p n (s ++ p)
def joinT : Nat := (joinN "ab€" 20 "").utf8ByteSize
@[noinline] def sameS (a b : String) : Nat := if a = b then 1 else 2
def eqT : Nat := sameS "abc" "abc" * 100 + sameS "abc" "abd" * 10 + sameS "" "a"

/-! ## Characters -/

/-- The sum of the characters from the position `p` on. -/
@[noinline] def sumC (s : String) : Nat → String.Pos.Raw → Nat → Nat
  | 0, _, r => r
  | k + 1, p, r => if p.byteIdx < s.utf8ByteSize then sumC s k (String.Pos.Raw.next s p) (r * 3 + (String.Pos.Raw.get s p).toNat) else r
def charsT : Nat := sumC "aé€😀" 9 0 0
@[noinline] def stars (n : Nat) (c : Char) : Nat → String → String
  | 0, s => s
  | k + 1, s => stars n c k (s.push c)
def pushT : Nat := sumC (stars 3 '€' 3 "x") 9 0 0

/-! ## The library's functions -/

@[noinline] def lenS (s : String) : Nat := s.length
def lenT : Nat := lenS "aé€😀"
@[noinline] def foldS (s : String) : Nat := s.foldl (fun r c => r * 7 + c.toNat) 0
def foldT : Nat := foldS "aé€😀"
@[noinline] def numS (s : String) : Nat := (s.toNat?).getD 77
def toNatT : Nat := numS "1203" + numS "x1"
@[noinline] def reprS (n : Nat) : String := toString n
def reprT : Nat := sumC (reprS 1203) 9 0 0
@[noinline] def words (s : String) : List String := s.splitOn " "
@[noinline] def countL : List String → Nat
  | [] => 0
  | w :: l => countL l * 10 + w.utf8ByteSize
def splitT : Nat := countL (words "to be or not")

end PureVeirTest.StrFront
