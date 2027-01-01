module

public import Lean.Compiler.LCNF.Basic

/-!
# Arrays of machine words as numbers, and primitives on them

An array of `n` words of 64 bits is the number `packW ws = w₀ + 2^64 w₁ + … + 2^(64 (n-1)) wₙ₋₁ + 2^(64 n)`. The last term
is a top limb 1. So the number has `n + 1` limbs whatever the words are, and in the run-time representation its digits are
the `n` words, one after the other, and then the word 1: a kernel that reads `n` words from an address reads them in place.

`ArrCall` is a primitive on such arrays: the lengths of its arguments, the bits that their words may have, the same for its
result, the argument that the kernel updates in place, and its meaning `f` on words. `arrCalls_res`: the words of a result
have only bits of `resMask`, so a result can be an argument again. Its meaning on numbers is `natF`: `f`
when each argument is an array of its length with allowed words (`arrOk`), and 0 else. So `natF` is total, and the kernel
is only called on its domain.
-/

@[expose] public section

open Lean

namespace PureVeir

/-! ## Arrays -/

/-- The number of the words `ws`, with the top limb 1. -/
def packW : List UInt64 → Nat
  | [] => 1
  | w :: ws => w.toNat + 2 ^ 64 * packW ws

/-- The limb `i` of a number. -/
def limbW (x i : Nat) : UInt64 := UInt64.ofNat (x >>> (64 * i))

/-- The low `n` limbs of a number. -/
def unpackW (n x : Nat) : Vector UInt64 n := Vector.ofFn fun i => limbW x i.val

/-- **The number `x` is an array of `n` words with bits of `mask` only**: above the low `n` limbs it is 1. So an array is one
    number, and equal numbers are equal arrays. -/
def arrOk (n : Nat) (mask : UInt64) (x : Nat) : Bool :=
  (x >>> (64 * n) == 1) && (List.range n).all fun i => limbW x i &&& ~~~mask == 0

/-! ## Primitives -/

/-- A primitive on arrays of words. -/
structure ArrCall where
  /-- The Lean function on numbers that it replaces. -/
  name : Name
  /-- For each argument the number of its words, and the bits that a word may have. -/
  args : List (Nat × UInt64)
  /-- The number of words of the result. -/
  res : Nat
  /-- The bits that a word of the result may have. -/
  resMask : UInt64
  /-- The argument that the kernel updates in place. The stub copies it to the buffer of the result, also when it is
      unique: the kernel works in place, the Lean argument is not reused. -/
  inPl : Option Nat
  /-- The symbol of the stub. -/
  sym : String
  /-- The symbol of the kernel. -/
  kernel : String
  /-- The meaning on words. -/
  f : List (List UInt64) → Vector UInt64 res

namespace ArrCall

/-- The arguments are arrays of the signature. -/
def okArgs (A : ArrCall) (xs : List Nat) : Bool := (A.args.zip xs).all fun p => arrOk p.1.1 p.1.2 p.2

/-- The words of the arguments. -/
def words (A : ArrCall) (xs : List Nat) : List (List UInt64) := (A.args.zip xs).map fun p => (unpackW p.1.1 p.2).toList

/-- The meaning on numbers. -/
def natF (A : ArrCall) (xs : List Nat) : Nat := if A.okArgs xs then packW (A.f (A.words xs)).toList else 0

end ArrCall

/-! ## The block step of SHA-256 -/

namespace Sha256

/-- The constants of the rounds. -/
def K : List UInt32 :=
  [0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
   0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
   0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
   0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
   0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
   0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
   0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
   0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

def rotr (x : UInt32) (n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))

/-- The state of the rounds. -/
structure St where
  (a b c d e f g h : UInt32)

/-- One round, with the word `w` of the schedule and the constant `k`. -/
def round (s : St) (k w : UInt32) : St :=
  let t1 := s.h + (rotr s.e 6 ^^^ rotr s.e 11 ^^^ rotr s.e 25) + ((s.e &&& s.f) ^^^ (~~~s.e &&& s.g)) + k + w
  let t2 := (rotr s.a 2 ^^^ rotr s.a 13 ^^^ rotr s.a 22) + ((s.a &&& s.b) ^^^ (s.a &&& s.c) ^^^ (s.b &&& s.c))
  ⟨t1 + t2, s.a, s.b, s.c, s.d + t1, s.e, s.f, s.g⟩

/-- The next word of the schedule from the last 16. -/
def next (w : List UInt32) : UInt32 :=
  let x := w.getD 1 0
  let y := w.getD 14 0
  w.getD 0 0 + (rotr x 7 ^^^ rotr x 18 ^^^ (x >>> 3)) + w.getD 9 0 + (rotr y 17 ^^^ rotr y 19 ^^^ (y >>> 10))

/-- The rounds with the constants `ks`; `w` are the next 16 words of the schedule. -/
def rounds : List UInt32 → List UInt32 → St → St
  | [], _, s => s
  | k :: ks, w, s => rounds ks (w.drop 1 ++ [next w]) (round s k (w.getD 0 0))

/-- **The block step**, on words of 32 bits. -/
def step (h w : List UInt32) : Vector UInt32 8 :=
  let g := fun i => h.getD i 0
  let s := rounds K w ⟨g 0, g 1, g 2, g 3, g 4, g 5, g 6, g 7⟩
  #v[g 0 + s.a, g 1 + s.b, g 2 + s.c, g 3 + s.d, g 4 + s.e, g 5 + s.f, g 6 + s.g, g 7 + s.h]

/-- The block step on words of 64 bits of which the upper half is zero. -/
def absorb (xs : List (List UInt64)) : Vector UInt64 8 :=
  (step ((xs.getD 0 []).map (·.toUInt32)) ((xs.getD 1 []).map (·.toUInt32))).map (·.toUInt64)

theorem toUInt64_mask (v : UInt32) : v.toUInt64 &&& ~~~(0xffffffff : UInt64) = 0 := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and]
  show v.toNat &&& 0xffffffff00000000 = 0
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.zero_testBit]
  rcases Nat.lt_or_ge i 32 with h | h
  · rw [(show ∀ i < 32, Nat.testBit 0xffffffff00000000 i = false by decide) i h, Bool.and_false]
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le v.toNat_lt (Nat.pow_le_pow_right (by decide) h)), Bool.false_and]

/-- The upper half of each word of the new state is zero. -/
theorem absorb_mask (xs : List (List UInt64)) : ∀ w ∈ (absorb xs).toList, w &&& ~~~(0xffffffff : UInt64) = 0 := by
  intro w hw
  simp only [absorb, Vector.toList_map, List.mem_map] at hw
  obtain ⟨v, -, rfl⟩ := hw
  exact toUInt64_mask v

end Sha256

/-- **The block step of SHA-256 as a primitive**: the state of 8 words, which the kernel updates in place, and a block of 16
    words. A word has 32 bits. -/
def shaCall : ArrCall where
  name := `Prim.sha256Absorb
  args := [(8, 0xffffffff), (16, 0xffffffff)]
  res := 8
  resMask := 0xffffffff
  inPl := some 0
  sym := "prim_sha256_absorb"
  kernel := "catcrypt_sha256_absorb_block"
  f := Sha256.absorb

/-- The primitives on arrays. -/
def arrCalls : List ArrCall := [shaCall]

/-- **The words of a result have only allowed bits.** -/
theorem arrCalls_res : ∀ A ∈ arrCalls, ∀ xs, ∀ w ∈ (A.f xs).toList, w &&& ~~~A.resMask = 0 := by
  simp only [arrCalls, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact Sha256.absorb_mask

end PureVeir
