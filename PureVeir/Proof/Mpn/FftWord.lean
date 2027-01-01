module

public import PureVeir.Proof.Mpn.Limbs

/-!
# The product by three primes on words

The product by three number-theoretic transforms, on lists of words, with the operations of the machine: `wAdd`, `wSub`, `wMul` modulo `2^64`
and `wHi`, the high word of a product. The sums of the last loop have 128 bits. A list is the content of an array; a
function is one loop, and its recursion or its `range` is the order of that loop.

* `Prime`: a modulus `p` below `2^62` with its constants; `P1`, `P2`, `P3`.
* `table`: the factors, `t[2^k + j] = t[j] * root (k + 2)`. The table does not depend on the length.
* `fwd`, `inv`: the transforms, two layers at a time. Up to `2^B` words layer by layer (`fwdIter`), above it one quarter
  after the other. `B` is any number: 0 gives only the recursion, a large number only the loops.
* `convP`: the coefficients of the product modulo one prime.
* `carries`: the Chinese remainder and the sum with carries.
* `fftMul`: the product. `FftMulSpec` states what it does; the proof is in `FftMul.lean`.

`shoup` corrects once, `scale` needs no division of 128 bits, and the loops of `convP` that change each word (reduction, product, scaling) are separate `map`s.
-/

@[expose] public section

namespace PureVeir.Proof.Mpn.Fft

/-! ## Operations on words -/

def wAdd (x y : Nat) : Nat := (x + y) % 2 ^ 64
def wSub (x y : Nat) : Nat := (x + 2 ^ 64 - y) % 2 ^ 64
def wMul (x y : Nat) : Nat := x * y % 2 ^ 64
def wHi (x y : Nat) : Nat := x * y / 2 ^ 64

/-- `x` or `x - m`. -/
def red (x m : Nat) : Nat := if m ≤ x then wSub x m else x

/-- A factor `w` and `q`, about `2^64 w / p`. -/
structure Tw where
  w : Nat
  q : Nat
  deriving Repr, DecidableEq, Inhabited

/-- `x w` modulo `p`, below `2p`, for every word `x`. -/
def mulLazy (x : Nat) (t : Tw) (p : Nat) : Nat := wSub (wMul x t.w) (wMul (wHi x t.q) p)

/-! ## The primes -/

/-- `g` has the order `2^32`, `d = 2^126 / p - 2^64`, and `p pinv = 1` modulo `2^64`. -/
structure Prime where
  p : Nat
  g : Nat
  d : Nat
  pinv : Nat

def P1 : Prime := ⟨4611685125074190337, 1285830752081625251, 3573413482492, 13835058948635361281⟩
def P2 : Prime := ⟨4611685318347718657, 1987246491706964068, 2800319102092, 13835058755361832961⟩
def P3 : Prime := ⟨4611685692009873409, 3385523647569167919, 1305670150396, 13835058381699678209⟩

/-- `1 / p1` modulo `p2`, `1 / p1` modulo `p3`, `1 / p2` modulo `p3`. -/
def I12 : Tw := ⟨2767011191032492120, 11068046444321174687⟩
def I13 : Tw := ⟨419244153827213808, 1676976734006133232⟩
def I23 : Tw := ⟨3498520180157763066, 13994081711139372114⟩

/-- The two words of `p1 p2`. -/
def P12lo : Nat := 9223370443421908993
def P12hi : Nat := 1152921106248664176

/-- `n` squarings. -/
def sqIter (p g : Nat) : Nat → Nat
  | 0 => g
  | n + 1 => sqIter p g n * sqIter p g n % p

/-- The root of the order `2^j`. For the program these are constants. -/
def Prime.root (f : Prime) (j : Nat) : Nat := sqIter f.p f.g (32 - j)
def Prime.rootTw (f : Prime) (j : Nat) : Tw := ⟨f.root j, f.root j * 2 ^ 64 / f.p⟩

/-- The factor `w < p` with its quotient. -/
def shoup (f : Prime) (w : Nat) : Tw :=
  let x := wMul w 4
  let q := wAdd x (wHi x f.d)
  if f.p ≤ wSub 0 (wMul q f.p) then ⟨w, wAdd q 1⟩ else ⟨w, q⟩

/-! ## The factors of the nodes -/

/-- The factors of the nodes below `2^k`. -/
def table (f : Prime) : Nat → List Tw
  | 0 => [shoup f 1]
  | k + 1 => table f k ++ (table f k).map fun t => shoup f (red (mulLazy t.w (f.rootTw (k + 2)) f.p) f.p)

def twAt (t : List Tw) (i : Nat) : Tw := t.getD i ⟨0, 0⟩

/-- The inverse of the factor of the node `i`: minus the factor of another node. -/
def invAt (p : Nat) (t : List Tw) (i : Nat) : Tw :=
  if i = 0 then twAt t 0 else
    let x := twAt t (3 * 2 ^ i.log2 - 1 - i)
    ⟨wSub p x.w, wSub (2 ^ 64 - 1) x.q⟩

/-! ## The transforms -/

/-- Two layers of butterflies on four words below `4p`. -/
def bf4 (p : Nat) (w1 w2 w3 : Tw) (a0 a1 a2 a3 : Nat) : Nat × Nat × Nat × Nat :=
  let x0 := red a0 (2 * p)
  let x1 := red a1 (2 * p)
  let x2 := mulLazy a2 w1 p
  let x3 := mulLazy a3 w1 p
  let y0 := red (wAdd x0 x2) (2 * p)
  let y2 := red (wAdd (wSub x0 x2) (2 * p)) (2 * p)
  let y1 := mulLazy (wAdd x1 x3) w2 p
  let y3 := mulLazy (wAdd (wSub x1 x3) (2 * p)) w3 p
  (wAdd y0 y1, wAdd (wSub y0 y1) (2 * p), wAdd y2 y3, wAdd (wSub y2 y3) (2 * p))

/-- The inverse of it, times 4, on words below `2p`. -/
def bi4 (p : Nat) (v1 v2 v3 : Tw) (x0 x1 x2 x3 : Nat) : Nat × Nat × Nat × Nat :=
  let y0 := red (wAdd x0 x1) (2 * p)
  let y1 := mulLazy (wAdd (wSub x0 x1) (2 * p)) v2 p
  let y2 := red (wAdd x2 x3) (2 * p)
  let y3 := mulLazy (wAdd (wSub x2 x3) (2 * p)) v3 p
  (red (wAdd y0 y2) (2 * p), red (wAdd y1 y3) (2 * p), mulLazy (wAdd (wSub y0 y2) (2 * p)) v1 p,
    mulLazy (wAdd (wSub y1 y3) (2 * p)) v1 p)

/-- One layer on two words below `4p`. -/
def bf2 (p : Nat) (w : Tw) (a0 a1 : Nat) : Nat × Nat :=
  let x := red a0 (2 * p)
  let y := mulLazy a1 w p
  (wAdd x y, wAdd (wSub x y) (2 * p))

def bi2 (p : Nat) (v : Tw) (x y : Nat) : Nat × Nat :=
  (red (wAdd x y) (2 * p), mulLazy (wAdd (wSub x y) (2 * p)) v p)

/-- `F` on the words `j`, `j + q`, `j + 2q`, `j + 3q`, for each `j < q`. -/
def quad (q : Nat) (F : Nat → Nat → Nat → Nat → Nat × Nat × Nat × Nat) (a : List Nat) : List Nat :=
  let G := fun j => F (a.getD j 0) (a.getD (j + q) 0) (a.getD (j + 2 * q) 0) (a.getD (j + 3 * q) 0)
  (List.range q).map (fun j => (G j).1) ++ (List.range q).map (fun j => (G j).2.1) ++
    (List.range q).map (fun j => (G j).2.2.1) ++ (List.range q).map (fun j => (G j).2.2.2)

/-- `F i` on the block `i - first` of `m` words, for `n` blocks. -/
def blocks (m : Nat) (F : Nat → List Nat → List Nat) : Nat → Nat → List Nat → List Nat
  | 0, _, _ => []
  | n + 1, first, a => F first (a.take m) ++ blocks m F n (first + 1) (a.drop m)

/-- Two layers at the node `i`, on `4q` words. -/
def fwd4 (p : Nat) (t : List Tw) (q i : Nat) : List Nat → List Nat :=
  quad q (bf4 p (twAt t i) (twAt t (2 * i)) (twAt t (2 * i + 1)))
def inv4 (p : Nat) (t : List Tw) (q i : Nat) : List Nat → List Nat :=
  quad q (bi4 p (invAt p t i) (invAt p t (2 * i)) (invAt p t (2 * i + 1)))
def fwd2 (p : Nat) (t : List Tw) (i : Nat) (a : List Nat) : List Nat :=
  let r := bf2 p (twAt t i) (a.getD 0 0) (a.getD 1 0)
  [r.1, r.2]
def inv2 (p : Nat) (t : List Tw) (i : Nat) (a : List Nat) : List Nat :=
  let r := bi2 p (invAt p t i) (a.getD 0 0) (a.getD 1 0)
  [r.1, r.2]

/-- The transform layer by layer: `n` blocks of `2^k` words, for the nodes from `first` on. -/
def fwdIter (p : Nat) (t : List Tw) : Nat → Nat → Nat → List Nat → List Nat
  | 0, _, _, a => a
  | 1, n, first, a => blocks 2 (fwd2 p t) n first a
  | k + 2, n, first, a => fwdIter p t k (4 * n) (4 * first) (blocks (2 ^ (k + 2)) (fwd4 p t (2 ^ k)) n first a)

/-- The way back: one layer of pairs when `k` is odd, then the blocks grow by 4. -/
def invIter (p : Nat) (t : List Tw) : Nat → Nat → Nat → List Nat → List Nat
  | 0, _, _, a => a
  | 1, n, first, a => blocks 2 (inv2 p t) n first a
  | k + 2, n, first, a => blocks (2 ^ (k + 2)) (inv4 p t (2 ^ k)) n first (invIter p t k (4 * n) (4 * first) a)

/-- The transform of `2^k` words at the node `i`, by quarters down to `2^B` words. -/
def fwd (p : Nat) (t : List Tw) (B : Nat) : Nat → Nat → List Nat → List Nat
  | 0, i, a => fwdIter p t 0 1 i a
  | 1, i, a => fwdIter p t 1 1 i a
  | k + 2, i, a =>
    if k + 2 ≤ B then fwdIter p t (k + 2) 1 i a
    else blocks (2 ^ k) (fwd p t B k) 4 (4 * i) (fwd4 p t (2 ^ k) i a)

def inv (p : Nat) (t : List Tw) (B : Nat) : Nat → Nat → List Nat → List Nat
  | 0, i, a => invIter p t 0 1 i a
  | 1, i, a => invIter p t 1 1 i a
  | k + 2, i, a =>
    if k + 2 ≤ B then invIter p t (k + 2) 1 i a
    else inv4 p t (2 ^ k) i (blocks (2 ^ k) (inv p t B k) 4 (4 * i) a)

/-! ## The product modulo one prime -/

/-- `a b / 2^64` modulo `p`, below `2p`, for `a` and `b` below `2p`. -/
def mont (f : Prime) (a b : Nat) : Nat := wAdd (wSub (wHi a b) (wHi (wMul (wMul a b) f.pinv) f.p)) f.p

/-- The operand as `2^k` words below `4p`. -/
def load (p k : Nat) (us : List Nat) : List Nat := us.map (red · (2 * p)) ++ List.replicate (2 ^ k - us.length) 0

/-- `2^64 / 2^k` modulo `p`: the rest of `2^64 x` for the inverse `x` of `2^k`. -/
def scale (f : Prime) (k : Nat) : Tw :=
  shoup f (wSub 0 (wMul (shoup f (f.p - (f.p - 1) / 2 ^ k)).q f.p))

/-- The first `len` coefficients of the product modulo `p`, by transforms of `2^k` words. -/
def convP (f : Prime) (B k len : Nat) (us vs : List Nat) : List Nat :=
  let t := table f (k - 1)
  let x := fwd f.p t B k 0 (load f.p k us)
  let y := fwd f.p t B k 0 (load f.p k vs)
  let z := inv f.p t B k 0 ((List.range (2 ^ k)).map fun j =>
    mont f (red (x.getD j 0) (2 * f.p)) (red (y.getD j 0) (2 * f.p)))
  let s := scale f k
  (List.range len).map fun j => red (mulLazy (z.getD j 0) s f.p) f.p

/-! ## The Chinese remainder -/

/-- The digits `k2` and `k3` of the number `r1 + p1 k2 + p1 p2 k3`. -/
def digits (r1 r2 r3 : Nat) : Nat × Nat :=
  let k2 := red (mulLazy (wSub (wAdd r2 P2.p) r1) I12 P2.p) P2.p
  let s := red (mulLazy (wSub (wAdd r3 P3.p) r1) I13 P3.p) P3.p
  (k2, red (mulLazy (wSub (wAdd s P3.p) k2) I23 P3.p) P3.p)

/-- A step of the sum: the carry `c0, c1, c2` plus `r1 + p1 k2 + p1 p2 k3`. The first word goes to the result, the others are
    the new carry. `x`, `lo`, `hi`, `z` have 128 bits. -/
def carry (c0 c1 c2 r1 k2 k3 : Nat) : Nat × Nat × Nat × Nat :=
  let x := (P1.p * k2 + r1) % 2 ^ 128
  let lo := P12lo * k3 % 2 ^ 128
  let hi := (P12hi * k3 + lo / 2 ^ 64) % 2 ^ 128
  let z0 := (c0 + x % 2 ^ 64 + lo % 2 ^ 64) % 2 ^ 128
  let z1 := (z0 / 2 ^ 64 + c1 + x / 2 ^ 64 + hi % 2 ^ 64) % 2 ^ 128
  let z2 := (z1 / 2 ^ 64 + c2 + hi / 2 ^ 64) % 2 ^ 128
  (z0 % 2 ^ 64, z1 % 2 ^ 64, z2 % 2 ^ 64, z2 / 2 ^ 64)

/-- The words of the sum, and the lowest word of the last carry. -/
def carries : List Nat → List Nat → List Nat → Nat → Nat → Nat → List Nat
  | r1 :: R1, r2 :: R2, r3 :: R3, c0, c1, c2 =>
    let k := digits r1 r2 r3
    let c := carry c0 c1 c2 r1 k.1 k.2
    c.1 :: carries R1 R2 R3 c.2.1 c.2.2.1 c.2.2.2
  | _, _, _, c0, _, _ => [c0]

/-! ## The product -/

/-- The number of layers: the least `k ≥ 2` with `len ≤ 2^k`. -/
def layers (len : Nat) : Nat := if len ≤ 4 then 2 else (len - 1).log2 + 1

def fftMul (B : Nat) (us vs : List Nat) : List Nat :=
  let len := us.length + vs.length - 1
  let k := layers len
  carries (convP P1 B k len us vs) (convP P2 B k len us vs) (convP P3 B k len us vs) 0 0 0

/-- **The statement of the stage**: for operands with at least one word and together at most `2^32 + 1`, the words of the
    product, for every size `2^B` of the blocks. -/
def FftMulSpec : Prop :=
  ∀ (B : Nat) (us vs : List Nat), Limbs us → Limbs vs → us ≠ [] → vs ≠ [] → us.length + vs.length ≤ 2 ^ 32 + 1 →
    fftMul B us vs = toWords (us.length + vs.length) (lval us * lval vs)

end PureVeir.Proof.Mpn.Fft
