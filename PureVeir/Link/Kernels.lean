module

public import PureVeir.Link.Contract

/-!
# Four kernels in the contract form

Lean core only, as `Contract.lean`. Each contract is a definition; the function that a kernel computes is a
parameter where its specification belongs to another file. The number of bytes of stack is a parameter too,
because it depends on the machine code.

| contract | operands | lengths |
|---|---|---|
| `addC` | `(rp, ap, bp, n)` | at run time |
| `mulC` | `(rp, up, vp, un, vn)` | at run time, the result is longer than the sources |
| `permC` | `(dst, src)` | fixed; Keccak-f is `permC 25` |
| `chainC` | `(st, t, d)`, in place | fixed, with a count in a bounded domain |
| `blockC` | `(st, blk)`, in place | fixed, with a range for the words; SHA-256 is `blockC 8 16 (2 ^ 32)` |
-/

@[expose] public section

namespace PureVeir.Link

/-- The number with the digits `ws` in base `2 ^ 64`, the lowest first. -/
def value : List Word → Nat
  | [] => 0
  | w :: ws => w.toNat + 2 ^ 64 * value ws

/-- `mpn_add_n(rp, ap, bp, n)`: `rp + 2^(64 n) · result = ap + bp` on `n` words. The result array may be at or
    below a source, or past its end; the sources may overlap. The equation determines the words and the
    carry. -/
def addC (stack : Nat) : Contract where
  args := [.ptr, .ptr, .ptr, .len]
  regions := [⟨0, fun x => (x 3).toNat, .write⟩, ⟨1, fun x => (x 3).toNat, .read⟩, ⟨2, fun x => (x 3).toNat, .read⟩]
  overlap i _ := if i = 0 then .below 0 else .any
  stack
  dom _ _ := True
  res := .word
  post x b d r := value (d 0) + 2 ^ (64 * (x 3).toNat) * r.toNat = value (b 1) + value (b 2)

/-- `mpn_mul_basecase_rt(rp, up, vp, un, vn)`: the product in `un + vn + 1` words that hold 0 before the call.
    The sources may overlap each other. -/
def mulC (stack : Nat) : Contract where
  args := [.ptr, .ptr, .ptr, .len, .len]
  regions := [⟨0, fun x => (x 3).toNat + (x 4).toNat + 1, .readWrite⟩, ⟨1, fun x => (x 3).toNat, .read⟩,
    ⟨2, fun x => (x 4).toNat, .read⟩]
  overlap i _ := if i = 0 then .apart else .any
  stack
  dom _ b := ∀ w ∈ b 0, w = 0
  res := .none
  post _ b d _ := value (d 0) = value (b 1) * value (b 2)

/-- `(dst, src)`: `dst = F src` on `n` words. -/
def permC (n stack : Nat) (F : List Word → List Word) : Contract where
  args := [.ptr, .ptr]
  regions := [⟨0, fun _ => n, .write⟩, ⟨1, fun _ => n, .read⟩]
  overlap _ _ := .apart
  stack
  dom _ _ := True
  res := .none
  post _ b d _ := d 0 = F (b 1)

/-- Keccak-f[1600], with the permutation `F` on 25 words. -/
def keccakC (stack : Nat) (F : List Word → List Word) : Contract := permC 25 stack F

/-- `iter G t 0 s`: the steps `0, …, t - 1` of `G`, from the state `s`. -/
def iter (G : Nat → List Word → List Word) : (t i : Nat) → List Word → List Word
  | 0, _, s => s
  | t + 1, i, s => iter G t (i + 1) (G i s)

/-- `(st, t, d)`: `t ≤ bound` steps of a hash chain on the `n` words `st` in place, with `k` words of data `d`
    that every step reads. `G d i` is the step `i`. -/
def chainC (n k bound stack : Nat) (G : List Word → Nat → List Word → List Word) : Contract where
  args := [.ptr, .len, .ptr]
  regions := [⟨0, fun _ => n, .readWrite⟩, ⟨2, fun _ => k, .read⟩]
  overlap _ _ := .apart
  stack
  dom x _ := (x 1).toNat ≤ bound
  res := .none
  post x b d _ := d 0 = iter (G (b 1)) (x 1).toNat 0 (b 0)

/-- `(st, blk)`: `st = F st blk` in place, for words below `lim`; the new state has words below `lim`. -/
def blockC (n k lim stack : Nat) (F : List Word → List Word → List Word) : Contract where
  args := [.ptr, .ptr]
  regions := [⟨0, fun _ => n, .readWrite⟩, ⟨1, fun _ => k, .read⟩]
  overlap _ _ := .apart
  stack
  dom _ b := (∀ w ∈ b 0, w.toNat < lim) ∧ ∀ w ∈ b 1, w.toNat < lim
  res := .none
  post _ b d _ := d 0 = F (b 0) (b 1) ∧ ∀ w ∈ d 0, w.toNat < lim

/-- The block step of SHA-256: one 32-bit word in each 64-bit word, the upper half 0. -/
def sha256C (stack : Nat) (F : List Word → List Word → List Word) : Contract := blockC 8 16 (2 ^ 32) stack F

/-! The regions of each contract have pointer arguments. -/

example (s : Nat) : (addC s).Wf := by simp [addC, Contract.Wf]
example (s : Nat) : (mulC s).Wf := by simp [mulC, Contract.Wf]
example (n s : Nat) (F) : (permC n s F).Wf := by simp [permC, Contract.Wf]
example (n k b s : Nat) (G) : (chainC n k b s G).Wf := by simp [chainC, Contract.Wf]
example (n k l s : Nat) (F) : (blockC n k l s F).Wf := by simp [blockC, Contract.Wf]

end PureVeir.Link
