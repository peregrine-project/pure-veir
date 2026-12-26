module

public import PureVeir.Proof.Arena.Ovf
public import PureVeir.Proof.RcMul.Cnt
import all Veir.Interpreter.Memory

/-!
# The multiplication of the counted runtime in the arena

The counted runtime takes its work arrays from `pg_alloc` and returns them to `pg_free`. There are two ways
to link it to a program with the arena.

* **Its own allocator** (`pgAlloc`, `pgFreeModel`: the oracle `baseOracleC` of `RcNumRt/Code.lean`): its
  objects lie outside of the arena, and the arena is kept. `arMul_of_rtCnt`, `arMul_module`: the check of
  `arMul` removes nothing at a product below `2^63`. `arMul_module` has the premise `RcHandlers M` (the
  module's `pg_alloc` is `pgAlloc`), and the end theorems have `ArHandlers M` (it is the arena's), so the two
  do not meet in one module: a runtime with an allocator of another name needs its own shapes theorem, and
  then `arMul_of_rtCnt` applies.
* **The arena's allocator** (`raAlloc`, `raFree`): the arena is not kept in general. `raFree` reads the size
  of the block at the offset 4 of its header, and a work array has no header: the offset 4 of the array of
  `lean_nat_overflow_mul(x, y)` holds the bits 32 to 47 of `x`. `not_arInv_of_head`: when the head of a free
  list is a block that is followed by a heap cell too early, there is no `ArInv`. The run is in
  `PureVeirTest/Arena/OvfArena.lean`. When those bits are 0 the array is not freed, and `ArInv` can still
  hold: it bounds the length of a free block from below only, so a free block next to the array can cover it.
-/

@[expose] public section

namespace PureVeir.Proof.Arena

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure
open PureVeir.Proof.RcMain.Free (NumM RtCnt)
open PureVeir.Proof.RcLink PureVeir.Proof.Mpn.Cnt
open PureVeir.Proof.Mpn (KernelRuns)

/-- **The check of the arena removes nothing from a runtime with the contract `RtCnt`** at a product below
    `2^63`: both fail, or the arena's answer is the linked function. -/
theorem arMul_of_rtCnt [NumM] (ht : NumM.tidy) {N : NatRep} {E : CallOracle} (hC : RtCnt N E)
    (hE : OracleNLA E) {m : MemoryState} (hinv : HeapInv m) (hnla : NLA m) {x y : BitVec 64}
    (hs : x.toNat * y.toNat < 2 ^ 63) :
    letI : OvfRt := ⟨E (sym "lean_nat_overflow_mul")⟩
    (∃ e, E (sym "lean_nat_overflow_mul") #[.int 64 (.val x), .int 64 (.val y)] m = .fail e ∧
      arMul #[.int 64 (.val x), .int 64 (.val y)] m = .fail none) ∨
    arMul #[.int 64 (.val x), .int 64 (.val y)] m =
      E (sym "lean_nat_overflow_mul") #[.int 64 (.val x), .int 64 (.val y)] m :=
  letI : OvfRt := ⟨E (sym "lean_nat_overflow_mul")⟩
  arMul_eq ((ovfRes_of_rtCnt ht hC hE hinv hnla hs).mono fun _ => .of_ovfRes)

/-- **The arena's answer in a module with the counted runtime**: at a product below `2^63`, the runtime fails
    at the fuel `F`, or the arena's answer is its result. -/
theorem arMul_module {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {T : MTy → TypeAttr} (hT : TOK T)
    (hM : RcHandlers M) (hrun : RcMain.Free.CntLink.cntShapesB M T = true)
    (hK : KernelRuns (interpretSym M)) (F : Nat) {m : MemoryState} {x y : BitVec 64} (hinv : HeapInv m)
    (hnla : NLA m) (hs : x.toNat * y.toNat < 2 ^ 63) :
    OkOrFail (RcMain.Free.CntLink.moduleCnt M T F (sym "lean_nat_overflow_mul")
        #[.int 64 (.val x), .int 64 (.val y)] m)
      fun r => @arMul (ovfOf M) #[.int 64 (.val x), .int 64 (.val y)] m = .ok r ∧
        OvfResA #[.int 64 (.val x), .int 64 (.val y)] m r :=
  (ovfRt_module hT hM hrun hK F hinv hnla hs).mono fun r ⟨h1, h2⟩ =>
    ⟨(@arMul_iff (ovfOf M) _ _ _).mpr ⟨@ovfRt_le (ovfOf M) _ _ _ h1, .of_ovfRes h2⟩, .of_ovfRes h2⟩

/-- A stored word is unique. -/
theorem wordAt_unique {m : MemoryState} {a w w' : Nat} (h : WordAt m a w) (h' : WordAt m a w') : w = w' := by
  have hb : ∀ i, i < 8 → (w / 2 ^ (8 * i)) % 256 = (w' / 2 ^ (8 * i)) % 256 := by
    intro i hi
    have e1 := h.2.2 i (by simpa using hi)
    have e2 := h'.2.2 i (by simpa using hi)
    rw [e1] at e2
    simp only [leBytes_getElem] at e2
    injection e2 with e3
    have := congrArg UInt8.toNat e3
    simpa [UInt8.toNat_ofNat] using this
  have key : ∀ n, n ≤ 8 → w % 2 ^ (8 * n) = w' % 2 ^ (8 * n) := by
    intro n
    induction n with
    | zero => intro _; simp [Nat.mod_one]
    | succ n ih =>
      intro hn
      have e : 2 ^ (8 * (n + 1)) = 2 ^ (8 * n) * 256 := by rw [Nat.mul_succ, Nat.pow_add]
      rw [e, Nat.mod_mul, Nat.mod_mul, ih (by omega), hb n (by omega)]
  have h1 := key 8 (Nat.le_refl _)
  rwa [Nat.mod_eq_of_lt h.1, Nat.mod_eq_of_lt h'.1] at h1

/-- **No invariant when a block is on the list of a larger class**: the head `a` of the list of class `k`
    is the address of a heap cell, or less than `8 * k` bytes below one. -/
theorem not_arInv_of_head {lo hi : Nat} {L : List Cell} {m : MemoryState} {k a : Nat} {c : Cell}
    (hk : k < allocClasses) (ha : WordAt m (freeSlot k) a) (h0 : a ≠ 0) (hc : c ∈ L) (hf : c.af = none)
    (h1 : a ≤ c.y) (h2 : c.y < a + 8 * k) : ¬ ArInv lo hi L m := by
  rintro ⟨p, B, F, h⟩
  obtain ⟨a', ha', hl⟩ := h.slots k hk
  obtain rfl : a = a' := wordAt_unique ha ha'
  generalize hF : F.filter (·.1 = k) = G at hl
  cases G with
  | nil => exact h0 hl
  | cons x G =>
    obtain ⟨hx, hxk⟩ := List.mem_filter.1 (hF ▸ List.mem_cons_self : x ∈ F.filter (·.1 = k))
    have h3 : a = x.2.1 := hl.1
    have h4 := (h.node x hx).2.1
    have h5 := h.heap_node hc hf hx
    have h6 := h.cells c hc hf
    have h7 : x.1 = k := by simpa using hxk
    omega

end PureVeir.Proof.Arena
