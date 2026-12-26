module

public import PureVeir.Proof.Mpn.Rules
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation
import all Veir.Data.LLVM.Int.Basic
import all Veir.Data.LLVM.Ptr.Basic

/-!
# A loop over limbs with a carry

`scanFn name step`: `name(rp, sp, n, c)` reads the words `sp[0..n]` from low to high, writes one
word per word read to `rp`, and passes a carry; the operations `step` compute the word `s` and the
next carry `cy2` from the word `x` and the carry `cy`. `scan g` is its meaning on lists, for the
function `g` that `step` computes (`StepOps`). `scan_spec` is the specification, for every number of
words: the result words, the last carry, and every other byte unchanged. The source and the result
may be the same array.

`incrFn` and `decrFn` (carry and borrow propagation, `incr` and `decr` of `Glue.lean`) are instances.
-/

@[expose] public section

namespace PureVeir.Proof.Mpn

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof

variable {T : MTy → TypeAttr} {call : CallOracle}

/-! ## On lists -/

/-- `g x c` is the result word and the next carry. -/
def scan (g : Nat → Nat → Nat × Nat) : List Nat → Nat → List Nat × Nat
  | [], c => ([], c)
  | x :: xs, c => ((g x c).1 :: (scan g xs (g x c).2).1, (scan g xs (g x c).2).2)

theorem scan_snoc (g : Nat → Nat → Nat × Nat) (y : Nat) : ∀ (xs : List Nat) (c : Nat),
    scan g (xs ++ [y]) c =
      ((scan g xs c).1 ++ [(g y (scan g xs c).2).1], (g y (scan g xs c).2).2)
  | [], c => rfl
  | x :: xs, c => by
    rw [List.cons_append, scan, scan_snoc g y xs]; rfl

theorem scan_length (g : Nat → Nat → Nat × Nat) : ∀ (xs : List Nat) (c : Nat),
    (scan g xs c).1.length = xs.length
  | [], _ => rfl
  | x :: xs, c => by rw [scan, List.length_cons, scan_length g xs, List.length_cons]

def incrStep (x c : Nat) : Nat × Nat := ((x + c) % 2 ^ 64, (x + c) / 2 ^ 64)
def decrStep (x b : Nat) : Nat × Nat := ((x + 2 ^ 64 - b) % 2 ^ 64, if x < b then 1 else 0)

theorem scan_incr : ∀ (xs : List Nat) (c : Nat), scan incrStep xs c = incr xs c
  | [], _ => rfl
  | x :: xs, c => by rw [scan, incr, incrStep, scan_incr xs]

theorem scan_decr : ∀ (xs : List Nat) (c : Nat), scan decrStep xs c = decr xs c
  | [], _ => rfl
  | x :: xs, c => by rw [scan, decr, decrStep, scan_decr xs]

/-! ## The function -/

def scanEntry : MBlock :=
  { label := "entry", args := [("rp", .ptr), ("sp", .ptr), ("n", .i 64), ("c", .i 64)],
    ops := #[.const "c0" (.i 64) 0],
    term := .br "head" [("c0", .i 64), ("c", .i 64)] }

def scanHead : MBlock :=
  { label := "head", args := [("i", .i 64), ("cy", .i 64)],
    ops := #[.icmp "d" 0 (.i 64) "i" "n"],
    term := .condBr "d" "done" [] "body" [] }

/-- The load of the word `i`. -/
def scanPre : List MOp :=
  [.const "c8" (.i 64) 8, .binop "o" "mul" (.i 64) "c8" "i", .gepDyn "q" "sp" "o",
    .load "x" (.i 64) "q"]

/-- The store of the word `i`, and the next index. -/
def scanPost : List MOp :=
  [.gepDyn "r" "rp" "o", .store "s" (.i 64) "r", .const "c1" (.i 64) 1,
    .binop "i1" "add" (.i 64) "i" "c1"]

def scanBody (step : List MOp) : MBlock :=
  { label := "body", args := [],
    ops := (scanPre ++ (step ++ scanPost)).toArray,
    term := .br "head" [("i1", .i 64), ("cy2", .i 64)] }

def scanDone : MBlock := { label := "done", args := [], ops := #[], term := .ret ("cy", .i 64) }

/-- `name(rp, sp, n, c)`: the loop; it returns the last carry. -/
def scanFn (name : String) (step : List MOp) : MFunc :=
  { name := name, params := [.ptr, .ptr, .i 64, .i 64], ret := .i 64,
    blocks := [scanEntry, scanHead, scanBody step, scanDone] }

/-- The operations `step` compute `g` on words `x` and carries with `P`, in the registers `s` and
    `cy2`, and keep the registers of the loop. -/
def StepOps (T : MTy → TypeAttr) (call : CallOracle) (step : List MOp) (P : Nat → Prop)
    (g : Nat → Nat → Nat × Nat) : Prop :=
  ∀ (regs : Regs) (m : MemoryState) (x c : Nat), regs "x" = some (argWord x) →
    regs "cy" = some (argWord c) → x < 2 ^ 64 → P c →
    ∃ regs', execOps T call step (regs, m) = .ok (regs', m) ∧ regs' "s" = some (argWord (g x c).1) ∧
      regs' "cy2" = some (argWord (g x c).2) ∧
      ∀ t ∈ ["rp", "sp", "n", "i", "o"], regs' t = regs t

/-- The specification of the loop, for a function `f` of `(rp, sp, n, c)`. -/
def ScanSpec (g : Nat → Nat → Nat × Nat) (P : Nat → Prop) (f : Ext) : Prop :=
  ∀ (m : MemoryState) (rp sp n c : Nat) (xs : List Nat), HeapInv m → NLA m → xs.length = n →
    WordsAt m sp xs → LiveHolds m rp (8 * n) → BelowOrPast rp sp n → P c →
    OkOrFail (f #[argPtr rp, argPtr sp, argWord n, argWord c] m) fun r =>
      r.2 = #[argWord (scan g xs c).2] ∧ Writes m r.1 rp (8 * n) ∧ WordsAt r.1 rp (scan g xs c).1

/-- The invariant of the loop: `k` words are left. -/
structure ScanInv (g : Nat → Nat → Nat × Nat) (P : Nat → Prop) (m₀ : MemoryState)
    (rp sp n c : Nat) (xs : List Nat) (k : Nat) (regs : Regs) (m : MemoryState) : Prop where
  rrp : regs "rp" = some (argPtr rp)
  rsp : regs "sp" = some (argPtr sp)
  rn : regs "n" = some (argWord n)
  le : k ≤ n
  ri : regs "i" = some (argWord (n - k))
  rcy : regs "cy" = some (argWord (scan g (xs.take (n - k)) c).2)
  carry : P (scan g (xs.take (n - k)) c).2
  filled : Filled m₀ m rp n (scan g (xs.take (n - k)) c).1

/-- **The specification of the loop, for every number of words.** -/
theorem scan_spec {sg : IntegerType.Signedness} (hT : (T (.i 64)).val = .integerType ⟨64, sg⟩)
    {step : List MOp} {P : Nat → Prop} {g : Nat → Nat → Nat × Nat}
    (hstep : StepOps T call step P g)
    (hP : ∀ x c, x < 2 ^ 64 → P c → (g x c).1 < 2 ^ 64 ∧ P (g x c).2) (name : String) (F : Nat) :
    ScanSpec g P (runFuncCFG T call F (scanFn name step)) := by
  intro m rp sp n c xs hinv hnla hl hs hr ho hc
  have hn : n < 2 ^ 61 := by have := hs.1.lt; omega
  refine Safe.func (b := scanEntry) (rest := [scanHead, scanBody step, scanDone]) rfl rfl
    (P := fun r => r.2 = #[argWord (scan g xs c).2] ∧ Writes m r.1 rp (8 * n) ∧
      WordsAt r.1 rp (scan g xs c).1) ?_ F
  have hb1 : blockOf (scanFn name step).blocks "head" = some scanHead := rfl
  have hb2 : blockOf (scanFn name step).blocks "body" = some (scanBody step) := rfl
  have hb3 : blockOf (scanFn name step).blocks "done" = some scanDone := rfl
  have hloop := Safe.loop (T := T) (call := call) (bs := (scanFn name step).blocks)
    (Q := fun r => #[r.1] = #[argWord (scan g xs c).2] ∧ Writes m (r.2.popFrame m.depth) rp (8 * n) ∧
      WordsAt (r.2.popFrame m.depth) rp (scan g xs c).1)
    (ops := scanHead.ops.toList) (term := scanHead.term)
    (I := ScanInv g P (enter m) rp sp n c xs) ?_ ?_
  · -- the entry
    refine Safe.step ?_
    simp only [scanEntry]
    run_ops [bindArgs]
    refine .ok ?_
    simp only [Exits, Enters, hb1, scanHead]
    run_ops [Option.map_some]
    refine hloop n _ _ ⟨?_, ?_, ?_, Nat.le_refl _, ?_, ?_, ?_, ?_⟩
    all_goals simp only [Nat.sub_self, List.take_zero, scan]
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact hc
    · exact Filled.start hr
  · -- the end
    intro regs m' h
    refine Safe.step ?_
    have h1 := h.ri
    have h2 := h.rcy
    have h3 := h.filled
    rw [Nat.sub_zero] at h1 h2 h3
    rw [← hl, List.take_length] at h2 h3
    simp only [scanHead]
    run_ops [h1, h.rn, word_eq (show n < 2 ^ 64 by omega) (show n < 2 ^ 64 by omega)]
    refine .ok ⟨n = n, inferInstance, ?_, fun _ => ?_, fun h => absurd rfl h⟩
    · simp [Regs.set, argBit]
    · simp only [Enters, hb3, scanDone]
      run_ops []
      refine Safe.step (.ok ⟨argWord (scan g xs c).2, ?_, rfl, ?_, ?_⟩)
      · run_ops [h2]
      · have := h3.writes
        rw [scan_length, hl] at this
        exact writes_return hnla this
      · exact h3.words.popFrame hnla h3.writes
  · -- one word
    intro k ih regs m' h
    refine Safe.step ?_
    have hle := h.le
    have hi : n - (k + 1) < n := by omega
    have hsl := scan_length g (xs.take (n - (k + 1))) c
    rw [List.length_take, Nat.min_eq_left (by omega)] at hsl
    simp only [scanHead]
    run_ops [h.ri, h.rn, word_eq (show n - (k + 1) < 2 ^ 64 by omega) (show n < 2 ^ 64 by omega)]
    refine .ok ⟨n - (k + 1) = n, inferInstance, ?_, fun h => absurd h (by omega), fun _ => ?_⟩
    · simp [Regs.set, argBit]
    simp only [Enters, hb2]
    run_ops [scanBody]
    refine Safe.step ?_
    -- the word read
    have hsrc := h.filled.source hs.enter hl ho
    rw [hsl] at hsrc
    have hx : xs[n - (k + 1)] < 2 ^ 64 := hs.2.1 _ (List.getElem_mem (by omega))
    have hld := load_limb hT (h.filled.writes.heapInv (heapInv_depth hinv _)) hsrc (k := 0)
      (by rw [List.length_drop]; omega)
    simp only [Nat.mul_zero, Nat.add_zero, List.getElem_drop] at hld
    rw [execOps_append]
    run_ops [scanPre, h.rsp, h.ri, hld]
    -- the step
    rw [execOps_append]
    generalize hR : Regs.set (Regs.set _ "q" _) "x" _ = R
    have q1 : R "x" = some (argWord xs[n - (k + 1)]) := by rw [← hR]; rfl
    have q2 : R "cy" = some (argWord (scan g (xs.take (n - (k + 1))) c).2) := by
      rw [← hR]; exact h.rcy
    have q3 : R "rp" = some (argPtr rp) := by rw [← hR]; exact h.rrp
    have q4 : R "sp" = some (argPtr sp) := by rw [← hR]; exact h.rsp
    have q5 : R "n" = some (argWord n) := by rw [← hR]; exact h.rn
    have q6 : R "i" = some (argWord (n - (k + 1))) := by rw [← hR]; exact h.ri
    have q7 : R "o" = some (argWord (8 * (n - (k + 1)))) := by rw [← hR]; rfl
    clear hR
    obtain ⟨regs', e1, e2, e3, e4⟩ := hstep R m' _ _ q1 q2 hx h.carry
    rw [e1, Interp.bind_ok]
    obtain ⟨hw1, hw2⟩ := hP _ _ hx h.carry
    -- the store
    obtain ⟨m1, hst, hf⟩ := h.filled.snoc (heapInv_depth hinv _) (by rw [hsl]; exact hi) hw1
    rw [hsl] at hst
    have r1 := (e4 "rp" (by simp)).trans q3
    have r2 := (e4 "o" (by simp)).trans q7
    have r3 := (e4 "i" (by simp)).trans q6
    simp only [argWord] at hst
    run_ops [scanPost, r1, r2, r3, e2, hst]
    refine .ok ?_
    simp only [Exits, Enters, hb1]
    run_ops [e3, scanHead, Option.map_some]
    have htk : xs.take (n - k) = xs.take (n - (k + 1)) ++ [xs[n - (k + 1)]] := by
      rw [show n - k = n - (k + 1) + 1 by omega, List.take_succ_eq_append_getElem (by omega)]
    have hsn := scan_snoc g xs[n - (k + 1)] (xs.take (n - (k + 1))) c
    rw [← htk] at hsn
    refine ih _ _ ⟨?_, ?_, ?_, by omega, ?_, ?_, ?_, ?_⟩
    · run_ops [r1]
    · run_ops [(e4 "sp" (by simp)).trans q4]
    · run_ops [(e4 "n" (by simp)).trans q5]
    · run_ops []; rw [show n - k = n - (k + 1) + 1 by omega]
    · rw [hsn]; run_ops []
    · rw [hsn]; exact hw2
    · rw [hsn]; exact hf

/-! ## Carry and borrow propagation -/

def incrOps : List MOp :=
  [.binop "s" "add" (.i 64) "x" "cy", .icmp "k" 6 (.i 64) "s" "x",
    .cast "cy2" "zext" (.i 1) (.i 64) "k"]

def decrOps : List MOp :=
  [.binop "s" "sub" (.i 64) "x" "cy", .icmp "k" 6 (.i 64) "x" "cy",
    .cast "cy2" "zext" (.i 1) (.i 64) "k"]

/-- `pg_limbs_incr(rp, sp, n, c)`: `rp[0..n] = sp[0..n] + c`, the carry returned. -/
def incrFn : MFunc := scanFn "pg_limbs_incr" incrOps
/-- `pg_limbs_decr(rp, sp, n, b)`: `rp[0..n] = sp[0..n] - b`, the borrow returned. -/
def decrFn : MFunc := scanFn "pg_limbs_decr" decrOps

theorem word_mod (n : Nat) : BitVec.ofNat 64 (n % 2 ^ 64) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat, Nat.mod_mod]

theorem incr_stepOps : StepOps T call incrOps (· ≤ 1) incrStep := by
  intro regs m x c hx hc hx64 hc1
  have h1 := word_ult (x := (x + c) % 2 ^ 64) (y := x) (Nat.mod_lt _ (by decide)) hx64
  rw [word_mod] at h1
  have h2 : (if (x + c) % 2 ^ 64 < x then 1 else 0) = (x + c) / 2 ^ 64 := by split <;> omega
  have h3 := word_zext ((x + c) % 2 ^ 64 < x) (by decide)
  rw [h2] at h3
  refine ⟨_, by run_ops [incrOps, hx, hc, h1, h3, Nat.reduceLT]; rfl, ?_, ?_, ?_⟩
  · run_ops [incrStep, word_mod]
  · run_ops [incrStep]
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl <;> run_ops []

theorem decr_stepOps : StepOps T call decrOps (· ≤ 1) decrStep := by
  intro regs m x c hx hc hx64 hc1
  have h1 := word_ult (x := x) (y := c) hx64 (by omega)
  have h2 := word_sub_wrap (x := x) (y := c) (by omega)
  refine ⟨_, by run_ops [decrOps, hx, hc, h1, h2, Nat.reduceLT]; rfl, ?_, ?_, ?_⟩
  · run_ops [decrStep]
  · run_ops [decrStep]
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl <;> run_ops []

/-- **Carry propagation**, for every number of words. -/
theorem incrFn_spec {sg : IntegerType.Signedness} (hT : (T (.i 64)).val = .integerType ⟨64, sg⟩)
    (F : Nat) : ScanSpec incrStep (· ≤ 1) (runFuncCFG T call F incrFn) :=
  scan_spec hT incr_stepOps (fun x c hx hc =>
    ⟨Nat.mod_lt _ (by decide), by simp only [incrStep]; omega⟩) _ F

/-- **Borrow propagation**, for every number of words. -/
theorem decrFn_spec {sg : IntegerType.Signedness} (hT : (T (.i 64)).val = .integerType ⟨64, sg⟩)
    (F : Nat) : ScanSpec decrStep (· ≤ 1) (runFuncCFG T call F decrFn) :=
  scan_spec hT decr_stepOps (fun x c hx hc =>
    ⟨Nat.mod_lt _ (by decide), by simp only [decrStep]; split <;> omega⟩) _ F

end PureVeir.Proof.Mpn
