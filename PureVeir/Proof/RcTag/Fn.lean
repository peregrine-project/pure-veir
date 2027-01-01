module

public import PureVeir.Proof.NatTag
public import PureVeir.Proof.RcBorrow.RenRun
import all Veir.Interpreter.Memory
import all Veir.Data.LLVM.Int.Basic
import all Veir.Data.LLVM.Ptr.Basic
import all PureVeir.Compiler.Mlir
import all Lean.Compiler.LCNF.Basic

/-!
# The `Nat` functions on tagged words refine the present ones

`natTagLit_ref`: for every builtin of both tables, every oracle, every fuel, every memory and **all
arguments**, a run of the function on the tagged words (`natTagLit`, `Compiler/NatTag.lean`) fails or is
the run of the present function (`primLit`). So the replacement of the functions keeps every
`OkOrFail` theorem on a knot, for every chain of counts (`RcTag/Knot.lean`), and needs no specification
of the builtins and no fact on the runtime.

The converse is false: `Nat.sub` on the words runs one block more, so at the fuel 4 it fails where the
present function returns.
-/

@[expose] public section

namespace PureVeir.Proof.RcTag

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

/-- Every odd address is the box of a number below `2^63`. -/
theorem box_of_odd {p : Pointer} (h : p.address.toNat % 2 = 1) :
    ∃ a, p.address.toNat = 2 * a + 1 ∧ a < 2 ^ 63 :=
  ⟨p.address.toNat / 2, by omega, by have := p.address.toNat_lt; omega⟩

/-- `ptrtoint` of a value that is not a pointer fails. -/
theorem ptrtoint_none {v : RuntimeValue} (h : ∀ x, v ≠ .addr x) (m : MemoryState) :
    castSem m "ptrtoint" .ptr (.i 64) v = none := by
  cases v with
  | addr x => exact absurd rfl (h x)
  | _ => rfl

section
variable (T : MTy → TypeAttr) (call : CallOracle)

/-- The first block at a first argument that is not a pointer. -/
theorem entry_bad1 {fn : MFunc} {r : List MBlock} (hf : fn.blocks = natEntry :: r) {v : RuntimeValue}
    (h : ∀ x, v ≠ .addr x) (w : RuntimeValue) (k : Nat) (m : MemoryState) :
    runFuncCFG T call (k + 1) fn #[v, w] m = .fail none := by
  simp only [runFuncCFG, hf]
  simp [natEntry, bindArgs, runFrom, execOps, execOp, Regs.set, ptrtoint_none h]

theorem entry_bad2 {fn : MFunc} {r : List MBlock} (hf : fn.blocks = natEntry :: r) {w : RuntimeValue}
    (h : ∀ x, w ≠ .addr x) (v : LLVM.Ptr) (k : Nat) (m : MemoryState) :
    runFuncCFG T call (k + 1) fn #[.addr v, w] m = .fail none := by
  have hc : ∀ m : MemoryState, castSem m "ptrtoint" .ptr (.i 64) (.addr v) = some (.int 64 v.toInt) :=
    fun _ => rfl
  simp only [runFuncCFG, hf]
  simp [natEntry, bindArgs, runFrom, execOps, execOp, Regs.set, ptrtoint_none h, hc]

theorem entry_poison1 {fn : MFunc} {r : List MBlock} (hf : fn.blocks = natEntry :: r) (y : LLVM.Ptr)
    (k : Nat) (m : MemoryState) :
    runFuncCFG T call (k + 1) fn #[.addr .poison, .addr y] m = .ub none := by
  simp only [runFuncCFG, hf]
  cases y <;>
  simp [natEntry, bindArgs, runFrom, execOps, execOp, Regs.int, Regs.set, castSem, binopSem,
    LLVM.Ptr.toInt, LLVM.Int.and, LLVM.Int.icmp, Id.run,
    show LLVM.IntPred.fromNat 0 = some .eq from rfl]

theorem entry_poison2 {fn : MFunc} {r : List MBlock} (hf : fn.blocks = natEntry :: r) (p : Pointer)
    (k : Nat) (m : MemoryState) :
    runFuncCFG T call (k + 1) fn #[.addr (.val p), .addr .poison] m = .ub none := by
  simp only [runFuncCFG, hf]
  simp [natEntry, bindArgs, runFrom, execOps, execOp, Regs.int, Regs.set, castSem, binopSem,
    LLVM.Ptr.toInt, LLVM.Int.and, LLVM.Int.icmp, Id.run,
    show LLVM.IntPred.fromNat 0 = some .eq from rfl]

theorem entry_big1 {fn : MFunc} {rty : MTy} {g : String} {r : List MBlock}
    (hf : fn.blocks = natEntry :: natBig rty g :: r) {p q : Pointer}
    (hod : ¬ (p.address.toNat % 2 = 1 ∧ q.address.toNat % 2 = 1)) (m : MemoryState) :
    runFuncCFG T call 1 fn #[.addr (.val p), .addr (.val q)] m = .fail none := by
  simp only [runFuncCFG, hf]
  simp [natEntry, natBig, bindArgs, runFrom, execOps, execOp, Regs.int, blockOf, bindInto,
    Regs.set, castSem, binopSem, LLVM.Ptr.toInt, LLVM.Int.and, LLVM.Int.icmp, Id.run,
    toBitVec_and2_one_even hod, show LLVM.IntPred.fromNat 0 = some .eq from rfl, LLVM.IntPred.eval]

/-- A function whose first two blocks are those of the binary builtins: refinement at two boxes gives
    refinement at all arguments. -/
theorem ref_of_boxes {fT fn : MFunc} {rty : MTy} {g : String} {bT bn : List MBlock}
    (hT : fT.blocks = natEntry :: natBig rty g :: bT) (hn : fn.blocks = natEntry :: natBig rty g :: bn)
    (k : Nat) (m : MemoryState)
    (h : ∀ (p q : Pointer) (a b : Nat), p.address.toNat = 2 * a + 1 → q.address.toNat = 2 * b + 1 →
      a < 2 ^ 63 → b < 2 ^ 63 →
      RefR Eq (runFuncCFG T call k fT #[.addr (.val p), .addr (.val q)] m)
        (runFuncCFG T call k fn #[.addr (.val p), .addr (.val q)] m)) (args : Array RuntimeValue) :
    RefR Eq (runFuncCFG T call k fT args m) (runFuncCFG T call k fn args m) := by
  cases k with
  | zero =>
    obtain ⟨e, he⟩ := runFuncCFG_zero T call fT args m
    rw [he]; exact trivial
  | succ k =>
  obtain ⟨l⟩ := args
  match l with
  | [] | [_] | _ :: _ :: _ :: _ =>
    unfold runFuncCFG
    rw [hT]
    exact trivial
  | [v, w] =>
  by_cases hv : ∃ x, v = .addr x
  case neg =>
    show RefR Eq (runFuncCFG T call (k + 1) fT #[v, w] m) _
    rw [entry_bad1 T call hT (fun x hx => hv ⟨x, hx⟩)]
    exact trivial
  obtain ⟨x, rfl⟩ := hv
  by_cases hw : ∃ y, w = .addr y
  case neg =>
    show RefR Eq (runFuncCFG T call (k + 1) fT #[.addr x, w] m) _
    rw [entry_bad2 T call hT (fun x hx => hw ⟨x, hx⟩)]
    exact trivial
  obtain ⟨y, rfl⟩ := hw
  show RefR Eq (runFuncCFG T call (k + 1) fT #[.addr x, .addr y] m)
    (runFuncCFG T call (k + 1) fn #[.addr x, .addr y] m)
  match x, y with
  | .poison, y =>
    rw [entry_poison1 T call hT, entry_poison1 T call hn]; exact rfl
  | .val p, .poison =>
    rw [entry_poison2 T call hT, entry_poison2 T call hn]; exact rfl
  | .val p, .val q =>
    by_cases hod : p.address.toNat % 2 = 1 ∧ q.address.toNat % 2 = 1
    · obtain ⟨a, ha, ha'⟩ := box_of_odd hod.1
      obtain ⟨b, hb, hb'⟩ := box_of_odd hod.2
      exact h p q a b ha hb ha' hb'
    · cases k with
      | zero => rw [entry_big1 T call hT hod]; exact trivial
      | succ k =>
        rw [run_big2 T call fT rty g bT hT k m p q hod, run_big2 T call fn rty g bn hn k m p q hod]
        exact RefR.refl _

/-! ## Comparisons -/

theorem cmpT_ref (name g : String) {pred : Nat} {pr : LLVM.IntPred}
    (hpr : LLVM.IntPred.fromNat pred = some pr) (hpr' : pr = .eq ∨ pr = .ult ∨ pr = .ule) (k : Nat)
    (args : Array RuntimeValue) (m : MemoryState) :
    RefR Eq (runFuncCFG T call k (cmpFnT name pred g) args m)
      (runFuncCFG T call k (cmpFn name pred g) args m) := by
  refine ref_of_boxes T call (rty := .i 8) (g := g) rfl rfl k m (fun p q a b ha hb ha' hb' => ?_) args
  match k with
  | 0 =>
    obtain ⟨e, he⟩ := runFuncCFG_zero T call (cmpFnT name pred g) #[.addr (.val p), .addr (.val q)] m
    rw [he]; exact trivial
  | 1 =>
    have : runFuncCFG T call 1 (cmpFnT name pred g) #[.addr (.val p), .addr (.val q)] m = .fail none := by
      simp [runFuncCFG, cmpFnT, tagEntry2, tagBig2, bindArgs, runFrom, execOps, execOp, Regs.int,
        blockOf, bindInto, Regs.set, castSem, binopSem, LLVM.Ptr.toInt, LLVM.Int.and,
        LLVM.Int.icmp, Id.run, toBitVec_and_one ha hb,
        show LLVM.IntPred.fromNat 0 = some .eq from rfl, LLVM.IntPred.eval]
    rw [this]; exact trivial
  | k + 2 =>
    rw [run_cmpT T call m (k + 2) name hpr hpr' g ha hb ha' hb' (by omega)]; exact RefR.refl _

/-! ## `Nat.sub` and `Nat.add` -/

theorem retBox_eq {m : MemoryState} {n : Nat} {x y : Interp (MemoryState × Array RuntimeValue)}
    (hx : RetBox m n x) (hy : RetBox m n y) : x = y := by
  obtain ⟨p, rfl, hp⟩ := hy
  exact retBox_unique m hx rfl ⟨p, rfl, hp⟩

/-- The run fails or returns the box, and at the fuel of the present function that returns the box too. -/
theorem ref_of_retBox {x y : Interp (MemoryState × Array RuntimeValue)} {m : MemoryState} {n : Nat}
    (hx : (∃ e, x = .fail e) ∨ RetBox m n x) (hy : (∀ e, x ≠ .fail e) → RetBox m n y) : RefR Eq x y := by
  rcases hx with ⟨e, rfl⟩ | hx
  · exact trivial
  · rw [retBox_eq hx (hy fun e he => by obtain ⟨p, h, -⟩ := hx; rw [h] at he; cases he)]
    exact RefR.refl _

section
variable (m : MemoryState) {p q : Pointer} {a b : Nat}
  (ha : p.address.toNat = 2 * a + 1) (hb : q.address.toNat = 2 * b + 1)
include ha hb

set_option maxRecDepth 20000 in
/-- The present `Nat.sub` does not fail at two boxes. -/
theorem run_sub_box (ha' : a < 2 ^ 63) (hb' : b < 2 ^ 63) (k : Nat) (name : String) :
    RetBox m (a - b) (runFuncCFG T call (k + 4) (subFn name) #[.addr (.val p), .addr (.val q)] m) := by
  have hult : (BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b) = decide (a < b) := ofNat_ult ha' hb'
  have hbox := box_toNat (x := BitVec.ofNat 64 (a - b)) (by simp; omega)
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show a - b < 2 ^ 64 by omega)] at hbox
  refine retBox_of m { m with depth := m.depth + 1 } _ hbox ?_
  by_cases hlt : a < b
  · have h0 : a - b = 0 := by omega
    rw [h0]
    simp [subFn, natEntry, natBig, runFuncCFG, bindArgs, runFrom, execOps, execOp, Regs.int, blockOf,
      bindInto, Regs.set, castSem, binopSem, LLVM.Ptr.toInt, LLVM.Int.and, LLVM.Int.icmp,
      LLVM.Int.lshr, LLVM.Int.sub, LLVM.Int.or, LLVM.Int.shl, Id.run, toBitVec_and_one ha hb,
      toBitVec_lshr_one' ha, toBitVec_lshr_one' hb, show LLVM.IntPred.fromNat 0 = some .eq from rfl,
      show LLVM.IntPred.fromNat 6 = some .ult from rfl, LLVM.IntPred.eval, hult, hlt]
  · have hd : BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    simp [subFn, natEntry, natBig, runFuncCFG, bindArgs, runFrom, execOps, execOp, Regs.int, blockOf,
      bindInto, Regs.set, castSem, binopSem, LLVM.Ptr.toInt, LLVM.Int.and, LLVM.Int.icmp,
      LLVM.Int.lshr, LLVM.Int.sub, LLVM.Int.or, LLVM.Int.shl, Id.run, toBitVec_and_one ha hb,
      toBitVec_lshr_one' ha, toBitVec_lshr_one' hb, show LLVM.IntPred.fromNat 0 = some .eq from rfl,
      show LLVM.IntPred.fromNat 6 = some .ult from rfl, LLVM.IntPred.eval, hult, hlt, hd]

set_option maxRecDepth 20000 in
/-- The present `Nat.add` does not fail at two boxes with a sum below `2^63`. -/
theorem run_add_box (hab : a + b < 2 ^ 63) (k : Nat) (name : String) :
    RetBox m (a + b) (runFuncCFG T call (k + 4) (addFn name) #[.addr (.val p), .addr (.val q)] m) := by
  have hsum : BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hule : (9223372036854775808#64).ule (BitVec.ofNat 64 (a + b)) = false := by
    simp only [BitVec.ule, BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]; simp; omega
  have hbox := box_toNat (x := BitVec.ofNat 64 (a + b)) (by simp; omega)
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show a + b < 2 ^ 64 by omega)] at hbox
  refine retBox_of m { m with depth := m.depth + 1 } _ hbox ?_
  simp [runFuncCFG, addFn, natEntry, natBig, bindArgs, runFrom, execOps, execOp, Regs.int, blockOf,
    bindInto, Regs.set, castSem, binopSem, LLVM.Ptr.toInt, LLVM.Int.and, LLVM.Int.icmp,
    LLVM.Int.lshr, LLVM.Int.add, LLVM.Int.or, LLVM.Int.shl, toBitVec_and_one ha hb,
    toBitVec_lshr_one' ha, toBitVec_lshr_one' hb, Id.run,
    show LLVM.IntPred.fromNat 0 = some .eq from rfl, show LLVM.IntPred.fromNat 9 = some .uge from rfl,
    LLVM.IntPred.eval, hsum, hule]

set_option maxRecDepth 20000 in
theorem run_subT_three_one (h3 : (q.address.toBitVec == 3#64) = true) (name : String) :
    runFuncCFG T call 3 (subFnT name) #[.addr (.val p), .addr (.val q)] m = .fail none := by
  have h1 := toBitVec_and_one ha hb
  cases h0 : p.address.toBitVec == 1#64 <;>
  simp [runFuncCFG, subFnT, tagEntry2, tagBig2, tagBox, bindArgs, runFrom, execOps, execOp,
    Regs.int, blockOf, bindInto, Regs.set, castSem, binopSem, LLVM.Ptr.toInt, LLVM.Int.and,
    LLVM.Int.icmp, LLVM.Int.sub, Id.run, h1, h3, h0,
    show LLVM.IntPred.fromNat 0 = some .eq from rfl, LLVM.IntPred.eval]

set_option maxRecDepth 20000 in
theorem run_subT_three_gen (h3 : (q.address.toBitVec == 3#64) = false) (name : String) :
    runFuncCFG T call 3 (subFnT name) #[.addr (.val p), .addr (.val q)] m = .fail none := by
  have h1 := toBitVec_and_one ha hb
  cases hl : p.address.toBitVec.ult q.address.toBitVec <;>
  simp [runFuncCFG, subFnT, tagEntry2, tagBig2, tagBox, bindArgs, runFrom, execOps, execOp,
    Regs.int, blockOf, bindInto, Regs.set, castSem, binopSem, LLVM.Ptr.toInt, LLVM.Int.and,
    LLVM.Int.icmp, LLVM.Int.sub, LLVM.Int.add, Id.run, h1, h3, hl,
    show LLVM.IntPred.fromNat 0 = some .eq from rfl,
    show LLVM.IntPred.fromNat 6 = some .ult from rfl, LLVM.IntPred.eval]

/-- `Nat.sub` on the words runs at least four blocks. -/
theorem run_subT_low (k : Nat) (hk : k < 4) (name : String) :
    ∃ e, runFuncCFG T call k (subFnT name) #[.addr (.val p), .addr (.val q)] m = .fail e := by
  obtain ⟨j, hj⟩ : ∃ j, k + j = 3 := ⟨3 - k, by omega⟩
  rcases runFuncCFG_fuel_fle T call k j (subFnT name) #[.addr (.val p), .addr (.val q)] m with h | h
  · exact ⟨none, h⟩
  · rw [h, hj]
    cases h3 : q.address.toBitVec == 3#64 with
    | true => exact ⟨none, run_subT_three_one T call m ha hb h3 name⟩
    | false => exact ⟨none, run_subT_three_gen T call m ha hb h3 name⟩

set_option maxRecDepth 20000 in
theorem run_addT_two (name : String) :
    runFuncCFG T call 2 (addFnT name) #[.addr (.val p), .addr (.val q)] m = .fail none := by
  have h1 := toBitVec_and_one ha hb
  cases hl : (p.address.toBitVec - 1#64 + q.address.toBitVec).ult q.address.toBitVec <;>
  simp [runFuncCFG, addFnT, tagEntry2, tagBig2, tagBox, bindArgs, runFrom, execOps, execOp,
    Regs.int, blockOf, bindInto, Regs.set, castSem, binopSem, LLVM.Ptr.toInt, LLVM.Int.and,
    LLVM.Int.icmp, LLVM.Int.sub, LLVM.Int.add, Id.run, h1, hl,
    show LLVM.IntPred.fromNat 0 = some .eq from rfl,
    show LLVM.IntPred.fromNat 6 = some .ult from rfl, LLVM.IntPred.eval]

/-- `Nat.add` on the words runs at least three blocks. -/
theorem run_addT_low (k : Nat) (hk : k < 3) (name : String) :
    ∃ e, runFuncCFG T call k (addFnT name) #[.addr (.val p), .addr (.val q)] m = .fail e := by
  obtain ⟨j, hj⟩ : ∃ j, k + j = 2 := ⟨2 - k, by omega⟩
  rcases runFuncCFG_fuel_fle T call k j (addFnT name) #[.addr (.val p), .addr (.val q)] m with h | h
  · exact ⟨none, h⟩
  · rw [h, hj]; exact ⟨none, run_addT_two T call m ha hb name⟩

set_option maxRecDepth 20000 in
theorem run_addT_three (hab : a + b < 2 ^ 63) (name : String) :
    ∃ e, runFuncCFG T call 3 (addFnT name) #[.addr (.val p), .addr (.val q)] m = .fail e := by
  have h1 := toBitVec_and_one ha hb
  have hc := word_add_ult ha hb
  rw [decide_eq_false (by omega)] at hc
  refine ⟨none, ?_⟩
  simp [runFuncCFG, addFnT, tagEntry2, tagBig2, tagBox, bindArgs, runFrom, execOps, execOp,
    Regs.int, blockOf, bindInto, Regs.set, castSem, binopSem, LLVM.Ptr.toInt, LLVM.Int.and,
    LLVM.Int.icmp, LLVM.Int.sub, LLVM.Int.add, Id.run, h1, hc,
    show LLVM.IntPred.fromNat 0 = some .eq from rfl,
    show LLVM.IntPred.fromNat 6 = some .ult from rfl, LLVM.IntPred.eval]

end

theorem subT_ref (name : String) (k : Nat) (args : Array RuntimeValue) (m : MemoryState) :
    RefR Eq (runFuncCFG T call k (subFnT name) args m) (runFuncCFG T call k (subFn name) args m) := by
  refine ref_of_boxes T call (rty := .ptr) (g := "lean_nat_big_sub") rfl rfl k m
    (fun p q a b ha hb ha' hb' => ?_) args
  by_cases hk : k < 4
  · obtain ⟨e, he⟩ := run_subT_low T call m ha hb k hk name
    rw [he]; exact trivial
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 4 := ⟨k - 4, by omega⟩
    exact ref_of_retBox (RetBox.anyFuel T call m (fun k => run_subT T call m k name ha hb) _)
      fun _ => run_sub_box T call m ha hb ha' hb' j name

theorem addT_ref (name : String) (k : Nat) (args : Array RuntimeValue) (m : MemoryState) :
    RefR Eq (runFuncCFG T call k (addFnT name) args m) (runFuncCFG T call k (addFn name) args m) := by
  refine ref_of_boxes T call (rty := .ptr) (g := "lean_nat_big_add") rfl rfl k m
    (fun p q a b ha hb ha' hb' => ?_) args
  by_cases hk : k < 3
  · obtain ⟨e, he⟩ := run_addT_low T call m ha hb k hk name
    rw [he]; exact trivial
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
  by_cases hab : a + b < 2 ^ 63
  · cases j with
    | zero =>
      obtain ⟨e, he⟩ := run_addT_three T call m ha hb hab name
      rw [he]; exact trivial
    | succ j =>
      rw [retBox_eq (run_addT T call m j name ha hb hab) (run_add_box T call m ha hb hab j name)]
      exact RefR.refl _
  · rw [run_addT_ovf T call m j name ha hb ha' hb' (by omega)]; exact RefR.refl _

/-- **The functions on the tagged words refine the present ones** at every argument, oracle, fuel and
    memory. -/
theorem natTagLit_ref {g : Name} {fT fn : MFunc} (hT : natTagLit g = some fT) (hn : primLit g = some fn)
    (k : Nat) (args : Array RuntimeValue) (m : MemoryState) :
    RefR Eq (runFuncCFG T call k fT args m) (runFuncCFG T call k fn args m) := by
  unfold natTagLit at hT
  split at hT <;> cases hT
  · cases hn; exact cmpT_ref T call _ _ (pr := .eq) rfl (.inl rfl) k args m
  · cases hn; exact cmpT_ref T call _ _ (pr := .eq) rfl (.inl rfl) k args m
  · cases hn; exact cmpT_ref T call _ _ (pr := .ult) rfl (.inr (.inl rfl)) k args m
  · cases hn; exact cmpT_ref T call _ _ (pr := .ult) rfl (.inr (.inl rfl)) k args m
  · cases hn; exact cmpT_ref T call _ _ (pr := .ule) rfl (.inr (.inr rfl)) k args m
  · cases hn; exact cmpT_ref T call _ _ (pr := .ule) rfl (.inr (.inr rfl)) k args m
  · cases hn; exact addT_ref T call _ k args m
  · cases hn; exact subT_ref T call _ k args m
  · exact absurd hn (by simp [primLit, primLitU, natCall?])

end

end PureVeir.Proof.RcTag
