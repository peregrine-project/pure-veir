module

public import PureVeir.Proof.PrimSpec
import all Veir.Data.LLVM.Int.Basic
import all Veir.Data.LLVM.Ptr.Basic
import all Veir.Interpreter.Memory

/-!
# Specifications of the `Nat` arithmetic builtins

`Nat.add`, `Nat.sub`, `Nat.mul`, `Nat.div`, `Nat.mod`, `Nat.shiftRight`: the emitted functions
(`addFn`, …, written out as `compileBuiltin` emits them) unbox the two arguments, compute on
64-bit integers, and box the result (`shl`, `or`, `inttoptr`). An argument that is not a box goes
to the runtime's `lean_nat_big_*` (`big2_natFn`); `Nat.add` calls `lean_big_usize_to_nat` when
the sum is `2^63` or more (`run_add_ovf`), `Nat.mul` calls `lean_nat_overflow_mul` when a factor
is `2^31` or more (`run_mul_ovf`); there the result is the runtime's, by its model (`RtModels`).
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

theorem ptrFromInt_val (m : MemoryState) (v : BitVec 64) :
    ∃ p : Pointer, m.ptrFromInt (.val v) = .val p ∧ p.address.toNat = v.toNat := by
  refine ⟨_, rfl, ?_⟩
  simp [MemoryState.decode]

theorem box_toNat {x : BitVec 64} (h : x.toNat < 2 ^ 63) :
    ((x <<< 1) ||| 1#64).toNat = 2 * x.toNat + 1 := by
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft]
  rw [show (1#64).toNat = 1 from rfl, Nat.shiftLeft_eq, Nat.pow_one,
    Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
  exact (Nat.two_pow_add_eq_or_of_lt (b := 1) (i := 1) (by decide) x.toNat).symm

/-- The function the emitter emits for `Nat.add`. -/
def addFn (name : String) : MFunc :=
  { name := name, params := [.ptr, .ptr], ret := .ptr,
    blocks := [
      natEntry, natBig .ptr "lean_nat_big_add",
      { label := "small", args := [],
        ops := #[.binop "v9" "lshr" (.i 64) "v2" "c4",
                 .binop "v10" "lshr" (.i 64) "v3" "c4",
                 .const "c11" (.i 64) 0,
                 .binop "v12" "add" (.i 64) "v9" "v10",
                 .const "c13" (.i 64) 9223372036854775808,
                 .icmp "v14" 9 (.i 64) "v12" "c13"],
        term := .condBr "v14" "ovf" [] "fits" [] },
      { label := "ovf", args := [],
        ops := #[.call "v15" .ptr "lean_big_usize_to_nat" [("v12", .i 64)]],
        term := .ret ("v15", .ptr) },
      { label := "fits", args := [], ops := #[], term := .br "box" [("v12", .i 64)] },
      { label := "box", args := [("n", .i 64)],
        ops := #[.binop "v16" "shl" (.i 64) "n" "c4",
                 .binop "v17" "or" (.i 64) "v16" "c4",
                 .cast "v18" "inttoptr" (.i 64) .ptr "v17"],
        term := .ret ("v18", .ptr) }] }

set_option maxRecDepth 20000 in
theorem run_add (T : MTy → TypeAttr) (call : CallOracle) (k : Nat) (name : String)
    (m : MemoryState) {p q : Pointer} {a b : Nat}
    (ha : p.address.toNat = 2 * a + 1) (hb : q.address.toNat = 2 * b + 1)
    (ha' : a < 2 ^ 63) (hb' : b < 2 ^ 63) (hab : a + b < 2 ^ 63) :
    ∃ e, runFuncCFG T call (k + 4) (addFn name) #[.addr (.val p), .addr (.val q)] m = e ∧
      OkOrFail e fun r => r.1 = ({ m with depth := m.depth + 1 } : MemoryState).popFrame m.depth ∧
        ∃ p' : Pointer, r.2 = #[.addr (.val p')] ∧ p'.address.toNat = 2 * (a + b) + 1 := by
  refine ⟨_, rfl, ?_⟩
  have hsum : BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hule : (9223372036854775808#64).ule (BitVec.ofNat 64 (a + b)) = false := by
    simp only [BitVec.ule, BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]; simp; omega
  have hbox := box_toNat (x := BitVec.ofNat 64 (a + b)) (by simp; omega)
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show a + b < 2 ^ 64 by omega)] at hbox
  simp [runFuncCFG, addFn, natEntry, natBig, bindArgs, runFrom, execOps, execOp, Regs.int, blockOf, bindInto, Regs.set,
    castSem, binopSem, LLVM.Ptr.toInt, LLVM.Int.and, LLVM.Int.icmp, LLVM.Int.lshr, LLVM.Int.add,
    LLVM.Int.shl, LLVM.Int.or,
    toBitVec_and_one ha hb, toBitVec_lshr_one' ha, toBitVec_lshr_one' hb, Id.run,
    show LLVM.IntPred.fromNat 0 = some .eq from rfl, show LLVM.IntPred.fromNat 9 = some .uge from rfl,
    LLVM.IntPred.eval, hsum, hule, OkOrFail, MemoryState.ptrFromInt, MemoryState.decode]
  have e1 : UInt64.toNat (OfNat.ofNat (a + b)) = (a + b) % 18446744073709551616 := UInt64.toNat_ofNat
  have e2 : UInt64.toNat (OfNat.ofNat 1) = 1 := rfl
  rw [e1, e2]; simpa using hbox

set_option maxRecDepth 20000 in
theorem run_add_low (T : MTy → TypeAttr) (call : CallOracle) (k : Nat) (hk : k < 3) (name : String)
    (m : MemoryState) {p q : Pointer} {a b : Nat}
    (ha : p.address.toNat = 2 * a + 1) (hb : q.address.toNat = 2 * b + 1) :
    ∃ e, runFuncCFG T call k (addFn name) #[.addr (.val p), .addr (.val q)] m = .fail e := by
  match k, hk with
  | 0, _ => exact runFuncCFG_zero T call _ _ m
  | 1, _ =>
    refine ⟨none, ?_⟩
    simp [runFuncCFG, addFn, natEntry, natBig, bindArgs, runFrom, execOps, execOp, Regs.int, blockOf, bindInto,
      Regs.set, castSem, binopSem, LLVM.Ptr.toInt, LLVM.Int.and, LLVM.Int.icmp, Id.run,
      toBitVec_and_one ha hb, show LLVM.IntPred.fromNat 0 = some .eq from rfl, LLVM.IntPred.eval]
  | 2, _ =>
    refine ⟨none, ?_⟩
    simp [runFuncCFG, addFn, natEntry, natBig, bindArgs, runFrom, execOps, execOp, Regs.int, blockOf, bindInto,
      Regs.set, castSem, binopSem, LLVM.Ptr.toInt, LLVM.Int.and, LLVM.Int.icmp, LLVM.Int.lshr,
      LLVM.Int.add, Id.run, toBitVec_and_one ha hb, toBitVec_lshr_one' ha, toBitVec_lshr_one' hb,
      show LLVM.IntPred.fromNat 0 = some .eq from rfl, show LLVM.IntPred.fromNat 9 = some .uge from rfl,
      LLVM.IntPred.eval]

set_option maxRecDepth 20000 in
/-- The overflow path of `Nat.add`: a sum of `2^63` or more (below `2^64`) goes to
    `lean_big_usize_to_nat`. -/
theorem run_add_ovf (T : MTy → TypeAttr) (call : CallOracle) (k : Nat) (name : String)
    (m : MemoryState) {p q : Pointer} {a b : Nat}
    (ha : p.address.toNat = 2 * a + 1) (hb : q.address.toNat = 2 * b + 1)
    (ha' : a < 2 ^ 63) (hb' : b < 2 ^ 63) (hab : 2 ^ 63 ≤ a + b) :
    runFuncCFG T call (k + 3) (addFn name) #[.addr (.val p), .addr (.val q)] m =
      (call (sym "lean_big_usize_to_nat") #[.int 64 (.val (BitVec.ofNat 64 (a + b)))]
          { m with depth := m.depth + 1 }) >>= fun r => match r.2.toList with
        | [rv] => .ok (r.1.popFrame m.depth, #[rv])
        | _ => .fail none := by
  have hsum : BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hule : (9223372036854775808#64).ule (BitVec.ofNat 64 (a + b)) = true := by
    simp only [BitVec.ule, BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]; simp; omega
  simp [runFuncCFG, addFn, natEntry, natBig, bindArgs, runFrom, execOps, execOp, Regs.int, blockOf, bindInto, Regs.set,
    castSem, binopSem, LLVM.Ptr.toInt, LLVM.Int.and, LLVM.Int.icmp, LLVM.Int.lshr, LLVM.Int.add,
    toBitVec_and_one ha hb, toBitVec_lshr_one' ha, toBitVec_lshr_one' hb, Id.run,
    show LLVM.IntPred.fromNat 0 = some .eq from rfl, show LLVM.IntPred.fromNat 9 = some .uge from rfl,
    LLVM.IntPred.eval, hsum, hule]
  rcases call (sym "lean_big_usize_to_nat") #[.int 64 (.val (BitVec.ofNat 64 (a + b)))]
    { m with depth := m.depth + 1 } with _ | _ | ⟨m', rs⟩ <;> simp
  rcases h : rs.toList with _ | ⟨rv, _ | ⟨_, _⟩⟩ <;> simp [Regs.set]

/-- The λpure meaning of a `natPrims` builtin with a number result. -/
theorem ofMono_nat {n : Nat} {w : IVal}
    (h : ofMono? (match Val.nat n with
      | .ctor ``Decidable.intro [_, b, _] => b
      | v => v) = some w) : w = .num n := by
  simp [ofMono?] at h; exact h.symm

theorem impurePrims_add : impurePrims false ``Nat.add = (Mono.monoNatPrims false ``Nat.add).map ofMono := rfl

set_option maxRecDepth 20000 in
/-- Fuel 3 on a sum below `2^63`: the run stops before the boxing block. -/
theorem run_add_three (T : MTy → TypeAttr) (call : CallOracle) (name : String)
    (m : MemoryState) {p q : Pointer} {a b : Nat}
    (ha : p.address.toNat = 2 * a + 1) (hb : q.address.toNat = 2 * b + 1)
    (hab : a + b < 2 ^ 63) :
    ∃ e, runFuncCFG T call 3 (addFn name) #[.addr (.val p), .addr (.val q)] m = .fail e := by
  have hsum : BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hule : (9223372036854775808#64).ule (BitVec.ofNat 64 (a + b)) = false := by
    simp only [BitVec.ule, BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]; simp; omega
  refine ⟨none, ?_⟩
  simp [runFuncCFG, addFn, natEntry, natBig, bindArgs, runFrom, execOps, execOp, Regs.int, blockOf, bindInto, Regs.set,
    castSem, binopSem, LLVM.Ptr.toInt, LLVM.Int.and, LLVM.Int.icmp, LLVM.Int.lshr, LLVM.Int.add,
    toBitVec_and_one ha hb, toBitVec_lshr_one' ha, toBitVec_lshr_one' hb, Id.run,
    show LLVM.IntPred.fromNat 0 = some .eq from rfl, show LLVM.IntPred.fromNat 9 = some .uge from rfl,
    LLVM.IntPred.eval, hsum, hule]

theorem add_spec (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``Nat.add [.obj, .obj] .obj (addFn (mangle (nameStr ``Nat.add))) := by
  intro _ call hcall hmod k m vs args w hinv hrl hres
  obtain ⟨a, b, rfl, hw⟩ := primRes_natPrims impurePrims_add rfl hres
  have hw' := ofMono_nat hw
  simp only [Bool.false_eq_true, ite_false, Nat.add_zero] at hw'
  obtain ⟨p, q, rfl, hp0, hq0⟩ := rvList_num2 hrl
  rcases natObj2_cases hp0 hq0 with ⟨hp, hq, ha, hb⟩ | ⟨hbig, hev⟩
  case inr =>
    rw [hw']; exact big2_natFn R T call _ _ _ rfl k m hinv hp0 hq0 hbig hev _ hmod.add
  by_cases hk : k < 3
  · exact .inl (run_add_low T call k hk _ m hp hq)
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
  by_cases hab : a + b < 2 ^ 63
  · cases k with
    | zero => exact .inl (run_add_three T call _ m hp hq hab)
    | succ k =>
    obtain ⟨e, he, hok⟩ := run_add T call k _ m hp hq ha hb hab
    show OkOrFail (runFuncCFG T call (k + 4) _ #[.addr (.val p), .addr (.val q)] m) _
    rw [he]
    refine hok.imp id fun ⟨r, hr, hm, p', hrs, hp'⟩ => ⟨r, hr, ?_⟩
    obtain ⟨m', rs⟩ := r
    simp only at hm hrs; subst hm hrs
    refine prim_post hinv fun m'' => ?_
    rw [hw']
    simp only [Rv, RObj, NatObj, boxWord]
    simp at hp' ⊢
    exact .inl ⟨by omega, by omega⟩
  · rw [run_add_ovf T call k _ m hp hq ha hb (by omega), hw']
    have hx : (BitVec.ofNat 64 (a + b)).toNat = a + b := by
      simp only [BitVec.toNat_ofNat]; omega
    have h1 := hmod.usizeToNat { m with depth := m.depth + 1 } (BitVec.ofNat 64 (a + b))
      (heapInv_depth hinv _) (by omega)
    rw [hx] at h1
    exact callRet_spec _ rv_num_mono (natRes_post h1)

/-! ## `Nat.sub` -/

/-- The function the emitter emits for `Nat.sub`. -/
def subFn (name : String) : MFunc :=
  { name := name, params := [.ptr, .ptr], ret := .ptr,
    blocks := [
      natEntry, natBig .ptr "lean_nat_big_sub",
      { label := "small", args := [],
        ops := #[.binop "v9" "lshr" (.i 64) "v2" "c4",
                 .binop "v10" "lshr" (.i 64) "v3" "c4",
                 .const "c11" (.i 64) 0,
                 .icmp "v12" 6 (.i 64) "v9" "v10"],
        term := .condBr "v12" "zero" [] "sub" [] },
      { label := "zero", args := [], ops := #[], term := .br "box" [("c11", .i 64)] },
      { label := "sub", args := [],
        ops := #[.binop "v13" "sub" (.i 64) "v9" "v10"],
        term := .br "box" [("v13", .i 64)] },
      { label := "box", args := [("n", .i 64)],
        ops := #[.binop "v14" "shl" (.i 64) "n" "c4",
                 .binop "v15" "or" (.i 64) "v14" "c4",
                 .cast "v16" "inttoptr" (.i 64) .ptr "v15"],
        term := .ret ("v16", .ptr) }] }

set_option maxRecDepth 20000 in
theorem run_sub (T : MTy → TypeAttr) (call : CallOracle) (k : Nat) (name : String)
    (m : MemoryState) {p q : Pointer} {a b : Nat}
    (ha : p.address.toNat = 2 * a + 1) (hb : q.address.toNat = 2 * b + 1)
    (ha' : a < 2 ^ 63) (hb' : b < 2 ^ 63) :
    ∃ e, runFuncCFG T call (k + 4) (subFn name) #[.addr (.val p), .addr (.val q)] m = e ∧
      OkOrFail e fun r => r.1 = ({ m with depth := m.depth + 1 } : MemoryState).popFrame m.depth ∧
        ∃ p' : Pointer, r.2 = #[.addr (.val p')] ∧ p'.address.toNat = 2 * (a - b) + 1 := by
  refine ⟨_, rfl, ?_⟩
  have hult : (BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b) = decide (a < b) := ofNat_ult ha' hb'
  have hdiff : BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) ∨ a < b := by
    by_cases h : a < b
    · exact .inr h
    · left; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show a - b < 2 ^ 64 by omega)]
      omega
  have hbox := box_toNat (x := BitVec.ofNat 64 (a - b)) (by simp; omega)
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show a - b < 2 ^ 64 by omega)] at hbox
  by_cases hlt : a < b
  · have h0 : a - b = 0 := by omega
    rw [h0] at hbox ⊢
    simp [subFn, natEntry, natBig, runFuncCFG, bindArgs, runFrom, execOps, execOp, Regs.int, blockOf, bindInto,
      Regs.set, castSem, binopSem, LLVM.Ptr.toInt, LLVM.Int.and, LLVM.Int.icmp, LLVM.Int.lshr,
      LLVM.Int.sub, LLVM.Int.mul, LLVM.Int.or, LLVM.Int.shl, Id.run, toBitVec_and_one ha hb,
      toBitVec_lshr_one' ha, toBitVec_lshr_one' hb, show LLVM.IntPred.fromNat 0 = some .eq from rfl,
      show LLVM.IntPred.fromNat 6 = some .ult from rfl, LLVM.IntPred.eval, hult, hlt, OkOrFail, MemoryState.ptrFromInt, MemoryState.decode]
    rfl
  · have hd := hdiff.resolve_right hlt
    simp [subFn, natEntry, natBig, runFuncCFG, bindArgs, runFrom, execOps, execOp, Regs.int, blockOf, bindInto,
      Regs.set, castSem, binopSem, LLVM.Ptr.toInt, LLVM.Int.and, LLVM.Int.icmp, LLVM.Int.lshr,
      LLVM.Int.sub, LLVM.Int.mul, LLVM.Int.or, LLVM.Int.shl, Id.run, toBitVec_and_one ha hb,
      toBitVec_lshr_one' ha, toBitVec_lshr_one' hb, show LLVM.IntPred.fromNat 0 = some .eq from rfl,
      show LLVM.IntPred.fromNat 6 = some .ult from rfl, LLVM.IntPred.eval, hult, hlt, hd, OkOrFail, MemoryState.ptrFromInt,
      MemoryState.decode]
    have e1 : UInt64.toNat (OfNat.ofNat (a - b)) = (a - b) % 18446744073709551616 := UInt64.toNat_ofNat
    have e2 : UInt64.toNat (OfNat.ofNat 1) = 1 := rfl
    rw [e1, e2]; simpa using hbox

set_option maxRecDepth 20000 in
theorem run_sub_low (T : MTy → TypeAttr) (call : CallOracle) (k : Nat) (hk : k < 4) (name : String)
    (m : MemoryState) {p q : Pointer} {a b : Nat}
    (ha : p.address.toNat = 2 * a + 1) (hb : q.address.toNat = 2 * b + 1) :
    ∃ e, runFuncCFG T call k (subFn name) #[.addr (.val p), .addr (.val q)] m = .fail e := by
  match k, hk with
  | 0, _ => exact runFuncCFG_zero T call _ _ m
  | 1, _ => exact ⟨none, by simp [subFn, natEntry, natBig, runFuncCFG, bindArgs, runFrom, execOps, execOp, Regs.int, blockOf, bindInto,
      Regs.set, castSem, binopSem, LLVM.Ptr.toInt, LLVM.Int.and, LLVM.Int.icmp, LLVM.Int.lshr,
      LLVM.Int.sub, LLVM.Int.mul, LLVM.Int.or, LLVM.Int.shl, Id.run, toBitVec_and_one ha hb,
      toBitVec_lshr_one' ha, toBitVec_lshr_one' hb, show LLVM.IntPred.fromNat 0 = some .eq from rfl,
      show LLVM.IntPred.fromNat 6 = some .ult from rfl, LLVM.IntPred.eval]⟩
  | 2, _ => exact ⟨none, by simp [subFn, natEntry, natBig, runFuncCFG, bindArgs, runFrom, execOps, execOp, Regs.int, blockOf, bindInto,
      Regs.set, castSem, binopSem, LLVM.Ptr.toInt, LLVM.Int.and, LLVM.Int.icmp, LLVM.Int.lshr,
      LLVM.Int.sub, LLVM.Int.mul, LLVM.Int.or, LLVM.Int.shl, Id.run, toBitVec_and_one ha hb,
      toBitVec_lshr_one' ha, toBitVec_lshr_one' hb, show LLVM.IntPred.fromNat 0 = some .eq from rfl,
      show LLVM.IntPred.fromNat 6 = some .ult from rfl, LLVM.IntPred.eval]⟩
  | 3, _ => exact ⟨none, by simp [subFn, natEntry, natBig, runFuncCFG, bindArgs, runFrom, execOps, execOp, Regs.int, blockOf, bindInto,
      Regs.set, castSem, binopSem, LLVM.Ptr.toInt, LLVM.Int.and, LLVM.Int.icmp, LLVM.Int.lshr,
      LLVM.Int.sub, LLVM.Int.mul, LLVM.Int.or, LLVM.Int.shl, Id.run, toBitVec_and_one ha hb,
      toBitVec_lshr_one' ha, toBitVec_lshr_one' hb, show LLVM.IntPred.fromNat 0 = some .eq from rfl,
      show LLVM.IntPred.fromNat 6 = some .ult from rfl, LLVM.IntPred.eval]⟩

theorem impurePrims_sub : impurePrims false ``Nat.sub = (Mono.monoNatPrims false ``Nat.sub).map ofMono := rfl

theorem sub_spec (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``Nat.sub [.obj, .obj] .obj (subFn (mangle (nameStr ``Nat.sub))) := by
  intro _ call hcall hmod k m vs args w hinv hrl hres
  obtain ⟨a, b, rfl, hw⟩ := primRes_natPrims impurePrims_sub rfl hres
  have hw' := ofMono_nat hw
  obtain ⟨p, q, rfl, hp0, hq0⟩ := rvList_num2 hrl
  rcases natObj2_cases hp0 hq0 with ⟨hp, hq, ha, hb⟩ | ⟨hbig, hev⟩
  case inr =>
    rw [hw']; exact big2_natFn R T call _ _ _ rfl k m hinv hp0 hq0 hbig hev _ (hmod.sub)
  by_cases hk : k < 4
  · exact .inl (run_sub_low T call k hk _ m hp hq)
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 4 := ⟨k - 4, by omega⟩
  obtain ⟨e, he, hok⟩ := run_sub T call k _ m hp hq ha hb
  show OkOrFail (runFuncCFG T call (k + 4) _ #[.addr (.val p), .addr (.val q)] m) _
  rw [he]
  refine hok.imp id fun ⟨r, hr, hm, p', hrs, hp'⟩ => ⟨r, hr, ?_⟩
  obtain ⟨m', rs⟩ := r
  simp only at hm hrs; subst hm hrs
  refine prim_post hinv fun m'' => ?_
  rw [hw']
  simp only [Rv, RObj, NatObj, boxWord]
  exact .inl ⟨by omega, by omega⟩

/-! ## `Nat.mul` -/

/-- The function the emitter emits for `Nat.mul`. -/
def mulFn (name : String) : MFunc :=
  { name := name, params := [.ptr, .ptr], ret := .ptr,
    blocks := [
      natEntry, natBig .ptr "lean_nat_big_mul",
      { label := "small", args := [],
        ops := #[.binop "v9" "lshr" (.i 64) "v2" "c4",
                 .binop "v10" "lshr" (.i 64) "v3" "c4",
                 .const "c11" (.i 64) 0,
                 .const "c12" (.i 64) 2147483648,
                 .binop "v13" "or" (.i 64) "v9" "v10",
                 .icmp "v14" 6 (.i 64) "v13" "c12"],
        term := .condBr "v14" "mul" [] "omul" [] },
      { label := "omul", args := [],
        ops := #[.call "v15" .ptr "lean_nat_overflow_mul" [("v9", .i 64), ("v10", .i 64)]],
        term := .ret ("v15", .ptr) },
      { label := "mul", args := [],
        ops := #[.binop "v16" "mul" (.i 64) "v9" "v10"],
        term := .br "box" [("v16", .i 64)] },
      { label := "box", args := [("n", .i 64)],
        ops := #[.binop "v17" "shl" (.i 64) "n" "c4",
                 .binop "v18" "or" (.i 64) "v17" "c4",
                 .cast "v19" "inttoptr" (.i 64) .ptr "v18"],
        term := .ret ("v19", .ptr) }] }

theorem ofNat_or {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) :
    BitVec.ofNat 64 a ||| BitVec.ofNat 64 b = BitVec.ofNat 64 (a ||| b) := by
  apply BitVec.eq_of_toNat_eq
  have := Nat.or_lt_two_pow (n := 64) (x := a) (y := b) (by omega) (by omega)
  simp only [BitVec.toNat_or, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt this]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 200000 in
theorem run_mul (T : MTy → TypeAttr) (call : CallOracle) (k : Nat) (name : String)
    (m : MemoryState) {p q : Pointer} {a b : Nat}
    (ha : p.address.toNat = 2 * a + 1) (hb : q.address.toNat = 2 * b + 1)
    (ha' : a < 2 ^ 63) (hb' : b < 2 ^ 63) (hs : a ||| b < 2 ^ 31) :
    ∃ e, runFuncCFG T call (k + 4) (mulFn name) #[.addr (.val p), .addr (.val q)] m = e ∧
      OkOrFail e fun r => r.1 = ({ m with depth := m.depth + 1 } : MemoryState).popFrame m.depth ∧
        ∃ p' : Pointer, r.2 = #[.addr (.val p')] ∧ p'.address.toNat = 2 * (a * b) + 1 := by
  refine ⟨_, rfl, ?_⟩
  have hor := ofNat_or ha' hb'
  have hult : (BitVec.ofNat 64 (a ||| b)).ult (2147483648#64) = decide (a ||| b < 2 ^ 31) := by
    have := Nat.or_lt_two_pow (n := 64) (x := a) (y := b) (by omega) (by omega)
    simp only [BitVec.ult, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt this]
  have ha2 : a < 2 ^ 31 := Nat.lt_of_le_of_lt Nat.left_le_or hs
  have hb2 : b < 2 ^ 31 := Nat.lt_of_le_of_lt Nat.right_le_or hs
  have hab : a * b < 2 ^ 62 := by
    have := Nat.mul_lt_mul_of_lt_of_le ha2 (Nat.le_of_lt hb2) (by omega : 0 < 2 ^ 31); omega
  have hmul : BitVec.ofNat 64 a * BitVec.ofNat 64 b = BitVec.ofNat 64 (a * b) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega)]
  have hbox := box_toNat (x := BitVec.ofNat 64 (a * b)) (by simp; omega)
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show a * b < 2 ^ 64 by omega)] at hbox
  have hu : (BitVec.ofNat 64 a ||| BitVec.ofNat 64 b).ult (2147483648#64) = true := by
    rw [hor, hult]; simpa using hs
  simp only [mulFn, natEntry, natBig, runFuncCFG, bindArgs, runFrom, blockOf, bindInto, List.find?, beq_iff_eq]
  simp (maxSteps := 2000000) [ runFuncCFG, bindArgs, runFrom, execOps, execOp, Regs.int, blockOf, bindInto,
    Regs.set, castSem, binopSem, LLVM.Ptr.toInt, LLVM.Int.and, LLVM.Int.icmp, LLVM.Int.lshr,
    LLVM.Int.sub, LLVM.Int.mul, LLVM.Int.or, LLVM.Int.shl, Id.run, toBitVec_and_one ha hb,
    toBitVec_lshr_one' ha, toBitVec_lshr_one' hb, show LLVM.IntPred.fromNat 0 = some .eq from rfl,
    show LLVM.IntPred.fromNat 6 = some .ult from rfl, LLVM.IntPred.eval, hu, hmul, OkOrFail,
    MemoryState.ptrFromInt, MemoryState.decode]
  have e1 : UInt64.toNat (OfNat.ofNat (a * b)) = (a * b) % 18446744073709551616 := UInt64.toNat_ofNat
  have e2 : UInt64.toNat (OfNat.ofNat 1) = 1 := rfl
  rw [e1, e2]; simpa using hbox

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 200000 in
/-- The overflow path of `Nat.mul`: a factor of `2^31` or more goes to `lean_nat_overflow_mul`
   . -/
theorem run_mul_ovf (T : MTy → TypeAttr) (call : CallOracle) (k : Nat) (name : String)
    (m : MemoryState) {p q : Pointer} {a b : Nat}
    (ha : p.address.toNat = 2 * a + 1) (hb : q.address.toNat = 2 * b + 1)
    (ha' : a < 2 ^ 63) (hb' : b < 2 ^ 63) (hs : ¬ a ||| b < 2 ^ 31) :
    runFuncCFG T call (k + 3) (mulFn name) #[.addr (.val p), .addr (.val q)] m =
      (call (sym "lean_nat_overflow_mul") #[.int 64 (.val (BitVec.ofNat 64 a)), .int 64 (.val (BitVec.ofNat 64 b))]
          { m with depth := m.depth + 1 }) >>= fun r => match r.2.toList with
        | [rv] => .ok (r.1.popFrame m.depth, #[rv])
        | _ => .fail none := by
  have hor := ofNat_or ha' hb'
  have hult : (BitVec.ofNat 64 (a ||| b)).ult (2147483648#64) = decide (a ||| b < 2 ^ 31) := by
    have := Nat.or_lt_two_pow (n := 64) (x := a) (y := b) (by omega) (by omega)
    simp only [BitVec.ult, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt this]
  have hu : (BitVec.ofNat 64 a ||| BitVec.ofNat 64 b).ult (2147483648#64) = false := by
    rw [hor, hult]; simpa using hs
  simp (maxSteps := 2000000) [mulFn, natEntry, natBig, runFuncCFG, bindArgs, runFrom, execOps, execOp, Regs.int, blockOf, bindInto,
    Regs.set, castSem, binopSem, LLVM.Ptr.toInt, LLVM.Int.and, LLVM.Int.icmp, LLVM.Int.lshr,
    LLVM.Int.sub, LLVM.Int.mul, LLVM.Int.or, LLVM.Int.shl, Id.run, toBitVec_and_one ha hb,
    toBitVec_lshr_one' ha, toBitVec_lshr_one' hb, show LLVM.IntPred.fromNat 0 = some .eq from rfl,
    show LLVM.IntPred.fromNat 6 = some .ult from rfl, LLVM.IntPred.eval, hu]
  rcases call (sym "lean_nat_overflow_mul") #[.int 64 (.val (BitVec.ofNat 64 a)), .int 64 (.val (BitVec.ofNat 64 b))]
    { m with depth := m.depth + 1 } with _ | _ | ⟨m', rs⟩ <;> simp
  rcases h : rs.toList with _ | ⟨rv, _ | ⟨_, _⟩⟩ <;> simp [Regs.set]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 200000 in
theorem run_mul_low (T : MTy → TypeAttr) (call : CallOracle) (k : Nat) (hk : k < 3)
    (name : String) (m : MemoryState) {p q : Pointer} {a b : Nat}
    (ha : p.address.toNat = 2 * a + 1) (hb : q.address.toNat = 2 * b + 1) :
    ∃ e, runFuncCFG T call k (mulFn name) #[.addr (.val p), .addr (.val q)] m = .fail e := by
  match k, hk with
  | 0, _ => exact runFuncCFG_zero T call _ _ m
  | 1, _ => exact ⟨none, by simp [mulFn, natEntry, natBig, runFuncCFG, bindArgs, runFrom, execOps, execOp, Regs.int, blockOf, bindInto,
      Regs.set, castSem, binopSem, LLVM.Ptr.toInt, LLVM.Int.and, LLVM.Int.icmp, LLVM.Int.lshr,
      LLVM.Int.mul, LLVM.Int.or, LLVM.Int.shl, Id.run, toBitVec_and_one ha hb,
      toBitVec_lshr_one' ha, toBitVec_lshr_one' hb, show LLVM.IntPred.fromNat 0 = some .eq from rfl,
      show LLVM.IntPred.fromNat 6 = some .ult from rfl, LLVM.IntPred.eval]⟩
  | 2, _ => exact ⟨none, by
      simp (maxSteps := 2000000) [mulFn, natEntry, natBig, runFuncCFG, bindArgs, runFrom, execOps, execOp, Regs.int, blockOf, bindInto,
      Regs.set, castSem, binopSem, LLVM.Ptr.toInt, LLVM.Int.and, LLVM.Int.icmp, LLVM.Int.lshr,
      LLVM.Int.mul, LLVM.Int.or, LLVM.Int.shl, Id.run, toBitVec_and_one ha hb,
      toBitVec_lshr_one' ha, toBitVec_lshr_one' hb, show LLVM.IntPred.fromNat 0 = some .eq from rfl,
      show LLVM.IntPred.fromNat 6 = some .ult from rfl, LLVM.IntPred.eval]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 200000 in
theorem run_mul_three (T : MTy → TypeAttr) (call : CallOracle)
    (name : String) (m : MemoryState) {p q : Pointer} {a b : Nat}
    (ha : p.address.toNat = 2 * a + 1) (hb : q.address.toNat = 2 * b + 1)
    (ha' : a < 2 ^ 63) (hb' : b < 2 ^ 63) (hs : a ||| b < 2 ^ 31) :
    ∃ e, runFuncCFG T call 3 (mulFn name) #[.addr (.val p), .addr (.val q)] m = .fail e := by
  have hor := ofNat_or ha' hb'
  have hult : (BitVec.ofNat 64 (a ||| b)).ult (2147483648#64) = decide (a ||| b < 2 ^ 31) := by
    have := Nat.or_lt_two_pow (n := 64) (x := a) (y := b) (by omega) (by omega)
    simp only [BitVec.ult, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt this]
  have hu : (BitVec.ofNat 64 a ||| BitVec.ofNat 64 b).ult (2147483648#64) = true := by
    rw [hor, hult]; simpa using hs
  exact ⟨none, by simp (maxSteps := 2000000) [mulFn, natEntry, natBig, runFuncCFG, bindArgs, runFrom, execOps, execOp, Regs.int, blockOf, bindInto,
      Regs.set, castSem, binopSem, LLVM.Ptr.toInt, LLVM.Int.and, LLVM.Int.icmp, LLVM.Int.lshr,
      LLVM.Int.mul, LLVM.Int.or, LLVM.Int.shl, Id.run, toBitVec_and_one ha hb,
      toBitVec_lshr_one' ha, toBitVec_lshr_one' hb, show LLVM.IntPred.fromNat 0 = some .eq from rfl,
      show LLVM.IntPred.fromNat 6 = some .ult from rfl, LLVM.IntPred.eval, hu]⟩

theorem impurePrims_mul : impurePrims false ``Nat.mul = (Mono.monoNatPrims false ``Nat.mul).map ofMono := rfl

theorem mul_spec (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``Nat.mul [.obj, .obj] .obj (mulFn (mangle (nameStr ``Nat.mul))) := by
  intro _ call hcall hmod k m vs args w hinv hrl hres
  obtain ⟨a, b, rfl, hw⟩ := primRes_natPrims impurePrims_mul rfl hres
  have hw' := ofMono_nat hw
  obtain ⟨p, q, rfl, hp0, hq0⟩ := rvList_num2 hrl
  rcases natObj2_cases hp0 hq0 with ⟨hp, hq, ha, hb⟩ | ⟨hbig, hev⟩
  case inr =>
    rw [hw']; exact big2_natFn R T call _ _ _ rfl k m hinv hp0 hq0 hbig hev _ (hmod.mul)
  by_cases hk : k < 3
  · exact .inl (run_mul_low T call k hk _ m hp hq)
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
  by_cases hs : a ||| b < 2 ^ 31
  case neg =>
    rw [run_mul_ovf T call k _ m hp hq ha hb hs, hw']
    have hx : ∀ n, n < 2 ^ 63 → (BitVec.ofNat 64 n).toNat = n := fun n hn => by
      simp only [BitVec.toNat_ofNat]; omega
    have h1 := hmod.overflowMul { m with depth := m.depth + 1 } (BitVec.ofNat 64 a)
      (BitVec.ofNat 64 b) (heapInv_depth hinv _)
    rw [hx a ha, hx b hb] at h1
    exact callRet_spec _ rv_num_mono (natRes_post h1)
  cases k with
  | zero => exact .inl (run_mul_three T call _ m hp hq ha hb hs)
  | succ k =>
  obtain ⟨e, he, hok⟩ := run_mul T call k _ m hp hq ha hb hs
  show OkOrFail (runFuncCFG T call (k + 4) _ #[.addr (.val p), .addr (.val q)] m) _
  rw [he]
  refine hok.imp id fun ⟨r, hr, hm, p', hrs, hp'⟩ => ⟨r, hr, ?_⟩
  obtain ⟨m', rs⟩ := r
  simp only at hm hrs; subst hm hrs
  refine prim_post hinv fun m'' => ?_
  rw [hw']
  simp only [Rv, RObj, NatObj, boxWord]
  refine .inl ⟨?_, by omega⟩
  have h64 := p'.address.toNat_lt
  omega

/-! ## `Nat.div` and `Nat.mod` -/

/-- The function the emitter emits for `Nat.div` (`op = "udiv"`, `z = "c11"`, the result `0` on
    a zero divisor) and `Nat.mod` (`op = "urem"`, `z = "v9"`, the dividend). -/
def divFn (name op z g : String) : MFunc :=
  { name := name, params := [.ptr, .ptr], ret := .ptr,
    blocks := [
      natEntry, natBig .ptr g,
      { label := "small", args := [],
        ops := #[.binop "v9" "lshr" (.i 64) "v2" "c4",
                 .binop "v10" "lshr" (.i 64) "v3" "c4",
                 .const "c11" (.i 64) 0,
                 .icmp "v12" 0 (.i 64) "v10" "c11"],
        term := .condBr "v12" "byzero" [] "div" [] },
      { label := "byzero", args := [], ops := #[], term := .br "box" [(z, .i 64)] },
      { label := "div", args := [],
        ops := #[.binop "v13" op (.i 64) "v9" "v10"],
        term := .br "box" [("v13", .i 64)] },
      { label := "box", args := [("n", .i 64)],
        ops := #[.binop "v14" "shl" (.i 64) "n" "c4",
                 .binop "v15" "or" (.i 64) "v14" "c4",
                 .cast "v16" "inttoptr" (.i 64) .ptr "v15"],
        term := .ret ("v16", .ptr) }] }

theorem ofNat_ne_zero {b : Nat} (hb : b < 2 ^ 63) (h0 : b ≠ 0) : BitVec.ofNat 64 b ≠ 0#64 := by
  intro h
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at this
  rw [Nat.mod_eq_of_lt (by omega)] at this
  exact h0 (by simpa using this)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 200000 in
theorem run_div (T : MTy → TypeAttr) (call : CallOracle) (k : Nat) (name : String)
    (isDiv : Bool) (m : MemoryState) {p q : Pointer} {a b : Nat}
    (ha : p.address.toNat = 2 * a + 1) (hb : q.address.toNat = 2 * b + 1)
    (ha' : a < 2 ^ 63) (hb' : b < 2 ^ 63) :
    ∃ e, runFuncCFG T call (k + 4)
        (divFn name (if isDiv then "udiv" else "urem") (if isDiv then "c11" else "v9") (if isDiv then "lean_nat_big_div" else "lean_nat_big_mod"))
        #[.addr (.val p), .addr (.val q)] m = e ∧
      OkOrFail e fun r => r.1 = ({ m with depth := m.depth + 1 } : MemoryState).popFrame m.depth ∧
        ∃ p' : Pointer, r.2 = #[.addr (.val p')] ∧
          p'.address.toNat = 2 * (if isDiv then a / b else a % b) + 1 := by
  refine ⟨_, rfl, ?_⟩
  have hres : (if isDiv then a / b else a % b) < 2 ^ 63 := by
    cases isDiv
    · simp only [Bool.false_eq_true, ite_false]
      exact Nat.lt_of_le_of_lt (Nat.mod_le a b) ha'
    · simp only [ite_true]
      exact Nat.lt_of_le_of_lt (Nat.div_le_self a b) ha'
  have hbox := box_toNat (x := BitVec.ofNat 64 (if isDiv then a / b else a % b)) (by simp; omega)
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show (if isDiv then a / b else a % b) < 2 ^ 64 by omega)] at hbox
  have e2 : UInt64.toNat (OfNat.ofNat 1) = 1 := rfl
  by_cases h0 : b = 0
  · subst h0
    have hq0 : BitVec.ofNat 64 0 = 0#64 := rfl
    cases isDiv
    · simp only [Bool.false_eq_true, ite_false, Nat.mod_zero] at hbox ⊢
      simp (maxSteps := 2000000) [divFn, natEntry, natBig, runFuncCFG, bindArgs, runFrom, execOps, execOp, Regs.int, blockOf, bindInto,
      Regs.set, castSem, binopSem, LLVM.Ptr.toInt, LLVM.Int.and, LLVM.Int.icmp, LLVM.Int.lshr,
      LLVM.Int.udiv, LLVM.Int.urem, LLVM.Int.or, LLVM.Int.shl, Id.run, toBitVec_and_one ha hb,
      toBitVec_lshr_one' ha, toBitVec_lshr_one' hb, show LLVM.IntPred.fromNat 0 = some .eq from rfl,
      LLVM.IntPred.eval, OkOrFail, MemoryState.ptrFromInt,
        MemoryState.decode]
      have e1 : UInt64.toNat (OfNat.ofNat a) = a % 18446744073709551616 := UInt64.toNat_ofNat
      rw [e1, e2]; simpa using hbox
    · simp only [ite_true, Nat.div_zero] at hbox ⊢
      simp (maxSteps := 2000000) [divFn, natEntry, natBig, runFuncCFG, bindArgs, runFrom, execOps, execOp, Regs.int, blockOf, bindInto,
      Regs.set, castSem, binopSem, LLVM.Ptr.toInt, LLVM.Int.and, LLVM.Int.icmp, LLVM.Int.lshr,
      LLVM.Int.udiv, LLVM.Int.urem, LLVM.Int.or, LLVM.Int.shl, Id.run, toBitVec_and_one ha hb,
      toBitVec_lshr_one' ha, toBitVec_lshr_one' hb, show LLVM.IntPred.fromNat 0 = some .eq from rfl,
      LLVM.IntPred.eval, OkOrFail, MemoryState.ptrFromInt,
        MemoryState.decode]
      rfl
  · have hne := ofNat_ne_zero hb' h0
    have hub : (LLVM.Int.val (BitVec.ofNat 64 b)).isUnsignedDivisionUB = false := by
      simp [LLVM.Int.isUnsignedDivisionUB, hne]
    have heq : (BitVec.ofNat 64 b == 0#64) = false := by simpa using hne
    cases isDiv
    · have hm : BitVec.ofNat 64 a % BitVec.ofNat 64 b = BitVec.ofNat 64 (a % b) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_umod, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega),
          Nat.mod_eq_of_lt (show a % b < 2 ^ 64 by
            exact Nat.lt_of_le_of_lt (Nat.mod_le a b) (by omega))]
      simp only [Bool.false_eq_true, ite_false] at hbox ⊢
      simp (maxSteps := 2000000) [divFn, natEntry, natBig, runFuncCFG, bindArgs, runFrom, execOps, execOp, Regs.int, blockOf, bindInto,
      Regs.set, castSem, binopSem, LLVM.Ptr.toInt, LLVM.Int.and, LLVM.Int.icmp, LLVM.Int.lshr,
      LLVM.Int.udiv, LLVM.Int.urem, LLVM.Int.or, LLVM.Int.shl, Id.run, toBitVec_and_one ha hb,
      toBitVec_lshr_one' ha, toBitVec_lshr_one' hb, show LLVM.IntPred.fromNat 0 = some .eq from rfl,
      LLVM.IntPred.eval, hub, hne, heq, hm, OkOrFail,
        MemoryState.ptrFromInt, MemoryState.decode]
      have e1 : UInt64.toNat (OfNat.ofNat (a % b)) = (a % b) % 18446744073709551616 :=
        UInt64.toNat_ofNat
      rw [e1, e2]; simpa using hbox
    · have hm : BitVec.ofNat 64 a / BitVec.ofNat 64 b = BitVec.ofNat 64 (a / b) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_udiv, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega),
          Nat.mod_eq_of_lt (show a / b < 2 ^ 64 by
            exact Nat.lt_of_le_of_lt (Nat.div_le_self a b) (by omega))]
      simp only [ite_true] at hbox ⊢
      simp (maxSteps := 2000000) [divFn, natEntry, natBig, runFuncCFG, bindArgs, runFrom, execOps, execOp, Regs.int, blockOf, bindInto,
      Regs.set, castSem, binopSem, LLVM.Ptr.toInt, LLVM.Int.and, LLVM.Int.icmp, LLVM.Int.lshr,
      LLVM.Int.udiv, LLVM.Int.urem, LLVM.Int.or, LLVM.Int.shl, Id.run, toBitVec_and_one ha hb,
      toBitVec_lshr_one' ha, toBitVec_lshr_one' hb, show LLVM.IntPred.fromNat 0 = some .eq from rfl,
      LLVM.IntPred.eval, hub, hne, heq, hm, OkOrFail,
        MemoryState.ptrFromInt, MemoryState.decode]
      have e1 : UInt64.toNat (OfNat.ofNat (a / b)) = (a / b) % 18446744073709551616 :=
        UInt64.toNat_ofNat
      rw [e1, e2]; simpa using hbox

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 200000 in
theorem run_div_low (T : MTy → TypeAttr) (call : CallOracle) (k : Nat) (hk : k < 4)
    (name : String) (isDiv : Bool) (m : MemoryState) {p q : Pointer} {a b : Nat}
    (ha : p.address.toNat = 2 * a + 1) (hb : q.address.toNat = 2 * b + 1) :
    ∃ e, runFuncCFG T call k
      (divFn name (if isDiv then "udiv" else "urem") (if isDiv then "c11" else "v9") (if isDiv then "lean_nat_big_div" else "lean_nat_big_mod"))
      #[.addr (.val p), .addr (.val q)] m = .fail e := by
  match k, hk with
  | 0, _ => exact runFuncCFG_zero T call _ _ m
  | 1, _ =>
    cases isDiv <;> exact ⟨none, by simp (maxSteps := 2000000) [divFn, natEntry, natBig, runFuncCFG, bindArgs, runFrom, execOps, execOp, Regs.int, blockOf, bindInto,
        Regs.set, castSem, binopSem, LLVM.Ptr.toInt, LLVM.Int.and, LLVM.Int.icmp, LLVM.Int.lshr,
        LLVM.Int.udiv, LLVM.Int.urem, LLVM.Int.or, LLVM.Int.shl, Id.run, toBitVec_and_one ha hb,
        toBitVec_lshr_one' ha, toBitVec_lshr_one' hb, show LLVM.IntPred.fromNat 0 = some .eq from rfl,
        LLVM.IntPred.eval]⟩
  | 2, _ =>
    cases isDiv <;> exact ⟨none, by simp (maxSteps := 2000000) [divFn, natEntry, natBig, runFuncCFG, bindArgs, runFrom, execOps, execOp, Regs.int, blockOf, bindInto,
        Regs.set, castSem, binopSem, LLVM.Ptr.toInt, LLVM.Int.and, LLVM.Int.icmp, LLVM.Int.lshr,
        LLVM.Int.udiv, LLVM.Int.urem, LLVM.Int.or, LLVM.Int.shl, Id.run, toBitVec_and_one ha hb,
        toBitVec_lshr_one' ha, toBitVec_lshr_one' hb, show LLVM.IntPred.fromNat 0 = some .eq from rfl,
        LLVM.IntPred.eval]⟩
  | 3, _ =>
    refine ⟨none, ?_⟩
    cases isDiv <;>
    · by_cases h0 : (BitVec.ofNat 64 b == 0#64) = true
      · simp (maxSteps := 2000000) [h0, divFn, natEntry, natBig, runFuncCFG, bindArgs, runFrom, execOps, execOp, Regs.int, blockOf, bindInto,
        Regs.set, castSem, binopSem, LLVM.Ptr.toInt, LLVM.Int.and, LLVM.Int.icmp, LLVM.Int.lshr,
        LLVM.Int.udiv, LLVM.Int.urem, LLVM.Int.or, LLVM.Int.shl, Id.run, toBitVec_and_one ha hb,
        toBitVec_lshr_one' ha, toBitVec_lshr_one' hb, show LLVM.IntPred.fromNat 0 = some .eq from rfl,
        LLVM.IntPred.eval]
      · simp only [Bool.not_eq_true] at h0
        simp (maxSteps := 2000000) [h0, divFn, natEntry, natBig, runFuncCFG, bindArgs, runFrom, execOps, execOp, Regs.int, blockOf, bindInto,
        Regs.set, castSem, binopSem, LLVM.Ptr.toInt, LLVM.Int.and, LLVM.Int.icmp, LLVM.Int.lshr,
        LLVM.Int.udiv, LLVM.Int.urem, LLVM.Int.or, LLVM.Int.shl, Id.run, toBitVec_and_one ha hb,
        toBitVec_lshr_one' ha, toBitVec_lshr_one' hb, show LLVM.IntPred.fromNat 0 = some .eq from rfl,
        LLVM.IntPred.eval]
        all_goals (split <;> first | rfl | simp_all [LLVM.Int.isUnsignedDivisionUB])

theorem impurePrims_div : impurePrims false ``Nat.div = (Mono.monoNatPrims false ``Nat.div).map ofMono := rfl
theorem impurePrims_mod : impurePrims false ``Nat.mod = (Mono.monoNatPrims false ``Nat.mod).map ofMono := rfl

theorem divmod_spec (R : RtCtx) (T : MTy → TypeAttr) (g : Name) (isDiv : Bool)
    (hg : impurePrims false g = (Mono.monoNatPrims false g).map ofMono)
    (hf : natPrims false g = some (nat2 fun a b => .nat (if isDiv then a / b else a % b))) :
    PrimFnSpec R T g [.obj, .obj] .obj
      (divFn (mangle (nameStr g)) (if isDiv then "udiv" else "urem") (if isDiv then "c11" else "v9") (if isDiv then "lean_nat_big_div" else "lean_nat_big_mod")) := by
  intro _ call hcall hmod k m vs args w hinv hrl hres
  obtain ⟨a, b, rfl, hw⟩ := primRes_natPrims hg hf hres
  have hw' := ofMono_nat hw
  obtain ⟨p, q, rfl, hp0, hq0⟩ := rvList_num2 hrl
  rcases natObj2_cases hp0 hq0 with ⟨hp, hq, ha, hb⟩ | ⟨hbig, hev⟩
  case inr =>
    rw [hw']
    cases isDiv
    · exact big2_natFn R T call _ "lean_nat_big_mod" _ rfl k m hinv hp0 hq0 hbig hev (· % ·) hmod.mod
    · exact big2_natFn R T call _ "lean_nat_big_div" _ rfl k m hinv hp0 hq0 hbig hev (· / ·) hmod.div
  by_cases hk : k < 4
  · exact .inl (run_div_low T call k hk _ isDiv m hp hq)
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 4 := ⟨k - 4, by omega⟩
  obtain ⟨e, he, hok⟩ := run_div T call k _ isDiv m hp hq ha hb
  show OkOrFail (runFuncCFG T call (k + 4) _ #[.addr (.val p), .addr (.val q)] m) _
  rw [he]
  refine hok.imp id fun ⟨r, hr, hm, p', hrs, hp'⟩ => ⟨r, hr, ?_⟩
  obtain ⟨m', rs⟩ := r
  simp only at hm hrs; subst hm hrs
  refine prim_post hinv fun m'' => ?_
  rw [hw']
  simp only [Rv, RObj, NatObj, boxWord]
  refine .inl ⟨?_, by omega⟩
  have h64 := p'.address.toNat_lt
  omega

theorem div_spec (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``Nat.div [.obj, .obj] .obj (divFn (mangle (nameStr ``Nat.div)) "udiv" "c11" "lean_nat_big_div") :=
  divmod_spec R T ``Nat.div true impurePrims_div rfl

theorem mod_spec (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``Nat.mod [.obj, .obj] .obj (divFn (mangle (nameStr ``Nat.mod)) "urem" "v9" "lean_nat_big_mod") :=
  divmod_spec R T ``Nat.mod false impurePrims_mod rfl

/-! ## `Nat.shiftRight` -/

/-- The function the emitter emits for `Nat.shiftRight`. -/
def shrFn (name : String) : MFunc :=
  { name := name, params := [.ptr, .ptr], ret := .ptr,
    blocks := [
      natEntry, natBig .ptr "lean_nat_big_shiftr",
      { label := "small", args := [],
        ops := #[.binop "v9" "lshr" (.i 64) "v2" "c4",
                 .binop "v10" "lshr" (.i 64) "v3" "c4",
                 .const "c11" (.i 64) 0,
                 .const "c12" (.i 64) 64,
                 .icmp "v13" 6 (.i 64) "v10" "c12"],
        term := .condBr "v13" "shr" [] "zero" [] },
      { label := "zero", args := [], ops := #[], term := .br "box" [("c11", .i 64)] },
      { label := "shr", args := [],
        ops := #[.binop "v14" "lshr" (.i 64) "v9" "v10"],
        term := .br "box" [("v14", .i 64)] },
      { label := "box", args := [("n", .i 64)],
        ops := #[.binop "v15" "shl" (.i 64) "n" "c4",
                 .binop "v16" "or" (.i 64) "v15" "c4",
                 .cast "v17" "inttoptr" (.i 64) .ptr "v16"],
        term := .ret ("v17", .ptr) }] }

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 200000 in
theorem run_shr (T : MTy → TypeAttr) (call : CallOracle) (k : Nat) (name : String)
    (m : MemoryState) {p q : Pointer} {a b : Nat}
    (ha : p.address.toNat = 2 * a + 1) (hb : q.address.toNat = 2 * b + 1)
    (ha' : a < 2 ^ 63) (hb' : b < 2 ^ 63) :
    ∃ e, runFuncCFG T call (k + 4) (shrFn name) #[.addr (.val p), .addr (.val q)] m = e ∧
      OkOrFail e fun r => r.1 = ({ m with depth := m.depth + 1 } : MemoryState).popFrame m.depth ∧
        ∃ p' : Pointer, r.2 = #[.addr (.val p')] ∧ p'.address.toNat = 2 * (a >>> b) + 1 := by
  refine ⟨_, rfl, ?_⟩
  have hult : (BitVec.ofNat 64 b).ult (64#64) = decide (b < 64) := by
    simp only [BitVec.ult, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega)]
  have hres : a >>> b < 2 ^ 63 := by
    rw [Nat.shiftRight_eq_div_pow]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha'
  have hbox := box_toNat (x := BitVec.ofNat 64 (a >>> b)) (by
    simp only [BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]; exact hres)
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show a >>> b < 2 ^ 64 by omega)] at hbox
  have e2 : UInt64.toNat (OfNat.ofNat 1) = 1 := rfl
  by_cases hlt : b < 64
  · have hu : (BitVec.ofNat 64 b).ult (64#64) = true := by rw [hult]; simpa using hlt
    have hsh : BitVec.ofNat 64 a >>> BitVec.ofNat 64 b = BitVec.ofNat 64 (a >>> b) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight]
      simp only [BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show a >>> b < 2 ^ 64 by omega)]
    have hle : ¬ (BitVec.ofNat 64 b ≥ 64#64) := by
      intro h; simp only [GE.ge, BitVec.le_def, BitVec.toNat_ofNat] at h
      rw [Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega)] at h; simp at h; omega
    simp (maxSteps := 2000000) [shrFn, natEntry, natBig, runFuncCFG, bindArgs, runFrom, execOps, execOp, Regs.int, blockOf, bindInto,
      Regs.set, castSem, binopSem, LLVM.Ptr.toInt, LLVM.Int.and, LLVM.Int.icmp, LLVM.Int.lshr,
      LLVM.Int.or, LLVM.Int.shl, Id.run, toBitVec_and_one ha hb,
      toBitVec_lshr_one' ha, toBitVec_lshr_one' hb, show LLVM.IntPred.fromNat 0 = some .eq from rfl,
      show LLVM.IntPred.fromNat 6 = some .ult from rfl, LLVM.IntPred.eval, hu, hsh, hle, OkOrFail,
      MemoryState.ptrFromInt, MemoryState.decode]
    rw [Nat.mod_eq_of_lt (show a < 18446744073709551616 by omega),
      Nat.mod_eq_of_lt (show b < 18446744073709551616 by omega), e2]
    simpa [Nat.mod_eq_of_lt (show a >>> b < 18446744073709551616 by omega)] using hbox
  · have hu : (BitVec.ofNat 64 b).ult (64#64) = false := by rw [hult]; simpa using hlt
    have h0 : a >>> b = 0 := by
      rw [Nat.shiftRight_eq_div_pow]
      apply Nat.div_eq_of_lt
      exact Nat.lt_of_lt_of_le ha' (Nat.pow_le_pow_right (by omega) (by omega))
    rw [h0]
    simp (maxSteps := 2000000) [shrFn, natEntry, natBig, runFuncCFG, bindArgs, runFrom, execOps, execOp, Regs.int, blockOf, bindInto,
      Regs.set, castSem, binopSem, LLVM.Ptr.toInt, LLVM.Int.and, LLVM.Int.icmp, LLVM.Int.lshr,
      LLVM.Int.or, LLVM.Int.shl, Id.run, toBitVec_and_one ha hb,
      toBitVec_lshr_one' ha, toBitVec_lshr_one' hb, show LLVM.IntPred.fromNat 0 = some .eq from rfl,
      show LLVM.IntPred.fromNat 6 = some .ult from rfl, LLVM.IntPred.eval, hu, OkOrFail,
      MemoryState.ptrFromInt, MemoryState.decode]
    rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 200000 in
theorem run_shr_low (T : MTy → TypeAttr) (call : CallOracle) (k : Nat) (hk : k < 4)
    (name : String) (m : MemoryState) {p q : Pointer} {a b : Nat}
    (ha : p.address.toNat = 2 * a + 1) (hb : q.address.toNat = 2 * b + 1) :
    ∃ e, runFuncCFG T call k (shrFn name) #[.addr (.val p), .addr (.val q)] m = .fail e := by
  match k, hk with
  | 0, _ => exact runFuncCFG_zero T call _ _ m
  | 1, _ => exact ⟨none, by simp (maxSteps := 2000000) [shrFn, natEntry, natBig, runFuncCFG, bindArgs, runFrom, execOps, execOp, Regs.int, blockOf, bindInto,
      Regs.set, castSem, binopSem, LLVM.Ptr.toInt, LLVM.Int.and, LLVM.Int.icmp, LLVM.Int.lshr,
      LLVM.Int.or, LLVM.Int.shl, Id.run, toBitVec_and_one ha hb,
      toBitVec_lshr_one' ha, toBitVec_lshr_one' hb, show LLVM.IntPred.fromNat 0 = some .eq from rfl,
      show LLVM.IntPred.fromNat 6 = some .ult from rfl, LLVM.IntPred.eval]⟩
  | 2, _ => exact ⟨none, by simp (maxSteps := 2000000) [shrFn, natEntry, natBig, runFuncCFG, bindArgs, runFrom, execOps, execOp, Regs.int, blockOf, bindInto,
      Regs.set, castSem, binopSem, LLVM.Ptr.toInt, LLVM.Int.and, LLVM.Int.icmp, LLVM.Int.lshr,
      LLVM.Int.or, LLVM.Int.shl, Id.run, toBitVec_and_one ha hb,
      toBitVec_lshr_one' ha, toBitVec_lshr_one' hb, show LLVM.IntPred.fromNat 0 = some .eq from rfl,
      show LLVM.IntPred.fromNat 6 = some .ult from rfl, LLVM.IntPred.eval]⟩
  | 3, _ =>
    refine ⟨none, ?_⟩
    by_cases h0 : (BitVec.ofNat 64 b).ult (64#64) = true
    · simp (maxSteps := 2000000) [h0, shrFn, natEntry, natBig, runFuncCFG, bindArgs, runFrom, execOps, execOp, Regs.int, blockOf, bindInto,
      Regs.set, castSem, binopSem, LLVM.Ptr.toInt, LLVM.Int.and, LLVM.Int.icmp, LLVM.Int.lshr,
      LLVM.Int.or, LLVM.Int.shl, Id.run, toBitVec_and_one ha hb,
      toBitVec_lshr_one' ha, toBitVec_lshr_one' hb, show LLVM.IntPred.fromNat 0 = some .eq from rfl,
      show LLVM.IntPred.fromNat 6 = some .ult from rfl, LLVM.IntPred.eval]
      all_goals (split <;> rfl)
    · simp only [Bool.not_eq_true] at h0
      simp (maxSteps := 2000000) [h0, shrFn, natEntry, natBig, runFuncCFG, bindArgs, runFrom, execOps, execOp, Regs.int, blockOf, bindInto,
      Regs.set, castSem, binopSem, LLVM.Ptr.toInt, LLVM.Int.and, LLVM.Int.icmp, LLVM.Int.lshr,
      LLVM.Int.or, LLVM.Int.shl, Id.run, toBitVec_and_one ha hb,
      toBitVec_lshr_one' ha, toBitVec_lshr_one' hb, show LLVM.IntPred.fromNat 0 = some .eq from rfl,
      show LLVM.IntPred.fromNat 6 = some .ult from rfl, LLVM.IntPred.eval]

theorem impurePrims_shiftRight :
    impurePrims false ``Nat.shiftRight = (Mono.monoNatPrims false ``Nat.shiftRight).map ofMono := rfl

theorem shiftRight_spec (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``Nat.shiftRight [.obj, .obj] .obj (shrFn (mangle (nameStr ``Nat.shiftRight))) := by
  intro _ call hcall hmod k m vs args w hinv hrl hres
  obtain ⟨a, b, rfl, hw⟩ := primRes_natPrims impurePrims_shiftRight rfl hres
  have hw' := ofMono_nat hw
  obtain ⟨p, q, rfl, hp0, hq0⟩ := rvList_num2 hrl
  rcases natObj2_cases hp0 hq0 with ⟨hp, hq, ha, hb⟩ | ⟨hbig, hev⟩
  case inr =>
    rw [hw']; exact big2_natFn R T call _ _ _ rfl k m hinv hp0 hq0 hbig hev _ (hmod.shiftr)
  by_cases hk : k < 4
  · exact .inl (run_shr_low T call k hk _ m hp hq)
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 4 := ⟨k - 4, by omega⟩
  obtain ⟨e, he, hok⟩ := run_shr T call k _ m hp hq ha hb
  show OkOrFail (runFuncCFG T call (k + 4) _ #[.addr (.val p), .addr (.val q)] m) _
  rw [he]
  refine hok.imp id fun ⟨r, hr, hm, p', hrs, hp'⟩ => ⟨r, hr, ?_⟩
  obtain ⟨m', rs⟩ := r
  simp only at hm hrs; subst hm hrs
  refine prim_post hinv fun m'' => ?_
  rw [hw']
  simp only [Rv, RObj, NatObj, boxWord]
  refine .inl ⟨?_, by omega⟩
  have h64 := p'.address.toNat_lt
  omega

end PureVeir.Proof
