module

public import PureVeir.Proof.PrimCall
import all Veir.Data.LLVM.Int.Basic
import all Veir.Data.LLVM.Ptr.Basic
import all Veir.Interpreter.Memory

/-!
# The builtin `Nat.shiftLeft`

`shlFn` is the function the emitter emits for `Nat.shiftLeft`. On boxes of `a` and `b` with `b < 64` it computes the 128
bits of `2a · 2^b`; the high word is 0 exactly when `a <<< b < 2^63` (`shlWide_high`), and then the low word with the low
bit set is the box of the result. In all other cases the function is one call of `lean_nat_shiftl` on its arguments, which
is the whole of `callFn` (`PrimCall.lean`). `run_shl` states this for every fuel, without a premise about the
arguments, so that each specification of `callFn` gives the one of `shlFn`.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

/-- The function the emitter emits for `Nat.shiftLeft`. -/
def shlFn (name : String) : MFunc :=
  { name := name, params := [.ptr, .ptr], ret := .ptr,
    blocks := [
      natEntry, natBig .ptr "lean_nat_shiftl",
      { label := "small", args := [],
        ops := #[.binop "v9" "lshr" (.i 64) "v2" "c4",
                 .binop "v10" "lshr" (.i 64) "v3" "c4",
                 .const "c11" (.i 64) 0,
                 .const "c12" (.i 64) 64,
                 .icmp "v13" 6 (.i 64) "v10" "c12"],
        term := .condBr "v13" "shl" [] "slow" [] },
      { label := "slow", args := [],
        ops := #[.call "v14" .ptr "lean_nat_shiftl" [("x0", .ptr), ("x1", .ptr)]],
        term := .ret ("v14", .ptr) },
      { label := "shl", args := [],
        ops := #[.binop "v15" "sub" (.i 64) "v2" "c4",
                 .cast "v16" "zext" (.i 64) (.i 128) "v15",
                 .cast "v17" "zext" (.i 64) (.i 128) "v10",
                 .binop "v18" "shl" (.i 128) "v16" "v17",
                 .const "c19" (.i 128) 64,
                 .binop "v20" "lshr" (.i 128) "v18" "c19",
                 .cast "v21" "trunc" (.i 128) (.i 64) "v20",
                 .icmp "v22" 0 (.i 64) "v21" "c11"],
        term := .condBr "v22" "fit" [] "slow" [] },
      { label := "fit", args := [],
        ops := #[.cast "v23" "trunc" (.i 128) (.i 64) "v18",
                 .binop "v24" "or" (.i 64) "v23" "c4",
                 .cast "v25" "inttoptr" (.i 64) .ptr "v24"],
        term := .ret ("v25", .ptr) }] }

/-- The 128 bits of `2a · 2^b`, from the word `A = 2a + 1`. -/
def shlWide (A : BitVec 64) (b : Nat) : BitVec 128 := (A - 1#64).setWidth 128 <<< b

theorem shlWide_toNat {A : BitVec 64} {a b : Nat} (hA : A.toNat = 2 * a + 1) (hb : b < 64) :
    (shlWide A b).toNat = 2 * (a <<< b) := by
  have h := A.isLt
  have e1 : (A - 1#64).toNat = 2 * a := by
    simp only [BitVec.toNat_sub, show (1#64).toNat = 1 from rfl]; omega
  have hab : 2 * a * 2 ^ b < 2 ^ 64 * 2 ^ 64 :=
    Nat.mul_lt_mul'' (by omega) (Nat.pow_lt_pow_right (by omega) hb)
  rw [shlWide, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, e1, Nat.mod_eq_of_lt (show 2 * a < 2 ^ 128 by omega),
    Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), Nat.mul_assoc]

/-- **The test of the high word is exact**: the word is 0 if and only if the result is below `2^63`. -/
theorem shlWide_high {A : BitVec 64} {a b : Nat} (hA : A.toNat = 2 * a + 1) (hb : b < 64) :
    ((shlWide A b >>> 64).setWidth 64 == 0#64) = decide (a <<< b < 2 ^ 63) := by
  have h1 := shlWide_toNat hA hb
  have h2 := (shlWide A b).isLt
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, BitVec.toNat_setWidth,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, show (0#64).toNat = 0 from rfl]
  omega

/-- The low word with the low bit set is the box of the result. -/
theorem shlWide_low {A : BitVec 64} {a b : Nat} (hA : A.toNat = 2 * a + 1) (hb : b < 64)
    (hab : a <<< b < 2 ^ 63) : ((shlWide A b).setWidth 64 ||| 1#64).toNat = 2 * (a <<< b) + 1 := by
  rw [BitVec.toNat_or, BitVec.toNat_setWidth, shlWide_toNat hA hb, Nat.mod_eq_of_lt (by omega),
    show (1#64).toNat = 1 from rfl]
  exact (Nat.two_pow_add_eq_or_of_lt (b := 1) (i := 1) (by decide) (a <<< b)).symm

theorem shl_wide {A : BitVec 64} {b : Nat} (hb : b < 64) :
    LLVM.Int.shl (.val ((A - 1#64).setWidth 128)) (.val ((BitVec.ofNat 64 b).setWidth 128)) =
      .val (shlWide A b) := by
  have e : ((BitVec.ofNat 64 b).setWidth 128).toNat = b := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  have h : ¬ ((BitVec.ofNat 64 b).setWidth 128 ≥ BitVec.ofNat 128 128) := by
    rw [ge_iff_le, BitVec.le_def, e, BitVec.toNat_ofNat]; omega
  simp only [LLVM.Int.shl, Id.run, shlWide, BitVec.shiftLeft_eq', e]
  simp [h]

theorem shl_ult {b : Nat} (hb : b < 2 ^ 63) : (BitVec.ofNat 64 b).ult (64#64) = decide (b < 64) := by
  simp only [BitVec.ult, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega)]

/-- **The runs of `shlFn`**: a run fails (too little fuel), or is the run of `callFn` with `lean_nat_shiftl`, or the
    arguments are boxes of `a` and `b` with `b < 64` and `a <<< b < 2^63`, and it returns the box of `a <<< b` without a
    call. With fuel 4 or more the first case is excluded. -/
theorem run_shl (T : MTy → TypeAttr) (call : CallOracle) (k : Nat) (name : String) (m : MemoryState) (p q : Pointer) :
    (k < 4 ∧ ∃ e, runFuncCFG T call k (shlFn name) #[.addr (.val p), .addr (.val q)] m = .fail e) ∨
    runFuncCFG T call k (shlFn name) #[.addr (.val p), .addr (.val q)] m =
      runFuncCFG T call 1 (callFn name "lean_nat_shiftl") #[.addr (.val p), .addr (.val q)] m ∨
    ∃ (a b : Nat) (p' : Pointer), p.address.toNat = 2 * a + 1 ∧ q.address.toNat = 2 * b + 1 ∧ b < 64 ∧
      a <<< b < 2 ^ 63 ∧ p'.address.toNat = 2 * (a <<< b) + 1 ∧
      runFuncCFG T call k (shlFn name) #[.addr (.val p), .addr (.val q)] m =
        .ok (({ m with depth := m.depth + 1 } : MemoryState).popFrame m.depth, #[.addr (.val p')]) := by
  rw [run_call T call 0]
  match k with
  | 0 => exact .inl ⟨by omega, runFuncCFG_zero T call _ _ m⟩
  | 1 => exact .inl ⟨by omega, run_big2_one T call _ .ptr _ _ rfl m p q⟩
  | k + 2 =>
  by_cases hev : p.address.toNat % 2 = 1 ∧ q.address.toNat % 2 = 1
  case neg => exact .inr (.inl (run_big2 T call _ .ptr _ _ rfl k m p q hev))
  obtain ⟨a, ha⟩ : ∃ a, p.address.toNat = 2 * a + 1 := ⟨p.address.toNat / 2, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b, q.address.toNat = 2 * b + 1 := ⟨q.address.toNat / 2, by omega⟩
  have hb' : b < 2 ^ 63 := by have := q.address.toNat_lt; omega
  have hu := shl_ult hb'
  match k with
  | 0 =>
    refine .inl ⟨by omega, none, ?_⟩
    cases h : (BitVec.ofNat 64 b).ult (64#64) <;>
    simp [runFuncCFG, shlFn, natEntry, natBig, bindArgs, runFrom, execOps, execOp, Regs.int, blockOf, bindInto,
      Regs.set, castSem, binopSem, LLVM.Ptr.toInt, LLVM.Int.and, LLVM.Int.icmp, Id.run, mul_unbox ha, mul_unbox hb,
      toBitVec_and_one ha hb, h, show LLVM.IntPred.fromNat 0 = some .eq from rfl,
      show LLVM.IntPred.fromNat 6 = some .ult from rfl, LLVM.IntPred.eval]
  | k + 1 =>
  by_cases hs : b < 64
  case neg =>
    rw [decide_eq_false hs] at hu
    refine .inr (.inl ?_)
    simp [runFuncCFG, shlFn, natEntry, natBig, bindArgs, runFrom, execOps, execOp, Regs.int, blockOf, bindInto,
      Regs.set, castSem, binopSem, LLVM.Ptr.toInt, LLVM.Int.and, LLVM.Int.icmp, Id.run, mul_unbox ha, mul_unbox hb,
      toBitVec_and_one ha hb, hu, show LLVM.IntPred.fromNat 0 = some .eq from rfl,
      show LLVM.IntPred.fromNat 6 = some .ult from rfl, LLVM.IntPred.eval]
    rcases call (sym "lean_nat_shiftl") #[.addr (.val p), .addr (.val q)] { m with depth := m.depth + 1 } with
      _ | _ | ⟨m', rs⟩ <;> simp
    rcases h : rs.toList with _ | ⟨rv, _ | ⟨_, _⟩⟩ <;> simp [Regs.set]
  rw [decide_eq_true hs] at hu
  have hh := shlWide_high (A := p.address.toBitVec) ha hs
  match k with
  | 0 =>
    refine .inl ⟨by omega, none, ?_⟩
    cases h : ((shlWide p.address.toBitVec b >>> 64).setWidth 64 == 0#64) <;>
    simp [runFuncCFG, shlFn, natEntry, natBig, bindArgs, runFrom, execOps, execOp, Regs.int, blockOf, bindInto,
      Regs.set, castSem, binopSem, LLVM.Ptr.toInt, LLVM.Int.and, LLVM.Int.icmp, Id.run, mul_unbox ha, mul_unbox hb,
      mul_sub, mul_zext, shl_wide hs, mul_shr, mul_trunc, h,
      toBitVec_and_one ha hb, hu, show LLVM.IntPred.fromNat 0 = some .eq from rfl,
      show LLVM.IntPred.fromNat 6 = some .ult from rfl, LLVM.IntPred.eval]
  | k + 1 =>
  by_cases hf : a <<< b < 2 ^ 63
  case neg =>
    rw [decide_eq_false hf] at hh
    refine .inr (.inl ?_)
    simp [runFuncCFG, shlFn, natEntry, natBig, bindArgs, runFrom, execOps, execOp, Regs.int, blockOf, bindInto,
      Regs.set, castSem, binopSem, LLVM.Ptr.toInt, LLVM.Int.and, LLVM.Int.icmp, Id.run, mul_unbox ha, mul_unbox hb,
      mul_sub, mul_zext, shl_wide hs, mul_shr, mul_trunc, hh,
      toBitVec_and_one ha hb, hu, show LLVM.IntPred.fromNat 0 = some .eq from rfl,
      show LLVM.IntPred.fromNat 6 = some .ult from rfl, LLVM.IntPred.eval]
    rcases call (sym "lean_nat_shiftl") #[.addr (.val p), .addr (.val q)] { m with depth := m.depth + 1 } with
      _ | _ | ⟨m', rs⟩ <;> simp
    rcases h : rs.toList with _ | ⟨rv, _ | ⟨_, _⟩⟩ <;> simp [Regs.set]
  rw [decide_eq_true hf] at hh
  obtain ⟨p', h1, h2⟩ := ptrFromInt_val { m with depth := m.depth + 1 }
    ((shlWide p.address.toBitVec b).setWidth 64 ||| 1#64)
  refine .inr (.inr ⟨a, b, p', ha, hb, hs, hf, h2.trans (shlWide_low ha hs hf), ?_⟩)
  simp [runFuncCFG, shlFn, natEntry, natBig, bindArgs, runFrom, execOps, execOp, Regs.int, blockOf, bindInto,
    Regs.set, castSem, binopSem, LLVM.Ptr.toInt, LLVM.Int.and, LLVM.Int.icmp, LLVM.Int.or, Id.run, mul_unbox ha,
    mul_unbox hb, mul_sub, mul_zext, shl_wide hs, mul_shr, mul_trunc, hh, h1,
    toBitVec_and_one ha hb, hu, show LLVM.IntPred.fromNat 0 = some .eq from rfl,
    show LLVM.IntPred.fromNat 6 = some .ult from rfl, LLVM.IntPred.eval]

/-- An object that represents `x` and is the box of `a`: the numbers are equal. -/
theorem natObj_box_eq {N : NatRep} {m : MemoryState} {p : Pointer} {x a : Nat} (h : NatObj N m p.address.toNat x)
    (hp : p.address.toNat = 2 * a + 1) : x = a := by
  rcases h with ⟨_, h⟩ | ⟨_, h⟩
  · simp only [boxWord] at h; omega
  · have := (N.tag h).2.1; omega

/-- The λpure meaning of `Nat.shiftLeft`. -/
theorem primRes_shiftLeft {vs : List IVal} {w : IVal} (h : primRes ``Nat.shiftLeft vs = some w) :
    ∃ a b, vs = [.num a, .num b] ∧ w = .num (a <<< b) := by
  obtain ⟨ns, hl, rfl, rfl⟩ := primRes_call (e := natCalls[1]) (List.getElem_mem _) h
  match ns, hl with
  | [a, b], _ => exact ⟨a, b, rfl, rfl⟩

/-- **The emitted `Nat.shiftLeft`**: the short way on boxes with a result below `2^63`, else `lean_nat_shiftl`. -/
theorem shiftLeft_spec (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``Nat.shiftLeft [.obj, .obj] .obj (shlFn (mangle (nameStr ``Nat.shiftLeft))) := by
  intro hT call hcall hmod k m vs args w hinv hrl hres
  obtain ⟨x, y, rfl, hw'⟩ := primRes_shiftLeft hres
  obtain ⟨p, q, rfl, hp0, hq0⟩ := rvList_num2 hrl
  rcases run_shl T call k (mangle (nameStr ``Nat.shiftLeft)) m p q with ⟨-, h⟩ | h | ⟨a, b, p', hp, hq, -, hs, hp', h⟩
  · exact .inl h
  · show OkOrFail (runFuncCFG T call k _ #[.addr (.val p), .addr (.val q)] m) _
    rw [h]
    exact linked_spec (e := natCalls[1]) (List.getElem_mem _) R T hT call hcall hmod 1 m _ _ w hinv hrl hres
  · obtain rfl := natObj_box_eq hp0 hp
    obtain rfl := natObj_box_eq hq0 hq
    refine .inr ⟨_, h, prim_post hinv fun m'' => ?_⟩
    rw [hw']
    simp only [Rv, RObj, NatObj, boxWord]
    exact .inl ⟨hs, hp'⟩

/-! ## The emitted function of a linked primitive -/

/-- The function the emitter emits for the linked primitive `e`: `shlFn` for `Nat.shiftLeft`, else one call of its symbol. -/
def linkCode (e : NatCall) : MFunc :=
  match e.name with
  | ``Nat.shiftLeft => shlFn (mangle (nameStr ``Nat.shiftLeft))
  | _ => linkedFn e

/-- A property of the emitted functions of `natCalls` holds if it holds of the call for every entry, and of `shlFn`. -/
theorem linkCode_cases {P : NatCall → MFunc → Prop} (h : ∀ e ∈ natCalls, P e (linkedFn e))
    (hs : P natCalls[1] (shlFn (mangle (nameStr ``Nat.shiftLeft)))) : ∀ e ∈ natCalls, P e (linkCode e) := by
  have h' := h
  simp only [natCalls, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at h' ⊢
  exact ⟨h'.1, hs, h'.2.2⟩

/-- The specification of the emitted function of every linked primitive. -/
theorem linkCode_spec (R : RtCtx) (T : MTy → TypeAttr) :
    ∀ e ∈ natCalls, PrimFnSpec R T e.name (linkedPs e) .obj (linkCode e) :=
  linkCode_cases (P := fun e fn => PrimFnSpec R T e.name (linkedPs e) .obj fn)
    (fun _ he => linked_spec he R T) (shiftLeft_spec R T)

end PureVeir.Proof
