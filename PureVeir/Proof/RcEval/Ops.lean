module

public import PureVeir.Proof.RcEval.Kern
import all Veir.Data.Pointer.Basic
import all Veir.IR.Attribute
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation
import all Veir.Data.LLVM.Int.Basic
import all Veir.Data.LLVM.Ptr.Basic

/-!
# The operations of the evaluator

An operation of the evaluator that gives a value is the operation of the semantics (`evalBin_sound`,
`evalCmp_sound`, `evalCast_sound`, `addOff_sound`), a load of the evaluator is one of the interpreter
(`load_int`, `load_ptr`), and a value has its type (`VR.conforms`).
-/

@[expose] public section

namespace PureVeir.Proof.RcEval

open Veir Veir.Data PureVeir.Compiler PureVeir.Proof PureVeir.Proof.Mpn PureVeir.Proof.RcLink

/-- The integer `n` of width `w`. -/
abbrev iv (w n : Nat) : LLVM.Int w := .val (BitVec.ofNat w n)

theorem ofNat_toNat_lt {w n : Nat} (h : n < 2 ^ w) : (BitVec.ofNat w n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem evalBin_sound {op : String} {w x y z : Nat} (hx : x < 2 ^ w) (hy : y < 2 ^ w)
    (h : evalBin op w x y = some z) : z < 2 ^ w ∧ binopSem op (iv w x) (iv w y) = some (iv w z) := by
  have ex := ofNat_toNat_lt hx
  have ey := ofNat_toNat_lt hy
  have hp : 0 < 2 ^ w := Nat.two_pow_pos w
  unfold evalBin at h
  split at h
  · rename_i ho; subst ho; cases h
    refine ⟨Nat.mod_lt _ hp, ?_⟩
    simp only [binopSem, LLVM.Int.add, Id.run]
    simp
    apply BitVec.eq_of_toNat_eq; simp
  split at h
  · rename_i ho; subst ho; cases h
    refine ⟨Nat.mod_lt _ hp, ?_⟩
    simp only [binopSem, LLVM.Int.sub, Id.run]
    simp
    apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt hy]
  split at h
  · rename_i ho; subst ho; cases h
    refine ⟨Nat.mod_lt _ hp, ?_⟩
    simp only [binopSem, LLVM.Int.mul, Id.run]
    simp
    apply BitVec.eq_of_toNat_eq; simp
  split at h
  · rename_i ho; subst ho; cases h
    refine ⟨Nat.lt_of_le_of_lt Nat.and_le_left hx, ?_⟩
    simp only [binopSem, LLVM.Int.and]
    refine congrArg some (congrArg LLVM.Int.val ?_)
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, ex, ey, ofNat_toNat_lt (Nat.lt_of_le_of_lt Nat.and_le_left hx)]
  split at h
  · rename_i ho; subst ho; cases h
    refine ⟨Nat.or_lt_two_pow hx hy, ?_⟩
    simp only [binopSem, LLVM.Int.or, Id.run]
    simp
  split at h
  · rename_i ho; subst ho; cases h
    refine ⟨Nat.xor_lt_two_pow hx hy, ?_⟩
    simp only [binopSem, LLVM.Int.xor]
    refine congrArg some (congrArg LLVM.Int.val ?_)
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_xor, ex, ey, ofNat_toNat_lt (Nat.xor_lt_two_pow hx hy)]
  split at h
  · rename_i ho; subst ho
    split at h
    · rename_i hyw
      cases h
      refine ⟨Nat.mod_lt _ hp, ?_⟩
      simp only [binopSem, LLVM.Int.shl, Id.run]
      simp [Nat.mod_eq_of_lt hy]
      rw [ite_eq_right (by omega)]
      refine congrArg LLVM.Int.val ?_
      apply BitVec.eq_of_toNat_eq
      simp [Nat.shiftLeft_eq, Nat.mod_eq_of_lt hx]
    · cases h
  split at h
  · rename_i ho; subst ho
    split at h
    · rename_i hyw
      cases h
      have hz : x >>> y < 2 ^ w := Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) hx
      refine ⟨hz, ?_⟩
      simp only [binopSem, LLVM.Int.lshr, Id.run]
      simp [Nat.mod_eq_of_lt hy]
      rw [ite_eq_right (by omega)]
      refine congrArg LLVM.Int.val ?_
      apply BitVec.eq_of_toNat_eq
      simp [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hz]
    · cases h
  split at h
  · rename_i ho; subst ho
    split at h
    · cases h
    · rename_i h0
      cases h
      have hz : x / y < 2 ^ w := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx
      refine ⟨hz, ?_⟩
      have hb : BitVec.ofNat w y ≠ 0#w := fun e => h0 (by rw [← ey, e]; simp)
      simp only [binopSem, LLVM.Int.isUnsignedDivisionUB, LLVM.Int.udiv, Id.run]
      simp [hb]
      apply BitVec.eq_of_toNat_eq
      simp [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt hz]
  split at h
  · rename_i ho; subst ho
    split at h
    · cases h
    · rename_i h0
      cases h
      have hz : x % y < 2 ^ w := Nat.lt_of_le_of_lt (Nat.mod_le _ _) hx
      refine ⟨hz, ?_⟩
      have hb : BitVec.ofNat w y ≠ 0#w := fun e => h0 (by rw [← ey, e]; simp)
      simp only [binopSem, LLVM.Int.isUnsignedDivisionUB, LLVM.Int.urem, Id.run]
      simp [hb]
      apply BitVec.eq_of_toNat_eq
      simp [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt hz]
  · cases h

theorem evalCmp_sound {pred w x y : Nat} {b : Bool} (hx : x < 2 ^ w) (hy : y < 2 ^ w)
    (h : evalCmp pred x y = some b) : ∃ pr, LLVM.IntPred.fromNat pred = some pr ∧
      LLVM.Int.icmp (iv w x) (iv w y) pr = iv 1 (if b then 1 else 0) := by
  have ex := ofNat_toNat_lt hx
  have ey := ofNat_toNat_lt hy
  have heq : (BitVec.ofNat w x == BitVec.ofNat w y) = Nat.beq x y := by
    rw [Bool.eq_iff_iff, beq_iff_eq, Nat.beq_eq, ← BitVec.toNat_inj, ex, ey]
  have hlt : ∀ {a b : Nat}, a < 2 ^ w → b < 2 ^ w → (BitVec.ofNat w a).ult (BitVec.ofNat w b) = Nat.ble (a + 1) b := by
    intro a b ha hb
    rw [BitVec.ult, ofNat_toNat_lt ha, ofNat_toNat_lt hb, Bool.eq_iff_iff, decide_eq_true_iff, Nat.ble_eq]; rfl
  have hle : ∀ {a b : Nat}, a < 2 ^ w → b < 2 ^ w → (BitVec.ofNat w a).ule (BitVec.ofNat w b) = Nat.ble a b := by
    intro a b ha hb
    rw [BitVec.ule, ofNat_toNat_lt ha, ofNat_toNat_lt hb, Bool.eq_iff_iff, decide_eq_true_iff, Nat.ble_eq]
  unfold evalCmp at h
  split at h
  · cases h
    refine ⟨.eq, rfl, ?_⟩
    simp only [LLVM.Int.icmp, LLVM.IntPred.eval, Id.run, heq]
    cases Nat.beq x y <;> rfl
  · cases h
    refine ⟨.ne, rfl, ?_⟩
    simp only [LLVM.Int.icmp, LLVM.IntPred.eval, Id.run, bne, heq]
    cases Nat.beq x y <;> rfl
  · cases h
    refine ⟨.ult, rfl, ?_⟩
    simp only [LLVM.Int.icmp, LLVM.IntPred.eval, Id.run, hlt hx hy]
    cases Nat.ble (x + 1) y <;> rfl
  · cases h
    refine ⟨.ule, rfl, ?_⟩
    simp only [LLVM.Int.icmp, LLVM.IntPred.eval, Id.run, hle hx hy]
    cases Nat.ble x y <;> rfl
  · cases h
    refine ⟨.ugt, rfl, ?_⟩
    simp only [LLVM.Int.icmp, LLVM.IntPred.eval, Id.run, hlt hy hx]
    cases Nat.ble (y + 1) x <;> rfl
  · cases h
    refine ⟨.uge, rfl, ?_⟩
    simp only [LLVM.Int.icmp, LLVM.IntPred.eval, Id.run, hle hy hx]
    cases Nat.ble y x <;> rfl
  · cases h

theorem evalCast_sound {op : String} {src dst : MTy} {v z : KV} {rv : RuntimeValue} (m : MemoryState)
    (hv : VR v rv) (h : evalCast op src dst v = some z) : ∃ rz, castSem m op src dst rv = some rz ∧ VR z rz := by
  unfold evalCast at h
  split at h
  · rename_i a b a' x
    obtain ⟨hx, rfl⟩ := hv
    split at h
    · rename_i ha; subst ha
      split at h
      · rename_i ho; subst ho
        split at h
        · rename_i hab
          cases h
          have hxb : x < 2 ^ b := Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt hab))
          refine ⟨_, by simp only [castSem]; rw [dite_eq_left ⟨trivial, hab⟩], hxb, ?_⟩
          simp only [LLVM.Int.zext, Id.run]
          simp
          apply BitVec.eq_of_toNat_eq
          simp [Nat.mod_eq_of_lt hx]
        · cases h
      · split at h
        · rename_i ho; subst ho
          split at h
          · rename_i hab
            cases h
            refine ⟨_, by simp only [castSem]; rw [dite_eq_left ⟨trivial, hab⟩], Nat.mod_lt _ (Nat.two_pow_pos _), ?_⟩
            simp only [LLVM.Int.trunc, Id.run]
            simp
            apply BitVec.eq_of_toNat_eq
            simp [Nat.mod_eq_of_lt hx]
          · cases h
        · cases h
    · cases h
  · rename_i a a' x
    obtain ⟨hx, rfl⟩ := hv
    split at h
    · rename_i hc
      obtain ⟨rfl, rfl, rfl⟩ := hc
      cases h
      exact ⟨_, by simp only [castSem]; rw [dite_eq_left trivial], hx, by simp only [ptrOf_word]⟩
    · cases h
  · rename_i b x
    obtain ⟨hx, rfl⟩ := hv
    split at h
    · rename_i hc
      obtain ⟨rfl, rfl⟩ := hc
      cases h
      exact ⟨_, rfl, hx, by rw [ptrtoint_word]⟩
    · cases h
  · cases h

theorem addOff_sound {a : Nat} (ha : a < 2 ^ 64) (off : Int) :
    addOff a off < 2 ^ 64 ∧ gepSem (.val (ptrAt a)) off = .val (ptrAt (addOff a off)) := by
  have hlt : addOff a off < 2 ^ 64 := by
    unfold addOff; split <;> exact Nat.mod_lt _ (by decide)
  refine ⟨hlt, ?_⟩
  simp only [gepSem, ptrAt_address ha]
  congr 2
  show UInt64.ofInt _ = UInt64.ofNat _
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_ofNat_of_lt' hlt]
  have : (UInt64.ofInt ((a : Int) + off)).toNat = (((a : Int) + off) % 2 ^ 64).toNat := by
    unfold UInt64.ofInt
    rw [UInt64.toNat_ofNat_of_lt']
    show _ < 2 ^ 64
    omega
  rw [this]
  unfold addOff
  split
  · rename_i n; simp only [Int.ofNat_eq_natCast]; omega
  · rename_i n; omega

/-! ## Loads -/

variable {n₀ d₀ B : Nat} {k k' : KM} {m m' : MemoryState} {T : MTy → TypeAttr}

theorem load_int (hT : TOK T) (h : MR n₀ d₀ B k m) {a w s n : Nat} (hs : szOf w = some s)
    (hl : k.load a s = some n) : n < 2 ^ w ∧ m.llvmLoad (ptrAt a) (T (.i w)) = .ok (.int w (iv w n)) := by
  obtain ⟨h1, h2, h3⟩ := szOf_cases hs
  obtain ⟨h4, h5⟩ := h.load hl
  refine ⟨by rw [h2]; exact h4.1, ?_⟩
  obtain ⟨sg, hi⟩ := hT.int w
  subst h3
  rcases h1 with rfl | rfl | rfl | rfl
  · exact llvmLoad_i8_of_scalarAt h4 h5 hi
  · exact llvmLoad_i16_of_halfAt h4 h5 hi
  · exact llvmLoad_i32_of_scalarAt h4 h5 hi
  · exact llvmLoad_i64_of_wordAt h4 h5 hi

theorem load_ptr (hT : TOK T) (h : MR n₀ d₀ B k m) {a n : Nat} (hl : k.load a 8 = some n) :
    n < 2 ^ 64 ∧ m.llvmLoad (ptrAt a) (T .ptr) = .ok (.addr (.val (ptrAt n))) := by
  obtain ⟨h4, h5⟩ := h.load hl
  obtain ⟨pa, hp⟩ := hT.ptr
  exact ⟨h4.1, llvmLoad_ptr_of_wordAt h4 h5 hp⟩

/-- A value conforms to its type. -/
theorem VR.conforms (hT : TOK T) {v : KV} {rv : RuntimeValue} {t : MTy} (h : VR v rv) (ht : v.hasTy t = true) :
    rv.Conforms (T t) := by
  unfold KV.hasTy at ht
  split at ht
  · obtain rfl := Nat.eq_of_beq_eq_true ht
    obtain ⟨-, rfl⟩ := h; exact conforms_int (hT.int _) _
  · obtain ⟨-, rfl⟩ := h; exact conforms_addr hT.ptr _
  · obtain rfl := Nat.eq_of_beq_eq_true ht
    obtain ⟨x, rfl⟩ := h; exact conforms_int (hT.int _) _
  · cases ht

end PureVeir.Proof.RcEval
