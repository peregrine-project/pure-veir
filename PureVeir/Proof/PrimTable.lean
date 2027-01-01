module

public import PureVeir.Proof.PrimTag
public import PureVeir.Proof.PrimCall
public import PureVeir.Proof.PrimShl
public import PureVeir.Proof.PrimBit
public import PureVeir.Proof.UIntPassB.Spec64
public import PureVeir.Proof.FUInt.TableW

/-!
# The emitted builtins with a specification, and `RuntimeSpec`

`primLit g` is the function the emitter emits for the builtin `g` (that `compileBuiltin` emits
exactly these is checked in the kernel in `PureVeirTest/PrimNonVacuity.lean`), for the
builtins of `specPrims`. Their specifications `PrimFnSpec` are proved (`primSpecs`), because the
module contains the body of every builtin, for every oracle whose runtime entry points meet their
models; `RuntimeSpec N E ps` collects the platform assumption the `USize` builtins need and the
models of the runtime entry points.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

/-- The emitted function of each 64-bit builtin of the 64-bit builtin development (`UIntPassB/Spec64.lean`), and
of the 8-, 16- and 32-bit builtins of the narrow builtin development (the arms of `primLitW`, `FUInt/TableW.lean`,
listed one by one so that a case split on `primLitU` gives a closed function in every arm). -/
def primLitU : Name → Option MFunc
  | ``UInt64.sub => some (uBinFn (mangle (nameStr ``UInt64.sub)) 64 "sub")
  | ``UInt64.div => some (uDivFn (mangle (nameStr ``UInt64.div)) 64 true)
  | ``UInt64.land => some (uBinFn (mangle (nameStr ``UInt64.land)) 64 "and")
  | ``UInt64.lor => some (uBinFn (mangle (nameStr ``UInt64.lor)) 64 "or")
  | ``UInt64.xor => some (uBinFn (mangle (nameStr ``UInt64.xor)) 64 "xor")
  | ``UInt64.shiftRight => some (uShrFn (mangle (nameStr ``UInt64.shiftRight)) 64)
  | ``UInt64.decLt => some (uCmpFn (mangle (nameStr ``UInt64.decLt)) 64 6)
  | ``UInt64.decLe => some (uCmpFn (mangle (nameStr ``UInt64.decLe)) 64 7)
  | ``UInt64.complement => some (uNotFn (mangle (nameStr ``UInt64.complement)) 64)
  | ``UInt64.neg => some (uNegFn (mangle (nameStr ``UInt64.neg)) 64)
  | ``USize.add => some (uBinFn (mangle (nameStr ``USize.add)) 64 "add")
  | ``USize.div => some (uDivFn (mangle (nameStr ``USize.div)) 64 true)
  | ``USize.mod => some (uDivFn (mangle (nameStr ``USize.mod)) 64 false)
  | ``USize.land => some (uBinFn (mangle (nameStr ``USize.land)) 64 "and")
  | ``USize.lor => some (uBinFn (mangle (nameStr ``USize.lor)) 64 "or")
  | ``USize.xor => some (uBinFn (mangle (nameStr ``USize.xor)) 64 "xor")
  | ``USize.shiftLeft => some (uShlFn (mangle (nameStr ``USize.shiftLeft)) 64)
  | ``USize.shiftRight => some (uShrFn (mangle (nameStr ``USize.shiftRight)) 64)
  | ``USize.decEq => some (uCmpFn (mangle (nameStr ``USize.decEq)) 64 0)
  | ``USize.decLt => some (uCmpFn (mangle (nameStr ``USize.decLt)) 64 6)
  | ``USize.decLe => some (uCmpFn (mangle (nameStr ``USize.decLe)) 64 7)
  | ``USize.complement => some (uNotFn (mangle (nameStr ``USize.complement)) 64)
  | ``USize.neg => some (uNegFn (mangle (nameStr ``USize.neg)) 64)
  -- The 8-, 16- and 32-bit builtins, as in `primLitW` (`FUInt/TableW.lean`).
  | ``UInt8.mod => some (uDivFn (mangle (nameStr ``UInt8.mod)) 8 false)
  | ``UInt8.land => some (uBinFn (mangle (nameStr ``UInt8.land)) 8 "and")
  | ``UInt8.lor => some (uBinFn (mangle (nameStr ``UInt8.lor)) 8 "or")
  | ``UInt8.shiftLeft => some (uShlFn (mangle (nameStr ``UInt8.shiftLeft)) 8)
  | ``UInt8.shiftRight => some (uShrFn (mangle (nameStr ``UInt8.shiftRight)) 8)
  | ``UInt8.complement => some (uNotFn (mangle (nameStr ``UInt8.complement)) 8)
  | ``UInt8.neg => some (uNegFn (mangle (nameStr ``UInt8.neg)) 8)
  | ``UInt8.decEq => some (uCmpFn (mangle (nameStr ``UInt8.decEq)) 8 0)
  | ``UInt8.decLt => some (uCmpFn (mangle (nameStr ``UInt8.decLt)) 8 6)
  | ``UInt8.decLe => some (uCmpFn (mangle (nameStr ``UInt8.decLe)) 8 7)
  | ``UInt16.sub => some (uBinFn (mangle (nameStr ``UInt16.sub)) 16 "sub")
  | ``UInt16.mul => some (uBinFn (mangle (nameStr ``UInt16.mul)) 16 "mul")
  | ``UInt16.div => some (uDivFn (mangle (nameStr ``UInt16.div)) 16 true)
  | ``UInt16.xor => some (uBinFn (mangle (nameStr ``UInt16.xor)) 16 "xor")
  | ``UInt16.mod => some (uDivFn (mangle (nameStr ``UInt16.mod)) 16 false)
  | ``UInt16.land => some (uBinFn (mangle (nameStr ``UInt16.land)) 16 "and")
  | ``UInt16.lor => some (uBinFn (mangle (nameStr ``UInt16.lor)) 16 "or")
  | ``UInt16.shiftLeft => some (uShlFn (mangle (nameStr ``UInt16.shiftLeft)) 16)
  | ``UInt16.shiftRight => some (uShrFn (mangle (nameStr ``UInt16.shiftRight)) 16)
  | ``UInt16.complement => some (uNotFn (mangle (nameStr ``UInt16.complement)) 16)
  | ``UInt16.neg => some (uNegFn (mangle (nameStr ``UInt16.neg)) 16)
  | ``UInt16.decEq => some (uCmpFn (mangle (nameStr ``UInt16.decEq)) 16 0)
  | ``UInt16.decLt => some (uCmpFn (mangle (nameStr ``UInt16.decLt)) 16 6)
  | ``UInt16.decLe => some (uCmpFn (mangle (nameStr ``UInt16.decLe)) 16 7)
  | ``UInt32.sub => some (uBinFn (mangle (nameStr ``UInt32.sub)) 32 "sub")
  | ``UInt32.mul => some (uBinFn (mangle (nameStr ``UInt32.mul)) 32 "mul")
  | ``UInt32.div => some (uDivFn (mangle (nameStr ``UInt32.div)) 32 true)
  | ``UInt32.xor => some (uBinFn (mangle (nameStr ``UInt32.xor)) 32 "xor")
  | ``UInt32.mod => some (uDivFn (mangle (nameStr ``UInt32.mod)) 32 false)
  | ``UInt32.land => some (uBinFn (mangle (nameStr ``UInt32.land)) 32 "and")
  | ``UInt32.lor => some (uBinFn (mangle (nameStr ``UInt32.lor)) 32 "or")
  | ``UInt32.shiftLeft => some (uShlFn (mangle (nameStr ``UInt32.shiftLeft)) 32)
  | ``UInt32.shiftRight => some (uShrFn (mangle (nameStr ``UInt32.shiftRight)) 32)
  | ``UInt32.complement => some (uNotFn (mangle (nameStr ``UInt32.complement)) 32)
  | ``UInt32.neg => some (uNegFn (mangle (nameStr ``UInt32.neg)) 32)
  | ``UInt32.decEq => some (uCmpFn (mangle (nameStr ``UInt32.decEq)) 32 0)
  | ``UInt32.decLe => some (uCmpFn (mangle (nameStr ``UInt32.decLe)) 32 7)
  | _ => none

theorem primLitU_name {g : Name} {fn : MFunc} (h : primLitU g = some fn) :
    fn.name = mangle (nameStr g) := by
  unfold primLitU at h
  split at h <;> (try cases h) <;> rfl

/-- The emitted function of each builtin with a specification. -/
def primLit : Name → Option MFunc
  | ``Nat.decEq => some (cmpFn (mangle (nameStr ``Nat.decEq)) 0 "lean_nat_big_eq")
  | ``Nat.beq => some (cmpFn (mangle (nameStr ``Nat.beq)) 0 "lean_nat_big_eq")
  | ``Nat.decLt => some (cmpFn (mangle (nameStr ``Nat.decLt)) 6 "lean_nat_big_lt")
  | ``Nat.blt => some (cmpFn (mangle (nameStr ``Nat.blt)) 6 "lean_nat_big_lt")
  | ``Nat.decLe => some (cmpFn (mangle (nameStr ``Nat.decLe)) 7 "lean_nat_big_le")
  | ``Nat.ble => some (cmpFn (mangle (nameStr ``Nat.ble)) 7 "lean_nat_big_le")
  | ``Nat.add => some (addFn (mangle (nameStr ``Nat.add)))
  | ``Nat.sub => some (subFn (mangle (nameStr ``Nat.sub)))
  | ``Nat.mul => some (mulFn (mangle (nameStr ``Nat.mul)))
  | ``Nat.div => some (divFn (mangle (nameStr ``Nat.div)) "udiv" "c11" "lean_nat_big_div")
  | ``Nat.mod => some (divFn (mangle (nameStr ``Nat.mod)) "urem" "v9" "lean_nat_big_mod")
  | ``Nat.shiftRight => some (shrFn (mangle (nameStr ``Nat.shiftRight)))
  | ``Nat.shiftLeft => some (shlFn (mangle (nameStr ``Nat.shiftLeft)))
  | ``Nat.land => some (landFn (mangle (nameStr ``Nat.land)))
  | ``Nat.lor => some (lorFn (mangle (nameStr ``Nat.lor)))
  | ``Nat.xor => some (xorFn (mangle (nameStr ``Nat.xor)))
  | ``UInt8.add => some (uBinFn (mangle (nameStr ``UInt8.add)) 8 "add")
  | ``UInt8.sub => some (uBinFn (mangle (nameStr ``UInt8.sub)) 8 "sub")
  | ``UInt8.mul => some (uBinFn (mangle (nameStr ``UInt8.mul)) 8 "mul")
  | ``UInt8.xor => some (uBinFn (mangle (nameStr ``UInt8.xor)) 8 "xor")
  | ``UInt8.div => some (uDivFn (mangle (nameStr ``UInt8.div)) 8 true)
  | ``UInt8.ofNat => some (ofNatFn (mangle (nameStr ``UInt8.ofNat)) 8 "lean_uint8_of_big_nat")
  | ``UInt8.toNat => some (toNatFn (mangle (nameStr ``UInt8.toNat)) 8)
  | ``UInt16.add => some (uBinFn (mangle (nameStr ``UInt16.add)) 16 "add")
  | ``UInt16.ofNat => some (ofNatFn (mangle (nameStr ``UInt16.ofNat)) 16 "lean_uint16_of_big_nat")
  | ``UInt16.toNat => some (toNatFn (mangle (nameStr ``UInt16.toNat)) 16)
  | ``UInt32.add => some (uBinFn (mangle (nameStr ``UInt32.add)) 32 "add")
  | ``UInt32.ofNat => some (ofNatFn (mangle (nameStr ``UInt32.ofNat)) 32 "lean_uint32_of_big_nat")
  | ``UInt32.toNat => some (toNatFn (mangle (nameStr ``UInt32.toNat)) 32)
  | ``UInt32.decLt => some (uCmpFn (mangle (nameStr ``UInt32.decLt)) 32 6)
  | ``UInt64.add => some (uBinFn (mangle (nameStr ``UInt64.add)) 64 "add")
  | ``UInt64.mul => some (uBinFn (mangle (nameStr ``UInt64.mul)) 64 "mul")
  | ``UInt64.mod => some (uDivFn (mangle (nameStr ``UInt64.mod)) 64 false)
  | ``UInt64.shiftLeft => some (uShlFn (mangle (nameStr ``UInt64.shiftLeft)) 64)
  | ``UInt64.decEq => some (uCmpFn (mangle (nameStr ``UInt64.decEq)) 64 0)
  | ``UInt64.ofNat => some (ofNat64Fn (mangle (nameStr ``UInt64.ofNat)) "lean_uint64_of_big_nat")
  | ``UInt64.toNat => some (toNat64Fn (mangle (nameStr ``UInt64.toNat)) "lean_big_uint64_to_nat")
  | `getObjTagNat => some (tagFn (mangle (nameStr `getObjTagNat)))
  | ``USize.mul => some (uBinFn (mangle (nameStr ``USize.mul)) 64 "mul")
  | ``USize.sub => some (uBinFn (mangle (nameStr ``USize.sub)) 64 "sub")
  | ``USize.ofNat => some (ofNat64Fn (mangle (nameStr ``USize.ofNat)) "lean_usize_of_big_nat")
  | ``USize.toNat => some (toNat64Fn (mangle (nameStr ``USize.toNat)) "lean_big_usize_to_nat")
  | g => match natCall? g with
    | some e => some (linkedFn e)
    | none => primLitU g

/-- The emitted function of a linked primitive. -/
theorem primLit_call : ∀ e ∈ natCalls, primLit e.name = some (linkCode e) := by
  simp only [natCalls, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  and_intros <;> rfl

/-- The signature of a linked primitive. -/
theorem builtinSig_call : ∀ e ∈ natCalls, builtinSig e.name = some (linkedPs e, .obj) := by
  simp only [natCalls, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  and_intros <;> rfl

/-- The `USize` builtins: their λpure width is `System.Platform.numBits`. -/
def usizePrims : List Name := [``USize.mul, ``USize.sub, ``USize.ofNat, ``USize.toNat]
  ++ [``USize.add, ``USize.div, ``USize.mod, ``USize.land, ``USize.lor, ``USize.xor,
    ``USize.shiftLeft, ``USize.shiftRight, ``USize.decEq, ``USize.decLt, ``USize.decLe,
    ``USize.complement, ``USize.neg]

theorem primLit_name {g : Name} {fn : MFunc} (h : primLit g = some fn) :
    fn.name = mangle (nameStr g) := by
  unfold primLit at h
  split at h <;> try (cases h; rfl)
  split at h
  · rename_i he
    cases h
    rw [← (natCall?_spec he).2]; rfl
  · exact primLitU_name h

/-- What the model of a program whose emitted builtins are `ps` assumes of the runtime (the
    trusted base), for the representation `N` of runtime numbers and the runtime's external
    functions `E` (the interpretation of the module's externals). The module contains the body of
    every builtin, and the emitted functions meet the λpure meaning of their builtins by proof
    (`primSpecs`) for every oracle that meets the models of the runtime entry points. Fields:
    * `platform`: if `ps` has a `USize` builtin, the width of `USize` in the λpure semantics,
      `System.Platform.numBits`, is 64, the width the emitter computes with;
    * `models`: each runtime entry point the builtins call implements its model
      (`RtModels`, one field per entry point). -/
structure RuntimeSpec (N : NatRep) (E : CallOracle) (ps : List Name) : Prop where
  platform : (∃ g ∈ ps, g ∈ usizePrims) → System.Platform.numBits = 64
  models : RtModels N E

/-- The platform part of `RuntimeSpec`, the only part `primSpecs` needs. -/
structure PlatformSpec (ps : List Name) : Prop where
  platform : (∃ g ∈ ps, g ∈ usizePrims) → System.Platform.numBits = 64

theorem RuntimeSpec.toPlatform {N : NatRep} {E : CallOracle} {ps : List Name}
    (h : RuntimeSpec N E ps) : PlatformSpec ps := ⟨h.platform⟩

theorem platformSpec {ps : List Name} (h : ∀ g ∈ ps, g ∉ usizePrims) : PlatformSpec ps :=
  ⟨fun ⟨g, hg, hu⟩ => absurd hu (h g hg)⟩

/-- `RuntimeSpec` for programs without `USize` builtins, from the models. -/
theorem runtimeSpec {N : NatRep} {E : CallOracle} {ps : List Name} (h : ∀ g ∈ ps, g ∉ usizePrims)
    (hm : RtModels N E) : RuntimeSpec N E ps :=
  ⟨fun ⟨g, hg, hu⟩ => absurd hu (h g hg), hm⟩

/-- `primSpecs` for the builtins of `primLitU`. -/
theorem primSpecsU {ps : List Name} (hrt : PlatformSpec ps) :
    ∀ g fn, g ∈ ps → primLitU g = some fn → ∃ ps' rt, builtinSig g = some (ps', rt) ∧
      fn.name = mangle (nameStr g) ∧ fn.ret = rt.mty ∧ ∀ R T, PrimFnSpec R T g ps' rt fn := by
  intro g fn hg h
  unfold primLitU at h
  split at h <;> (try cases h)
  · exact ⟨_, _, rfl, rfl, rfl, u64sub_spec⟩
  · exact ⟨_, _, rfl, rfl, rfl, u64div_spec⟩
  · exact ⟨_, _, rfl, rfl, rfl, u64land_spec⟩
  · exact ⟨_, _, rfl, rfl, rfl, u64lor_spec⟩
  · exact ⟨_, _, rfl, rfl, rfl, u64xor_spec⟩
  · exact ⟨_, _, rfl, rfl, rfl, u64shiftRight_spec⟩
  · exact ⟨_, _, rfl, rfl, rfl, u64decLt_spec⟩
  · exact ⟨_, _, rfl, rfl, rfl, u64decLe_spec⟩
  · exact ⟨_, _, rfl, rfl, rfl, u64complement_spec⟩
  · exact ⟨_, _, rfl, rfl, rfl, u64neg_spec⟩
  · exact ⟨_, _, rfl, rfl, rfl, usizeAdd_spec (hrt.platform ⟨_, hg, by simp [usizePrims]⟩)⟩
  · exact ⟨_, _, rfl, rfl, rfl, usizeDiv_spec (hrt.platform ⟨_, hg, by simp [usizePrims]⟩)⟩
  · exact ⟨_, _, rfl, rfl, rfl, usizeMod_spec (hrt.platform ⟨_, hg, by simp [usizePrims]⟩)⟩
  · exact ⟨_, _, rfl, rfl, rfl, usizeLand_spec (hrt.platform ⟨_, hg, by simp [usizePrims]⟩)⟩
  · exact ⟨_, _, rfl, rfl, rfl, usizeLor_spec (hrt.platform ⟨_, hg, by simp [usizePrims]⟩)⟩
  · exact ⟨_, _, rfl, rfl, rfl, usizeXor_spec (hrt.platform ⟨_, hg, by simp [usizePrims]⟩)⟩
  · exact ⟨_, _, rfl, rfl, rfl, usizeShiftLeft_spec (hrt.platform ⟨_, hg, by simp [usizePrims]⟩)⟩
  · exact ⟨_, _, rfl, rfl, rfl, usizeShiftRight_spec (hrt.platform ⟨_, hg, by simp [usizePrims]⟩)⟩
  · exact ⟨_, _, rfl, rfl, rfl, usizeDecEq_spec (hrt.platform ⟨_, hg, by simp [usizePrims]⟩)⟩
  · exact ⟨_, _, rfl, rfl, rfl, usizeDecLt_spec (hrt.platform ⟨_, hg, by simp [usizePrims]⟩)⟩
  · exact ⟨_, _, rfl, rfl, rfl, usizeDecLe_spec (hrt.platform ⟨_, hg, by simp [usizePrims]⟩)⟩
  · exact ⟨_, _, rfl, rfl, rfl, usizeComplement_spec (hrt.platform ⟨_, hg, by simp [usizePrims]⟩)⟩
  · exact ⟨_, _, rfl, rfl, rfl, usizeNeg_spec (hrt.platform ⟨_, hg, by simp [usizePrims]⟩)⟩
  all_goals exact primSpecsW _ _ rfl

/-- `primSpecs` for the builtins that do not read the tag of an object: in every context. -/
theorem primSpecsN {ps : List Name} (hrt : PlatformSpec ps) :
    ∀ g fn, g ∈ ps → primLit g = some fn → g ≠ `getObjTagNat →
      ∃ ps' rt, builtinSig g = some (ps', rt) ∧
      fn.name = mangle (nameStr g) ∧ fn.ret = rt.mty ∧ ∀ R T, PrimFnSpec R T g ps' rt fn := by
  intro g fn hg h hne
  unfold primLit at h
  split at h <;> (try cases h)
  · exact ⟨_, _, rfl, rfl, rfl, decEq_spec⟩
  · exact ⟨_, _, rfl, rfl, rfl, beq_spec⟩
  · exact ⟨_, _, rfl, rfl, rfl, decLt_spec⟩
  · exact ⟨_, _, rfl, rfl, rfl, blt_spec⟩
  · exact ⟨_, _, rfl, rfl, rfl, decLe_spec⟩
  · exact ⟨_, _, rfl, rfl, rfl, ble_spec⟩
  · exact ⟨_, _, rfl, rfl, rfl, add_spec⟩
  · exact ⟨_, _, rfl, rfl, rfl, sub_spec⟩
  · exact ⟨_, _, rfl, rfl, rfl, mul_spec⟩
  · exact ⟨_, _, rfl, rfl, rfl, div_spec⟩
  · exact ⟨_, _, rfl, rfl, rfl, mod_spec⟩
  · exact ⟨_, _, rfl, rfl, rfl, shiftRight_spec⟩
  · exact ⟨_, _, rfl, rfl, rfl, shiftLeft_spec⟩
  · exact ⟨_, _, rfl, rfl, rfl, land_spec⟩
  · exact ⟨_, _, rfl, rfl, rfl, lor_spec⟩
  · exact ⟨_, _, rfl, rfl, rfl, xor_spec⟩
  · exact ⟨_, _, rfl, rfl, rfl, u8add_spec⟩
  · exact ⟨_, _, rfl, rfl, rfl, u8sub_spec⟩
  · exact ⟨_, _, rfl, rfl, rfl, u8mul_spec⟩
  · exact ⟨_, _, rfl, rfl, rfl, u8xor_spec⟩
  · exact ⟨_, _, rfl, rfl, rfl, u8div_spec⟩
  · exact ⟨_, _, rfl, rfl, rfl, u8ofNat_spec⟩
  · exact ⟨_, _, rfl, rfl, rfl, u8toNat_spec⟩
  · exact ⟨_, _, rfl, rfl, rfl, u16add_spec⟩
  · exact ⟨_, _, rfl, rfl, rfl, u16ofNat_spec⟩
  · exact ⟨_, _, rfl, rfl, rfl, u16toNat_spec⟩
  · exact ⟨_, _, rfl, rfl, rfl, u32add_spec⟩
  · exact ⟨_, _, rfl, rfl, rfl, u32ofNat_spec⟩
  · exact ⟨_, _, rfl, rfl, rfl, u32toNat_spec⟩
  · exact ⟨_, _, rfl, rfl, rfl, u32decLt_spec⟩
  · exact ⟨_, _, rfl, rfl, rfl, u64add_spec⟩
  · exact ⟨_, _, rfl, rfl, rfl, u64mul_spec⟩
  · exact ⟨_, _, rfl, rfl, rfl, u64mod_spec⟩
  · exact ⟨_, _, rfl, rfl, rfl, u64shiftLeft_spec⟩
  · exact ⟨_, _, rfl, rfl, rfl, u64decEq_spec⟩
  · exact ⟨_, _, rfl, rfl, rfl, u64ofNat_spec⟩
  · exact ⟨_, _, rfl, rfl, rfl, u64toNat_spec⟩
  · exact absurd rfl hne
  · exact ⟨_, _, rfl, rfl, rfl, usizeMul_spec (hrt.platform ⟨_, hg, by simp [usizePrims]⟩)⟩
  · exact ⟨_, _, rfl, rfl, rfl, usizeSub_spec (hrt.platform ⟨_, hg, by simp [usizePrims]⟩)⟩
  · exact ⟨_, _, rfl, rfl, rfl, usizeOfNat_spec (hrt.platform ⟨_, hg, by simp [usizePrims]⟩)⟩
  · exact ⟨_, _, rfl, rfl, rfl, usizeToNat_spec (hrt.platform ⟨_, hg, by simp [usizePrims]⟩)⟩
  · split at h
    · rename_i he
      cases h
      obtain ⟨hm, rfl⟩ := natCall?_spec he
      exact ⟨_, _, builtinSig_call _ hm, rfl, rfl, linked_spec hm⟩
    · exact primSpecsU hrt g fn hg h

/-- The emitted function of each builtin of `ps` meets the λpure meaning of the builtin
    (`PrimFnSpec`) at the signature of `builtinSig`, under the platform part of `RuntimeSpec`, in a
    context without further kinds of objects (`getObjTagNat` reads the tag of a constructor). -/
theorem primSpecs {ps : List Name} (hrt : PlatformSpec ps) :
    ∀ g fn, g ∈ ps → primLit g = some fn → ∃ ps' rt, builtinSig g = some (ps', rt) ∧
      fn.name = mangle (nameStr g) ∧ fn.ret = rt.mty ∧
      ∀ (R : RtCtx) [NoKinds R] T, PrimFnSpec R T g ps' rt fn := by
  intro g fn hg h
  by_cases hne : g = `getObjTagNat
  · subst hne
    cases h
    exact ⟨_, _, rfl, rfl, rfl, fun R _ T => tag_spec R T⟩
  · obtain ⟨ps', rt, h1, h2, h3, h4⟩ := primSpecsN hrt g fn hg h hne
    exact ⟨ps', rt, h1, h2, h3, fun R _ T => h4 R T⟩

/-- The builtins of `primLitW` are builtins with a specification. -/
theorem wPrims_specPrims : ∀ g ∈ wPrims, g ∈ specPrims := by simp [wPrims, specPrims]

theorem ofMono_res {q : Nat × (List Val → Option Val)} {vs : List IVal} {w : IVal}
    (h : (ofMono q).2 vs = some w) : ∃ v, ofMono? v = some w := by
  simp only [ofMono, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, v, _, hv⟩ := h
  exact ⟨v, hv⟩

/-- The arity of a linked primitive fits in the arity field of a closure. -/
theorem natCalls_ar : ∀ e ∈ natCalls, e.ar < 2 ^ 16 := by decide +kernel

/-- The arity of a builtin of `specPrims` fits in the arity field of a closure, and the builtin returns a
    value of `ofMono?` or a number. -/
theorem specPrims_res {g : Name} (hg : g ∈ specPrims) :
    ∃ p : Nat × (List IVal → Option IVal), impurePrims false g = some p ∧ p.1 < 2 ^ 16 ∧
      ∀ vs w, p.2 vs = some w → (∃ v, ofMono? v = some w) ∨ ∃ n, w = .num n := by
  replace hg := List.mem_append.mp hg
  rcases hg with hg | hg
  case inr =>
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hg
    refine ⟨_, by rw [impurePrims_call e he, Mono.monoNatPrims, natPrims_call e he]; rfl, natCalls_ar e he,
      fun vs w h => .inl (ofMono_res h)⟩
  -- one goal per entry of the list, whatever its length
  revert g
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  and_intros
  all_goals first
    | exact ⟨_, rfl, by decide, fun vs w h => .inl (ofMono_res h)⟩
    | exact ⟨_, impurePrims_uint rfl rfl rfl rfl
        (by simp [Mono.uintPrims, Mono.uintTypes, Mono.uintOp]; rfl), by decide,
        fun vs w h => .inl (ofMono_res h)⟩
    | exact ⟨_, impurePrims_tag, by decide, fun vs w h => by
        match vs, h with
        | [_, v], h =>
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨k, -, rfl⟩ := h
          exact .inr ⟨k, rfl⟩⟩

end PureVeir.Proof
