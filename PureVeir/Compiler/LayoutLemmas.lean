module

public import PureVeir.Compiler.Emit

/-!
# The header encoding and the boxing of the emitter (the first emitter development)

The header word `headerWord tag other` written by the emitter has `m_rc = 0` and `m_cs_sz = 0`
(its low 48 bits), `m_other = other` (bits 48–55, byte 6) and `m_tag = tag` (bits 56–63,
byte 7); it fits in 64 bits. `boxWord n` is odd and unboxes to `n`. The object fields, the `usize`
fields and the scalar bytes of a constructor do not overlap, and a closure's fields lie before
its first fixed argument.
-/

@[expose] public section

namespace PureVeir.Compiler

theorem headerWord_low (tag other : Nat) : headerWord tag other % 2 ^ 48 = 0 := by
  unfold headerWord; omega

theorem headerWord_other (tag other : Nat) (ho : other < 256) :
    headerWord tag other / 2 ^ 48 % 256 = other := by
  unfold headerWord; omega

theorem headerWord_tag (tag other : Nat) (ho : other < 256) :
    headerWord tag other / 2 ^ 56 = tag := by
  unfold headerWord; omega

theorem headerWord_lt (tag other : Nat) (ht : tag < 256) (ho : other < 256) :
    headerWord tag other < 2 ^ 64 := by
  unfold headerWord; omega

theorem boxWord_odd (n : Nat) : boxWord n % 2 = 1 := by unfold boxWord; omega

theorem boxWord_unbox (n : Nat) : boxWord n / 2 = n := by unfold boxWord; omega

theorem boxWord_lt (n : Nat) (h : n < 2 ^ 63) : boxWord n < 2 ^ 64 := by unfold boxWord; omega

/-- Object fields lie inside the object and below the scalar area. -/
theorem ctorObjOff_lt_scalar {k size usize ssize : Nat} (hk : k < size) :
    ctorObjOff k + 8 ≤ ctorScalarOff size 0 ∧ ctorObjOff k + 8 ≤ ctorBytes size usize ssize := by
  unfold ctorObjOff ctorScalarOff ctorBytes; omega

/-- A scalar field of `w` bytes at offset `off < ssize - w + 1` after the `usize` fields lies
    inside the object. -/
theorem ctorScalarOff_lt {size usize ssize off w : Nat} (h : off + w ≤ ssize) :
    ctorScalarOff (size + usize) off + w ≤ ctorBytes size usize ssize := by
  unfold ctorScalarOff ctorBytes; omega

/-- The fields of a closure precede its fixed arguments, and the arguments do not overlap. -/
theorem clo_fields_disjoint (k : Nat) :
    cloFunOff + 8 ≤ cloArityOff ∧ cloArityOff + 2 ≤ cloNumFixedOff ∧
    cloNumFixedOff + 2 ≤ cloObjOff 0 ∧ cloObjOff k + 8 = cloObjOff (k + 1) := by
  unfold cloFunOff cloArityOff cloNumFixedOff cloObjOff; omega

end PureVeir.Compiler
