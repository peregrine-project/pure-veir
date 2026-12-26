module

public import PureVeir.Proof.BitOp
public import PureVeir.Proof.Mpn.Bits

/-!
# The kernels and the functions of the runtime for the table `BitOp`
-/

@[expose] public section

namespace PureVeir.Proof.BitOp

/-- The kernel on arrays of words. -/
def kern : BitOp → String
  | land => Mpn.andName
  | lor => Mpn.iorName
  | xor => Mpn.xorName

/-- The function of the runtime. -/
def fn : BitOp → PureVeir.Compiler.MFunc
  | land => Mpn.landFn
  | lor => Mpn.lorFn
  | xor => Mpn.xorFn

theorem fn_name (o : BitOp) : o.fn.name = o.big := by cases o <;> rfl

end PureVeir.Proof.BitOp
