module

public import PureVeir.Proof.RcRet.Base
public import PureVeir.Proof.PrimArith
public import PureVeir.Proof.PrimCall
import all Veir.Data.LLVM.Int.Basic
import all Veir.Data.LLVM.Ptr.Basic
import all Veir.Interpreter.Memory

/-!
# The product of boxes returns

`run_mul` of `Proof/PrimArith.lean` with `OkOrFail` for runs that return, from the same equation
`run_mul_eq`.
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace PureVeir.Proof.RcRet

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

theorem run_mul (T : MTy → TypeAttr) (call : CallOracle) (k : Nat) (name : String)
    (m : MemoryState) {p q : Pointer} {a b : Nat}
    (ha : p.address.toNat = 2 * a + 1) (hb : q.address.toNat = 2 * b + 1)
    (_ha' : a < 2 ^ 63) (hb' : b < 2 ^ 63) (hs : a * b < 2 ^ 63) :
    ∃ e, PureVeir.Proof.runFuncCFG T call (k + 3) (mulFn name) #[.addr (.val p), .addr (.val q)] m = e ∧
      OkOrFail e fun r => r.1 = ({ m with depth := m.depth + 1 } : MemoryState).popFrame m.depth ∧
        ∃ p' : Pointer, r.2 = #[.addr (.val p')] ∧ p'.address.toNat = 2 * (a * b) + 1 := by
  obtain ⟨p', h, h'⟩ := run_mul_eq T call k name m ha hb hb' hs
  exact ⟨_, h, _, rfl, rfl, p', rfl, h'⟩

end PureVeir.Proof.RcRet
