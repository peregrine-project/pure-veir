module

public import PureVeir.Proof.RcRet.PrimDivZero
public import PureVeir.Proof.RcRet.PrimDivPos
public import PureVeir.Proof.RcRet.PrimModPos

/-!
# Quotient and remainder of boxes return

`run_div` of `Proof/PrimArith.lean` for runs that return, from its three cases.
-/

@[expose] public section

namespace PureVeir.Proof.RcRet

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

theorem run_div (T : MTy → TypeAttr) (call : CallOracle) (k : Nat) (name : String)
    (isDiv : Bool) (m : MemoryState) {p q : Pointer} {a b : Nat}
    (ha : p.address.toNat = 2 * a + 1) (hb : q.address.toNat = 2 * b + 1)
    (ha' : a < 2 ^ 63) (hb' : b < 2 ^ 63) :
    ∃ e, PureVeir.Proof.runFuncCFG T call (k + 4)
        (divFn name (if isDiv then "udiv" else "urem") (if isDiv then "c11" else "v9") (if isDiv then "lean_nat_big_div" else "lean_nat_big_mod"))
        #[.addr (.val p), .addr (.val q)] m = e ∧
      OkOrFail e fun r => r.1 = ({ m with depth := m.depth + 1 } : MemoryState).popFrame m.depth ∧
        ∃ p' : Pointer, r.2 = #[.addr (.val p')] ∧
          p'.address.toNat = 2 * (if isDiv then a / b else a % b) + 1 :=
  if h0 : b = 0 then run_div_zero T call k name isDiv m ha hb ha' h0
  else if hd : isDiv = true then run_quot_pos T call k name isDiv m ha hb ha' hb' h0 hd
  else run_mod_pos T call k name isDiv m ha hb ha' hb' h0 (by simpa using hd)

end PureVeir.Proof.RcRet
