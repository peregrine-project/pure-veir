import PureVeir.Compiler.EmitFast
import PureVeir.Proof.Gate.End
import PureVeir.Proof.Gate.EndSrc
import PureVeir.Proof.Gate.Infer
import PureVeirTest.ReuseJp.FastCopy

/-!
# The theorems for both rules, and their axioms

The class theorems hold for each kind `K` with `K.projB = true`. `K.noJp` (no tokens across join points, the old
rule) is such a kind: the first theorems say it for the kinds of the emitter.
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain PureVeir.Proof.RcRlink
open PureVeir.Proof.RcMain.Gate

namespace PureVeirTest.ReuseJp

variable {e : FVarId} {root : Name} {ds : List (Decl .impure)} {fc : Nat}

/-- The check accepts the output of the old rule. -/
theorem accepts_old (hf : freshE e = true) (h : classR root ds = true)
    (hfc : depP (cntOf e root (Uniq.uqP ds) Kd.br.noJp).dr ≤ fc) :
    rcCheckR fc e root (Uniq.uqP ds) (cntOf e root (Uniq.uqP ds) Kd.br.noJp) = true :=
  classR_accepts (K := Kd.br.noJp) rfl hf h hfc

/-- The check accepts the output of the new rule. -/
theorem accepts_new (hf : freshE e = true) (h : classR root ds = true)
    (hfc : depP (cntOf e root (Uniq.uqP ds) Kd.br).dr ≤ fc) :
    rcCheckR fc e root (Uniq.uqP ds) (cntOf e root (Uniq.uqP ds) Kd.br) = true :=
  classR_accepts (K := Kd.br) rfl hf h hfc

example : Kd.br.rrd = { d := false, jp := true } := rfl
example : Kd.br.noJp.rrd = { d := false, jp := false } := rfl
example : Kd.brn.noJp.projB = true ∧ Kd.brd.noJp.projB = true := ⟨rfl, rfl⟩

#print axioms accepts_old
#print axioms accepts_new
#print axioms infer_accepts
#print axioms classR_accepts
#print axioms class_emits
#print axioms classT_sound
#print axioms class_big
#print axioms class_big_text
#print axioms source_start_text
#print axioms PureVeir.Compiler.RCB.rrCodeF_eq
#print axioms PureVeir.Compiler.RCB.rrProgF_eq
#print axioms PureVeir.Proof.RcRlink.fwdB_sound
#print axioms PureVeirTest.ReuseJp.FastCopy.ownBF_eq
#print axioms PureVeirTest.ReuseJp.FastCopy.cfBF_eq

end PureVeirTest.ReuseJp
