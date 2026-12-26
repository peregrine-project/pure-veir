import PureVeirTest.GuardUseAll
import PureVeirTest.MainBNonVacuity

/-!
# An end-to-end run

For `Cases.isRed_t`, the model run terminates (`isRed_model_run`, by symbolic execution of the
three emitted functions, written out as `litCall`; that `compileProg` emits them is checked by
`#eval`, the kernel does not evaluate the emitter's names), so part (ii) of the main theorem
applies: VeIR's interpretation of the parsed module, from its start memory, returns a value
related to the λpure result (`isRed_end_to_end`).
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof Veir Veir.Data

namespace PureVeirTest.EndToEnd

open PureVeirTest.SimNonVacuity PureVeirTest.MainNonVacuity PureVeirTest.GuardNonVacuity

def litCall : List MFunc :=
[{ name := "PureVeirTest.Regress.cases.Cases.isRed_t._closed_0",
   params := [],
   ret := MTy.i 8,
   blocks := [{ label := "entry",
                args := [],
                ops := #[MOp.const "c0" (MTy.i 8) 2,
                         MOp.call
                           "v1"
                           (MTy.i 8)
                           "PureVeirTest.Regress.cases.Cases.isRed"
                           [("c0", MTy.i 8)]],
                term := MTerm.ret ("v1", MTy.i 8) }] },
 { name := "PureVeirTest.Regress.cases.Cases.isRed_t",
   params := [],
   ret := MTy.i 8,
   blocks := [{ label := "entry",
                args := [],
                ops := #[MOp.call
                           "v0"
                           (MTy.i 8)
                           "PureVeirTest.Regress.cases.Cases.isRed_t._closed_0"
                           []],
                term := MTerm.ret ("v0", MTy.i 8) }] },
 { name := "PureVeirTest.Regress.cases.Cases.isRed",
   params := [MTy.i 8],
   ret := MTy.i 8,
   blocks := [{ label := "entry",
                args := [("x0", MTy.i 8)],
                ops := #[],
                term := MTerm.switch "x0" (MTy.i 8) "dflt2" [(0, "alt1")] },
              { label := "alt1",
                args := [],
                ops := #[MOp.const "c3" (MTy.i 8) 1],
                term := MTerm.ret ("c3", MTy.i 8) },
              { label := "dflt2",
                args := [],
                ops := #[MOp.const "c4" (MTy.i 8) 0],
                term := MTerm.ret ("c4", MTy.i 8) }] }]

/-- info: true -/
#guard_msgs in
#eval decide (declFns (IProg.ofDecls dsCall) dsCall (emitted dsCall rootCall) = litCall)

/-- info: true -/
#guard_msgs in
#eval decide (mangle (nameStr rootCall) = "PureVeirTest.Regress.cases.Cases.isRed_t")

theorem conf_i8 (v : BitVec 8) : (RuntimeValue.int 8 (.val v)).Conforms (Tm (.i 8)) :=
  conforms_int ⟨_, rfl⟩ _

set_option maxRecDepth 20000 in
theorem run_isRed (R : RtCtx) [NoKinds R] (m : MemoryState) (hg : GlobalsOK m) :
    knotCallC Tm R P litCall 3 (sym "PureVeirTest.Regress.cases.Cases.isRed")
      #[.int 8 (.val 2#8)] m =
      .ok (({ m with depth := m.depth + 1 } : MemoryState).popFrame m.depth,
        #[.int 8 (.val 0#8)]) := by
  have hguard : CallGuard Tm R P litCall[2] (sym "PureVeirTest.Regress.cases.Cases.isRed")
      #[.int 8 (.val 2#8)] m :=
    call_guard Tm R _ _ _ m hg ⟨rfl, fun j h1 h2 => by
      match j, h1 with
      | 0, _ => exact conf_i8 _⟩
  simp only [knotCallC]
  rw [if_neg (sym_ne (by decide))]
  rw [show List.find? (fun fn => sym fn.name == sym "PureVeirTest.Regress.cases.Cases.isRed") litCall
    = some litCall[2] from rfl]
  simp only
  rw [if_pos hguard]
  have hc : RsConform Tm (.i 8) #[.int 8 (.val 0#8)] := by
    intro rv hrv; simp at hrv; subst hrv; exact conf_i8 _
  simp [runFuncCFG, litCall, bindArgs, runFrom, execOps, execOp, Regs.int, blockOf, bindInto, hc]

theorem globalsOK_depth {m : MemoryState} (h : GlobalsOK m) (d : Nat) :
    GlobalsOK ({ m with depth := d } : MemoryState) := h.mono (extends_depth m d)

theorem globalsOK_pop {m : MemoryState} (h : GlobalsOK m) (d : Nat) : GlobalsOK (m.popFrame d) :=
  h.mono (extends_popFrame m d)

set_option maxRecDepth 20000 in
theorem run_closed (R : RtCtx) [NoKinds R] (m : MemoryState) (hg : GlobalsOK m) :
    ∃ m', knotCallC Tm R P litCall 4 (sym "PureVeirTest.Regress.cases.Cases.isRed_t._closed_0")
      #[] m = .ok (m', #[.int 8 (.val 0#8)]) := by
  have hguard : CallGuard Tm R P litCall[0]
      (sym "PureVeirTest.Regress.cases.Cases.isRed_t._closed_0") #[] m :=
    call_guard Tm R _ _ _ m hg ⟨rfl, fun j h1 h2 => absurd h1 (by simp)⟩
  have hc : RsConform Tm (.i 8) #[.int 8 (.val 0#8)] := by
    intro rv hrv; simp at hrv; subst hrv; exact conf_i8 _
  have hin := run_isRed R ({ m with depth := m.depth + 1 } : MemoryState) (globalsOK_depth hg _)
  rw [knotCallC.eq_2]
  simp only
  rw [if_neg (sym_ne (by decide))]
  rw [show List.find? (fun fn => sym fn.name == sym "PureVeirTest.Regress.cases.Cases.isRed_t._closed_0")
    litCall = some litCall[0] from rfl]
  simp only
  rw [if_pos hguard]
  simp only [litCall] at hin
  simp [runFuncCFG, litCall, bindArgs, runFrom, execOps, execOp, hin, hc]

set_option maxRecDepth 20000 in
/-- The model run of `isRed_t` terminates, from every memory with its global objects. -/
theorem isRed_model_run (R : RtCtx) [NoKinds R] (m : MemoryState) (hg : GlobalsOK m) :
    ∃ m', knotCallC Tm R P litCall 5 (sym "PureVeirTest.Regress.cases.Cases.isRed_t")
      #[] m = .ok (m', #[.int 8 (.val 0#8)]) := by
  have hguard : CallGuard Tm R P litCall[1]
      (sym "PureVeirTest.Regress.cases.Cases.isRed_t") #[] m :=
    call_guard Tm R _ _ _ m hg ⟨rfl, fun j h1 h2 => absurd h1 (by simp)⟩
  have hc : RsConform Tm (.i 8) #[.int 8 (.val 0#8)] := by
    intro rv hrv; simp at hrv; subst hrv; exact conf_i8 _
  obtain ⟨m1, hin⟩ := run_closed R ({ m with depth := m.depth + 1 } : MemoryState)
    (globalsOK_depth hg _)
  rw [knotCallC.eq_2]
  simp only
  rw [if_neg (sym_ne (by decide))]
  rw [show List.find? (fun fn => sym fn.name == sym "PureVeirTest.Regress.cases.Cases.isRed_t")
    litCall = some litCall[1] from rfl]
  simp only
  rw [if_pos hguard]
  simp only [litCall] at hin
  simp [runFuncCFG, litCall, bindArgs, runFrom, execOps, execOp, hin, hc]

/-- **End to end for `Cases.isRed_t`.** For the module environment of a parsed module that passes
    the checks (`checkAll`) and whose emitted functions are `litCall` (`#eval` above), VeIR's
    interpretation of `isRed_t` from VeIR's start memory returns, and its value realises the
    λpure result `num 0` (the `UInt8` 0). -/
theorem isRed_end_to_end {ctx : WfIRContext OpCode} {mop : OperationPtr} (l : Nat)
    (hb : (MemoryState.ofModule (PureVeirTest.VeirCheck.moduleEnv ctx mop) l).nextBase < 2 ^ 64)
    (hnames : namesB dsCall = true)
    (hsh : shapesB (PureVeirTest.VeirCheck.moduleEnv ctx mop) Tm
      (tyOf (declFns (IProg.ofDecls dsCall) dsCall (emitted dsCall rootCall)))
      (declFns (IProg.ofDecls dsCall) dsCall (emitted dsCall rootCall)) = true)
    (hpa : ((PureVeirTest.VeirCheck.moduleEnv ctx mop).functions[sym "pg_alloc"]?).isNone = true)
    (hfns : declFns (IProg.ofDecls dsCall) dsCall (emitted dsCall rootCall) = litCall)
    (hsym : mangle (nameStr rootCall) = "PureVeirTest.Regress.cases.Cases.isRed_t") :
    ∃ r, interpretSym (PureVeirTest.VeirCheck.moduleEnv ctx mop) (sym (mangle (nameStr rootCall))) #[]
        (MemoryState.ofModule (PureVeirTest.VeirCheck.moduleEnv ctx mop) l) = .ok r ∧
      ∃ rv, r.2 = #[rv] ∧ Rv (rtOf dsCall (compiled dsCall rootCall).widths) r.1 (.u 8) (.num 0) rv := by
  obtain ⟨m', hrun⟩ := isRed_model_run (rtOf dsCall (compiled dsCall rootCall).widths)
    (MemoryState.ofModule (PureVeirTest.VeirCheck.moduleEnv ctx mop) l) (ofModule_ok _ l hb).2
  have := PureVeirTest.MainBNonVacuity.callP_correct l hb hnames hsh hpa 5 _
    (by rw [hfns, hsym]; exact hrun)
  exact ⟨_, this⟩

end PureVeirTest.EndToEnd
