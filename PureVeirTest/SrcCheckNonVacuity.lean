import PureVeirTest.MainBNonVacuity

/-!
# The static check `srcProgB` on the four instance programs

`srcProgB` (`SrcCheckProg.lean`) holds for the four programs (kernel evaluation), so for each of
them the model's guard is `GlobalsOK` and argument conformance (`callGuard_iff`) and the main
theorem holds for the model `knotCallS` / `knotCall2S` whose guard is just that. An earlier file proves the
reduction of the guard for these four programs by hand (`GuardNonVacuity.lean`,
`GuardUseAll.lean`); here it is an instance of the general theorem.
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof Veir Veir.Data

namespace PureVeirTest.SrcCheckNonVacuity

open PureVeirTest.SimNonVacuity PureVeirTest.MainNonVacuity PureVeirTest.MainBNonVacuity

theorem call_src : srcProgB dsCall = true := by decide +kernel
theorem rec_src : srcProgB dsRec = true := by decide +kernel
theorem clo_src : srcProgB dsClo2 = true := by decide +kernel
theorem w_src : srcProgB dsW = true := by decide +kernel

/-- The guard at every call of `useAll_t` (35 declarations), from the check. -/
theorem useAll_guard (fn : MFunc) (s : ByteArray) (a : Array RuntimeValue) (m : MemoryState) :
    CallGuard Tm (rtOf dsClo2 (compiled dsClo2 rootClo2).widths) (IProg.ofDecls dsClo2) fn s a m ↔
      GlobalsOK m ∧ ArgsFitM Tm fn a :=
  callGuard_iff clo_src fn s a m

open PureVeirTest.VeirCheck in
/-- `isRed_t` with the model `knotCallS`. -/
theorem callS_correct {ctx : WfIRContext OpCode} {mop : OperationPtr} (l : Nat)
    (hb : (MemoryState.ofModule (moduleEnv ctx mop) l).nextBase < 2 ^ 64)
    (hnames : namesB dsCall = true)
    (hsh : shapesB (moduleEnv ctx mop) Tm
      (tyOf (declFns (IProg.ofDecls dsCall) dsCall (emitted dsCall rootCall)))
      (declFns (IProg.ofDecls dsCall) dsCall (emitted dsCall rootCall)) = true)
    (hpa : ((moduleEnv ctx mop).functions[sym "pg_alloc"]?).isNone = true) :
    ∀ k r, knotCallS Tm (declFns (IProg.ofDecls dsCall) dsCall (emitted dsCall rootCall)) k
        (sym (mangle (nameStr rootCall))) #[] (MemoryState.ofModule (moduleEnv ctx mop) l) = .ok r →
      interpretSym (moduleEnv ctx mop) (sym (mangle (nameStr rootCall))) #[]
        (MemoryState.ofModule (moduleEnv ctx mop) l) = .ok r ∧
      ∃ rv, r.2 = #[rv] ∧ Rv (rtOf dsCall (compiled dsCall rootCall).widths) r.1 (.u 8) (.num 0) rv := by
  intro k r h
  rw [← knotCallC_eq_S (widths := (compiled dsCall rootCall).widths) call_src] at h
  exact callP_correct l hb hnames hsh hpa k r h

open PureVeirTest.VeirCheck in
theorem recS_correct {ctx : WfIRContext OpCode} {mop : OperationPtr} (l : Nat)
    (hb : (MemoryState.ofModule (moduleEnv ctx mop) l).nextBase < 2 ^ 64)
    (hnames : namesB dsRec = true)
    (hsh : shapesB (moduleEnv ctx mop) Tm
      (tyOf (declFns (IProg.ofDecls dsRec) dsRec (emitted dsRec rootRec)))
      (declFns (IProg.ofDecls dsRec) dsRec (emitted dsRec rootRec)) = true)
    (hpa : ((moduleEnv ctx mop).functions[sym "pg_alloc"]?).isNone = true) :
    ∀ k r, knotCallS Tm (declFns (IProg.ofDecls dsRec) dsRec (emitted dsRec rootRec)) k
        (sym (mangle (nameStr rootRec))) #[] (MemoryState.ofModule (moduleEnv ctx mop) l) = .ok r →
      interpretSym (moduleEnv ctx mop) (sym (mangle (nameStr rootRec))) #[]
        (MemoryState.ofModule (moduleEnv ctx mop) l) = .ok r ∧
      ∃ rv, r.2 = #[rv] ∧ Rv (rtOf dsRec (compiled dsRec rootRec).widths) r.1 .obj
        (.ctor lnS [.ctor lnS [.ctor lnS [.ctor lnS [.ctor lnZ [] []] []] []] []] []) rv := by
  intro k r h
  rw [← knotCallC_eq_S (widths := (compiled dsRec rootRec).widths) rec_src] at h
  exact recP_correct l hb hnames hsh hpa k r h

open PureVeirTest.VeirCheck in
theorem cloS_correct {ctx : WfIRContext OpCode} {mop : OperationPtr} (l : Nat)
    (hb : (MemoryState.ofModule (moduleEnv ctx mop) l).nextBase < 2 ^ 64)
    (hnames : namesB dsClo2 = true)
    (hsh : shapesB (moduleEnv ctx mop) Tm
      (tyOf (declFns (IProg.ofDecls dsClo2) dsClo2 (emitted dsClo2 rootClo2)))
      (declFns (IProg.ofDecls dsClo2) dsClo2 (emitted dsClo2 rootClo2)) = true)
    (hpa : ((moduleEnv ctx mop).functions[sym "pg_alloc"]?).isNone = true) :
    ∀ k r, knotCallS Tm (declFns (IProg.ofDecls dsClo2) dsClo2 (emitted dsClo2 rootClo2)) k
        (sym (mangle (nameStr rootClo2))) #[] (MemoryState.ofModule (moduleEnv ctx mop) l) = .ok r →
      interpretSym (moduleEnv ctx mop) (sym (mangle (nameStr rootClo2))) #[]
        (MemoryState.ofModule (moduleEnv ctx mop) l) = .ok r ∧
      ∃ rv, r.2 = #[rv] ∧ Rv (rtOf dsClo2 (compiled dsClo2 rootClo2).widths) r.1 .obj (nVal 15) rv := by
  intro k r h
  rw [← knotCallC_eq_S (widths := (compiled dsClo2 rootClo2).widths) clo_src] at h
  exact cloP_correct l hb hnames hsh hpa k r h

open PureVeirTest.VeirCheck in
/-- The closure program with the model `knotCall2S`; every hypothesis is a check. -/
theorem wS_correct {ctx : WfIRContext OpCode} {mop : OperationPtr} (l : Nat)
    (hb : (MemoryState.ofModule (moduleEnv ctx mop) l).nextBase < 2 ^ 64)
    (hnames : namesB2 dsW = true)
    (hsh : shapesB (moduleEnv ctx mop) Tm
      (tyOf2 (fns2 (IProg.ofDecls dsW) dsW (emitted dsW mainName) [kcName]))
      (fns2 (IProg.ofDecls dsW) dsW (emitted dsW mainName) [kcName]) = true)
    (hpa : ((moduleEnv ctx mop).functions[sym "pg_alloc"]?).isNone = true)
    (hshA : funcShapedA (moduleEnv ctx mop) Tm tyPtrAll applyFnLit
      (vmList (moduleEnv ctx mop) applyFnLit) (ptrList (moduleEnv ctx mop) applyFnLit) = true) :
    ∀ k r, knotCall2S Tm (fns2 (IProg.ofDecls dsW) dsW (emitted dsW mainName) [kcName]) k
        (sym (mangle (nameStr mainName))) #[] (MemoryState.ofModule (moduleEnv ctx mop) l) = .ok r →
      interpretSym (moduleEnv ctx mop) (sym (mangle (nameStr mainName))) #[]
        (MemoryState.ofModule (moduleEnv ctx mop) l) = .ok r ∧
      ∃ rv, r.2 = #[rv] ∧ Rv (rtOf dsW (compiled dsW mainName).widths) r.1 .obj (.ctor ciUnit [] []) rv := by
  intro k r h
  rw [← knotCall2C_eq_S (widths := (compiled dsW mainName).widths) w_src] at h
  exact wQ_correct l hb hnames hsh hpa hshA k r h

end PureVeirTest.SrcCheckNonVacuity

/-! ## `namesB` in the kernel

`mangle` is now defined on the list of characters and the emitter prints names with the
structural `nameStr` (`Mlir.lean`), so the kernel evaluates `namesB`. -/

namespace PureVeirTest.SrcCheckNonVacuity
open PureVeirTest.SimNonVacuity PureVeirTest.MainNonVacuity PureVeirTest.MainBNonVacuity

theorem call_names : namesB dsCall = true := by decide +kernel
theorem rec_names : namesB dsRec = true := by decide +kernel
theorem clo_names : namesB dsClo2 = true := by decide +kernel
theorem w_names : namesB2 dsW = true := by decide +kernel

end PureVeirTest.SrcCheckNonVacuity
