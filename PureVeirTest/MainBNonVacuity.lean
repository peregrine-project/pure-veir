import PureVeirTest.ShapesPV5

/-!
# The instances with the shape check as a `Bool`

The four programs of `MainNonVacuity` through `pure_veir_correctB` / `pure_veir_correct2B`, at
VeIR's start memory `MemoryState.ofModule M l`. The module-side shape hypothesis is
`shapesB M Tm ty fns = true`; `ShapesPV5.lean` evaluates it to `true` on the module environment
of the parsed module of each program. The remaining hypotheses: `namesB`/`namesB2` (evaluated),
the external `pg_alloc` of `M` (how the module environment is built), the bound on VeIR's start
memory, and `ApplyLinkC` for the closure program.
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof Veir Veir.Data

namespace PureVeirTest.MainBNonVacuity

open PureVeirTest.SimNonVacuity PureVeirTest.MainNonVacuity

theorem callB_correct {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} (l : Nat)
    (hb : (MemoryState.ofModule M l).nextBase < 2 ^ 64)
    (hnames : namesB dsCall = true)
    (hsh : shapesB M Tm (tyOf (declFns (IProg.ofDecls dsCall) dsCall (emitted dsCall rootCall)))
      (declFns (IProg.ofDecls dsCall) dsCall (emitted dsCall rootCall)) = true)
    (halloc : ∀ a m, interpretSym M (sym "pg_alloc") a m = pgAlloc a m) :
    ∀ k r, knotCallC Tm (rtOf dsCall (compiled dsCall rootCall).widths) (IProg.ofDecls dsCall)
        (declFns (IProg.ofDecls dsCall) dsCall (emitted dsCall rootCall)) k
        (sym (mangle (nameStr rootCall))) #[] (MemoryState.ofModule M l) = .ok r →
      interpretSym M (sym (mangle (nameStr rootCall))) #[] (MemoryState.ofModule M l) = .ok r ∧
      ∃ rv, r.2 = #[rv] ∧ Rv (rtOf dsCall (compiled dsCall rootCall).widths) r.1 (.u 8) (.num 0) rv :=
  fun k r h =>
    have H := (pure_veir_correctB call_frag hnames call_ar tm_ptr tm_int hsh halloc
      (ofModule_ok M l hb).1 (ofModule_ok M l hb).2
      (d := dsCall[1]) ⟨rfl, ⟨_, rfl⟩, rfl, rfl⟩ call_eval).2 k r h
    ⟨H.1, H.2.2.2⟩

theorem recB_correct {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} (l : Nat)
    (hb : (MemoryState.ofModule M l).nextBase < 2 ^ 64)
    (hnames : namesB dsRec = true)
    (hsh : shapesB M Tm (tyOf (declFns (IProg.ofDecls dsRec) dsRec (emitted dsRec rootRec)))
      (declFns (IProg.ofDecls dsRec) dsRec (emitted dsRec rootRec)) = true)
    (halloc : ∀ a m, interpretSym M (sym "pg_alloc") a m = pgAlloc a m) :
    ∀ k r, knotCallC Tm (rtOf dsRec (compiled dsRec rootRec).widths) (IProg.ofDecls dsRec)
        (declFns (IProg.ofDecls dsRec) dsRec (emitted dsRec rootRec)) k
        (sym (mangle (nameStr rootRec))) #[] (MemoryState.ofModule M l) = .ok r →
      interpretSym M (sym (mangle (nameStr rootRec))) #[] (MemoryState.ofModule M l) = .ok r ∧
      ∃ rv, r.2 = #[rv] ∧ Rv (rtOf dsRec (compiled dsRec rootRec).widths) r.1 .obj
        (.ctor lnS [.ctor lnS [.ctor lnS [.ctor lnS [.ctor lnZ [] []] []] []] []] []) rv :=
  fun k r h =>
    have H := (pure_veir_correctB rec_frag hnames rec_ar tm_ptr tm_int hsh halloc
      (ofModule_ok M l hb).1 (ofModule_ok M l hb).2
      (d := dsRec[1]) ⟨rfl, ⟨_, rfl⟩, rfl, rfl⟩ rec_eval).2 k r h
    ⟨H.1, H.2.2.2⟩

theorem cloB_correct {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} (l : Nat)
    (hb : (MemoryState.ofModule M l).nextBase < 2 ^ 64)
    (hnames : namesB dsClo2 = true)
    (hsh : shapesB M Tm (tyOf (declFns (IProg.ofDecls dsClo2) dsClo2 (emitted dsClo2 rootClo2)))
      (declFns (IProg.ofDecls dsClo2) dsClo2 (emitted dsClo2 rootClo2)) = true)
    (halloc : ∀ a m, interpretSym M (sym "pg_alloc") a m = pgAlloc a m) :
    ∀ k r, knotCallC Tm (rtOf dsClo2 (compiled dsClo2 rootClo2).widths) (IProg.ofDecls dsClo2)
        (declFns (IProg.ofDecls dsClo2) dsClo2 (emitted dsClo2 rootClo2)) k
        (sym (mangle (nameStr rootClo2))) #[] (MemoryState.ofModule M l) = .ok r →
      interpretSym M (sym (mangle (nameStr rootClo2))) #[] (MemoryState.ofModule M l) = .ok r ∧
      ∃ rv, r.2 = #[rv] ∧ Rv (rtOf dsClo2 (compiled dsClo2 rootClo2).widths) r.1 .obj (nVal 15) rv :=
  fun k r h =>
    have H := (pure_veir_correctB clo_frag hnames clo_ar tm_ptr tm_int hsh halloc
      (ofModule_ok M l hb).1 (ofModule_ok M l hb).2
      (d := dsClo2[5]) ⟨rfl, ⟨_, rfl⟩, rfl, rfl⟩ clo_eval).2 k r h
    ⟨H.1, H.2.2.2⟩

theorem wB_correct {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} (l : Nat)
    (hb : (MemoryState.ofModule M l).nextBase < 2 ^ 64)
    (hnames : namesB2 dsW = true)
    (hsh : shapesB M Tm (tyOf2 (fns2 (IProg.ofDecls dsW) dsW (emitted dsW mainName) [kcName]))
      (fns2 (IProg.ofDecls dsW) dsW (emitted dsW mainName) [kcName]) = true)
    (happ : ApplyLinkC M Tm)
    (halloc : ∀ a m, interpretSym M (sym "pg_alloc") a m = pgAlloc a m) :
    ∀ k r, knotCall2C Tm (rtOf dsW (compiled dsW mainName).widths) (IProg.ofDecls dsW)
        (fns2 (IProg.ofDecls dsW) dsW (emitted dsW mainName) [kcName]) k
        (sym (mangle (nameStr mainName))) #[] (MemoryState.ofModule M l) = .ok r →
      interpretSym M (sym (mangle (nameStr mainName))) #[] (MemoryState.ofModule M l) = .ok r ∧
      ∃ rv, r.2 = #[rv] ∧ Rv (rtOf dsW (compiled dsW mainName).widths) r.1 .obj (.ctor ciUnit [] []) rv :=
  fun k r h =>
    have H := (pure_veir_correct2B w_frag hnames w_clos w_ar tm_ptr tm_int hsh happ halloc
      (ofModule_ok M l hb).1 (ofModule_ok M l hb).2 (d := mainDecl) ⟨rfl, ⟨_, rfl⟩, rfl, rfl⟩
      w_eval).2 k r h
    ⟨H.1, H.2.2.2⟩

/-! ## The module environment of the parsed module

For the module environment the harness builds from VeIR's parse (`moduleEnv`, with the harness's
`externals`), the hypothesis on `pg_alloc` is the decidable condition that the module has no
function with that symbol. With it, every hypothesis of the instances except `ApplyLinkC` (for the
closure program) is a `Bool` or a comparison of numbers, and `checkAll` evaluates them all on the
parsed module of each program. -/

open PureVeirTest.VeirCheck in
theorem moduleEnv_externals (ctx : WfIRContext OpCode) (mop : OperationPtr) :
    (moduleEnv ctx mop).externals = externals := rfl

open PureVeirTest.VeirCheck in
theorem alloc_moduleEnv {ctx : WfIRContext OpCode} {mop : OperationPtr}
    (h : ((moduleEnv ctx mop).functions[sym "pg_alloc"]?).isNone = true) :
    ∀ a m, interpretSym (moduleEnv ctx mop) (sym "pg_alloc") a m = pgAlloc a m :=
  fun a m => interpretSym_eq_external _ (Option.isNone_iff_eq_none.mp h)
    (by rw [moduleEnv_externals]; simp [externals]) a m

open PureVeirTest.VeirCheck in
/-- The checks of the instances on the parsed module of `C`, with heap limit `l`. -/
def checkAll (C : Compiled) (fns : List MFunc) (ty : ByteArray → Option MTy) (names : Bool)
    (l : Nat) : String :=
  match parseModule C.module.print with
  | .ok (ctx, mop) =>
    let M := moduleEnv ctx mop
    s!"namesB {names}, shapesB {shapesB M Tm ty fns}, pg_alloc external {(M.functions[sym "pg_alloc"]?).isNone}, nextBase < 2^64 {decide ((MemoryState.ofModule M l).nextBase < 2 ^ 64)}"
  | .error e => s!"parse/verify: {e.take 200}"

/-- info: "namesB true, shapesB true, pg_alloc external true, nextBase < 2^64 true" -/
#guard_msgs in
#eval checkAll (compiled dsCall rootCall)
  (declFns (IProg.ofDecls dsCall) dsCall (emitted dsCall rootCall))
  (tyOf (declFns (IProg.ofDecls dsCall) dsCall (emitted dsCall rootCall))) (namesB dsCall) (2 ^ 20)

/-- info: "namesB true, shapesB true, pg_alloc external true, nextBase < 2^64 true" -/
#guard_msgs in
#eval checkAll (compiled dsRec rootRec)
  (declFns (IProg.ofDecls dsRec) dsRec (emitted dsRec rootRec))
  (tyOf (declFns (IProg.ofDecls dsRec) dsRec (emitted dsRec rootRec))) (namesB dsRec) (2 ^ 20)

/-- info: "namesB true, shapesB true, pg_alloc external true, nextBase < 2^64 true" -/
#guard_msgs in
#eval checkAll (compiled dsClo2 rootClo2)
  (declFns (IProg.ofDecls dsClo2) dsClo2 (emitted dsClo2 rootClo2))
  (tyOf (declFns (IProg.ofDecls dsClo2) dsClo2 (emitted dsClo2 rootClo2))) (namesB dsClo2) (2 ^ 20)

/-- info: "namesB true, shapesB true, pg_alloc external true, nextBase < 2^64 true" -/
#guard_msgs in
#eval checkAll (compiled dsW mainName)
  (fns2 (IProg.ofDecls dsW) dsW (emitted dsW mainName) [kcName])
  (tyOf2 (fns2 (IProg.ofDecls dsW) dsW (emitted dsW mainName) [kcName])) (namesB2 dsW) (2 ^ 20)

open PureVeirTest.VeirCheck in
/-- `isRed_t` on the module environment of a parsed module: the hypotheses are the checks that
    `checkAll` evaluates. -/
theorem callP_correct {ctx : WfIRContext OpCode} {mop : OperationPtr} (l : Nat)
    (hb : (MemoryState.ofModule (moduleEnv ctx mop) l).nextBase < 2 ^ 64)
    (hnames : namesB dsCall = true)
    (hsh : shapesB (moduleEnv ctx mop) Tm
      (tyOf (declFns (IProg.ofDecls dsCall) dsCall (emitted dsCall rootCall)))
      (declFns (IProg.ofDecls dsCall) dsCall (emitted dsCall rootCall)) = true)
    (hpa : ((moduleEnv ctx mop).functions[sym "pg_alloc"]?).isNone = true) :
    ∀ k r, knotCallC Tm (rtOf dsCall (compiled dsCall rootCall).widths) (IProg.ofDecls dsCall)
        (declFns (IProg.ofDecls dsCall) dsCall (emitted dsCall rootCall)) k
        (sym (mangle (nameStr rootCall))) #[] (MemoryState.ofModule (moduleEnv ctx mop) l) = .ok r →
      interpretSym (moduleEnv ctx mop) (sym (mangle (nameStr rootCall))) #[]
        (MemoryState.ofModule (moduleEnv ctx mop) l) = .ok r ∧
      ∃ rv, r.2 = #[rv] ∧ Rv (rtOf dsCall (compiled dsCall rootCall).widths) r.1 (.u 8) (.num 0) rv :=
  callB_correct l hb hnames hsh (alloc_moduleEnv hpa)

open PureVeirTest.VeirCheck in
theorem recP_correct {ctx : WfIRContext OpCode} {mop : OperationPtr} (l : Nat)
    (hb : (MemoryState.ofModule (moduleEnv ctx mop) l).nextBase < 2 ^ 64)
    (hnames : namesB dsRec = true)
    (hsh : shapesB (moduleEnv ctx mop) Tm
      (tyOf (declFns (IProg.ofDecls dsRec) dsRec (emitted dsRec rootRec)))
      (declFns (IProg.ofDecls dsRec) dsRec (emitted dsRec rootRec)) = true)
    (hpa : ((moduleEnv ctx mop).functions[sym "pg_alloc"]?).isNone = true) :
    ∀ k r, knotCallC Tm (rtOf dsRec (compiled dsRec rootRec).widths) (IProg.ofDecls dsRec)
        (declFns (IProg.ofDecls dsRec) dsRec (emitted dsRec rootRec)) k
        (sym (mangle (nameStr rootRec))) #[] (MemoryState.ofModule (moduleEnv ctx mop) l) = .ok r →
      interpretSym (moduleEnv ctx mop) (sym (mangle (nameStr rootRec))) #[]
        (MemoryState.ofModule (moduleEnv ctx mop) l) = .ok r ∧
      ∃ rv, r.2 = #[rv] ∧ Rv (rtOf dsRec (compiled dsRec rootRec).widths) r.1 .obj
        (.ctor lnS [.ctor lnS [.ctor lnS [.ctor lnS [.ctor lnZ [] []] []] []] []] []) rv :=
  recB_correct l hb hnames hsh (alloc_moduleEnv hpa)

open PureVeirTest.VeirCheck in
theorem cloP_correct {ctx : WfIRContext OpCode} {mop : OperationPtr} (l : Nat)
    (hb : (MemoryState.ofModule (moduleEnv ctx mop) l).nextBase < 2 ^ 64)
    (hnames : namesB dsClo2 = true)
    (hsh : shapesB (moduleEnv ctx mop) Tm
      (tyOf (declFns (IProg.ofDecls dsClo2) dsClo2 (emitted dsClo2 rootClo2)))
      (declFns (IProg.ofDecls dsClo2) dsClo2 (emitted dsClo2 rootClo2)) = true)
    (hpa : ((moduleEnv ctx mop).functions[sym "pg_alloc"]?).isNone = true) :
    ∀ k r, knotCallC Tm (rtOf dsClo2 (compiled dsClo2 rootClo2).widths) (IProg.ofDecls dsClo2)
        (declFns (IProg.ofDecls dsClo2) dsClo2 (emitted dsClo2 rootClo2)) k
        (sym (mangle (nameStr rootClo2))) #[] (MemoryState.ofModule (moduleEnv ctx mop) l) = .ok r →
      interpretSym (moduleEnv ctx mop) (sym (mangle (nameStr rootClo2))) #[]
        (MemoryState.ofModule (moduleEnv ctx mop) l) = .ok r ∧
      ∃ rv, r.2 = #[rv] ∧ Rv (rtOf dsClo2 (compiled dsClo2 rootClo2).widths) r.1 .obj (nVal 15) rv :=
  cloB_correct l hb hnames hsh (alloc_moduleEnv hpa)

open PureVeirTest.VeirCheck in
theorem wP_correct {ctx : WfIRContext OpCode} {mop : OperationPtr} (l : Nat)
    (hb : (MemoryState.ofModule (moduleEnv ctx mop) l).nextBase < 2 ^ 64)
    (hnames : namesB2 dsW = true)
    (hsh : shapesB (moduleEnv ctx mop) Tm
      (tyOf2 (fns2 (IProg.ofDecls dsW) dsW (emitted dsW mainName) [kcName]))
      (fns2 (IProg.ofDecls dsW) dsW (emitted dsW mainName) [kcName]) = true)
    (hpa : ((moduleEnv ctx mop).functions[sym "pg_alloc"]?).isNone = true)
    (happ : ApplyLinkC (moduleEnv ctx mop) Tm) :
    ∀ k r, knotCall2C Tm (rtOf dsW (compiled dsW mainName).widths) (IProg.ofDecls dsW)
        (fns2 (IProg.ofDecls dsW) dsW (emitted dsW mainName) [kcName]) k
        (sym (mangle (nameStr mainName))) #[] (MemoryState.ofModule (moduleEnv ctx mop) l) = .ok r →
      interpretSym (moduleEnv ctx mop) (sym (mangle (nameStr mainName))) #[]
        (MemoryState.ofModule (moduleEnv ctx mop) l) = .ok r ∧
      ∃ rv, r.2 = #[rv] ∧ Rv (rtOf dsW (compiled dsW mainName).widths) r.1 .obj (.ctor ciUnit [] []) rv :=
  wB_correct l hb hnames hsh happ (alloc_moduleEnv hpa)

/-! ## The closure program without `ApplyLinkC`

`applyLinkC_lit` gives `ApplyLinkC` from the `Bool` shapes of the parsed `pg_apply_1` against the
emitted function `applyFnLit` (and `pg_alloc` external). On the module environment of the parsed
module, every hypothesis of the closure instance is then a check: -/

open PureVeirTest.VeirCheck in
def checkApply (C : Compiled) : String :=
  match parseModule C.module.print with
  | .ok (ctx, mop) =>
    let M := moduleEnv ctx mop
    s!"funcShapedA pg_apply_1 = {funcShapedA M Tm tyPtrAll applyFnLit (vmList M applyFnLit) (ptrList M applyFnLit)}"
  | .error e => s!"parse/verify: {e.take 200}"

/-- info: "funcShapedA pg_apply_1 = true" -/
#guard_msgs in
#eval checkApply (compiled dsW mainName)

open PureVeirTest.VeirCheck in
/-- The closure program on the module environment of a parsed module: every hypothesis is a
    check that `checkAll` and `checkApply` evaluate. -/
theorem wQ_correct {ctx : WfIRContext OpCode} {mop : OperationPtr} (l : Nat)
    (hb : (MemoryState.ofModule (moduleEnv ctx mop) l).nextBase < 2 ^ 64)
    (hnames : namesB2 dsW = true)
    (hsh : shapesB (moduleEnv ctx mop) Tm
      (tyOf2 (fns2 (IProg.ofDecls dsW) dsW (emitted dsW mainName) [kcName]))
      (fns2 (IProg.ofDecls dsW) dsW (emitted dsW mainName) [kcName]) = true)
    (hpa : ((moduleEnv ctx mop).functions[sym "pg_alloc"]?).isNone = true)
    (hshA : funcShapedA (moduleEnv ctx mop) Tm tyPtrAll applyFnLit
      (vmList (moduleEnv ctx mop) applyFnLit) (ptrList (moduleEnv ctx mop) applyFnLit) = true) :
    ∀ k r, knotCall2C Tm (rtOf dsW (compiled dsW mainName).widths) (IProg.ofDecls dsW)
        (fns2 (IProg.ofDecls dsW) dsW (emitted dsW mainName) [kcName]) k
        (sym (mangle (nameStr mainName))) #[] (MemoryState.ofModule (moduleEnv ctx mop) l) = .ok r →
      interpretSym (moduleEnv ctx mop) (sym (mangle (nameStr mainName))) #[]
        (MemoryState.ofModule (moduleEnv ctx mop) l) = .ok r ∧
      ∃ rv, r.2 = #[rv] ∧ Rv (rtOf dsW (compiled dsW mainName).widths) r.1 .obj (.ctor ciUnit [] []) rv :=
  wP_correct l hb hnames hsh hpa (applyLinkC_lit rfl (alloc_moduleEnv hpa) hshA)

end PureVeirTest.MainBNonVacuity
