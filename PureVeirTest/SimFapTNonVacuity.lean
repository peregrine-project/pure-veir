import PureVeirTest.SimScalarCfgNonVacuity
import PureVeir.Proof.SimLinkCFG

/-!
# Non-vacuity of a call to a callee with a scalar signature (the control-flow simulation development)

A declaration written for this test: `addOne (x : UInt8) : UInt8 := let r := fap inc8 [x]; return r`,
where `inc8 : UInt8 → UInt8` is another declaration of the program. The callee's parameters and
result are `i8` registers, so the call is outside the straight-line simulation object fragment (`ObjSig`); it is
`CodeOK.letFapT` with the signature `SigT Pg4 inc8 _ [.u 8] (.u 8)` and the specification
`CallSpecT` of the callee at the fuels below the fuel of the `let`.

`addOne_sim`: `compileDecl` succeeds on `addOne`, and for every oracle that satisfies the
callee's specification, the compiled function on an `i8` argument fails or returns an `i8` value
realising the λpure result.
-/

namespace PureVeirTest.SimFapTNonVacuity

open Veir Veir.Data Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof
open PureVeirTest.SimNonVacuity PureVeirTest.SimScalarCfgNonVacuity

/-! ## The two declarations -/

def incName : Name := `PureVeirTest.SimFapT.inc8
def addName : Name := `PureVeirTest.SimFapT.addOne

/-- The parameter of both declarations, a `UInt8`. -/
def xP : Param .impure := { fvarId := fv 1, binderName := `x, type := u8E, borrow := false }

/-- `inc8 (x : UInt8) : UInt8 := return x` (its body is immaterial: the caller uses only its
    signature and its specification). -/
def inc8 : Decl .impure :=
  { name := incName, levelParams := [], type := u8E, params := #[xP],
    value := .code (.return (fv 1)), inlineAttr? := none }

/-- `let r := fap inc8 [x]`. -/
def rD : LetDecl .impure :=
  { fvarId := fv 2, binderName := `r, type := u8E, value := .fap incName #[.fvar (fv 1)] }

def addBody : Code .impure := .let rD (.return (fv 2))

def addOne : Decl .impure :=
  { name := addName, levelParams := [], type := u8E, params := #[xP],
    value := .code addBody, inlineAttr? := none }

/-! ## The caller, for any program in which the callee has that signature -/

def R4 : RtCtx := ⟨fun _ _ => 0, fun f => sym (mangle (nameStr f) ++ "._clo"), fun _ => 1, NatRep.none,
  ObjKinds.none, false⟩

instance : NoKinds R4 := ⟨rfl, rfl⟩

/-- Both variables are `UInt8`. -/
def Γ4 : Ctx := fun _ => some (.u 8)

theorem add_codeOK {Pg : IProg} {dd : Decl .impure} (hsig : SigT Pg incName dd [.u 8] (.u 8)) :
    CodeOK R4 Pg none (fun _ => none) (.u 8) Γ4 addBody :=
  .letFapT rD _ incName #[.fvar (fv 1)] dd [.u 8] (.u 8) rfl (.inl hsig) rfl
    (fun p hp => by
      simp only [List.zip, List.zipWith, List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      exact ⟨fun x hx => by cases hx; rfl, fun h => absurd rfl (h (fv 1))⟩)
    rfl rfl (fun s pps h => by cases h) (.ret _ rfl)

theorem add_tys : addOne.params.toList.mapM (fun p => rtyOf p.type) = .ok [.u 8] := rfl

theorem add_Γp : ∀ j (h1 : j < addOne.params.size) (h2 : j < [RTy.u 8].length),
    Γ4 addOne.params[j].fvarId = some [RTy.u 8][j] := by
  intro j h1 h2
  match j, h1 with
  | 0, _ => rfl

theorem add_noSelfTail : hasSelfTail addOne.name addBody = false := by
  rw [hasSelfTail.eq_def]
  simp only [addBody, rD, addOne]
  rw [hasSelfTail.eq_def]
  first | rfl | decide | simp [fv, incName, addName]

theorem add_scoped (k : Nat) : CodeScopedC
    { vars := foldVars (addOne.params.toList.zip (((List.range' k addOne.params.size).map (nm "x")).zip
      [RTy.u 8])) ∅ } addBody := by
  refine .let _ _ _ ?_ fun r t env' he hj => .ret _ _ ?_
  · intro a ha
    simp only [rD, List.mem_singleton] at ha
    subst ha
    simp [ArgScoped, addOne, xP, foldVars, fv]
  · simp [he, rD]

/-! ## The λpure run -/

theorem add_eval {Pg : IProg} {n : Nat} {w : IVal} {k : Nat}
    (h : callDecl Pg k incName [.num n] = .ok w) :
    evalCode Pg (k + 2) (bindParams [] (declParams addOne) [.num n]) addBody = .ok w := by
  show evalCode Pg (k + 2) [(fv 1, IVal.num n)] addBody = .ok w
  have e : evalLet Pg (k + 1) [(fv 1, IVal.num n)] (.fap incName #[.fvar (fv 1)]) = .ok w := by
    simp only [evalLet]
    exact h
  simp only [addBody, rD, evalCode]
  rw [e]
  rfl

theorem add_srcok {Pg : IProg} {n : Nat} {k : Nat}
    (hfc : ∀ v, callDecl Pg k incName [.num n] = .ok v → IVal.FirstClass v) :
    SrcOK R4 Pg addOne.name (k + 2) (bindParams [] (declParams addOne) [.num n]) addBody := by
  show SrcOK R4 Pg addOne.name (k + 2) [(fv 1, IVal.num n)] addBody
  simp only [addBody, SrcOK, rD]
  refine ⟨fun a ha => ?_, trivial, ?_, fun v hv => ?_⟩
  · simp only [List.mem_singleton] at ha
    subst ha
    -- the argument is the first-class variable `x`
    exact PureVeirTest.SimCfgNonVacuity.fc_of_find (x := fv 1) rfl trivial
  · intro args hargs
    exfalso
    injection hargs with h2 h3
    exact absurd h2 (by decide)
  · -- the continuation `return r`: the value of the call is first-class
    obtain ⟨k', vs, hk, hav, hcd⟩ := evalLet_fap hv
    have hk' : k' = k := by omega
    subst hk'
    have hvs : vs = [IVal.num n] := by
      have : argVals [(fv 1, IVal.num n)] #[Arg.fvar (fv 1)] = .ok [IVal.num n] := rfl
      rw [this] at hav; cases hav; rfl
    subst hvs
    exact PureVeirTest.SimCfgNonVacuity.fc_of_find (x := fv 2) rfl (hfc v hcd)

/-! ## Non-vacuity -/

/-- Non-vacuity of a call to a callee with a scalar signature: `compileDecl` succeeds on
    `addOne`, and for every program in which `inc8` has the signature `[.u 8] → .u 8` and every
    oracle satisfying the callee's specification at the fuels below the fuel of the `let`
    (`CallSpecT`), the compiled function on an `i8` argument fails or returns an `i8` value
    realising the λpure result of the call. -/
theorem addOne_sim {Pg : IProg} {dd : Decl .impure} (hsig : SigT Pg incName dd [.u 8] (.u 8)) :
    ∃ fn ms', PureVeir.Compiler.compileDecl Pg {} addOne = .ok (fn, ms') ∧
    ∀ (call : CallOracle), (∀ a m, call (sym "pg_alloc") a m = pgAlloc a m) →
      (∀ g ar, Pg.arity? g = some ar → R4.arity g = ar) →
      ∀ (k : Nat),
      (∀ g d ps rt', FSig Pg g d ps rt' → ∀ j, j < k + 2 → CallSpecT R4 Pg call g ps rt' j) →
      (∀ j, j < k + 2 → ApplySpec R4 Pg call j) →
      (∀ g d, ObjSig Pg g d → ∀ j, j < k + 2 → CallSpec R4 Pg call g j) →
      (∀ g d, ObjSig Pg g d → R4.cloSym g = sym (mangle (nameStr g) ++ "._clo")) →
      (∀ g d, ObjSig Pg g d → R4.arity g < 2 ^ 16) →
      ∀ (m : MemoryState) (a0 : RuntimeValue) (n : Nat) (w : IVal), HeapInv m → GlobalsOK m →
      Rv R4 m (.u 8) (.num n) a0 →
      (∀ v, callDecl Pg k incName [.num n] = .ok v → IVal.FirstClass v) →
      callDecl Pg k incName [.num n] = .ok w → ∀ f,
      OkOrFail (runFuncCFG Tm call f fn #[a0] m) fun res => Extends m res.1 ∧
        HeapInv res.1 ∧ ∃ rv, res.2 = #[rv] ∧ Rv R4 res.1 (.u 8) w rv := by
  obtain ⟨fn, ms', hc⟩ := compileDecl_okCT (R := R4) (Pg := Pg) (ms := {}) (d := addOne) rfl
    (add_codeOK hsig) (add_Γp) add_noSelfTail add_tys rfl add_scoped
  refine ⟨fn, ms', hc, fun call hcall hRar k hcsT hap hcs hRclo har16 m a0 n w hinv hg h0 hfc hcd
    f => ?_⟩
  exact compileDecl_cfg_correctT (T := Tm) (call := call) (R := R4) (pa := default) rfl hcall
    (sg := .signless) rfl rfl rfl rfl rfl (add_codeOK hsig) add_Γp add_noSelfTail add_tys rfl
    hc (vs := [.num n]) (args := [a0]) (kf := k + 2) rfl rfl
    (fun j h1 h2 h3 => by match j, h1 with | 0, _ => exact h0) hinv (add_eval hcd)
    (add_srcok hfc) hcs hcsT hap hRar hRclo har16 (papMem_of_globalsOK hg) f

/-! ## Through VeIR's `interpretSym` -/

/-- Non-vacuity of the repaired link for a declaration with a scalar parameter and a scalar
    result, which is the case the first statement of `FuncLinkCFG` could not cover: under the link
    of the compiled function (`FuncLinkCFG M Tm fn`, whose premise `ArgsFitM Tm fn #[a0]` the
    corollary discharges from the value relation of the argument), a terminating run of the
    emitted function by `runFuncCFG` is VeIR's run of the parsed module by `interpretSym`, and its
    result realises the λpure result of the call. -/
theorem addOne_interp {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {Pg : IProg}
    {dd : Decl .impure} (hsig : SigT Pg incName dd [.u 8] (.u 8)) :
    ∃ fn ms', PureVeir.Compiler.compileDecl Pg {} addOne = .ok (fn, ms') ∧
      ((∀ a m, interpretSym M (sym "pg_alloc") a m = pgAlloc a m) →
      FuncLinkCFG M Tm fn →
      (∀ g ar, Pg.arity? g = some ar → R4.arity g = ar) →
      ∀ (k : Nat),
      (∀ g d ps rt', FSig Pg g d ps rt' → ∀ j, j < k + 2 →
        CallSpecT R4 Pg (interpretSym M) g ps rt' j) →
      (∀ j, j < k + 2 → ApplySpec R4 Pg (interpretSym M) j) →
      (∀ g d, ObjSig Pg g d → ∀ j, j < k + 2 → CallSpec R4 Pg (interpretSym M) g j) →
      (∀ g d, ObjSig Pg g d → R4.cloSym g = sym (mangle (nameStr g) ++ "._clo")) →
      (∀ g d, ObjSig Pg g d → R4.arity g < 2 ^ 16) →
      ∀ (m : MemoryState) (a0 : RuntimeValue) (n : Nat) (w : IVal), HeapInv m → GlobalsOK m →
      Rv R4 m (.u 8) (.num n) a0 →
      (∀ v, callDecl Pg k incName [.num n] = .ok v → IVal.FirstClass v) →
      callDecl Pg k incName [.num n] = .ok w →
      ∀ (f : Nat) (r : MemoryState × Array RuntimeValue),
      runFuncCFG Tm (interpretSym M) f fn #[a0] m = .ok r →
      interpretSym M (sym (mangle (nameStr addName))) #[a0] m = .ok r ∧ Extends m r.1 ∧
        HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv R4 r.1 (.u 8) w rv) := by
  obtain ⟨fn, ms', hc⟩ := compileDecl_okCT (R := R4) (Pg := Pg) (ms := {}) (d := addOne) rfl
    (add_codeOK hsig) (add_Γp) add_noSelfTail add_tys rfl add_scoped
  refine ⟨fn, ms', hc, fun hcall hlink hRar k hcsT hap hcs hRclo har16 m a0 n w hinv hg h0 hfc hcd
    f r hrun => ?_⟩
  exact compileDecl_cfg_interpT (M := M) (T := Tm) (R := R4) (pa := default) rfl hcall
    (sg := .signless) rfl rfl rfl rfl (fun w => ⟨.signless, rfl⟩) rfl (add_codeOK hsig) add_Γp
    add_noSelfTail add_tys rfl hc hlink (vs := [.num n]) (args := [a0]) (kf := k + 2) rfl rfl
    (fun j h1 h2 h3 => by match j, h1 with | 0, _ => exact h0) hinv (add_eval hcd)
    (add_srcok hfc) hcs hcsT hap hRar hRclo har16 (papMem_of_globalsOK hg) hrun


end PureVeirTest.SimFapTNonVacuity
