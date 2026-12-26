import PureVeirTest.SimJpNonVacuity
import PureVeirTest.SimScalarCfgNonVacuity

/-!
# Non-vacuity of a join point with a scalar parameter (the control-flow simulation development)

A declaration written for this test:

`jsel x y := jp j (t : UInt8) := cases t | Bool.false => return x | Bool.true => return y;
  let u : UInt8 := 1; jmp j u`.

The join point's block takes an `i8` argument; the jump passes the register of `u`
(`CodeOK.jp` at `[.u 8]`, `CodeOK.jmp` with typed arguments).
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof Veir Veir.Data

namespace PureVeirTest.SimJpTNonVacuity

open PureVeirTest.SimNonVacuity PureVeirTest.SimCfgNonVacuity PureVeirTest.SimScalarCfgNonVacuity

def jtP : Param .impure := { fvarId := fv 6, binderName := `t, type := u8E, borrow := false }

def jsCases : Code .impure :=
  .cases (.mk ``Bool u8E (fv 6) #[.ctorAlt ciF (.return (fv 1)), .ctorAlt ciT (.return (fv 2))])

def jsD : FunDecl .impure := .mk (fv 5) `_jp #[jtP] objE jsCases

def jsU : LetDecl .impure := { fvarId := fv 4, binderName := `u, type := u8E, value := .lit (.uint8 1) }

def jsBody : Code .impure := .jp jsD <| .let jsU <| .jmp (fv 5) #[.fvar (fv 4)]

def jsel : Decl .impure :=
  { name := `PureVeirTest.SimJpT.jsel, levelParams := [], type := objE, params := #[sbX, sbY],
    value := .code jsBody, inlineAttr? := none }

/-- `u` and `t` are `UInt8`, the other variables objects. -/
def ΓJ : Ctx := fun x => if x == fv 4 || x == fv 6 then some (.u 8) else some .obj

/-- The join point takes one `UInt8`. -/
def ΔJ : FVarId → Option (List RTy) := fun _ => some [.u 8]

theorem js_codeOK : CodeOK R0 Pg0 none ΔJ .obj ΓJ jsBody := by
  refine .jp _ _ [.u 8] rfl rfl (fun j h1 h2 => by match j, h1 with | 0, _ => rfl) ?_ ?_
  · refine .casesU _ 8 rfl (by simp [scalarTypeNames, Cases.typeName]) ?_ ?_
    · intro j k h
      match j with
      | 0 => simp [jsD, jsCases, FunDecl.value, Cases.alts, ctorTag?, ciF] at h; omega
      | 1 => simp [jsD, jsCases, FunDecl.value, Cases.alts, ctorTag?, ciT] at h; omega
      | j + 2 => simp [jsD, jsCases, FunDecl.value, Cases.alts] at h
    · intro j h
      match j, h with
      | 0, _ => exact .ret _ rfl
      | 1, _ => exact .ret _ rfl
      | j + 2, h => exact absurd h (by simp [Cases.alts])
  · refine .letLit _ _ (.uint8 1) 1 8 rfl rfl rfl rfl (.jmp _ _ fun ps hps p hp => ?_)
    cases hps
    simp at hp; subst hp
    exact ⟨fun x hx => by cases hx; rfl, fun h => absurd rfl (h _)⟩

theorem js_noSelfTail : hasSelfTail jsel.name jsBody = false := by
  simp [hasSelfTail, jsBody, jsD, jsCases, FunDecl.value, Cases.alts, Alt.getCode, jsU]

theorem js_params : ∀ p ∈ jsel.params.toList, rtyOf p.type = .ok .obj := by
  intro p hp; simp [jsel, sbX, sbY] at hp; rcases hp with rfl | rfl <;> rfl

theorem js_Γp : ∀ p ∈ jsel.params.toList, ΓJ p.fvarId = some .obj := by
  intro p hp; simp [jsel, sbX, sbY] at hp; rcases hp with rfl | rfl <;> rfl

theorem js_scoped (k : Nat) : CodeScopedC
    { vars := foldVars (jsel.params.toList.zip (((List.range' k jsel.params.size).map (nm "x")).zip
      (jsel.params.toList.map fun _ => RTy.obj))) ∅ } jsBody := by
  refine .jp _ _ _ (fun ps l e hps hv hj => ?_) (fun ps names e hps hlen hv hj => ?_)
  all_goals
    have h0 : jsD.params.toList.mapM (fun p => rtyOf p.type) = .ok [.u 8] := rfl
    rw [h0] at hps; cases hps
  · refine .let _ _ _ (by simp [LetScopedC, LetScoped, jsU]) fun r1 _ e1 h1 hj1 => ?_
    refine .jmp _ _ _ ⟨l, [.u 8], by rw [hj1, hj]; simp [jsD, FunDecl.fvarId], by simp⟩ ?_
    intro a ha; simp at ha; subst ha; simp [ArgScoped, h1, jsU, fv]
  · obtain ⟨nm1, rfl⟩ : ∃ a, names = [a] := by
      match names, hlen with
      | [a], _ => exact ⟨a, rfl⟩
    refine .cases _ _ (by rw [hv]; simp [foldVars, jsD, FunDecl.params, jtP, fv, Cases.discr, jsCases])
      fun j h => ?_
    match j, h with
    | 0, _ =>
      exact .ret _ _ (by rw [hv]; simp [foldVars, jsD, FunDecl.params, jtP, fv, jsel, sbX, sbY,
        List.range'_succ])
    | 1, _ =>
      exact .ret _ _ (by rw [hv]; simp [foldVars, jsD, FunDecl.params, jtP, fv, jsel, sbX, sbY,
        List.range'_succ])
    | j + 2, h => exact absurd h (by simp [Cases.alts, jsCases, jsD, FunDecl.value])

theorem js_eval (x y : IVal) :
    evalCode Pg0 6 (bindParams [] (declParams jsel) [x, y]) jsBody = .ok y := rfl

theorem js_srcok (x y : IVal) (hy : IVal.FirstClass y) :
    SrcOK R0 Pg0 jsel.name 6 (bindParams [] (declParams jsel) [x, y]) jsBody := by
  show SrcOK R0 Pg0 jsel.name 6 [(fv 2, y), (fv 1, x)] jsBody
  unfold jsBody
  simp only [SrcOK, jsU, LetFC, FvarOK]
  refine ⟨trivial, trivial, ⟨fun _ hn => by simp at hn, fun u hu => ?_⟩⟩
  have e1 : evalLet Pg0 4 [(jsD.fvarId, IVal.jp [(fv 2, y), (fv 1, x)] (jpParams jsD) jsD.value),
      (fv 2, y), (fv 1, x)] (.lit (.uint8 1)) = .ok (.num 1) := rfl
  rw [e1] at hu; cases hu
  refine ⟨fun a ha => ?_, fun vs ρ' ps body hvs hj => ?_⟩
  · simp at ha; subst ha; exact fc_of_find rfl trivial
  · have e2 : argVals [(fv 4, IVal.num 1), (jsD.fvarId, IVal.jp [(fv 2, y), (fv 1, x)] (jpParams jsD)
        jsD.value), (fv 2, y), (fv 1, x)] #[.fvar (fv 4)] = .ok [.num 1] := rfl
    rw [e2] at hvs; cases hvs
    have e3 : IEnv.find? [(fv 4, IVal.num 1), (jsD.fvarId, IVal.jp [(fv 2, y), (fv 1, x)] (jpParams jsD)
        jsD.value), (fv 2, y), (fv 1, x)] (fv 5) =
        some (IVal.jp [(fv 2, y), (fv 1, x)] (jpParams jsD) jsD.value) := rfl
    rw [e3] at hj; cases hj
    show SrcOK R0 Pg0 jsel.name 3 [(fv 6, .num 1), (fv 2, y), (fv 1, x)] jsCases
    have hf : IEnv.find? [(fv 6, IVal.num 1), (fv 2, y), (fv 1, x)] (fv 6) = some (.num 1) := rfl
    simp only [jsCases, SrcOK, Cases.discr, Cases.alts, Cases.typeName]
    rw [hf]
    refine ⟨NoKinds.noBit, fun w hw => .inr (.inl ⟨by simp [scalarTypeNames], 1, (Option.some.inj hw).symm⟩),
      fun t code ht hc => ?_⟩
    simp only [Option.bind_some, tagOf, Option.some.injEq] at ht
    subst ht
    have ha : altForTag [Alt.ctorAlt ciF (Code.return (fv 1)), Alt.ctorAlt ciT (Code.return (fv 2))] 1 =
        some (.return (fv 2)) := rfl
    rw [ha] at hc; cases hc
    simp only [SrcOK]
    exact fc_of_find rfl hy

/-- Non-vacuity of a join point with a scalar parameter: `compileDecl` succeeds on `jsel`, and the
    compiled function (the jump `br ^jp(%u)` with an `i8` register, the join-point block with an
    `i8` block argument and the `switch` on it) on pointers realising `x`, `y` fails or returns a
    value realising `y`. -/
theorem jsel_sim : ∃ fn ms', PureVeir.Compiler.compileDecl Pg0 {} jsel = .ok (fn, ms') ∧
    ∀ (m : MemoryState) (a0 a1 : RuntimeValue) (x y : IVal), HeapInv m →
      Rv R0 m .obj x a0 → Rv R0 m .obj y a1 → ∀ f,
      OkOrFail (runFuncCFG Tm callA f fn #[a0, a1] m) fun res => Extends m res.1 ∧ HeapInv res.1 ∧
        ∃ rv, res.2 = #[rv] ∧ Rv R0 res.1 .obj y rv := by
  obtain ⟨fn, ms', hc⟩ := compileDecl_okC (Pg := Pg0) (ms := {}) (d := jsel) rfl js_codeOK js_Γp
    js_noSelfTail js_params rfl js_scoped
  refine ⟨fn, ms', hc, fun m a0 a1 x y hinv h0 h1 f => ?_⟩
  exact compileDecl_cfg_correct (T := Tm) (call := callA) (R := R0) (pa := default) rfl
    (fun a m => by simp [callA]) (sg := .signless) rfl rfl rfl rfl rfl js_codeOK js_Γp js_noSelfTail
    js_params rfl hc (vs := [x, y]) (args := [a0, a1]) (kf := 6) rfl rfl
    (fun j hj1 hj2 => by match j, hj1 with | 0, _ => exact h0 | 1, _ => exact h1) hinv
    (js_eval x y) (js_srcok x y h1.firstClass) (fun g d hd => by simp [ObjSig, Pg0] at hd)
    (fun g d ps rt' hd => hd.elim (fun hd => by simp [SigT, Pg0] at hd)
      (fun hp _ _ => callSpecT_noPrim hp.1 rfl _ _ _))
    (fun k _ m g us v w c x _ _ _ _ hP => by simp [IProg.arity?, Pg0] at hP)
    (fun g ar h => by simp [IProg.arity?, Pg0] at h)
    (fun g d hd => by simp [ObjSig, Pg0] at hd) (fun g d hd => by simp [ObjSig, Pg0] at hd)
    (fun g d hd => by simp [ObjSig, Pg0] at hd) f

end PureVeirTest.SimJpTNonVacuity
