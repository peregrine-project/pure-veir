import PureVeirTest.SimLoopNonVacuity

/-!
# Non-vacuity of the `pg_apply_1` chain (the control-flow simulation development)

`PureVeirTest.VeirFeat.app2` of the corpus (`f_exact := app2 (mk 1) 2 3`): `let _x.1 := f x y;
return _x.1`, a closure applied to two arguments, emitted as two calls of `pg_apply_1`.
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof Veir Veir.Data

namespace PureVeirTest.SimChainNonVacuity

open PureVeirTest.SimNonVacuity PureVeirTest.SimCfgNonVacuity

def a2F : Param .impure := { fvarId := fv 10, binderName := `f, type := objE, borrow := false }
def a2X : Param .impure := { fvarId := fv 11, binderName := `x, type := tobj, borrow := false }
def a2Y : Param .impure := { fvarId := fv 12, binderName := `y, type := tobj, borrow := false }

def a2Body : Code .impure := .let (letX 1 (.fvar (fv 10) #[.fvar (fv 11), .fvar (fv 12)])) (.return (fv 1))

def app2 : Decl .impure :=
  { name := `PureVeirTest.VeirFeat.app2, levelParams := [], type := tobj,
    params := #[a2F, a2X, a2Y], value := .code a2Body, inlineAttr? := none }

/-- info: "PureVeirTest.VeirFeat.app2: same module (3636 characters)" -/
#guard_msgs in
#eval transcriptionCheck `PureVeirTest.VeirFeat.f_exact app2

theorem a2_codeOK (Pg : IProg) {R : RtCtx} : CodeOK R Pg none (fun _ => none) .obj (fun _ => some .obj) a2Body := .let _ _ (.fvar _ _) (LetArgsOK.allObj _) rfl rfl (.ret _ rfl)

theorem a2_noSelfTail : hasSelfTail app2.name a2Body = false := by
  simp [hasSelfTail, a2Body, letX]

theorem a2_params : ∀ p ∈ app2.params.toList, rtyOf p.type = .ok .obj := by
  intro p hp
  simp [app2, a2F, a2X, a2Y] at hp
  rcases hp with rfl | rfl | rfl <;> rfl

theorem a2_scoped (k : Nat) : CodeScopedC
    { vars := foldVars (app2.params.toList.zip (((List.range' k app2.params.size).map (nm "x")).zip
      (app2.params.toList.map fun _ => RTy.obj))) ∅ } a2Body := by
  refine .let _ _ _ ⟨by simp [app2, a2F, a2X, a2Y, foldVars, fv, List.range'_succ], fun a ha => ?_⟩
    fun r _ e h _ => ?_
  · simp [letX] at ha
    rcases ha with rfl | rfl
    all_goals simp [ArgScoped, app2, a2F, a2X, a2Y, foldVars, fv, List.range'_succ]
  · exact .ret _ _ (by simp [h, letX])

theorem a2_eval {Pg : IProg} {g : Name} {us : List IVal} {x y w : IVal} {k : Nat}
    (h : applyVal Pg k (.pap g us) [x, y] = .ok w) :
    evalCode Pg (k + 2) (bindParams [] (declParams app2) [.pap g us, x, y]) a2Body = .ok w := by
  show evalCode Pg (k + 2) [(fv 12, y), (fv 11, x), (fv 10, .pap g us)] a2Body = .ok w
  have e : evalLet Pg (k + 1) [(fv 12, y), (fv 11, x), (fv 10, .pap g us)]
      (.fvar (fv 10) #[.fvar (fv 11), .fvar (fv 12)]) = .ok w := by
    simp only [evalLet]
    exact h
  simp only [a2Body, letX, evalCode]
  rw [e]
  rfl

theorem a2_srcok {R : RtCtx} {Pg : IProg} {g : Name} {us : List IVal} {x y w : IVal} {k ar : Nat}
    (hx : IVal.FirstClass x) (hy : IVal.FirstClass y) (hw : IVal.FirstClass w)
    (hP : Pg.arity? g = some ar) (hlt : us.length + 1 < ar)
    (h : applyVal Pg k (.pap g us) [x, y] = .ok w) :
    SrcOK R Pg app2.name (k + 2) (bindParams [] (declParams app2) [.pap g us, x, y]) a2Body := by
  show SrcOK R Pg app2.name (k + 2) [(fv 12, y), (fv 11, x), (fv 10, .pap g us)] a2Body
  simp only [a2Body, letX, SrcOK, LetFC, FvarOK]
  refine ⟨⟨fc_of_find rfl trivial, fun a ha => ?_⟩, fun u vs hu hvs => ?_, (fun _ hn => by cases hn),
    fun w' hw' => ?_⟩
  · simp at ha
    rcases ha with rfl | rfl
    · exact fc_of_find rfl hx
    · exact fc_of_find rfl hy
  · have e1 : IEnv.find? [(fv 12, y), (fv 11, x), (fv 10, .pap g us)] (fv 10) = some (.pap g us) := rfl
    rw [e1] at hu; cases hu
    have e2 : argVals [(fv 12, y), (fv 11, x), (fv 10, .pap g us)] #[.fvar (fv 11), .fvar (fv 12)] =
        .ok [x, y] := rfl
    rw [e2] at hvs; cases hvs
    refine ⟨fun _ _ _ => ⟨g, us, ar, rfl, hP, by omega⟩, fun k' w1 h1 => ?_⟩
    cases k' with
    | zero => cases h1
    | succ k' =>
      rw [applyVal_pap_partial Pg k' g us [x] ar (by simp) hP (by simpa using hlt)] at h1
      cases h1
      exact ⟨fun _ _ _ => ⟨g, us ++ [x], ar, rfl, hP, by simpa using hlt⟩, fun _ _ _ => trivial⟩
  · have e : evalLet Pg (k + 1) [(fv 12, y), (fv 11, x), (fv 10, .pap g us)]
        (.fvar (fv 10) #[.fvar (fv 11), .fvar (fv 12)]) = .ok w := by simp only [evalLet]; exact h
    rw [e] at hw'; cases hw'
    exact fc_of_find rfl hw

/-- Non-vacuity, `VeirFeat.app2` (a closure applied to two arguments, two calls of
    `pg_apply_1`): `compileDecl` succeeds, for every program; under the specification of
    `pg_apply_1` below the fuel, the compiled function on pointers realising a partial
    application `pap g us` with at least two missing arguments, `x` and `y`, fails or returns a
    value realising `applyVal (pap g us) [x, y]` (the case of `f_exact`: `mk 1` is `pap add3 [1]`,
    arity 3). -/
theorem app2_sim (Pg : IProg) : ∃ fn ms', PureVeir.Compiler.compileDecl Pg {} app2 = .ok (fn, ms') ∧
    ∀ (R : RtCtx) (call : CallOracle), R.bitTag = false →
      (∀ a m, call (sym "pg_alloc") a m = pgAlloc a m) →
      (∀ g ar, Pg.arity? g = some ar → R.arity g = ar) →
      ∀ (k : Nat), (∀ g d, ObjSig Pg g d → ∀ j, j < k + 2 → CallSpec R Pg call g j) →
      (∀ g d ps rt', FSig Pg g d ps rt' → ∀ j, j < k + 2 → CallSpecT R Pg call g ps rt' j) →
      (∀ j, j < k + 2 → ApplySpec R Pg call j) →
      (∀ f d, ObjSig Pg f d → R.cloSym f = sym (mangle (nameStr f) ++ "._clo")) →
      (∀ f d, ObjSig Pg f d → R.arity f < 2 ^ 16) →
      ∀ (m : MemoryState) (a0 a1 a2 : RuntimeValue) (g : Name) (us : List IVal) (x y w : IVal)
        (ar : Nat), HeapInv m → GlobalsOK m → Rv R m .obj (.pap g us) a0 → Rv R m .obj x a1 →
        Rv R m .obj y a2 → Pg.arity? g = some ar → us.length + 1 < ar → IVal.FirstClass w →
        applyVal Pg k (.pap g us) [x, y] = .ok w → ∀ f,
        OkOrFail (runFuncCFG Tm call f fn #[a0, a1, a2] m) fun res => Extends m res.1 ∧
          HeapInv res.1 ∧ ∃ rv, res.2 = #[rv] ∧ Rv R res.1 .obj w rv := by
  obtain ⟨fn, ms', hc⟩ := compileDecl_okC (R := R0) (Pg := Pg) (ms := {}) (d := app2) rfl (a2_codeOK Pg) (fun _ _ => rfl)
    a2_noSelfTail a2_params rfl a2_scoped
  refine ⟨fn, ms', hc, fun R call hbit hcall hRar k hcs hcsT hap hRclo har16 m a0 a1 a2 g us x y w ar hinv hpm
    h0 h1 h2 hP hlt hw happ f => ?_⟩
  exact compileDecl_cfg_correct (T := Tm) (call := call) (R := R) (pa := default) rfl hcall
    (sg := .signless) rfl rfl rfl rfl rfl (a2_codeOK Pg) (fun _ _ => rfl) a2_noSelfTail a2_params rfl
    (by rw [hbit]; exact hc)
    (vs := [.pap g us, x, y]) (args := [a0, a1, a2]) (kf := k + 2) rfl rfl
    (fun j hj1 hj2 => by match j, hj1 with | 0, _ => exact h0 | 1, _ => exact h1 | 2, _ => exact h2)
    hinv (a2_eval happ) (a2_srcok h1.firstClass h2.firstClass hw hP hlt happ) hcs hcsT hap hRar hRclo
    har16 (papMem_of_globalsOK hpm) f

end PureVeirTest.SimChainNonVacuity
