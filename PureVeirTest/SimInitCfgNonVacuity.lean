import PureVeirTest.SimScalarCfgNonVacuity

/-!
# Non-vacuity of initialisation chains in the multi-block simulation (the control-flow simulation development)

The corpus declaration `PureVeirTest.Regress.pure_inductive.PI.swap_t._closed_0` (transcribed in
the straight-line simulation `SimNonVacuity`, checked there against the replayed corpus declaration):
`let _x.1 := (1 : UInt8); let _x.2 := (0 : UInt8); let _x.3 := ctor_0.0.2[P2.mk];
sset _x.3[0, 0] := _x.2; sset _x.3[0, 1] := _x.1; return _x.3` — two literals at scalar binders
(`CodeOK.letLit`) and an initialisation chain (`CodeOK.init`), through `compileDecl_cfg_correct`.
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof Veir Veir.Data

namespace PureVeirTest.SimInitCfgNonVacuity

open PureVeirTest.SimNonVacuity

/-- `_x.1`, `_x.2` are `UInt8`, `_x.3` an object. -/
def ΓW : Ctx := fun x => if x == fv 1 || x == fv 2 then some (.u 8) else some .obj

theorem sw_codeOK : CodeOK PureVeirTest.SimNonVacuity.R1 Pg0 none (fun _ => none) .obj ΓW swapc0Body := by
  refine .letLit _ _ (.uint8 1) 1 8 rfl rfl rfl rfl ?_
  refine .letLit _ _ (.uint8 0) 0 8 rfl rfl rfl rfl ?_
  refine .init _ _ (.return (fv 3)) ciP2 #[] rfl (by decide) (by decide) (by decide) (by decide) rfl
    rfl (fun a ha => by simp at ha) ?_ (.ret _ rfl)
  refine .sset [] 0 0 (fv 2) u8 1 _ _ _ rfl (by decide) rfl rfl (by decide) (by decide)
    (fun k' hk' => by simp at hk') ?_
  refine .sset [0 + 0] 0 1 (fv 1) u8 1 _ _ _ rfl (by decide) rfl rfl (by decide) (by decide)
    (fun k' hk' hne => ?_) (.nil _ _)
  simp at hk'; subst hk'; decide

theorem sw_scoped (k : Nat) : CodeScopedC
    { vars := foldVars (swapc0.params.toList.zip (((List.range' k swapc0.params.size).map (nm "x")).zip
      (swapc0.params.toList.map fun _ => RTy.obj))) ∅ } swapc0Body := by
  refine .let _ _ _ trivial fun r1 t1 e1 h1 _ => ?_
  refine .let _ _ _ trivial fun r2 t2 e2 h2 _ => ?_
  refine .let _ _ _ ⟨rfl, fun a ha => by simp at ha⟩ fun r3 t3 e3 h3 _ => ?_
  refine .sset _ _ _ _ _ _ _ _ (by simp [h3, letT]) (by simp [h3, h2, letT, fv]) ?_
  refine .sset _ _ _ _ _ _ _ _ (by simp [h3, letT]) (by simp [h3, h2, h1, letT, fv]) ?_
  exact .ret _ _ (by simp [h3, letT])

theorem sw_srcok :
    SrcOK PureVeirTest.SimNonVacuity.R1 Pg0 swapc0.name 10 (bindParams [] (declParams swapc0) [])
      swapc0Body := by
  show SrcOK PureVeirTest.SimNonVacuity.R1 Pg0 swapc0.name 10 [] swapc0Body
  simp only [swapc0Body, letT, SrcOK, LetFC, FvarOK]
  refine ⟨trivial, trivial, (fun _ hn => by cases hn), fun v1 h1 => ?_⟩
  have e1 : evalLet Pg0 9 [] (.lit (.uint8 1)) = .ok (.num 1) := rfl
  rw [e1] at h1; cases h1
  refine ⟨trivial, trivial, (fun _ hn => by cases hn), fun v2 h2 => ?_⟩
  have e2 : evalLet Pg0 8 [(fv 1, IVal.num 1)] (.lit (.uint8 0)) = .ok (.num 0) := rfl
  rw [e2] at h2; cases h2
  refine ⟨fun a ha => by simp at ha, NoKinds.plain _, (fun _ hn => by cases hn), fun v3 h3 => ?_⟩
  have e3 : evalLet Pg0 7 [(fv 2, IVal.num 0), (fv 1, IVal.num 1)] (.ctor ciP2 #[]) =
      .ok (.ctor ciP2 [] []) := rfl
  rw [e3] at h3; cases h3
  intro ρ' hρ'
  have e4 : setScalar [(fv 3, IVal.ctor ciP2 [] []), (fv 2, IVal.num 0), (fv 1, IVal.num 1)]
      (fv 3) (fv 2) (0 + 0) = .ok ((fv 3, .ctor ciP2 [] [(0 + 0, 0)]) ::
        [(fv 3, IVal.ctor ciP2 [] []), (fv 2, IVal.num 0), (fv 1, IVal.num 1)]) := rfl
  rw [e4] at hρ'; cases hρ'
  intro ρ'' hρ''
  have e5 : setScalar ((fv 3, .ctor ciP2 [] [(0 + 0, 0)]) ::
      [(fv 3, IVal.ctor ciP2 [] []), (fv 2, IVal.num 0), (fv 1, IVal.num 1)]) (fv 3) (fv 1) (0 + 1) =
      .ok ((fv 3, .ctor ciP2 [] [(0 + 1, 1), (0 + 0, 0)]) :: (fv 3, .ctor ciP2 [] [(0 + 0, 0)]) ::
        [(fv 3, IVal.ctor ciP2 [] []), (fv 2, IVal.num 0), (fv 1, IVal.num 1)]) := rfl
  rw [e5] at hρ''; cases hρ''
  intro u hu
  have e6 : IEnv.find? ((fv 3, .ctor ciP2 [] [(0 + 1, 1), (0 + 0, 0)]) :: (fv 3, .ctor ciP2 [] [(0 + 0, 0)]) ::
      [(fv 3, IVal.ctor ciP2 [] []), (fv 2, IVal.num 0), (fv 1, IVal.num 1)]) (fv 3) =
      some (.ctor ciP2 [] [(0 + 1, 1), (0 + 0, 0)]) := rfl
  rw [e6] at hu; cases hu; trivial

/-- Non-vacuity of an initialisation chain on a corpus declaration: `compileDecl`
    succeeds on `PI.swap_t._closed_0`, and the compiled function (`runFuncCFG`) on any memory with
    `HeapInv` fails or returns a pointer realising `P2.mk` with the scalar bytes `0 ↦ 0`, `1 ↦ 1`. -/
theorem swapc0_cfg_sim : ∃ fn ms', PureVeir.Compiler.compileDecl Pg0 {} swapc0 = .ok (fn, ms') ∧
    ∀ m : MemoryState, HeapInv m → ∀ f,
      OkOrFail (runFuncCFG Tm callA f fn #[] m) fun res => Extends m res.1 ∧ HeapInv res.1 ∧
        ∃ rv, res.2 = #[rv] ∧
          Rv PureVeirTest.SimNonVacuity.R1 res.1 .obj (.ctor ciP2 [] [(1, 1), (0, 0)]) rv := by
  obtain ⟨fn, ms', hc⟩ := compileDecl_okC (Pg := Pg0) (ms := {}) (d := swapc0) rfl sw_codeOK
    (fun p hp => by simp [swapc0] at hp) swapc0_noSelfTail (fun p hp => by simp [swapc0] at hp) rfl
    sw_scoped
  refine ⟨fn, ms', hc, fun m hinv f => ?_⟩
  exact compileDecl_cfg_correct (T := Tm) (call := callA) (R := PureVeirTest.SimNonVacuity.R1)
    (pa := default) rfl (fun a m => by simp [callA]) (sg := .signless) rfl rfl rfl rfl rfl sw_codeOK
    (fun p hp => by simp [swapc0] at hp) swapc0_noSelfTail (fun p hp => by simp [swapc0] at hp) rfl hc
    (vs := []) (args := []) (kf := 10) rfl rfl (fun j h1 => absurd h1 (by simp)) hinv
    swapc0_eval sw_srcok (fun g d hd => by simp [ObjSig, Pg0] at hd)
    (fun g d ps rt' hd => hd.elim (fun hd => by simp [SigT, Pg0] at hd)
      (fun hp _ _ => callSpecT_noPrim hp.1 rfl _ _ _))
    (fun k _ m g us v w c x _ _ _ _ hP => by simp [IProg.arity?, Pg0] at hP)
    (fun g ar h => by simp [IProg.arity?, Pg0] at h)
    (fun g d hd => by simp [ObjSig, Pg0] at hd) (fun g d hd => by simp [ObjSig, Pg0] at hd)
    (fun g d hd => by simp [ObjSig, Pg0] at hd) f

/-! ## A `uset` link: `let _x.1 := (7 : UInt64); let _x.2 := ctor_0.0.0[U.mk]; uset _x.2[0] := _x.1; return _x.2`

A written declaration (a constructor with one `usize` field). -/

def u64T : Expr := .const ``UInt64 []
def ciU1 : CtorInfo := { name := `PureVeirTest.SimInit.U.mk, cidx := 0, size := 0, usize := 1, ssize := 0 }

def useBody : Code .impure :=
  .let (letT 1 u64T (.lit (.uint64 7))) <|
  .let (letT 2 objE (.ctor ciU1 #[])) <|
  .uset (fv 2) 0 (fv 1) <|
  .return (fv 2)

def useU : Decl .impure :=
  { name := `PureVeirTest.SimInit.useU, levelParams := [], type := objE, params := #[],
    value := .code useBody, inlineAttr? := none }

def ΓV : Ctx := fun x => if x == fv 1 then some (.u 64) else some .obj

theorem use_codeOK : CodeOK R0 Pg0 none (fun _ => none) .obj ΓV useBody := by
  refine .letLit _ _ (.uint64 7) 7 64 rfl rfl rfl rfl ?_
  refine .init _ _ (.return (fv 2)) ciU1 #[] rfl (by decide) (by decide) (by decide) (by decide) rfl
    rfl (fun a ha => by simp at ha) ?_ (.ret _ rfl)
  exact .uset [] 0 (fv 1) _ _ _ rfl (by decide) (by decide) (fun k' hk' => by simp at hk') (.nil _ _)

theorem use_noSelfTail : hasSelfTail useU.name useBody = false := by
  simp [hasSelfTail, useBody, letT]

theorem use_scoped (k : Nat) : CodeScopedC
    { vars := foldVars (useU.params.toList.zip (((List.range' k useU.params.size).map (nm "x")).zip
      (useU.params.toList.map fun _ => RTy.obj))) ∅ } useBody := by
  refine .let _ _ _ trivial fun r1 t1 e1 h1 _ => ?_
  refine .let _ _ _ ⟨rfl, fun a ha => by simp at ha⟩ fun r2 t2 e2 h2 _ => ?_
  refine .uset _ _ _ _ _ _ (by simp [h2, letT]) (by simp [h2, h1, letT, fv]) ?_
  exact .ret _ _ (by simp [h2, letT])

theorem use_eval : evalCode Pg0 6 [] useBody = .ok (.ctor ciU1 [] [(0, 7)]) := rfl

theorem use_srcok : SrcOK R0 Pg0 useU.name 6 (bindParams [] (declParams useU) []) useBody := by
  show SrcOK R0 Pg0 useU.name 6 [] useBody
  simp only [useBody, letT, SrcOK, LetFC, FvarOK]
  refine ⟨trivial, trivial, (fun _ hn => by cases hn), fun v1 h1 => ?_⟩
  have e1 : evalLet Pg0 5 [] (.lit (.uint64 7)) = .ok (.num 7) := rfl
  rw [e1] at h1; cases h1
  refine ⟨fun a ha => by simp at ha, NoKinds.plain _, (fun _ hn => by cases hn), fun v2 h2 => ?_⟩
  have e2 : evalLet Pg0 4 [(fv 1, IVal.num 7)] (.ctor ciU1 #[]) = .ok (.ctor ciU1 [] []) := rfl
  rw [e2] at h2; cases h2
  intro ρ' hρ'
  have e3 : setScalar [(fv 2, IVal.ctor ciU1 [] []), (fv 1, IVal.num 7)] (fv 2) (fv 1) 0 =
      .ok ((fv 2, .ctor ciU1 [] [(0, 7)]) :: [(fv 2, IVal.ctor ciU1 [] []), (fv 1, IVal.num 7)]) := rfl
  rw [e3] at hρ'; cases hρ'
  intro u hu
  have e4 : IEnv.find? ((fv 2, .ctor ciU1 [] [(0, 7)]) :: [(fv 2, IVal.ctor ciU1 [] []), (fv 1, IVal.num 7)])
      (fv 2) = some (.ctor ciU1 [] [(0, 7)]) := rfl
  rw [e4] at hu; cases hu; trivial

/-- Non-vacuity of a `uset` link: `compileDecl` succeeds on `useU`, and the compiled function on any
    memory with `HeapInv` fails or returns a pointer realising `U.mk` with `usize` field `7`. -/
theorem useU_sim : ∃ fn ms', PureVeir.Compiler.compileDecl Pg0 {} useU = .ok (fn, ms') ∧
    ∀ m : MemoryState, HeapInv m → ∀ f,
      OkOrFail (runFuncCFG Tm callA f fn #[] m) fun res => Extends m res.1 ∧ HeapInv res.1 ∧
        ∃ rv, res.2 = #[rv] ∧ Rv R0 res.1 .obj (.ctor ciU1 [] [(0, 7)]) rv := by
  obtain ⟨fn, ms', hc⟩ := compileDecl_okC (Pg := Pg0) (ms := {}) (d := useU) rfl use_codeOK
    (fun p hp => by simp [useU] at hp) use_noSelfTail (fun p hp => by simp [useU] at hp) rfl
    use_scoped
  refine ⟨fn, ms', hc, fun m hinv f => ?_⟩
  exact compileDecl_cfg_correct (T := Tm) (call := callA) (R := R0)
    (pa := default) rfl (fun a m => by simp [callA]) (sg := .signless) rfl rfl rfl rfl rfl use_codeOK
    (fun p hp => by simp [useU] at hp) use_noSelfTail (fun p hp => by simp [useU] at hp) rfl hc
    (vs := []) (args := []) (kf := 6) rfl rfl (fun j h1 => absurd h1 (by simp)) hinv
    use_eval use_srcok (fun g d hd => by simp [ObjSig, Pg0] at hd)
    (fun g d ps rt' hd => hd.elim (fun hd => by simp [SigT, Pg0] at hd)
      (fun hp _ _ => callSpecT_noPrim hp.1 rfl _ _ _))
    (fun k _ m g us v w c x _ _ _ _ hP => by simp [IProg.arity?, Pg0] at hP)
    (fun g ar h => by simp [IProg.arity?, Pg0] at h)
    (fun g d hd => by simp [ObjSig, Pg0] at hd) (fun g d hd => by simp [ObjSig, Pg0] at hd)
    (fun g d hd => by simp [ObjSig, Pg0] at hd) f

end PureVeirTest.SimInitCfgNonVacuity
