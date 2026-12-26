import PureVeirTest.SimLoopNonVacuity

/-!
# Non-vacuity of a self tail call with a scalar result (the control-flow simulation development)

A declaration written for this test: follow the left child of a `Tree` until a leaf and return
the `UInt8` `1`,

`leftU x : UInt8 := cases x | Tree.node => let l := oproj[0] x; let r : UInt8 := leftU l; return r
  | _ => let o : UInt8 := 1; return o`.

The self tail call binds a `UInt8` (`CodeOK.letSelf`); it is compiled to `br ^loop(l)`.
`compileDecl_okL` and `compileDecl_loop_correct` at `rt := .u 8`.
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof Veir Veir.Data

namespace PureVeirTest.SimLoopUNonVacuity

open PureVeirTest.SimNonVacuity PureVeirTest.SimCfgNonVacuity PureVeirTest.SimLoopNonVacuity

def luName : Name := `PureVeirTest.SimLoopU.leftU

def u8T : Expr := .const ``UInt8 []

def luR : LetDecl .impure :=
  { fvarId := fv 3, binderName := `r, type := u8T, value := .fap luName #[.fvar (fv 2)] }

def luOne : LetDecl .impure :=
  { fvarId := fv 4, binderName := `o, type := u8T, value := .lit (.uint8 1) }

def luAlt : Code .impure :=
  .let (letX 2 (.oproj 0 (fv 1))) <| .let luR <| .return (fv 3)

def luBody : Code .impure :=
  .cases (.mk `PureVeirTest.Regress.cases.Cases.Tree objE (fv 1)
    #[.ctorAlt ciNode luAlt, .default (.let luOne (.return (fv 4)))])

def leftU : Decl .impure :=
  { name := luName, levelParams := [], type := u8T, params := #[loP], value := .code luBody,
    inlineAttr? := none }

/-- The program of `leftU` alone. -/
def Pg2 : IProg := { decl? := fun n => if n = luName then some leftU else none, prim? := fun _ => none }

def R2 : RtCtx := ⟨fun _ _ => 0, fun f => sym (mangle (nameStr f) ++ "._clo"),
  fun f => if f = luName then 1 else 0, NatRep.none, ObjKinds.none, false⟩

instance : NoKinds R2 := ⟨rfl, rfl⟩

/-- `r` and `o` are `UInt8`, the other variables objects. -/
def ΓL : Ctx := fun x => if x == fv 3 || x == fv 4 then some (.u 8) else some .obj

theorem lu_codeOK : CodeOK R2 Pg2 (some (leftU.name, leftU.params.toList.map fun _ => RTy.obj)) (fun _ => none) (.u 8) ΓL luBody := by
  refine .cases _ rfl (by simp [scalarTypeNames, Cases.typeName]) ?_ ?_
  · intro j k h
    match j with
    | 0 => simp [luBody, Cases.alts, ctorTag?, ciNode] at h; omega
    | 1 => simp [luBody, Cases.alts, ctorTag?] at h
    | j + 2 => simp [luBody, Cases.alts] at h
  · intro j h
    match j, h with
    | 0, _ =>
      exact .let _ _ (.base _ (.oproj _ _)) trivial rfl rfl
        (.letSelf luR luName [.obj] _ rfl rfl rfl (fun p hp => by
          simp at hp; subst hp
          exact ⟨fun x hx => by cases hx; rfl, fun h => absurd rfl (h _)⟩))
    | 1, _ => exact .letLit _ _ (.uint8 1) 1 8 rfl rfl rfl rfl (.ret _ rfl)
    | j + 2, h => exact absurd h (by simp [Cases.alts])

theorem lu_selfTail : hasSelfTail leftU.name luBody = true := by
  simp [hasSelfTail, luBody, Cases.alts, luAlt, letX, leftU, Alt.getCode]
  rw [hasSelfTail.eq_def]
  first | rfl | decide | simp [fv, luName, luR]

theorem lu_params : ∀ p ∈ leftU.params.toList, rtyOf p.type = .ok .obj :=
  fun p hp => by simp [leftU, loP] at hp; subst hp; rfl

theorem lu_scoped (k : Nat) : CodeScopedC
    { vars := foldVars (leftU.params.toList.zip (((List.range' k leftU.params.size).map (nm "l")).zip
      (leftU.params.toList.map fun _ => RTy.obj))) ∅ } luBody := by
  refine .cases _ _ (by simp [leftU, luBody, foldVars, loP, Cases.discr]) fun j h => ?_
  match j, h with
  | 0, _ =>
    refine .let _ _ _ (by simp [LetScopedC, LetScoped, leftU, foldVars, loP, letX]) fun r1 _ e1 h1 _ => ?_
    refine .let _ _ _ (by simp [LetScopedC, LetScoped, ArgScoped, luR, letX, h1, fv]) fun r2 _ e2 h2 _ => ?_
    exact .ret _ _ (by simp [h2, luR, fv])
  | 1, _ =>
    refine .let _ _ _ (by simp [LetScopedC, LetScoped, luOne]) fun r1 _ e1 h1 _ => ?_
    exact .ret _ _ (by simp [h1, luOne, fv])
  | j + 2, h => exact absurd h (by simp [Cases.alts])

theorem lu_call (k : Nat) (v : IVal) :
    callDecl Pg2 (k + 1) luName [v] = evalCode Pg2 k [(fv 1, v)] luBody := rfl

/-- `leftU` returns `1`. -/
theorem lu_ret : ∀ (k : Nat) (v w : IVal), Spine v → callDecl Pg2 k luName [v] = .ok w → w = .num 1
  | 0, _, _, _, h => by simp [callDecl] at h
  | k + 1, v, w, hv, h => by
    rw [lu_call] at h
    cases hv with
    | leaf =>
      match k, h with
      | 0, h => cases h
      | 1, h => cases h
      | 2, h => cases h
      | k + 3, h =>
        have e : evalCode Pg2 (k + 3) [(fv 1, lf)] luBody = .ok (.num 1) := rfl
        rw [e] at h; cases h; rfl
    | node l a b hl =>
      match k, h with
      | 0, h => cases h
      | 1, h => cases h
      | 2, h => cases h
      | 3, h => cases h
      | k + 4, h =>
        have e : evalCode Pg2 (k + 4) [(fv 1, .ctor ciNode [l, a, b] [])] luBody =
            (callDecl Pg2 k luName [l] >>= fun w3 => evalCode Pg2 (k + 1)
              [(fv 3, w3), (fv 2, l), (fv 1, .ctor ciNode [l, a, b] [])] (.return (fv 3))) := rfl
        rw [e] at h
        cases hc : callDecl Pg2 k luName [l] with
        | ok w3 =>
          rw [hc] at h
          have := lu_ret k l w3 hl hc
          subst this
          have e2 : evalCode Pg2 (k + 1) [(fv 3, .num 1), (fv 2, l), (fv 1, .ctor ciNode [l, a, b] [])]
              (.return (fv 3)) = .ok (.num 1) := rfl
          simp only [PureVeir.Res.bind_ok, e2] at h
          cases h; rfl
        | stuck => rw [hc] at h; cases h
        | timeout => rw [hc] at h; cases h

theorem lu_srcok : ∀ (n : Nat) (v : IVal), Spine v → SrcOK R2 Pg2 luName n [(fv 1, v)] luBody
  | 0, _, _ => trivial
  | n + 1, v, hv => by
    unfold luBody
    simp only [SrcOK, Cases.discr, Cases.alts]
    cases hv with
    | leaf =>
      have hf : IEnv.find? [(fv 1, lf)] (fv 1) = some lf := rfl
      rw [hf]
      refine ⟨NoKinds.noBit, fun w hw => .inl ⟨_, _, _, (Option.some.inj hw).symm, NoKinds.plain _⟩, fun t code ht hc => ?_⟩
      simp only [Option.bind_some, lf, tagOf, Option.some.injEq] at ht
      subst ht
      have ha : altForTag [Alt.ctorAlt ciNode luAlt, Alt.default (Code.let luOne (.return (fv 4)))]
          ciLeaf.cidx = some (.let luOne (.return (fv 4))) := rfl
      rw [ha] at hc; cases hc
      cases n with
      | zero => trivial
      | succ n =>
        simp only [SrcOK, luOne, LetFC, FvarOK]
        refine ⟨trivial, trivial, ⟨?_, ?_⟩⟩
        · intro _ hn; exact absurd hn (by simp)
        intro u hu
        cases n with
        | zero => trivial
        | succ n =>
          simp only [SrcOK]
          intro u' hu'
          have e : IEnv.find? [(fv 4, u), (fv 1, lf)] (fv 4) = some u := rfl
          rw [e] at hu'; cases hu'
          have : u = .num 1 := by
            have e1 : evalLet Pg2 (n + 1) [(fv 1, lf)] (.lit (.uint8 1)) = .ok (.num 1) := rfl
            rw [e1] at hu; cases hu; rfl
          subst this; trivial
    | node l a b hl =>
      have hf : IEnv.find? [(fv 1, IVal.ctor ciNode [l, a, b] [])] (fv 1) =
          some (.ctor ciNode [l, a, b] []) := rfl
      rw [hf]
      refine ⟨NoKinds.noBit, fun w hw => .inl ⟨_, _, _, (Option.some.inj hw).symm, NoKinds.plain _⟩, fun t code ht hc => ?_⟩
      simp only [Option.bind_some, tagOf, Option.some.injEq] at ht
      subst ht
      have ha : altForTag [Alt.ctorAlt ciNode luAlt, Alt.default (Code.let luOne (.return (fv 4)))]
          ciNode.cidx = some luAlt := rfl
      rw [ha] at hc; cases hc
      unfold luAlt
      cases n with
      | zero => trivial
      | succ n =>
      simp only [SrcOK, letX, LetFC, FvarOK]
      refine ⟨fc_of_find rfl trivial, NoKinds.varPlain _ _, (fun _ hn => by cases hn), fun w1 h1 => ?_⟩
      have hw1 : w1 = l := by
        cases n with
        | zero => cases h1
        | succ n =>
          have e : evalLet Pg2 (n + 1) [(fv 1, IVal.ctor ciNode [l, a, b] [])] (.oproj 0 (fv 1)) =
              .ok l := rfl
          rw [e] at h1; cases h1; rfl
      subst hw1
      cases n with
      | zero => trivial
      | succ n =>
      simp only [SrcOK, luR]
      refine ⟨fun x hx => ?_, trivial, fun args hargs _ vs hvs dd body hd hb => ?_, fun w3 h3 => ?_⟩
      · simp at hx; subst hx; exact fc_of_find rfl (spine_fc hl)
      · cases hargs
        have e : argVals [(fv 2, w1), (fv 1, IVal.ctor ciNode [w1, a, b] [])] #[.fvar (fv 2)] =
            .ok [w1] := rfl
        rw [e] at hvs; cases hvs
        simp only [Pg2, if_pos] at hd; cases hd
        cases hb
        exact lu_srcok n w1 hl
      · have hw3 : w3 = .num 1 := by
          cases n with
          | zero => cases h3
          | succ n =>
            exact lu_ret n w1 w3 hl (by
              have e : evalLet Pg2 (n + 1) [(fv 2, w1), (fv 1, IVal.ctor ciNode [w1, a, b] [])]
                  (.fap luName #[.fvar (fv 2)]) = callDecl Pg2 n luName [w1] := rfl
              rw [← e]; exact h3)
        subst hw3
        cases n with
        | zero => trivial
        | succ n =>
          simp only [SrcOK]
          intro u hu
          have e : IEnv.find? [(fv 3, IVal.num 1), (fv 2, w1), (fv 1, IVal.ctor ciNode [w1, a, b] [])]
              (fv 3) = some (.num 1) := rfl
          rw [e] at hu; cases hu; trivial
termination_by n => n

/-- The hypothesis on the source run is satisfiable: two iterations. -/
example : callDecl Pg2 20 luName [.ctor ciNode [.ctor ciNode [lf, lf, lf] [], lf, lf] []] = .ok (.num 1) :=
  rfl

theorem lu_rar : ∀ g ar, Pg2.arity? g = some ar → R2.arity g = ar := by
  intro g ar h
  by_cases hg : g = luName
  · subst hg; simp [IProg.arity?, Pg2, leftU] at h; simp [R2, ← h]
  · simp [IProg.arity?, Pg2, hg] at h

theorem lu_noObjSig {g : Name} {d : Decl .impure} (h : ObjSig Pg2 g d) : False := by
  obtain ⟨hd, -, -, hr⟩ := h
  simp only [Pg2] at hd
  split at hd
  · cases hd; cases hr
  · cases hd

theorem lu_sigT_inv {g : Name} {d : Decl .impure} {ps : List RTy} {rt : RTy}
    (h : SigT Pg2 g d ps rt) : g = luName ∧ d = leftU ∧ ps = [.obj] := by
  obtain ⟨hd, -, hps, -⟩ := h
  simp only [Pg2] at hd
  split at hd
  · cases hd
    rename_i hg
    refine ⟨hg, rfl, ?_⟩
    simp only [leftU, loP] at hps; cases hps; rfl
  · cases hd

/-- Non-vacuity of a self tail call with a scalar result: `compileDecl` succeeds on `leftU`
    (loop mode), and for every tree whose left spine ends in a leaf and every fuel at which the
    λpure call returns, the compiled function fails or returns an `i8` value realising `1`. -/
theorem leftU_sim : ∃ fn ms', PureVeir.Compiler.compileDecl Pg2 {} leftU = .ok (fn, ms') ∧
    ∀ (m : MemoryState) (a0 : RuntimeValue) (v w : IVal) (kf : Nat), HeapInv m → Spine v →
      Rv R2 m .obj v a0 → GlobalsOK m → callDecl Pg2 kf luName [v] = .ok w → ∀ f,
      w = .num 1 ∧ OkOrFail (runFuncCFG Tm callA f fn #[a0] m) fun res => Extends m res.1 ∧
        HeapInv res.1 ∧ ∃ rv, res.2 = #[rv] ∧ Rv R2 res.1 (.u 8) w rv := by
  obtain ⟨fn, ms', hc⟩ := compileDecl_okL (Pg := Pg2) (ms := {}) (d := leftU) rfl lu_codeOK
    (fun p hp => by simp [leftU, loP] at hp; subst hp; rfl) lu_selfTail lu_params rfl lu_scoped
  refine ⟨fn, ms', hc, fun m a0 v w kf hinv hsp hrel hpm hsrc f => ⟨lu_ret kf v w hsp hsrc, ?_⟩⟩
  exact compileDecl_loop_correct (T := Tm) (call := callA) (R := R2) (pa := default) rfl
    (fun a m => by simp [callA]) (sg := .signless) rfl rfl rfl rfl rfl lu_codeOK
    (fun p hp => by simp [leftU, loP] at hp; subst hp; rfl) lu_selfTail
    (show Pg2.decl? luName = some leftU by simp [Pg2])
    lu_params rfl hc (vs := [v]) (args := [a0]) (kf := kf) rfl rfl
    (fun j h1 h2 => by match j, h1 with | 0, _ => exact hrel) hinv hsrc (lu_srcok kf v hsp)
    (fun g d hd => (lu_noObjSig hd).elim)
    (fun g d ps rt' hd k _ => by
      rcases hd with hd | hp
      · obtain ⟨rfl, rfl, rfl⟩ := lu_sigT_inv hd
        exact PureVeirTest.SimLoopNonVacuity.callSpecT_callA_obj1
      · exact callSpecT_noPrim hp.1 rfl _ _ _)
    (fun k _ m g us v w c x _ _ _ _ _ _ => Or.inl ⟨none, by unfold callA; split <;> rfl⟩)
    lu_rar (fun g d hd => (lu_noObjSig hd).elim) (fun g d hd => (lu_noObjSig hd).elim)
    (papMem_of_globalsOK hpm) f

end PureVeirTest.SimLoopUNonVacuity
