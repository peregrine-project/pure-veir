import PureVeirTest.SimCfgNonVacuity

/-!
# Non-vacuity of the simulation of join points (the control-flow simulation development)

A declaration written for this test (not from the corpus: the corpus declarations with join points
bind scalars, e.g. the `Bool` of `Nat.decLt`, outside the object fragment): `Cases.leftOr`
through a join point,

`jp j y := return y; cases x | Tree.node => let l := oproj[0] x; jmp j l | _ => jmp j x`.

`compileDecl_okC` gives success of the emitter (with `jp`/`jmp` in `CodeScopedC`), and
`compileDecl_cfg_correct` the relation of the multi-block run with the λpure result, with the
join-point block entered by `br`.
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof Veir Veir.Data

namespace PureVeirTest.SimJpNonVacuity

open PureVeirTest.SimNonVacuity PureVeirTest.SimCfgNonVacuity

def jpY : Param .impure := { fvarId := fv 6, binderName := `y, type := objE, borrow := false }

def jD : FunDecl .impure := .mk (fv 5) `_jp #[jpY] objE (.return (fv 6))

def jAlt : Code .impure :=
  .let (letX 2 (.oproj 0 (fv 1))) <| .jmp (fv 5) #[.fvar (fv 2)]

def jBody : Code .impure :=
  .jp jD <| .cases (.mk `PureVeirTest.Regress.cases.Cases.Tree objE (fv 1)
    #[.ctorAlt ciNode jAlt, .default (.jmp (fv 5) #[.fvar (fv 1)])])

def jpLeft : Decl .impure :=
  { name := `PureVeirTest.SimJp.jpLeft, levelParams := [], type := objE,
    params := #[loP], value := .code jBody, inlineAttr? := none }

/-- Every join point takes one object (`Δ`). -/
theorem jmp_ty (args : Array (Arg .impure)) (hargs : args.size = 1) :
    ∀ ps, (fun _ : FVarId => some [RTy.obj]) (fv 5) = some ps →
      ∀ p ∈ args.toList.zip ps, ArgTyΓ (fun _ => some .obj) p.1 p.2 := by
  intro ps hps p hp
  cases hps
  have h2 := (List.of_mem_zip hp).2
  simp at h2
  rw [h2]
  exact ⟨fun _ _ => rfl, fun _ => rfl⟩

theorem jp_codeOK : CodeOK R0 Pg0 none (fun _ => some [.obj]) .obj (fun _ => some .obj) jBody := by
  refine .jp _ _ [.obj] rfl rfl (fun j h1 h2 => by match j, h1 with | 0, _ => rfl)
    (.ret _ rfl) ?_
  refine .cases _ rfl (by simp [scalarTypeNames, Cases.typeName]) ?_ ?_
  · intro j k h
    match j with
    | 0 => simp [Cases.alts, ctorTag?, ciNode] at h; omega
    | 1 => simp [Cases.alts, ctorTag?] at h
    | j + 2 => simp [Cases.alts] at h
  · intro j h
    match j, h with
    | 0, _ => exact .let _ _ (.base _ (.oproj _ _)) (LetArgsOK.allObj _) rfl rfl (.jmp _ _ (jmp_ty _ rfl))
    | 1, _ => exact .jmp _ _ (jmp_ty _ rfl)
    | j + 2, h => exact absurd h (by simp [Cases.alts])

theorem jp_noSelfTail : hasSelfTail jpLeft.name jBody = false := by
  simp only [hasSelfTail, jBody]
  simp [jD, FunDecl.value, hasSelfTail, -Array.size_attach]
  try rw [Array.any_eq_false]
  intro i hi
  match i, hi with
  | 0, _ => simp [Cases.alts, Alt.getCode, jAlt, hasSelfTail, letX]
  | 1, _ => simp [Cases.alts, Alt.getCode, hasSelfTail]
  | i + 2, hi => exact absurd hi (by simp [Cases.alts])

theorem jp_scoped (k : Nat) : CodeScopedC
    { vars := foldVars (jpLeft.params.toList.zip (((List.range' k jpLeft.params.size).map (nm "x")).zip
      (jpLeft.params.toList.map fun _ => RTy.obj))) ∅ } jBody := by
  refine .jp _ _ _ (fun ps l e hps hv hj => ?_) (fun ps names e hps hlen hv hj => ?_)
  all_goals
    have h0 : jD.params.toList.mapM (fun p => rtyOf p.type) = .ok [.obj] := rfl
    rw [h0] at hps; cases hps
  · refine .cases _ _ (by rw [hv]; simp [jpLeft, foldVars, loP, Cases.discr]) fun j h => ?_
    match j, h with
    | 0, _ =>
      refine .let _ _ _ (by simp [LetScopedC, LetScoped, hv, jpLeft, foldVars, loP, letX])
        fun r1 _ e1 h1 hj1 => ?_
      refine .jmp _ _ _ ⟨l, [.obj], by rw [hj1, hj]; simp [jD, FunDecl.fvarId, FunDecl.params],
        by simp⟩ ?_
      intro a ha; simp at ha; subst ha; simp [ArgScoped, h1, letX, fv]
    | 1, _ =>
      refine .jmp _ _ _ ⟨l, [.obj], by rw [hj]; simp [jD, FunDecl.fvarId, FunDecl.params],
        by simp⟩ ?_
      intro a ha; simp at ha; subst ha; simp [ArgScoped, hv, jpLeft, foldVars, loP]
    | j + 2, h => exact absurd h (by simp [Cases.alts])
  · obtain ⟨nm1, rfl⟩ : ∃ a, names = [a] := by
      match names, hlen with
      | [a], _ => exact ⟨a, rfl⟩
    exact .ret _ _ (by rw [hv]; simp [foldVars, jD, FunDecl.params, jpY, fv])

theorem jp_eval_node (l v r : IVal) :
    evalCode Pg0 6 (bindParams [] (declParams jpLeft) [.ctor ciNode [l, v, r] []]) jBody = .ok l := by
  rfl

theorem jp_eval_leaf :
    evalCode Pg0 6 (bindParams [] (declParams jpLeft) [.ctor ciLeaf [] []]) jBody =
      .ok (.ctor ciLeaf [] []) := by
  rfl

theorem jp_srcok_node (l v r : IVal) (hl : IVal.FirstClass l) :
    SrcOK R0 Pg0 jpLeft.name 6 (bindParams [] (declParams jpLeft) [.ctor ciNode [l, v, r] []]) jBody := by
  show SrcOK R0 Pg0 jpLeft.name 6 [(fv 1, .ctor ciNode [l, v, r] [])] jBody
  unfold jBody
  simp only [SrcOK, Cases.discr, Cases.alts]
  have hf : IEnv.find? [(jD.fvarId, IVal.jp [(fv 1, IVal.ctor ciNode [l, v, r] [])] (jpParams jD) jD.value),
      (fv 1, IVal.ctor ciNode [l, v, r] [])] (fv 1) = some (.ctor ciNode [l, v, r] []) := rfl
  rw [hf]
  refine ⟨NoKinds.noBit, fun w hw => .inl ⟨_, _, _, (Option.some.inj hw).symm, NoKinds.plain _⟩, fun t code ht hc => ?_⟩
  simp only [Option.bind_some, tagOf, Option.some.injEq] at ht
  subst ht
  have ha : altForTag [Alt.ctorAlt ciNode jAlt, Alt.default (Code.jmp (fv 5) #[Arg.fvar (fv 1)])]
      ciNode.cidx = some jAlt := rfl
  rw [ha] at hc; cases hc
  unfold jAlt
  simp only [SrcOK, letX, LetFC, FvarOK]
  refine ⟨fc_of_find rfl trivial, NoKinds.varPlain _ _, (fun _ hn => by cases hn), fun w1 h1 => ?_⟩
  have e1 : evalLet Pg0 3 [(jD.fvarId, IVal.jp [(fv 1, IVal.ctor ciNode [l, v, r] [])] (jpParams jD) jD.value),
      (fv 1, IVal.ctor ciNode [l, v, r] [])] (.oproj 0 (fv 1)) = .ok l := rfl
  rw [e1] at h1; cases h1
  refine ⟨fun a ha => ?_, fun vs ρ' ps body hvs hj => ?_⟩
  · simp at ha; subst ha; exact fc_of_find rfl hl
  · have e2 : argVals [(fv 2, l), (jD.fvarId, IVal.jp [(fv 1, IVal.ctor ciNode [l, v, r] [])] (jpParams jD)
        jD.value), (fv 1, IVal.ctor ciNode [l, v, r] [])] #[.fvar (fv 2)] = .ok [l] := rfl
    rw [e2] at hvs; cases hvs
    have e3 : IEnv.find? [(fv 2, l), (jD.fvarId, IVal.jp [(fv 1, IVal.ctor ciNode [l, v, r] [])] (jpParams jD)
        jD.value), (fv 1, IVal.ctor ciNode [l, v, r] [])] (fv 5) =
        some (IVal.jp [(fv 1, IVal.ctor ciNode [l, v, r] [])] (jpParams jD) jD.value) := rfl
    rw [e3] at hj; cases hj
    show SrcOK R0 Pg0 jpLeft.name 2 [(fv 6, l), (fv 1, IVal.ctor ciNode [l, v, r] [])] (.return (fv 6))
    simp only [SrcOK]
    exact fc_of_find rfl hl

theorem jp_srcok_leaf :
    SrcOK R0 Pg0 jpLeft.name 6 (bindParams [] (declParams jpLeft) [.ctor ciLeaf [] []]) jBody := by
  show SrcOK R0 Pg0 jpLeft.name 6 [(fv 1, .ctor ciLeaf [] [])] jBody
  unfold jBody
  simp only [SrcOK, Cases.discr, Cases.alts]
  have hf : IEnv.find? [(jD.fvarId, IVal.jp [(fv 1, IVal.ctor ciLeaf [] [])] (jpParams jD) jD.value),
      (fv 1, IVal.ctor ciLeaf [] [])] (fv 1) = some (.ctor ciLeaf [] []) := rfl
  rw [hf]
  refine ⟨NoKinds.noBit, fun w hw => .inl ⟨_, _, _, (Option.some.inj hw).symm, NoKinds.plain _⟩, fun t code ht hc => ?_⟩
  simp only [Option.bind_some, tagOf, Option.some.injEq] at ht
  subst ht
  have ha : altForTag [Alt.ctorAlt ciNode jAlt, Alt.default (Code.jmp (fv 5) #[Arg.fvar (fv 1)])]
      ciLeaf.cidx = some (.jmp (fv 5) #[Arg.fvar (fv 1)]) := rfl
  rw [ha] at hc; cases hc
  simp only [SrcOK]
  refine ⟨fun a ha => ?_, fun vs ρ' ps body hvs hj => ?_⟩
  · simp at ha; subst ha; exact fc_of_find hf trivial
  · have e2 : argVals [(jD.fvarId, IVal.jp [(fv 1, IVal.ctor ciLeaf [] [])] (jpParams jD) jD.value),
        (fv 1, IVal.ctor ciLeaf [] [])] #[.fvar (fv 1)] = .ok [.ctor ciLeaf [] []] := rfl
    rw [e2] at hvs; cases hvs
    have e3 : IEnv.find? [(jD.fvarId, IVal.jp [(fv 1, IVal.ctor ciLeaf [] [])] (jpParams jD) jD.value),
        (fv 1, IVal.ctor ciLeaf [] [])] (fv 5) =
        some (IVal.jp [(fv 1, IVal.ctor ciLeaf [] [])] (jpParams jD) jD.value) := rfl
    rw [e3] at hj; cases hj
    show SrcOK R0 Pg0 jpLeft.name 3 [(fv 6, .ctor ciLeaf [] []), (fv 1, IVal.ctor ciLeaf [] [])] (.return (fv 6))
    simp only [SrcOK]
    exact fc_of_find rfl trivial

theorem jp_params : ∀ p ∈ jpLeft.params.toList, rtyOf p.type = .ok .obj :=
  fun p hp => by simp [jpLeft, loP] at hp; subst hp; rfl

/-- Non-vacuity: `compileDecl` succeeds on the join-point declaration, and the compiled
    function (several blocks: the entry, the `switch` dispatch, the alternatives ending in
    `br ^jp(..)`, the join-point block with one block argument) on a pointer realising
    `node l v r` fails or returns a value realising `l`. -/
theorem jpLeft_node_sim : ∃ fn ms', PureVeir.Compiler.compileDecl Pg0 {} jpLeft = .ok (fn, ms') ∧
    ∀ (m : MemoryState) (a0 : RuntimeValue) (l v r : IVal), HeapInv m →
      Rv R0 m .obj (.ctor ciNode [l, v, r] []) a0 → ∀ f,
      OkOrFail (runFuncCFG Tm callA f fn #[a0] m) fun res => Extends m res.1 ∧ HeapInv res.1 ∧
        ∃ rv, res.2 = #[rv] ∧ Rv R0 res.1 .obj l rv := by
  obtain ⟨fn, ms', hc⟩ := compileDecl_okC (Pg := Pg0) (ms := {}) (d := jpLeft) rfl jp_codeOK (fun _ _ => rfl)
    jp_noSelfTail jp_params rfl jp_scoped
  refine ⟨fn, ms', hc, fun m a0 l v r hinv hrel f => ?_⟩
  have hl : IVal.FirstClass l := rv_firstClass_field hrel l (by simp)
  exact compileDecl_cfg_correct (T := Tm) (call := callA) (R := R0) (pa := default) rfl
    (fun a m => by simp [callA]) (sg := .signless) rfl rfl rfl rfl rfl jp_codeOK (fun _ _ => rfl) jp_noSelfTail jp_params rfl hc
    (vs := [.ctor ciNode [l, v, r] []]) (args := [a0]) (kf := 6) rfl rfl
    (fun j h1 h2 => by match j, h1 with | 0, _ => exact hrel) hinv (jp_eval_node l v r)
    (jp_srcok_node l v r hl) (fun g d hd => by simp [ObjSig, Pg0] at hd)
    (fun g d ps rt' hd => hd.elim (fun hd => by simp [SigT, Pg0] at hd)
      (fun hp _ _ => callSpecT_noPrim hp.1 rfl _ _ _))
    (fun k _ m g us v w c x _ _ _ _ hP => by simp [IProg.arity?, Pg0] at hP)
    (fun g ar h => by simp [IProg.arity?, Pg0] at h)
    (fun g d hd => by simp [ObjSig, Pg0] at hd) (fun g d hd => by simp [ObjSig, Pg0] at hd)
    (fun g d hd => by simp [ObjSig, Pg0] at hd) f

/-- The default alternative jumps with the argument itself. -/
theorem jpLeft_leaf_sim : ∃ fn ms', PureVeir.Compiler.compileDecl Pg0 {} jpLeft = .ok (fn, ms') ∧
    ∀ (m : MemoryState) (a0 : RuntimeValue), HeapInv m →
      Rv R0 m .obj (.ctor ciLeaf [] []) a0 → ∀ f,
      OkOrFail (runFuncCFG Tm callA f fn #[a0] m) fun res => Extends m res.1 ∧ HeapInv res.1 ∧
        ∃ rv, res.2 = #[rv] ∧ Rv R0 res.1 .obj (.ctor ciLeaf [] []) rv := by
  obtain ⟨fn, ms', hc⟩ := compileDecl_okC (Pg := Pg0) (ms := {}) (d := jpLeft) rfl jp_codeOK (fun _ _ => rfl)
    jp_noSelfTail jp_params rfl jp_scoped
  refine ⟨fn, ms', hc, fun m a0 hinv hrel f => ?_⟩
  exact compileDecl_cfg_correct (T := Tm) (call := callA) (R := R0) (pa := default) rfl
    (fun a m => by simp [callA]) (sg := .signless) rfl rfl rfl rfl rfl jp_codeOK (fun _ _ => rfl) jp_noSelfTail jp_params rfl hc
    (vs := [.ctor ciLeaf [] []]) (args := [a0]) (kf := 6) rfl rfl
    (fun j h1 h2 => by match j, h1 with | 0, _ => exact hrel) hinv jp_eval_leaf
    jp_srcok_leaf (fun g d hd => by simp [ObjSig, Pg0] at hd)
    (fun g d ps rt' hd => hd.elim (fun hd => by simp [SigT, Pg0] at hd)
      (fun hp _ _ => callSpecT_noPrim hp.1 rfl _ _ _))
    (fun k _ m g us v w c x _ _ _ _ hP => by simp [IProg.arity?, Pg0] at hP)
    (fun g ar h => by simp [IProg.arity?, Pg0] at h)
    (fun g d hd => by simp [ObjSig, Pg0] at hd) (fun g d hd => by simp [ObjSig, Pg0] at hd)
    (fun g d hd => by simp [ObjSig, Pg0] at hd) f

end PureVeirTest.SimJpNonVacuity
