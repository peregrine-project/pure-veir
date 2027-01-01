import PureVeir.Proof.GenOkCfg
import PureVeir.Proof.SimLinkCFG
import PureVeirTest.SimCasesNonVacuity
import PureVeirTest.VeirFeatures

/-!
# Non-vacuity of the simulation of the control-flow simulation development

Two declarations of the corpus, as `toImpure` produces them (`#lambda_pure`):

* `PureVeirTest.Regress.cases.Cases.leftOr` (a `cases` with a constructor alternative and a
  default):
  `cases x.1 | Tree.node => let l.2 := oproj[0] x.1; let v.3 := oproj[1] x.1;
   let r.4 := oproj[2] x.1; return l.2 | _ => return x.1`;
* `PureVeirTest.VeirFeat.app1` (a closure application): `let _x.1 := f x; return _x.1`.

They are transcribed as Lean terms; `transcriptionCheck` compiles each transcription and the
replayed corpus declaration and compares the printed modules. `compileDecl_cfg_correct` is
applied with every hypothesis on the code discharged (`CodeOK`, no self tail call, object
signature, the emitter succeeds by `compileDecl_okC`); the source facts (`evalCode`, `SrcOK`) are
proved for every argument of the stated form.
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof Veir Veir.Data

namespace PureVeirTest.SimCfgNonVacuity

open PureVeirTest.SimNonVacuity

/-! ## `Cases.leftOr` -/

def ciNode : CtorInfo :=
  { name := `PureVeirTest.Regress.cases.Cases.Tree.node, cidx := 1, size := 3, usize := 0, ssize := 0 }

def loP : Param .impure := { fvarId := fv 1, binderName := `x, type := objE, borrow := false }

def loAlt : Code .impure :=
  .let (letX 2 (.oproj 0 (fv 1))) <|
  .let (letX 3 (.oproj 1 (fv 1))) <|
  .let (letX 4 (.oproj 2 (fv 1))) <|
  .return (fv 2)

def loBody : Code .impure :=
  .cases (.mk `PureVeirTest.Regress.cases.Cases.Tree objE (fv 1)
    #[.ctorAlt ciNode loAlt, .default (.return (fv 1))])

def leftOr : Decl .impure :=
  { name := `PureVeirTest.Regress.cases.Cases.leftOr, levelParams := [], type := objE,
    params := #[loP], value := .code loBody, inlineAttr? := none }

/-- info: "PureVeirTest.Regress.cases.Cases.leftOr: same module (4997 characters)" -/
#guard_msgs in
#eval transcriptionCheck `PureVeirTest.Regress.cases.Cases.leftOr_t leftOr

def ciLeaf : CtorInfo :=
  { name := `PureVeirTest.Regress.cases.Cases.Tree.leaf, cidx := 0, size := 0, usize := 0, ssize := 0 }

theorem lo_codeOK : CodeOK R0 Pg0 none (fun _ => none) .obj (fun _ => some .obj) loBody := by
  refine .cases _ rfl (by simp [scalarTypeNames, Cases.typeName]) ?_ ?_
  · intro j k h
    match j with
    | 0 => simp [loBody, Cases.alts, ctorTag?, ciNode] at h; omega
    | 1 => simp [loBody, Cases.alts, ctorTag?] at h
    | j + 2 => simp [loBody, Cases.alts] at h
  · intro j h
    match j, h with
    | 0, _ =>
      exact .let _ _ (.base _ (.oproj _ _)) (LetArgsOK.allObj _) rfl rfl (.let _ _ (.base _ (.oproj _ _)) (LetArgsOK.allObj _) rfl rfl
        (.let _ _ (.base _ (.oproj _ _)) (LetArgsOK.allObj _) rfl rfl (.ret _ rfl)))
    | 1, _ => exact .ret _ rfl
    | j + 2, h => exact absurd h (by simp [Cases.alts])

theorem lo_noSelfTail : hasSelfTail leftOr.name loBody = false := by
  simp only [hasSelfTail, loBody]
  rw [Array.any_eq_false]
  intro i hi
  match i, hi with
  | 0, _ => simp [Cases.alts, Alt.getCode, loAlt, hasSelfTail, letX]
  | 1, _ => simp [Cases.alts, Alt.getCode, hasSelfTail]
  | i + 2, hi => exact absurd hi (by simp [Cases.alts])

theorem lo_scoped (k : Nat) : CodeScopedC
    { vars := foldVars (leftOr.params.toList.zip (((List.range' k leftOr.params.size).map (nm "x")).zip
      (leftOr.params.toList.map fun _ => RTy.obj))) ∅ } loBody := by
  refine .cases _ _ (by simp [leftOr, loBody, foldVars, loP, Cases.discr]) fun j h => ?_
  match j, h with
  | 0, _ =>
    refine .let _ _ _ (by simp [LetScopedC, LetScoped, leftOr, foldVars, loP, letX]) fun r1 _ e1 h1 _ => ?_
    refine .let _ _ _ (by simp [LetScopedC, LetScoped, leftOr, foldVars, loP, letX, h1, fv]) fun r2 _ e2 h2 _ => ?_
    refine .let _ _ _ (by simp [LetScopedC, LetScoped, leftOr, foldVars, loP, letX, h1, h2, fv]) fun r3 _ e3 h3 _ => ?_
    exact .ret _ _ (by simp [h3, h2, h1, letX, fv])
  | 1, _ => exact .ret _ _ (by simp [leftOr, foldVars, loP])
  | j + 2, h => exact absurd h (by simp [Cases.alts])

theorem lo_eval_node (l v r : IVal) :
    evalCode Pg0 5 (bindParams [] (declParams leftOr) [.ctor ciNode [l, v, r] []]) loBody = .ok l := by
  rfl

theorem lo_eval_leaf :
    evalCode Pg0 5 (bindParams [] (declParams leftOr) [.ctor ciLeaf [] []]) loBody =
      .ok (.ctor ciLeaf [] []) := by
  rfl

theorem fc_of_find {ρ : IEnv} {x : FVarId} {v0 : IVal} (h : IEnv.find? ρ x = some v0)
    (hv : IVal.FirstClass v0) : ∀ u, IEnv.find? ρ x = some u → IVal.FirstClass u :=
  fun u hu => by rw [h] at hu; cases hu; exact hv

theorem prop_of_find {P : IVal → Prop} {ρ : IEnv} {x : FVarId} {v0 : IVal}
    (h : IEnv.find? ρ x = some v0) (hv : P v0) : ∀ u, IEnv.find? ρ x = some u → P u :=
  fun u hu => by rw [h] at hu; cases hu; exact hv

theorem lo_srcok_node (l v r : IVal) (hl : IVal.FirstClass l) :
    SrcOK R0 Pg0 leftOr.name 5 (bindParams [] (declParams leftOr) [.ctor ciNode [l, v, r] []]) loBody := by
  show SrcOK R0 Pg0 leftOr.name 5 [(fv 1, .ctor ciNode [l, v, r] [])] loBody
  unfold loBody
  simp only [SrcOK, Cases.discr, Cases.alts]
  have hf : IEnv.find? [(fv 1, IVal.ctor ciNode [l, v, r] [])] (fv 1) =
      some (.ctor ciNode [l, v, r] []) := rfl
  rw [hf]
  refine ⟨NoKinds.noBit, fun w hw => .inl ⟨_, _, _, (Option.some.inj hw).symm, NoKinds.plain _⟩, fun t code ht hc => ?_⟩
  simp only [Option.bind_some, tagOf, Option.some.injEq] at ht
  subst ht
  have ha : altForTag [Alt.ctorAlt ciNode loAlt, Alt.default (Code.return (fv 1))] ciNode.cidx =
      some loAlt := rfl
  rw [ha] at hc; cases hc
  unfold loAlt
  simp only [SrcOK, letX, LetFC, FvarOK]
  refine ⟨fc_of_find rfl trivial, NoKinds.varPlain _ _, (fun _ hn => by cases hn), fun w1 h1 =>
    ⟨fc_of_find rfl trivial, NoKinds.varPlain _ _, (fun _ hn => by cases hn), fun w2 h2 =>
      ⟨fc_of_find rfl trivial, NoKinds.varPlain _ _, (fun _ hn => by cases hn),
        fun w3 h3 => fun u hu => ?_⟩⟩⟩
  have e1 : evalLet Pg0 3 [(fv 1, IVal.ctor ciNode [l, v, r] [])] (.oproj 0 (fv 1)) = .ok l := rfl
  rw [e1] at h1; cases h1
  have e : IEnv.find? [(fv 4, w3), (fv 3, w2), (fv 2, l), (fv 1, IVal.ctor ciNode [l, v, r] [])] (fv 2) =
      some l := rfl
  rw [e] at hu; cases hu; exact hl

theorem lo_srcok_leaf :
    SrcOK R0 Pg0 leftOr.name 5 (bindParams [] (declParams leftOr) [.ctor ciLeaf [] []]) loBody := by
  show SrcOK R0 Pg0 leftOr.name 5 [(fv 1, .ctor ciLeaf [] [])] loBody
  unfold loBody
  simp only [SrcOK, Cases.discr, Cases.alts]
  have hf : IEnv.find? [(fv 1, IVal.ctor ciLeaf [] [])] (fv 1) = some (.ctor ciLeaf [] []) := rfl
  rw [hf]
  refine ⟨NoKinds.noBit, fun w hw => .inl ⟨_, _, _, (Option.some.inj hw).symm, NoKinds.plain _⟩, fun t code ht hc => ?_⟩
  simp only [Option.bind_some, tagOf, Option.some.injEq] at ht
  subst ht
  have ha : altForTag [Alt.ctorAlt ciNode loAlt, Alt.default (Code.return (fv 1))] ciLeaf.cidx =
      some (.return (fv 1)) := rfl
  rw [ha] at hc; cases hc
  simp only [SrcOK]
  intro u hu; rw [hf] at hu; cases hu; trivial

theorem rv_firstClass_field {R : RtCtx} [NoKinds R] {m : MemoryState} {i : CtorInfo} {os : List IVal}
    {a : RuntimeValue} (h : Rv R m .obj (.ctor i os []) a) : ∀ o ∈ os, IVal.FirstClass o := by
  intro o ho
  match o with
  | .jp .. =>
    exfalso
    obtain ⟨P, rfl⟩ := rv_obj_addr h
    change RObj R m (.ctor i os []) P.address.toNat at h
    rw [RObj_ctorN] at h
    rcases h with ⟨-, -, -, rfl, -⟩ | ⟨-, -, -, hf, -⟩
    · cases ho
    · rw [RFields_iff] at hf
      obtain ⟨j, hj, hjo⟩ := List.getElem_of_mem ho
      obtain ⟨q, -, hq⟩ := hf j hj
      rw [hjo] at hq; simp [RObj] at hq
  | .erased | .num _ | .str _ | .ctor .. | .pap .. => trivial

/-- Non-vacuity, `Cases.leftOr` on a `Tree.node`: `compileDecl` succeeds, and the
    compiled function (several blocks, `runFuncCFG`) on a pointer realising `node l v r` fails
    or returns a value realising `l`. -/
theorem leftOr_node_sim : ∃ fn ms', PureVeir.Compiler.compileDecl Pg0 {} leftOr = .ok (fn, ms') ∧
    ∀ (m : MemoryState) (a0 : RuntimeValue) (l v r : IVal), HeapInv m →
      Rv R0 m .obj (.ctor ciNode [l, v, r] []) a0 → ∀ f,
      OkOrFail (runFuncCFG Tm callA f fn #[a0] m) fun res => Extends m res.1 ∧ HeapInv res.1 ∧
        ∃ rv, res.2 = #[rv] ∧ Rv R0 res.1 .obj l rv := by
  obtain ⟨fn, ms', hc⟩ := compileDecl_okC (Pg := Pg0) (ms := {}) (d := leftOr) rfl lo_codeOK (fun _ _ => rfl)
    lo_noSelfTail (fun p hp => by simp [leftOr, loP] at hp; subst hp; rfl) rfl lo_scoped
  refine ⟨fn, ms', hc, fun m a0 l v r hinv hrel f => ?_⟩
  have hl : IVal.FirstClass l := rv_firstClass_field hrel l (by simp)
  exact compileDecl_cfg_correct (T := Tm) (call := callA) (R := R0) (pa := default) rfl
    (fun a m => by simp [callA]) (sg := .signless) rfl rfl rfl rfl rfl lo_codeOK (fun _ _ => rfl) lo_noSelfTail
    (fun p hp => by simp [leftOr, loP] at hp; subst hp; rfl) rfl hc
    (vs := [.ctor ciNode [l, v, r] []]) (args := [a0]) (kf := 5) rfl rfl
    (fun j h1 h2 => by match j, h1 with | 0, _ => exact hrel) hinv (lo_eval_node l v r)
    (lo_srcok_node l v r hl) (fun g d hd => by simp [ObjSig, Pg0] at hd)
    (fun g d ps rt' hd => hd.elim (fun hd => by simp [SigT, Pg0] at hd)
      (fun hp _ _ => callSpecT_noPrim hp.1 rfl _ _ _))
    (fun k _ m g us v w c x _ _ _ _ hP => by simp [IProg.arity?, Pg0] at hP)
    (fun g ar h => by simp [IProg.arity?, Pg0] at h)
    (fun g d hd => by simp [ObjSig, Pg0] at hd) (fun g d hd => by simp [ObjSig, Pg0] at hd)
    (fun g d hd => by simp [ObjSig, Pg0] at hd) f

/-- The default alternative: `Cases.leftOr` on `Tree.leaf` (`lean_box 0`) returns its argument. -/
theorem leftOr_leaf_sim : ∃ fn ms', PureVeir.Compiler.compileDecl Pg0 {} leftOr = .ok (fn, ms') ∧
    ∀ (m : MemoryState) (a0 : RuntimeValue), HeapInv m →
      Rv R0 m .obj (.ctor ciLeaf [] []) a0 → ∀ f,
      OkOrFail (runFuncCFG Tm callA f fn #[a0] m) fun res => Extends m res.1 ∧ HeapInv res.1 ∧
        ∃ rv, res.2 = #[rv] ∧ Rv R0 res.1 .obj (.ctor ciLeaf [] []) rv := by
  obtain ⟨fn, ms', hc⟩ := compileDecl_okC (Pg := Pg0) (ms := {}) (d := leftOr) rfl lo_codeOK (fun _ _ => rfl)
    lo_noSelfTail (fun p hp => by simp [leftOr, loP] at hp; subst hp; rfl) rfl lo_scoped
  refine ⟨fn, ms', hc, fun m a0 hinv hrel f => ?_⟩
  exact compileDecl_cfg_correct (T := Tm) (call := callA) (R := R0) (pa := default) rfl
    (fun a m => by simp [callA]) (sg := .signless) rfl rfl rfl rfl rfl lo_codeOK (fun _ _ => rfl) lo_noSelfTail
    (fun p hp => by simp [leftOr, loP] at hp; subst hp; rfl) rfl hc
    (vs := [.ctor ciLeaf [] []]) (args := [a0]) (kf := 5) rfl rfl
    (fun j h1 h2 => by match j, h1 with | 0, _ => exact hrel) hinv lo_eval_leaf
    lo_srcok_leaf (fun g d hd => by simp [ObjSig, Pg0] at hd)
    (fun g d ps rt' hd => hd.elim (fun hd => by simp [SigT, Pg0] at hd)
      (fun hp _ _ => callSpecT_noPrim hp.1 rfl _ _ _))
    (fun k _ m g us v w c x _ _ _ _ hP => by simp [IProg.arity?, Pg0] at hP)
    (fun g ar h => by simp [IProg.arity?, Pg0] at h)
    (fun g d hd => by simp [ObjSig, Pg0] at hd) (fun g d hd => by simp [ObjSig, Pg0] at hd)
    (fun g d hd => by simp [ObjSig, Pg0] at hd) f

/-! ## `VeirFeat.app1` -/

def apF : Param .impure := { fvarId := fv 10, binderName := `f, type := objE, borrow := false }
def apX : Param .impure := { fvarId := fv 11, binderName := `x, type := tobj, borrow := false }

def apBody : Code .impure := .let (letX 1 (.fvar (fv 10) #[.fvar (fv 11)])) (.return (fv 1))

def app1 : Decl .impure :=
  { name := `PureVeirTest.VeirFeat.app1, levelParams := [], type := tobj,
    params := #[apF, apX], value := .code apBody, inlineAttr? := none }

/-- info: "PureVeirTest.VeirFeat.app1: same module (3512 characters)" -/
#guard_msgs in
#eval transcriptionCheck `PureVeirTest.VeirFeat.f_partial app1

theorem ap_codeOK (Pg : IProg) {R : RtCtx} : CodeOK R Pg none (fun _ => none) .obj (fun _ => some .obj) apBody := .let _ _ (.fvar _ _) (LetArgsOK.allObj _) rfl rfl (.ret _ rfl)

theorem ap_noSelfTail : hasSelfTail app1.name apBody = false := by
  simp [hasSelfTail, apBody, letX]

theorem ap_params : ∀ p ∈ app1.params.toList, rtyOf p.type = .ok .obj := by
  intro p hp
  simp [app1, apF, apX] at hp
  rcases hp with rfl | rfl <;> rfl

theorem ap_scoped (k : Nat) : CodeScopedC
    { vars := foldVars (app1.params.toList.zip (((List.range' k app1.params.size).map (nm "x")).zip
      (app1.params.toList.map fun _ => RTy.obj))) ∅ } apBody := by
  refine .let _ _ _ ⟨by simp [app1, apF, apX, foldVars, fv, List.range'_succ], fun a ha => ?_⟩
    fun r _ e h _ => ?_
  · simp [letX] at ha; subst ha
    simp [ArgScoped, app1, apF, apX, foldVars, fv, List.range'_succ]
  · exact .ret _ _ (by simp [h, letX])

theorem ap_eval {Pg : IProg} {g : Name} {us : List IVal} {v w : IVal} {k : Nat}
    (h : applyVal Pg k (.pap g us) [v] = .ok w) :
    evalCode Pg (k + 2) (bindParams [] (declParams app1) [.pap g us, v]) apBody = .ok w := by
  show evalCode Pg (k + 2) [(fv 11, v), (fv 10, .pap g us)] apBody = .ok w
  have e : evalLet Pg (k + 1) [(fv 11, v), (fv 10, .pap g us)] (.fvar (fv 10) #[.fvar (fv 11)]) =
      .ok w := by
    simp only [evalLet]
    exact h
  simp only [apBody, letX, evalCode]
  rw [e]
  rfl

theorem ap_srcok {R : RtCtx} {Pg : IProg} {g : Name} {us : List IVal} {v w : IVal} {k ar : Nat}
    (hv : IVal.FirstClass v) (hw : IVal.FirstClass w) (hP : Pg.arity? g = some ar)
    (hlt : us.length < ar) (h : applyVal Pg k (.pap g us) [v] = .ok w) :
    SrcOK R Pg app1.name (k + 2) (bindParams [] (declParams app1) [.pap g us, v]) apBody := by
  show SrcOK R Pg app1.name (k + 2) [(fv 11, v), (fv 10, .pap g us)] apBody
  simp only [apBody, letX, SrcOK, LetFC, FvarOK]
  refine ⟨⟨fc_of_find rfl trivial, fun a ha => ?_⟩, fun u vs hu hvs => prop_of_find (P := fun u => ∀ vs,
    argVals [(fv 11, v), (fv 10, .pap g us)] #[.fvar (fv 11)] = .ok vs → ChainOK Pg u vs) rfl
    (fun vs hvs => by
      have e : argVals [(fv 11, v), (fv 10, .pap g us)] #[.fvar (fv 11)] = .ok [v] := rfl
      rw [e] at hvs; cases hvs
      exact ⟨fun _ _ _ => ⟨g, us, ar, rfl, hP, hlt⟩, fun _ _ _ => trivial⟩) u hu vs hvs,
    (fun _ hn => by cases hn), fun w' hw' => ?_⟩
  · simp at ha; subst ha; exact fc_of_find rfl hv
  · have e : evalLet Pg (k + 1) [(fv 11, v), (fv 10, .pap g us)] (.fvar (fv 10) #[.fvar (fv 11)]) =
        .ok w := by simp only [evalLet]; exact h
    rw [e] at hw'; cases hw'
    exact fc_of_find rfl hw

/-- Non-vacuity, `VeirFeat.app1` (a closure application, `pg_apply_1`): `compileDecl`
    succeeds, for every program; under the specification of `pg_apply_1` below the fuel
    (`ApplySpec`, from the run-time model `pg_apply_1_total`), the compiled function on a pointer realising a
    partial application `pap g us` (fewer arguments than the arity of `g`) and a pointer
    realising `v` fails or returns a value realising `applyVal (pap g us) [v]`. -/
theorem app1_sim (Pg : IProg) : ∃ fn ms', PureVeir.Compiler.compileDecl Pg {} app1 = .ok (fn, ms') ∧
    ∀ (R : RtCtx) (call : CallOracle), R.bitTag = false →
      (∀ a m, call (sym "pg_alloc") a m = pgAlloc a m) →
      (∀ g ar, Pg.arity? g = some ar → R.arity g = ar) →
      ∀ (k : Nat), (∀ g d, ObjSig Pg g d → ∀ j, j < k + 2 → CallSpec R Pg call g j) →
      (∀ g d ps rt', FSig Pg g d ps rt' → ∀ j, j < k + 2 → CallSpecT R Pg call g ps rt' j) →
      (∀ j, j < k + 2 → ApplySpec R Pg call j) →
      (∀ f d, ObjSig Pg f d → R.cloSym f = sym (mangle (nameStr f) ++ "._clo")) →
      (∀ f d, ObjSig Pg f d → R.arity f < 2 ^ 16) →
      ∀ (m : MemoryState) (a0 a1 : RuntimeValue) (g : Name) (us : List IVal) (v w : IVal) (ar : Nat),
        HeapInv m → GlobalsOK m → Rv R m .obj (.pap g us) a0 → Rv R m .obj v a1 → Pg.arity? g = some ar →
        us.length < ar → IVal.FirstClass w → applyVal Pg k (.pap g us) [v] = .ok w → ∀ f,
        OkOrFail (runFuncCFG Tm call f fn #[a0, a1] m) fun res => Extends m res.1 ∧ HeapInv res.1 ∧
          ∃ rv, res.2 = #[rv] ∧ Rv R res.1 .obj w rv := by
  obtain ⟨fn, ms', hc⟩ := compileDecl_okC (R := R0) (Pg := Pg) (ms := {}) (d := app1) rfl (ap_codeOK Pg) (fun _ _ => rfl)
    ap_noSelfTail ap_params rfl ap_scoped
  refine ⟨fn, ms', hc, fun R call hbit hcall hRar k hcs hcsT hap hRclo har16 m a0 a1 g us v w ar hinv hpm h0 h1 hP hlt
    hw happ f => ?_⟩
  exact compileDecl_cfg_correct (T := Tm) (call := call) (R := R) (pa := default) rfl hcall
    (sg := .signless) rfl rfl rfl rfl rfl (ap_codeOK Pg) (fun _ _ => rfl) ap_noSelfTail ap_params rfl
    (by rw [hbit]; exact hc)
    (vs := [.pap g us, v]) (args := [a0, a1]) (kf := k + 2) rfl rfl
    (fun j hj1 hj2 => by match j, hj1 with | 0, _ => exact h0 | 1, _ => exact h1) hinv
    (ap_eval happ) (ap_srcok h1.firstClass hw hP hlt happ) hcs hcsT hap hRar hRclo har16 (papMem_of_globalsOK hpm) f

/-! ## `VeirFeat.f_partial._closed_0`: a closure allocation

`let _x.1 := 5; let _x.2 := 4; let _x.3 := pap VeirFeat.mk _x.2 _x.1; return _x.3`. -/

def mkName : Name := `PureVeirTest.VeirFeat.mk

def c0Body : Code .impure :=
  .let (letX 1 (.lit (.nat 5))) <|
  .let (letX 2 (.lit (.nat 4))) <|
  .let (letX 3 (.pap mkName #[.fvar (fv 2), .fvar (fv 1)])) <|
  .return (fv 3)

def c0 : Decl .impure :=
  { name := `PureVeirTest.VeirFeat.f_partial._closed_0, levelParams := [], type := objE,
    params := #[], value := .code c0Body, inlineAttr? := none }

/-- The module of the replayed program and of the same program with the transcription in place of
    the declaration (a `pap` needs the declaration of its function in the program). -/
def transcriptionCheckIn (root : Name) (d : Decl .impure) : MetaM String := do
  let (decls, env) ← PureVeir.Impure.replayImpure root
  let (m, _) ← PureVeir.Impure.closeProgram env decls
  let a := match compileProg (PureVeir.Impure.progOfMap m) [d.name] with
    | .ok C => C.module.print | .error e => toString e
  let b := match compileProg (PureVeir.Impure.progOfMap (m.insert d.name d)) [d.name] with
    | .ok C => C.module.print | .error e => toString e
  return if a == b then s!"{d.name}: same module ({a.length} characters)" else s!"{d.name}: modules differ"

/-- info: "PureVeirTest.VeirFeat.f_partial._closed_0: same module (11507 characters)" -/
#guard_msgs in
#eval transcriptionCheckIn `PureVeirTest.VeirFeat.f_partial c0

section
variable (Pg : IProg) (mkD : Decl .impure) (hmk : ObjSig Pg mkName mkD) (h3 : mkD.params.size = 3)
include hmk h3

theorem c0_codeOK {R : RtCtx} : CodeOK R Pg none (fun _ => none) .obj (fun _ => some .obj) c0Body :=
  .let _ _ (.base _ (.lit 5 (by decide))) (LetArgsOK.allObj _) rfl rfl (.let _ _ (.base _ (.lit 4 (by decide))) (LetArgsOK.allObj _) rfl rfl
    (.let _ _ (.pap _ _ mkD hmk (by simp [h3])) (LetArgsOK.allObj _) rfl rfl (.ret _ rfl)))

theorem c0_arity : Pg.arity? mkName = some 3 := by
  simp [IProg.arity?, hmk.1, h3]

theorem c0_eval : evalCode Pg 4 (bindParams [] (declParams c0) []) c0Body =
    .ok (.pap mkName [.num 4, .num 5]) := by
  have ha := c0_arity Pg mkD hmk h3
  show evalCode Pg 4 [] c0Body = _
  simp only [c0Body, letX, evalCode, evalLet, litVal, PureVeir.Res.bind_ok]
  simp [argVals, argVal, IEnv.find?, fv, ha]
  rfl

theorem c0_srcok {R : RtCtx} : SrcOK R Pg c0.name 4 (bindParams [] (declParams c0) []) c0Body := by
  have ha := c0_arity Pg mkD hmk h3
  show SrcOK R Pg c0.name 4 [] c0Body
  simp only [c0Body, letX, SrcOK, LetFC, FvarOK]
  refine ⟨trivial, trivial, (fun _ hn => by cases hn), fun v1 h1 => ⟨trivial, trivial, (fun _ hn => by cases hn), fun v2 h2 =>
    ⟨?_, trivial, (fun _ hn => by cases hn), fun v3 h3' => ?_⟩⟩⟩
  · intro a ha'
    have e1 := evalLet_lit h1; have e2 := evalLet_lit h2
    subst e1 e2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha'
    rcases ha' with rfl | rfl
    · exact fc_of_find rfl trivial
    · exact fc_of_find rfl trivial
  · obtain ⟨vs, ar, -, -, -, rfl⟩ := evalLet_pap_inv h3'
    exact fc_of_find rfl trivial

/-- Non-vacuity, `VeirFeat.f_partial._closed_0` (a closure allocation): `compileDecl`
    succeeds, for every program with the declaration of `VeirFeat.mk` (three object parameters);
    the compiled function, run on a memory with `HeapInv` in which the companion symbols resolve
    (`GlobalsOK`: the global objects of `m` are present, in no frame, with distinct bases), fails or returns a closure object realising `pap mk [4, 5]`. -/
theorem c0_sim : ∃ fn ms', PureVeir.Compiler.compileDecl Pg {} c0 = .ok (fn, ms') ∧
    ∀ (R : RtCtx) (call : CallOracle), R.bitTag = false →
      (∀ a m, call (sym "pg_alloc") a m = pgAlloc a m) →
      (∀ g ar, Pg.arity? g = some ar → R.arity g = ar) →
      (∀ g d, ObjSig Pg g d → ∀ j, j < 4 → CallSpec R Pg call g j) →
      (∀ g d ps rt', FSig Pg g d ps rt' → ∀ j, j < 4 → CallSpecT R Pg call g ps rt' j) →
      (∀ j, j < 4 → ApplySpec R Pg call j) →
      (∀ f d, ObjSig Pg f d → R.cloSym f = sym (mangle (nameStr f) ++ "._clo")) →
      (∀ f d, ObjSig Pg f d → R.arity f < 2 ^ 16) →
      ∀ (m : MemoryState), HeapInv m → GlobalsOK m → ∀ f,
        OkOrFail (runFuncCFG Tm call f fn #[] m) fun res => Extends m res.1 ∧ HeapInv res.1 ∧
          ∃ rv, res.2 = #[rv] ∧ Rv R res.1 .obj (.pap mkName [.num 4, .num 5]) rv := by
  obtain ⟨fn, ms', hc⟩ := compileDecl_okC (R := R0) (Pg := Pg) (ms := {}) (d := c0) rfl
    (c0_codeOK Pg mkD hmk h3) (fun _ _ => rfl) (by simp [hasSelfTail, c0Body, letX])
    (fun p hp => by simp [c0] at hp) rfl (fun k => by
      refine .let _ _ _ trivial fun r1 _ e1 h1 _ => .let _ _ _ trivial fun r2 _ e2 h2 _ =>
        .let _ _ _ ?_ fun r3 _ e3 h3 _ => .ret _ _ (by simp [h3, letX])
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · simp [ArgScoped, h2, h1, letX, fv]
      · simp [ArgScoped, h2, h1, letX, fv])
  refine ⟨fn, ms', hc, fun R call hbit hcall hRar hcs hcsT hap hRclo har16 m hinv hpm f => ?_⟩
  exact compileDecl_cfg_correct (T := Tm) (call := call) (R := R) (pa := default) rfl hcall
    (sg := .signless) rfl rfl rfl rfl rfl (c0_codeOK Pg mkD hmk h3) (fun _ _ => rfl) (by simp [hasSelfTail, c0Body, letX])
    (fun p hp => by simp [c0] at hp) rfl (by rw [hbit]; exact hc) (vs := []) (args := []) (kf := 4) rfl rfl
    (fun j h1 => absurd h1 (by simp)) hinv (c0_eval Pg mkD hmk h3) (c0_srcok Pg mkD hmk h3)
    hcs hcsT hap hRar hRclo har16 (papMem_of_globalsOK hpm) f
end


/-! ## Through VeIR's `interpretSym` -/

/-- Non-vacuity of the untyped link (`compileDecl_cfg_interp`, object parameters and result):
    under the link of the compiled function (`FuncLinkCFG M Tm fn`, whose premise
    `ArgsFitM Tm fn #[a0]` the corollary discharges from the value relation of the argument), a
    terminating run of the emitted `Cases.leftOr` by `runFuncCFG` is VeIR's run of the parsed
    module by `interpretSym`, and its result realises the λpure result. -/
theorem leftOr_interp {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} :
    ∃ fn ms', PureVeir.Compiler.compileDecl Pg0 {} leftOr = .ok (fn, ms') ∧
      ((∀ a m, interpretSym M (PureVeir.Compiler.sym "pg_alloc") a m = pgAlloc a m) →
      FuncLinkCFG M Tm fn →
      ∀ (m : MemoryState) (a0 : RuntimeValue) (l v r : IVal), HeapInv m →
      Rv R0 m .obj (.ctor ciNode [l, v, r] []) a0 →
      ∀ (f : Nat) (res : MemoryState × Array RuntimeValue),
      runFuncCFG Tm (interpretSym M) f fn #[a0] m = .ok res →
      interpretSym M (PureVeir.Compiler.sym (mangle (nameStr leftOr.name))) #[a0] m = .ok res ∧
        Extends m res.1 ∧ HeapInv res.1 ∧ ∃ rv, res.2 = #[rv] ∧ Rv R0 res.1 .obj l rv) := by
  obtain ⟨fn, ms', hc⟩ := compileDecl_okC (Pg := Pg0) (ms := {}) (d := leftOr) rfl lo_codeOK
    (fun _ _ => rfl) lo_noSelfTail (fun p hp => by simp [leftOr, loP] at hp; subst hp; rfl) rfl
    lo_scoped
  refine ⟨fn, ms', hc, fun hcall hlink m a0 l v r hinv hrel f res hrun => ?_⟩
  have hl : IVal.FirstClass l := rv_firstClass_field hrel l (by simp)
  exact compileDecl_cfg_interp (M := M) (T := Tm) (R := R0) (pa := default) rfl hcall
    (sg := .signless) rfl rfl rfl rfl rfl lo_codeOK (fun _ _ => rfl) lo_noSelfTail
    (fun p hp => by simp [leftOr, loP] at hp; subst hp; rfl) rfl hc hlink
    (vs := [.ctor ciNode [l, v, r] []]) (args := [a0]) (kf := 5) rfl rfl
    (fun j h1 h2 => by match j, h1 with | 0, _ => exact hrel) hinv (lo_eval_node l v r)
    (lo_srcok_node l v r hl) (fun g d hd => by simp [ObjSig, Pg0] at hd)
    (fun g d ps rt' hd => hd.elim (fun hd => by simp [SigT, Pg0] at hd)
      (fun hp _ _ => callSpecT_noPrim hp.1 rfl _ _ _))
    (fun k _ m g us v w c x _ _ _ _ hP => by simp [IProg.arity?, Pg0] at hP)
    (fun g ar h => by simp [IProg.arity?, Pg0] at h)
    (fun g d hd => by simp [ObjSig, Pg0] at hd) (fun g d hd => by simp [ObjSig, Pg0] at hd)
    (fun g d hd => by simp [ObjSig, Pg0] at hd) hrun


end PureVeirTest.SimCfgNonVacuity
