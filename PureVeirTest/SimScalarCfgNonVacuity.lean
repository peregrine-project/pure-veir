import PureVeirTest.SimChainNonVacuity
import PureVeir.Proof.SimDeclCfgT

/-!
# Non-vacuity of scalar binders and `cases` on scalars (the control-flow simulation development)

A declaration written for this test (the corpus declarations that case on scalars obtain them
from builtins, `Nat.decLt` etc., outside the fragment): `selB x y := let t : UInt8 := 1;
cases t | Bool.false => return x | Bool.true => return y`. The literal is a scalar binder
(`CodeOK.letLit`), the `cases` a `switch` on the `i8` register (`CodeOK.casesU`).
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof Veir Veir.Data

namespace PureVeirTest.SimScalarCfgNonVacuity

open PureVeirTest.SimNonVacuity PureVeirTest.SimCfgNonVacuity

def u8E : Expr := .const ``UInt8 []
def ciF : CtorInfo := { name := ``Bool.false, cidx := 0, size := 0, usize := 0, ssize := 0 }
def ciT : CtorInfo := { name := ``Bool.true, cidx := 1, size := 0, usize := 0, ssize := 0 }
def sbX : Param .impure := { fvarId := fv 1, binderName := `x, type := objE, borrow := false }
def sbY : Param .impure := { fvarId := fv 2, binderName := `y, type := objE, borrow := false }
def sbLet : LetDecl .impure := { fvarId := fv 3, binderName := `t, type := u8E, value := .lit (.uint8 1) }

def sbBody : Code .impure :=
  .let sbLet <| .cases (.mk ``Bool u8E (fv 3) #[.ctorAlt ciF (.return (fv 1)), .ctorAlt ciT (.return (fv 2))])

def selB : Decl .impure :=
  { name := `PureVeirTest.SimScalar.selB, levelParams := [], type := objE, params := #[sbX, sbY],
    value := .code sbBody, inlineAttr? := none }

/-- `t` is a `UInt8`, the other variables objects. -/
def ΓS : Ctx := fun x => if x == fv 3 then some (.u 8) else some .obj

theorem sb_codeOK : CodeOK R0 Pg0 none (fun _ => none) .obj ΓS sbBody := by
  refine .letLit _ _ (.uint8 1) 1 8 rfl rfl rfl rfl ?_
  refine .casesU _ 8 rfl (by simp [scalarTypeNames, Cases.typeName]) ?_ ?_
  · intro j k h
    match j with
    | 0 => simp [Cases.alts, ctorTag?, ciF] at h; omega
    | 1 => simp [Cases.alts, ctorTag?, ciT] at h; omega
    | j + 2 => simp [Cases.alts] at h
  · intro j h
    match j, h with
    | 0, _ => exact .ret _ rfl
    | 1, _ => exact .ret _ rfl
    | j + 2, h => exact absurd h (by simp [Cases.alts])

theorem sb_Γp : ∀ p ∈ selB.params.toList, ΓS p.fvarId = some .obj := by
  intro p hp
  simp [selB, sbX, sbY] at hp
  rcases hp with rfl | rfl <;> rfl

theorem sb_noSelfTail : hasSelfTail selB.name sbBody = false := by
  simp [hasSelfTail, sbBody, sbLet, Cases.alts, Alt.getCode]

theorem sb_params : ∀ p ∈ selB.params.toList, rtyOf p.type = .ok .obj := by
  intro p hp
  simp [selB, sbX, sbY] at hp
  rcases hp with rfl | rfl <;> rfl

theorem sb_scoped (k : Nat) : CodeScopedC
    { vars := foldVars (selB.params.toList.zip (((List.range' k selB.params.size).map (nm "x")).zip
      (selB.params.toList.map fun _ => RTy.obj))) ∅ } sbBody := by
  refine .let _ _ _ (by simp [LetScopedC, LetScoped, sbLet]) fun r t e h _ => ?_
  refine .cases _ _ (by simp [h, sbLet, Cases.discr]) fun j hj => ?_
  match j, hj with
  | 0, _ => exact .ret _ _ (by simp [h, sbLet, selB, sbX, sbY, foldVars, fv, List.range'_succ])
  | 1, _ => exact .ret _ _ (by simp [h, sbLet, selB, sbX, sbY, foldVars, fv, List.range'_succ])
  | j + 2, hj => exact absurd hj (by simp [Cases.alts])

theorem sb_eval (x y : IVal) :
    evalCode Pg0 4 (bindParams [] (declParams selB) [x, y]) sbBody = .ok y := rfl

theorem sb_srcok (x y : IVal) (hy : IVal.FirstClass y) :
    SrcOK R0 Pg0 selB.name 4 (bindParams [] (declParams selB) [x, y]) sbBody := by
  show SrcOK R0 Pg0 selB.name 4 [(fv 2, y), (fv 1, x)] sbBody
  simp only [sbBody, sbLet, SrcOK, LetFC, FvarOK]
  refine ⟨trivial, trivial, (fun _ hn => by cases hn), fun v hv => ?_⟩
  have e : evalLet Pg0 3 [(fv 2, y), (fv 1, x)] (.lit (.uint8 1)) = .ok (.num 1) := rfl
  rw [e] at hv; cases hv
  have hf : IEnv.find? [(fv 3, IVal.num 1), (fv 2, y), (fv 1, x)] (fv 3) = some (.num 1) := rfl
  simp only [Cases.discr, Cases.alts, Cases.typeName]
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

/-- Non-vacuity of scalars: `compileDecl` succeeds on `selB`, and the compiled function
    (the literal `1 : i8`, a `switch` on it, the alternative blocks) on pointers realising `x` and
    `y` fails or returns a value realising `y`. -/
theorem selB_sim : ∃ fn ms', PureVeir.Compiler.compileDecl Pg0 {} selB = .ok (fn, ms') ∧
    ∀ (m : MemoryState) (a0 a1 : RuntimeValue) (x y : IVal), HeapInv m →
      Rv R0 m .obj x a0 → Rv R0 m .obj y a1 → ∀ f,
      OkOrFail (runFuncCFG Tm callA f fn #[a0, a1] m) fun res => Extends m res.1 ∧ HeapInv res.1 ∧
        ∃ rv, res.2 = #[rv] ∧ Rv R0 res.1 .obj y rv := by
  obtain ⟨fn, ms', hc⟩ := compileDecl_okC (Pg := Pg0) (ms := {}) (d := selB) rfl sb_codeOK sb_Γp
    sb_noSelfTail sb_params rfl sb_scoped
  refine ⟨fn, ms', hc, fun m a0 a1 x y hinv h0 h1 f => ?_⟩
  exact compileDecl_cfg_correct (T := Tm) (call := callA) (R := R0) (pa := default) rfl
    (fun a m => by simp [callA]) (sg := .signless) rfl rfl rfl rfl rfl sb_codeOK sb_Γp sb_noSelfTail sb_params rfl hc
    (vs := [x, y]) (args := [a0, a1]) (kf := 4) rfl rfl
    (fun j hj1 hj2 => by match j, hj1 with | 0, _ => exact h0 | 1, _ => exact h1) hinv
    (sb_eval x y) (sb_srcok x y h1.firstClass) (fun g d hd => by simp [ObjSig, Pg0] at hd)
    (fun g d ps rt' hd => hd.elim (fun hd => by simp [SigT, Pg0] at hd)
      (fun hp _ _ => callSpecT_noPrim hp.1 rfl _ _ _))
    (fun k _ m g us v w c x _ _ _ _ hP => by simp [IProg.arity?, Pg0] at hP)
    (fun g ar h => by simp [IProg.arity?, Pg0] at h)
    (fun g d hd => by simp [ObjSig, Pg0] at hd) (fun g d hd => by simp [ObjSig, Pg0] at hd)
    (fun g d hd => by simp [ObjSig, Pg0] at hd) f

/-! ## `uproj` into a `u64` binder, then `cases` on it

`selU x y := let t : UInt64 := uproj[0] x; cases t | Bool.false => return x | Bool.true => return y`,
on `x` a constructor with one `usize` field. -/

def u64E : Expr := .const ``UInt64 []
def ciU : CtorInfo := { name := `PureVeirTest.SimScalar.U.mk, cidx := 0, size := 0, usize := 1, ssize := 0 }
def suLet : LetDecl .impure := { fvarId := fv 3, binderName := `t, type := u64E, value := .uproj 0 (fv 1) }

def suBody : Code .impure :=
  .let suLet <| .cases (.mk ``Bool u64E (fv 3) #[.ctorAlt ciF (.return (fv 1)), .ctorAlt ciT (.return (fv 2))])

def selU : Decl .impure :=
  { name := `PureVeirTest.SimScalar.selU, levelParams := [], type := objE, params := #[sbX, sbY],
    value := .code suBody, inlineAttr? := none }

def ΓU : Ctx := fun x => if x == fv 3 then some (.u 64) else some .obj

theorem su_codeOK : CodeOK R0 Pg0 none (fun _ => none) .obj ΓU suBody := by
  refine .letUproj _ _ 0 (fv 1) rfl rfl rfl ?_
  refine .casesU _ 64 rfl (by simp [scalarTypeNames, Cases.typeName]) ?_ ?_
  · intro j k h
    match j with
    | 0 => simp [Cases.alts, ctorTag?, ciF] at h; omega
    | 1 => simp [Cases.alts, ctorTag?, ciT] at h; omega
    | j + 2 => simp [Cases.alts] at h
  · intro j h
    match j, h with
    | 0, _ => exact .ret _ rfl
    | 1, _ => exact .ret _ rfl
    | j + 2, h => exact absurd h (by simp [Cases.alts])

theorem su_Γp : ∀ p ∈ selU.params.toList, ΓU p.fvarId = some .obj := by
  intro p hp
  simp [selU, sbX, sbY] at hp
  rcases hp with rfl | rfl <;> rfl

theorem su_noSelfTail : hasSelfTail selU.name suBody = false := by
  simp [hasSelfTail, suBody, suLet, Cases.alts, Alt.getCode]

theorem su_params : ∀ p ∈ selU.params.toList, rtyOf p.type = .ok .obj := by
  intro p hp
  simp [selU, sbX, sbY] at hp
  rcases hp with rfl | rfl <;> rfl

theorem su_scoped (k : Nat) : CodeScopedC
    { vars := foldVars (selU.params.toList.zip (((List.range' k selU.params.size).map (nm "x")).zip
      (selU.params.toList.map fun _ => RTy.obj))) ∅ } suBody := by
  refine .let _ _ _ (by simp [LetScopedC, suLet, selU, sbX, sbY, foldVars, fv, List.range'_succ])
    fun r t e h _ => ?_
  refine .cases _ _ (by simp [h, suLet, Cases.discr]) fun j hj => ?_
  match j, hj with
  | 0, _ => exact .ret _ _ (by simp [h, suLet, selU, sbX, sbY, foldVars, fv, List.range'_succ])
  | 1, _ => exact .ret _ _ (by simp [h, suLet, selU, sbX, sbY, foldVars, fv, List.range'_succ])
  | j + 2, hj => exact absurd hj (by simp [Cases.alts])

/-- The argument `x`: the constructor with `usize` field `1`. -/
def xU : IVal := .ctor ciU [] [(0, 1)]

theorem su_eval (y : IVal) :
    evalCode Pg0 4 (bindParams [] (declParams selU) [xU, y]) suBody = .ok y := rfl

theorem su_srcok (y : IVal) (hy : IVal.FirstClass y) :
    SrcOK R0 Pg0 selU.name 4 (bindParams [] (declParams selU) [xU, y]) suBody := by
  show SrcOK R0 Pg0 selU.name 4 [(fv 2, y), (fv 1, xU)] suBody
  simp only [suBody, suLet, SrcOK, LetFC, FvarOK]
  refine ⟨⟨fc_of_find rfl trivial, fun ci objs sc hx => ?_⟩, NoKinds.varPlain _ _,
    (fun _ hn => by cases hn), fun v hv => ?_⟩
  · have e : IEnv.find? [(fv 2, y), (fv 1, xU)] (fv 1) = some xU := rfl
    rw [e] at hx; cases hx
    simp [ciU, ctorWords]
  have e : evalLet Pg0 3 [(fv 2, y), (fv 1, xU)] (.uproj 0 (fv 1)) = .ok (.num 1) := rfl
  rw [e] at hv; cases hv
  have hf : IEnv.find? [(fv 3, IVal.num 1), (fv 2, y), (fv 1, xU)] (fv 3) = some (.num 1) := rfl
  simp only [Cases.discr, Cases.alts, Cases.typeName]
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

/-- Non-vacuity of `uproj`: `compileDecl` succeeds on `selU`, and the compiled function (the load
    of the `usize` field at offset 8, a `switch` on it) on pointers realising `xU` and `y` fails or
    returns a value realising `y`. -/
theorem selU_sim : ∃ fn ms', PureVeir.Compiler.compileDecl Pg0 {} selU = .ok (fn, ms') ∧
    ∀ (m : MemoryState) (a0 a1 : RuntimeValue) (y : IVal), HeapInv m →
      Rv R0 m .obj xU a0 → Rv R0 m .obj y a1 → ∀ f,
      OkOrFail (runFuncCFG Tm callA f fn #[a0, a1] m) fun res => Extends m res.1 ∧ HeapInv res.1 ∧
        ∃ rv, res.2 = #[rv] ∧ Rv R0 res.1 .obj y rv := by
  obtain ⟨fn, ms', hc⟩ := compileDecl_okC (Pg := Pg0) (ms := {}) (d := selU) rfl su_codeOK su_Γp
    su_noSelfTail su_params rfl su_scoped
  refine ⟨fn, ms', hc, fun m a0 a1 y hinv h0 h1 f => ?_⟩
  exact compileDecl_cfg_correct (T := Tm) (call := callA) (R := R0) (pa := default) rfl
    (fun a m => by simp [callA]) (sg := .signless) rfl rfl rfl rfl rfl su_codeOK su_Γp su_noSelfTail su_params rfl hc
    (vs := [xU, y]) (args := [a0, a1]) (kf := 4) rfl rfl
    (fun j hj1 hj2 => by match j, hj1 with | 0, _ => exact h0 | 1, _ => exact h1) hinv
    (su_eval y) (su_srcok y h1.firstClass) (fun g d hd => by simp [ObjSig, Pg0] at hd)
    (fun g d ps rt' hd => hd.elim (fun hd => by simp [SigT, Pg0] at hd)
      (fun hp _ _ => callSpecT_noPrim hp.1 rfl _ _ _))
    (fun k _ m g us v w c x _ _ _ _ hP => by simp [IProg.arity?, Pg0] at hP)
    (fun g ar h => by simp [IProg.arity?, Pg0] at h)
    (fun g d hd => by simp [ObjSig, Pg0] at hd) (fun g d hd => by simp [ObjSig, Pg0] at hd)
    (fun g d hd => by simp [ObjSig, Pg0] at hd) f

/-! ## `sproj` into a `u8` binder, then `cases` on it

`selS x y := let t : UInt8 := sproj[0, 0] x; cases t | Bool.false => return x | Bool.true => return y`,
on `x` a constructor with one byte of scalar fields; the runtime context gives that byte width 1. -/

def ciS : CtorInfo := { name := `PureVeirTest.SimScalar.S.mk, cidx := 0, size := 0, usize := 0, ssize := 1 }
def ssLet : LetDecl .impure := { fvarId := fv 3, binderName := `t, type := u8E, value := .sproj 0 0 (fv 1) }

def ssBody : Code .impure :=
  .let ssLet <| .cases (.mk ``Bool u8E (fv 3) #[.ctorAlt ciF (.return (fv 1)), .ctorAlt ciT (.return (fv 2))])

def selS : Decl .impure :=
  { name := `PureVeirTest.SimScalar.selS, levelParams := [], type := objE, params := #[sbX, sbY],
    value := .code ssBody, inlineAttr? := none }

/-- Scalar fields of one byte. -/
def RS : RtCtx := ⟨fun _ _ => 1, fun _ => .empty, fun _ => 0, NatRep.none, ObjKinds.none, false⟩

instance : NoKinds RS := ⟨rfl, rfl⟩

theorem ss_codeOK : CodeOK RS Pg0 none (fun _ => none) .obj ΓS ssBody := by
  refine .letSproj _ _ 0 0 (fv 1) 8 rfl rfl (.inl rfl) rfl ?_
  refine .casesU _ 8 rfl (by simp [scalarTypeNames, Cases.typeName]) ?_ ?_
  · intro j k h
    match j with
    | 0 => simp [Cases.alts, ctorTag?, ciF] at h; omega
    | 1 => simp [Cases.alts, ctorTag?, ciT] at h; omega
    | j + 2 => simp [Cases.alts] at h
  · intro j h
    match j, h with
    | 0, _ => exact .ret _ rfl
    | 1, _ => exact .ret _ rfl
    | j + 2, h => exact absurd h (by simp [Cases.alts])

theorem ss_Γp : ∀ p ∈ selS.params.toList, ΓS p.fvarId = some .obj := by
  intro p hp
  simp [selS, sbX, sbY] at hp
  rcases hp with rfl | rfl <;> rfl

theorem ss_noSelfTail : hasSelfTail selS.name ssBody = false := by
  simp [hasSelfTail, ssBody, ssLet, Cases.alts, Alt.getCode]

theorem ss_params : ∀ p ∈ selS.params.toList, rtyOf p.type = .ok .obj := by
  intro p hp
  simp [selS, sbX, sbY] at hp
  rcases hp with rfl | rfl <;> rfl

theorem ss_scoped (k : Nat) : CodeScopedC
    { vars := foldVars (selS.params.toList.zip (((List.range' k selS.params.size).map (nm "x")).zip
      (selS.params.toList.map fun _ => RTy.obj))) ∅ } ssBody := by
  refine .let _ _ _ (by simp [LetScopedC, ssLet, selS, sbX, sbY, foldVars, fv, List.range'_succ])
    fun r t e h _ => ?_
  refine .cases _ _ (by simp [h, ssLet, Cases.discr]) fun j hj => ?_
  match j, hj with
  | 0, _ => exact .ret _ _ (by simp [h, ssLet, selS, sbX, sbY, foldVars, fv, List.range'_succ])
  | 1, _ => exact .ret _ _ (by simp [h, ssLet, selS, sbX, sbY, foldVars, fv, List.range'_succ])
  | j + 2, hj => exact absurd hj (by simp [Cases.alts])

/-- The argument `x`: the constructor with scalar byte `1`. -/
def xS : IVal := .ctor ciS [] [(0, 1)]

theorem ss_eval (y : IVal) :
    evalCode Pg0 4 (bindParams [] (declParams selS) [xS, y]) ssBody = .ok y := rfl

theorem ss_srcok (y : IVal) (hy : IVal.FirstClass y) :
    SrcOK RS Pg0 selS.name 4 (bindParams [] (declParams selS) [xS, y]) ssBody := by
  show SrcOK RS Pg0 selS.name 4 [(fv 2, y), (fv 1, xS)] ssBody
  simp only [ssBody, ssLet, SrcOK, LetFC, FvarOK]
  refine ⟨fc_of_find rfl trivial, ⟨fun w hw ci objs sc hx => ?_, NoKinds.varPlain _ _⟩,
    (fun _ hn => by cases hn), fun v hv => ?_⟩
  · have e : IEnv.find? [(fv 2, y), (fv 1, xS)] (fv 1) = some xS := rfl
    rw [e] at hx; cases hx
    have hw8 : w = 8 := by simp [u8E, rtyOf] at hw; omega
    subst hw8
    simp [ciS, ctorWords, scalarWidth, RS]
  have e : evalLet Pg0 3 [(fv 2, y), (fv 1, xS)] (.sproj 0 0 (fv 1)) = .ok (.num 1) := rfl
  rw [e] at hv; cases hv
  have hf : IEnv.find? [(fv 3, IVal.num 1), (fv 2, y), (fv 1, xS)] (fv 3) = some (.num 1) := rfl
  simp only [Cases.discr, Cases.alts, Cases.typeName]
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

/-- Non-vacuity of `sproj`: `compileDecl` succeeds on `selS`, and the compiled function (the `i8`
    load of the scalar byte at offset 8, a `switch` on it) on pointers realising `xS` and `y` fails
    or returns a value realising `y`. -/
theorem selS_sim : ∃ fn ms', PureVeir.Compiler.compileDecl Pg0 {} selS = .ok (fn, ms') ∧
    ∀ (m : MemoryState) (a0 a1 : RuntimeValue) (y : IVal), HeapInv m →
      Rv RS m .obj xS a0 → Rv RS m .obj y a1 → ∀ f,
      OkOrFail (runFuncCFG Tm callA f fn #[a0, a1] m) fun res => Extends m res.1 ∧ HeapInv res.1 ∧
        ∃ rv, res.2 = #[rv] ∧ Rv RS res.1 .obj y rv := by
  obtain ⟨fn, ms', hc⟩ := compileDecl_okC (Pg := Pg0) (ms := {}) (d := selS) rfl ss_codeOK ss_Γp
    ss_noSelfTail ss_params rfl ss_scoped
  refine ⟨fn, ms', hc, fun m a0 a1 y hinv h0 h1 f => ?_⟩
  exact compileDecl_cfg_correct (T := Tm) (call := callA) (R := RS) (pa := default) rfl
    (fun a m => by simp [callA]) (sg := .signless) rfl rfl rfl rfl rfl ss_codeOK ss_Γp ss_noSelfTail ss_params rfl hc
    (vs := [xS, y]) (args := [a0, a1]) (kf := 4) rfl rfl
    (fun j hj1 hj2 => by match j, hj1 with | 0, _ => exact h0 | 1, _ => exact h1) hinv
    (ss_eval y) (ss_srcok y h1.firstClass) (fun g d hd => by simp [ObjSig, Pg0] at hd)
    (fun g d ps rt' hd => hd.elim (fun hd => by simp [SigT, Pg0] at hd)
      (fun hp _ _ => callSpecT_noPrim hp.1 rfl _ _ _))
    (fun k _ m g us v w c x _ _ _ _ hP => by simp [IProg.arity?, Pg0] at hP)
    (fun g ar h => by simp [IProg.arity?, Pg0] at h)
    (fun g d hd => by simp [ObjSig, Pg0] at hd) (fun g d hd => by simp [ObjSig, Pg0] at hd)
    (fun g d hd => by simp [ObjSig, Pg0] at hd) f

/-! ## A scalar parameter: `selP (t : UInt8) x y := cases t | Bool.false => return x | Bool.true => return y`

Through `compileDecl_cfg_correctT` (parameters of any representation). -/

def tP : Param .impure := { fvarId := fv 3, binderName := `t, type := u8E, borrow := false }

def spBody : Code .impure :=
  .cases (.mk ``Bool u8E (fv 3) #[.ctorAlt ciF (.return (fv 1)), .ctorAlt ciT (.return (fv 2))])

def selP : Decl .impure :=
  { name := `PureVeirTest.SimScalar.selP, levelParams := [], type := objE, params := #[tP, sbX, sbY],
    value := .code spBody, inlineAttr? := none }

theorem sp_codeOK : CodeOK R0 Pg0 none (fun _ => none) .obj ΓS spBody := by
  refine .casesU _ 8 rfl (by simp [scalarTypeNames, Cases.typeName]) ?_ ?_
  · intro j k h
    match j with
    | 0 => simp [Cases.alts, ctorTag?, ciF] at h; omega
    | 1 => simp [Cases.alts, ctorTag?, ciT] at h; omega
    | j + 2 => simp [Cases.alts] at h
  · intro j h
    match j, h with
    | 0, _ => exact .ret _ rfl
    | 1, _ => exact .ret _ rfl
    | j + 2, h => exact absurd h (by simp [Cases.alts])

theorem sp_tys : selP.params.toList.mapM (fun p => rtyOf p.type) = .ok [.u 8, .obj, .obj] := rfl

theorem sp_Γp : ∀ j (h1 : j < selP.params.size) (h2 : j < [RTy.u 8, .obj, .obj].length),
    ΓS selP.params[j].fvarId = some [RTy.u 8, .obj, .obj][j] := by
  intro j h1 h2
  match j, h1 with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl

theorem sp_noSelfTail : hasSelfTail selP.name spBody = false := by
  simp [hasSelfTail, spBody, Cases.alts, Alt.getCode]

theorem sp_scoped (k : Nat) : CodeScopedC
    { vars := foldVars (selP.params.toList.zip (((List.range' k selP.params.size).map (nm "x")).zip
      [RTy.u 8, .obj, .obj])) ∅ } spBody := by
  refine .cases _ _ (by simp [selP, tP, sbX, sbY, foldVars, fv, Cases.discr, List.range'_succ]) fun j hj => ?_
  match j, hj with
  | 0, _ => exact .ret _ _ (by simp [selP, tP, sbX, sbY, foldVars, fv, List.range'_succ])
  | 1, _ => exact .ret _ _ (by simp [selP, tP, sbX, sbY, foldVars, fv, List.range'_succ])
  | j + 2, hj => exact absurd hj (by simp [Cases.alts])

theorem sp_eval (x y : IVal) :
    evalCode Pg0 3 (bindParams [] (declParams selP) [.num 1, x, y]) spBody = .ok y := rfl

theorem sp_srcok (x y : IVal) (hy : IVal.FirstClass y) :
    SrcOK R0 Pg0 selP.name 3 (bindParams [] (declParams selP) [.num 1, x, y]) spBody := by
  show SrcOK R0 Pg0 selP.name 3 [(fv 2, y), (fv 1, x), (fv 3, .num 1)] spBody
  have hf : IEnv.find? [(fv 2, y), (fv 1, x), (fv 3, IVal.num 1)] (fv 3) = some (.num 1) := rfl
  simp only [spBody, SrcOK, Cases.discr, Cases.alts, Cases.typeName]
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

/-- Non-vacuity of a scalar parameter: `compileDecl` succeeds on `selP`, and the compiled function
    on an `i8` argument `1` and pointers realising `x`, `y` fails or returns a value realising `y`. -/
theorem selP_sim : ∃ fn ms', PureVeir.Compiler.compileDecl Pg0 {} selP = .ok (fn, ms') ∧
    ∀ (m : MemoryState) (a0 a1 a2 : RuntimeValue) (x y : IVal), HeapInv m →
      Rv R0 m (.u 8) (.num 1) a0 → Rv R0 m .obj x a1 → Rv R0 m .obj y a2 → ∀ f,
      OkOrFail (runFuncCFG Tm callA f fn #[a0, a1, a2] m) fun res => Extends m res.1 ∧
        HeapInv res.1 ∧ ∃ rv, res.2 = #[rv] ∧ Rv R0 res.1 .obj y rv := by
  obtain ⟨fn, ms', hc⟩ := compileDecl_okCT (Pg := Pg0) (ms := {}) (d := selP) rfl sp_codeOK sp_Γp
    sp_noSelfTail sp_tys rfl sp_scoped
  refine ⟨fn, ms', hc, fun m a0 a1 a2 x y hinv h0 h1 h2 f => ?_⟩
  exact compileDecl_cfg_correctT (T := Tm) (call := callA) (R := R0) (pa := default) rfl
    (fun a m => by simp [callA]) (sg := .signless) rfl rfl rfl rfl rfl sp_codeOK sp_Γp sp_noSelfTail
    sp_tys rfl hc (vs := [.num 1, x, y]) (args := [a0, a1, a2]) (kf := 3) rfl rfl
    (fun j hj1 hj2 hj3 => by
      match j, hj1 with
      | 0, _ => exact h0
      | 1, _ => exact h1
      | 2, _ => exact h2) hinv
    (sp_eval x y) (sp_srcok x y h2.firstClass) (fun g d hd => by simp [ObjSig, Pg0] at hd)
    (fun g d ps rt' hd => hd.elim (fun hd => by simp [SigT, Pg0] at hd)
      (fun hp _ _ => callSpecT_noPrim hp.1 rfl _ _ _))
    (fun k _ m g us v w c x _ _ _ _ hP => by simp [IProg.arity?, Pg0] at hP)
    (fun g ar h => by simp [IProg.arity?, Pg0] at h)
    (fun g d hd => by simp [ObjSig, Pg0] at hd) (fun g d hd => by simp [ObjSig, Pg0] at hd)
    (fun g d hd => by simp [ObjSig, Pg0] at hd) f

/-! ## A scalar result: `selR (t a b : UInt8) : UInt8 := cases t | Bool.false => return a | Bool.true => return b`

Through `compileDecl_cfg_correctT` at `rt := .u 8`: parameters and result are `i8` registers. -/

def aR : Param .impure := { fvarId := fv 1, binderName := `a, type := u8E, borrow := false }
def bR : Param .impure := { fvarId := fv 2, binderName := `b, type := u8E, borrow := false }

def selR : Decl .impure :=
  { name := `PureVeirTest.SimScalar.selR, levelParams := [], type := u8E, params := #[tP, aR, bR],
    value := .code spBody, inlineAttr? := none }

/-- All variables are `UInt8`. -/
def ΓR : Ctx := fun _ => some (.u 8)

theorem sr_codeOK : CodeOK R0 Pg0 none (fun _ => none) (.u 8) ΓR spBody := by
  refine .casesU _ 8 rfl (by simp [scalarTypeNames, Cases.typeName]) ?_ ?_
  · intro j k h
    match j with
    | 0 => simp [Cases.alts, ctorTag?, ciF] at h; omega
    | 1 => simp [Cases.alts, ctorTag?, ciT] at h; omega
    | j + 2 => simp [Cases.alts] at h
  · intro j h
    match j, h with
    | 0, _ => exact .ret _ rfl
    | 1, _ => exact .ret _ rfl
    | j + 2, h => exact absurd h (by simp [Cases.alts])

theorem sr_tys : selR.params.toList.mapM (fun p => rtyOf p.type) = .ok [.u 8, .u 8, .u 8] := rfl

theorem sr_Γp : ∀ j (h1 : j < selR.params.size) (h2 : j < [RTy.u 8, .u 8, .u 8].length),
    ΓR selR.params[j].fvarId = some [RTy.u 8, .u 8, .u 8][j] := by
  intro j h1 h2
  match j, h1 with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl

theorem sr_noSelfTail : hasSelfTail selR.name spBody = false := by
  simp [hasSelfTail, spBody, Cases.alts, Alt.getCode]

theorem sr_scoped (k : Nat) : CodeScopedC
    { vars := foldVars (selR.params.toList.zip (((List.range' k selR.params.size).map (nm "x")).zip
      [RTy.u 8, .u 8, .u 8])) ∅ } spBody := by
  refine .cases _ _ (by simp [selR, tP, aR, bR, foldVars, fv, Cases.discr, List.range'_succ]) fun j hj => ?_
  match j, hj with
  | 0, _ => exact .ret _ _ (by simp [selR, tP, aR, bR, foldVars, fv, List.range'_succ])
  | 1, _ => exact .ret _ _ (by simp [selR, tP, aR, bR, foldVars, fv, List.range'_succ])
  | j + 2, hj => exact absurd hj (by simp [Cases.alts])

theorem sr_eval (x y : IVal) :
    evalCode Pg0 3 (bindParams [] (declParams selR) [.num 1, x, y]) spBody = .ok y := rfl

theorem sr_srcok (x y : IVal) (hy : IVal.FirstClass y) :
    SrcOK R0 Pg0 selR.name 3 (bindParams [] (declParams selR) [.num 1, x, y]) spBody := by
  show SrcOK R0 Pg0 selR.name 3 [(fv 2, y), (fv 1, x), (fv 3, .num 1)] spBody
  have hf : IEnv.find? [(fv 2, y), (fv 1, x), (fv 3, IVal.num 1)] (fv 3) = some (.num 1) := rfl
  simp only [spBody, SrcOK, Cases.discr, Cases.alts, Cases.typeName]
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

/-- Non-vacuity of a scalar result: `compileDecl` succeeds on `selR`, and the compiled function on
    `i8` arguments `1`, `a`, `b` fails or returns an `i8` value realising `b`. -/
theorem selR_sim : ∃ fn ms', PureVeir.Compiler.compileDecl Pg0 {} selR = .ok (fn, ms') ∧
    ∀ (m : MemoryState) (a0 a1 a2 : RuntimeValue) (x y : IVal), HeapInv m →
      Rv R0 m (.u 8) (.num 1) a0 → Rv R0 m (.u 8) x a1 → Rv R0 m (.u 8) y a2 → ∀ f,
      OkOrFail (runFuncCFG Tm callA f fn #[a0, a1, a2] m) fun res => Extends m res.1 ∧
        HeapInv res.1 ∧ ∃ rv, res.2 = #[rv] ∧ Rv R0 res.1 (.u 8) y rv := by
  obtain ⟨fn, ms', hc⟩ := compileDecl_okCT (Pg := Pg0) (ms := {}) (d := selR) rfl sr_codeOK sr_Γp
    sr_noSelfTail sr_tys rfl sr_scoped
  refine ⟨fn, ms', hc, fun m a0 a1 a2 x y hinv h0 h1 h2 f => ?_⟩
  exact compileDecl_cfg_correctT (T := Tm) (call := callA) (R := R0) (pa := default) rfl
    (fun a m => by simp [callA]) (sg := .signless) rfl rfl rfl rfl rfl sr_codeOK sr_Γp sr_noSelfTail
    sr_tys rfl hc (vs := [.num 1, x, y]) (args := [a0, a1, a2]) (kf := 3) rfl rfl
    (fun j hj1 hj2 hj3 => by
      match j, hj1 with
      | 0, _ => exact h0
      | 1, _ => exact h1
      | 2, _ => exact h2) hinv
    (sr_eval x y) (sr_srcok x y h2.firstClassT) (fun g d hd => by simp [ObjSig, Pg0] at hd)
    (fun g d ps rt' hd => hd.elim (fun hd => by simp [SigT, Pg0] at hd)
      (fun hp _ _ => callSpecT_noPrim hp.1 rfl _ _ _))
    (fun k _ m g us v w c x _ _ _ _ hP => by simp [IProg.arity?, Pg0] at hP)
    (fun g ar h => by simp [IProg.arity?, Pg0] at h)
    (fun g d hd => by simp [ObjSig, Pg0] at hd) (fun g d hd => by simp [ObjSig, Pg0] at hd)
    (fun g d hd => by simp [ObjSig, Pg0] at hd) f

end PureVeirTest.SimScalarCfgNonVacuity
