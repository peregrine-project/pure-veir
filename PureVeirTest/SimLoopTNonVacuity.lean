import PureVeirTest.SimLoopUNonVacuity
import PureVeirTest.SimScalarCfgNonVacuity

/-!
# Non-vacuity of a self tail call with a scalar parameter (the control-flow simulation development)

A declaration written for this test:

`flip (t : UInt8) (x y : obj) : obj := cases t | Bool.false => return x
  | Bool.true => let z : UInt8 := 0; let r := flip z y x; return r`.

The self tail call passes the `UInt8` `z` and the two objects (`CodeOK.letSelf` at
`[.u 8, .obj, .obj]`); it is compiled to `br ^loop(z, y, x)`. `compileDecl_okLT` and
`compileDecl_loop_correctT`.
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof Veir Veir.Data

namespace PureVeirTest.SimLoopTNonVacuity

open PureVeirTest.SimNonVacuity PureVeirTest.SimCfgNonVacuity PureVeirTest.SimScalarCfgNonVacuity

def flName : Name := `PureVeirTest.SimLoopT.flip

def flZ : LetDecl .impure :=
  { fvarId := fv 4, binderName := `z, type := u8E, value := .lit (.uint8 0) }

def flR : LetDecl .impure :=
  { fvarId := fv 5, binderName := `r, type := objE,
    value := .fap flName #[.fvar (fv 4), .fvar (fv 2), .fvar (fv 1)] }

def flAlt : Code .impure := .let flZ <| .let flR <| .return (fv 5)

def flBody : Code .impure :=
  .cases (.mk ``Bool u8E (fv 3) #[.ctorAlt ciF (.return (fv 1)), .ctorAlt ciT flAlt])

def flip : Decl .impure :=
  { name := flName, levelParams := [], type := objE, params := #[tP, sbX, sbY],
    value := .code flBody, inlineAttr? := none }

def Pg3 : IProg := { decl? := fun n => if n = flName then some flip else none, prim? := fun _ => none }

def R3 : RtCtx := ⟨fun _ _ => 0, fun f => sym (mangle (nameStr f) ++ "._clo"),
  fun f => if f = flName then 3 else 0, NatRep.none, ObjKinds.none, false⟩

instance : NoKinds R3 := ⟨rfl, rfl⟩

/-- `t` and `z` are `UInt8`, the other variables objects. -/
def ΓF : Ctx := fun x => if x == fv 3 || x == fv 4 then some (.u 8) else some .obj

def flTys : List RTy := [.u 8, .obj, .obj]

theorem fl_codeOK : CodeOK R3 Pg3 (some (flip.name, flTys)) (fun _ => none) .obj ΓF flBody := by
  refine .casesU _ 8 rfl (by simp [scalarTypeNames, Cases.typeName]) ?_ ?_
  · intro j k h
    match j with
    | 0 => simp [flBody, Cases.alts, ctorTag?, ciF] at h; omega
    | 1 => simp [flBody, Cases.alts, ctorTag?, ciT] at h; omega
    | j + 2 => simp [flBody, Cases.alts] at h
  · intro j h
    match j, h with
    | 0, _ => exact .ret _ rfl
    | 1, _ =>
      refine .letLit _ _ (.uint8 0) 0 8 rfl rfl rfl rfl ?_
      refine .letSelf flR flName flTys _ rfl rfl rfl fun p hp => ?_
      simp [flTys] at hp
      rcases hp with rfl | rfl | rfl <;>
        exact ⟨fun x hx => by cases hx; rfl, fun h => absurd rfl (h _)⟩
    | j + 2, h => exact absurd h (by simp [Cases.alts])

theorem fl_tys : flip.params.toList.mapM (fun p => rtyOf p.type) = .ok flTys := rfl

theorem fl_Γp : ∀ j (h1 : j < flip.params.size) (h2 : j < flTys.length),
    ΓF flip.params[j].fvarId = some flTys[j] := by
  intro j h1 h2
  match j, h1 with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl

theorem fl_selfTail : hasSelfTail flip.name flBody = true := by
  simp [hasSelfTail, flBody, Cases.alts, flAlt, flip, Alt.getCode]
  rw [hasSelfTail.eq_def]
  first | rfl | decide | simp [fv, flName, flR, flZ]

theorem fl_scoped (k : Nat) : CodeScopedC
    { vars := foldVars (flip.params.toList.zip (((List.range' k flip.params.size).map (nm "l")).zip
      flTys)) ∅ } flBody := by
  refine .cases _ _ (by simp [flip, tP, sbX, sbY, foldVars, fv, Cases.discr, List.range'_succ, flTys]) fun j hj => ?_
  match j, hj with
  | 0, _ => exact .ret _ _ (by simp [flip, tP, sbX, sbY, foldVars, fv, List.range'_succ, flTys])
  | 1, _ =>
    refine .let _ _ _ (by simp [LetScopedC, LetScoped, flZ]) fun r1 _ e1 h1 _ => ?_
    refine .let _ _ _ (by
      simp [LetScopedC, LetScoped, ArgScoped, flR, flZ, h1, fv, flip, tP, sbX, sbY, foldVars,
        List.range'_succ, flTys]) fun r2 _ e2 h2 _ => ?_
    exact .ret _ _ (by simp [h2, flR, fv])
  | j + 2, hj => exact absurd hj (by simp [Cases.alts])

/-- `flip 0 a b = a`. -/
theorem fl_ret0 : ∀ (k : Nat) (a b w : IVal), callDecl Pg3 k flName [.num 0, a, b] = .ok w → w = a
  | 0, _, _, _, h => by simp [callDecl] at h
  | 1, _, _, _, h => by cases h
  | 2, _, _, _, h => by cases h
  | k + 3, a, b, w, h => by
    have e : callDecl Pg3 (k + 3) flName [.num 0, a, b] = .ok a := rfl
    rw [e] at h; cases h; rfl

theorem fl_srcok0 (n : Nat) (a b : IVal) (ha : IVal.FirstClass a) :
    SrcOK R3 Pg3 flName n [(fv 2, b), (fv 1, a), (fv 3, .num 0)] flBody := by
  cases n with
  | zero => trivial
  | succ n =>
    have hf : IEnv.find? [(fv 2, b), (fv 1, a), (fv 3, IVal.num 0)] (fv 3) = some (.num 0) := rfl
    simp only [flBody, SrcOK, Cases.discr, Cases.alts, Cases.typeName]
    rw [hf]
    refine ⟨NoKinds.noBit, fun w hw => .inr (.inl ⟨by simp [scalarTypeNames], 0, (Option.some.inj hw).symm⟩),
      fun t code ht hc => ?_⟩
    simp only [Option.bind_some, tagOf, Option.some.injEq] at ht
    subst ht
    have hl : altForTag [Alt.ctorAlt ciF (Code.return (fv 1)), Alt.ctorAlt ciT flAlt] 0 =
        some (.return (fv 1)) := rfl
    rw [hl] at hc; cases hc
    cases n with
    | zero => trivial
    | succ n => simp only [SrcOK]; exact fc_of_find rfl ha

theorem fl_srcok1 (n : Nat) (x y : IVal) (hx : IVal.FirstClass x) (hy : IVal.FirstClass y) :
    SrcOK R3 Pg3 flName n [(fv 2, y), (fv 1, x), (fv 3, .num 1)] flBody := by
  cases n with
  | zero => trivial
  | succ n =>
    have hf : IEnv.find? [(fv 2, y), (fv 1, x), (fv 3, IVal.num 1)] (fv 3) = some (.num 1) := rfl
    simp only [flBody, SrcOK, Cases.discr, Cases.alts, Cases.typeName]
    rw [hf]
    refine ⟨NoKinds.noBit, fun w hw => .inr (.inl ⟨by simp [scalarTypeNames], 1, (Option.some.inj hw).symm⟩),
      fun t code ht hc => ?_⟩
    simp only [Option.bind_some, tagOf, Option.some.injEq] at ht
    subst ht
    have hl : altForTag [Alt.ctorAlt ciF (Code.return (fv 1)), Alt.ctorAlt ciT flAlt] 1 =
        some flAlt := rfl
    rw [hl] at hc; cases hc
    unfold flAlt
    cases n with
    | zero => trivial
    | succ n =>
    simp only [SrcOK, flZ, LetFC, FvarOK]
    refine ⟨trivial, trivial, ⟨fun _ hn => by simp at hn, fun z hz => ?_⟩⟩
    have hz0 : z = .num 0 := by
      cases n with
      | zero => cases hz
      | succ n =>
        have e : evalLet Pg3 (n + 1) [(fv 2, y), (fv 1, x), (fv 3, IVal.num 1)] (.lit (.uint8 0)) =
            .ok (.num 0) := rfl
        rw [e] at hz; cases hz; rfl
    subst hz0
    cases n with
    | zero => trivial
    | succ n =>
    simp only [SrcOK, flR]
    refine ⟨fun v hv => ?_, trivial, fun args hargs _ vs hvs dd body hd hb => ?_, fun w hw => ?_⟩
    · simp at hv
      rcases hv with rfl | rfl | rfl
      · exact fc_of_find rfl trivial
      · exact fc_of_find rfl hy
      · exact fc_of_find rfl hx
    · cases hargs
      have e : argVals [(fv 4, IVal.num 0), (fv 2, y), (fv 1, x), (fv 3, IVal.num 1)]
          #[.fvar (fv 4), .fvar (fv 2), .fvar (fv 1)] = .ok [.num 0, y, x] := rfl
      rw [e] at hvs; cases hvs
      simp only [Pg3, if_pos] at hd; cases hd
      cases hb
      exact fl_srcok0 n y x hy
    · have hwy : w = y := by
        cases n with
        | zero => cases hw
        | succ n =>
          exact fl_ret0 n y x w (by
            have e : evalLet Pg3 (n + 1) [(fv 4, IVal.num 0), (fv 2, y), (fv 1, x), (fv 3, IVal.num 1)]
                (.fap flName #[.fvar (fv 4), .fvar (fv 2), .fvar (fv 1)]) =
                callDecl Pg3 n flName [.num 0, y, x] := rfl
            rw [← e]; exact hw)
      cases n with
      | zero => trivial
      | succ n =>
        simp only [SrcOK]
        intro u hu
        have e : IEnv.find? [(fv 5, w), (fv 4, IVal.num 0), (fv 2, y), (fv 1, x), (fv 3, IVal.num 1)]
            (fv 5) = some w := rfl
        rw [e] at hu; cases hu; rw [hwy]; exact hy

/-- The hypothesis on the source run is satisfiable. -/
example : callDecl Pg3 20 flName [.num 1, lf0, lf1] = .ok lf1 := rfl
where
  lf0 : IVal := .ctor ciLeaf [] []
  lf1 : IVal := .ctor ciNode [.ctor ciLeaf [] [], .ctor ciLeaf [] [], .ctor ciLeaf [] []] []

theorem fl_rar : ∀ g ar, Pg3.arity? g = some ar → R3.arity g = ar := by
  intro g ar h
  by_cases hg : g = flName
  · subst hg; simp [IProg.arity?, Pg3, flip] at h; simp [R3, ← h]
  · simp [IProg.arity?, Pg3, hg] at h

theorem fl_noObjSig {g : Name} {d : Decl .impure} (h : ObjSig Pg3 g d) : False := by
  obtain ⟨hd, -, hps, -⟩ := h
  simp only [Pg3] at hd
  split at hd
  · cases hd
    have := hps tP (by simp [flip])
    cases this
  · cases hd

/-- Non-vacuity of a self tail call with a scalar parameter: `compileDecl` succeeds on `flip`
    (loop mode, parameters `[i8, ptr, ptr]`), and on an `i8` argument `1` and pointers realising
    `x`, `y`, at every fuel at which the λpure call returns, the compiled function fails or returns
    a value realising the λpure result. -/
theorem flip_sim : ∃ fn ms', PureVeir.Compiler.compileDecl Pg3 {} flip = .ok (fn, ms') ∧
    ∀ (m : MemoryState) (a0 a1 a2 : RuntimeValue) (x y w : IVal) (kf : Nat),
      (∀ g d ps rt', FSig Pg3 g d ps rt' → ∀ j, j < kf → CallSpecT R3 Pg3 callA g ps rt' j) →
      HeapInv m →
      Rv R3 m (.u 8) (.num 1) a0 → Rv R3 m .obj x a1 → Rv R3 m .obj y a2 → GlobalsOK m →
      callDecl Pg3 kf flName [.num 1, x, y] = .ok w → ∀ f,
      OkOrFail (runFuncCFG Tm callA f fn #[a0, a1, a2] m) fun res => Extends m res.1 ∧
        HeapInv res.1 ∧ ∃ rv, res.2 = #[rv] ∧ Rv R3 res.1 .obj w rv := by
  obtain ⟨fn, ms', hc⟩ := compileDecl_okLT (Pg := Pg3) (ms := {}) (d := flip) rfl fl_codeOK fl_Γp
    fl_selfTail (show Pg3.decl? flName = some flip by simp [Pg3]) fl_tys rfl fl_scoped
  refine ⟨fn, ms', hc, fun m a0 a1 a2 x y w kf hcsT hinv h0 h1 h2 hpm hsrc f => ?_⟩
  exact compileDecl_loop_correctT (T := Tm) (call := callA) (R := R3) (pa := default) rfl
    (fun a m => by simp [callA]) (sg := .signless) rfl rfl rfl rfl rfl fl_codeOK fl_Γp fl_selfTail
    (show Pg3.decl? flName = some flip by simp [Pg3]) fl_tys rfl hc (vs := [.num 1, x, y])
    (args := [a0, a1, a2]) (kf := kf) rfl rfl
    (fun j hj1 hj2 hj3 => by
      match j, hj1 with
      | 0, _ => exact h0
      | 1, _ => exact h1
      | 2, _ => exact h2) hinv hsrc
    (fl_srcok1 kf x y h1.firstClass h2.firstClass)
    (fun g d hd => (fl_noObjSig hd).elim)
    hcsT
    (fun k _ m g us v w c x _ _ _ _ _ _ => Or.inl ⟨none, by unfold callA; split <;> rfl⟩)
    fl_rar (fun g d hd => (fl_noObjSig hd).elim) (fun g d hd => (fl_noObjSig hd).elim)
    (papMem_of_globalsOK hpm) f

end PureVeirTest.SimLoopTNonVacuity
