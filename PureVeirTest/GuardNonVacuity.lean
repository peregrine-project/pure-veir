import PureVeirTest.MainNonVacuity

/-!
# The guard of the model on a corpus program

The model `knotCall`/`knotCallC` runs a function only when `CallGuard` holds; its source part asks
`SrcOK` of the callee's body for every λpure argument list related to the arguments on which the
call returns. For `Cases.isRed_t` that part holds for every declaration and every argument list
(`call_srcOK`), so at the calls of this program the guard reduces to the global objects of the
memory and the conformance of the arguments (`call_guard`).

The same holds for `More.joinShared_t` (`rec_srcOK`, `rec_guard`): a recursive `add` that cases on
an object argument, projects the field of the successor, and calls itself in non-tail position,
and `joinShared`, which cases on two `UInt8` arguments. The guard quantifies over every λpure
argument list related to the arguments by `Rv`; `add`'s discriminant is then a constructor whose
fields are first-class (`rv_fields1`) or the number `0` (the alias of `LN.z`), which `SrcOK`'s
`num 0` disjunct admits.

And for the written closure program `dsW` (`w_srcOK`, `w_guard`): `main` builds a partial
application of `kc` and applies it, so `SrcOK` asks `FvarOK` (the chain of applications is
well-formed) besides the first-class conditions.
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof Veir Veir.Data

namespace PureVeirTest.GuardNonVacuity

open PureVeirTest.MainNonVacuity

theorem fc_litVal (l : LitValue) : IVal.FirstClass (litVal l) := by cases l <;> trivial

theorem evalLet_lit {Pg : IProg} {n : Nat} {ρ : IEnv} {l : LitValue} {v : IVal}
    (h : evalLet Pg n ρ (.lit l) = .ok v) : v = litVal l := by
  match n, h with
  | 0, h => simp [evalLet] at h
  | n + 1, h => simp [evalLet] at h; exact h.symm

theorem evalLet_fap {Pg : IProg} {n : Nat} {ρ : IEnv} {f : Name} {args : Array (Arg .impure)}
    {v : IVal} (h : evalLet Pg n ρ (.fap f args) = .ok v) : ∃ k vs, callDecl Pg k f vs = .ok v := by
  match n, h with
  | 0, h => simp [evalLet] at h
  | n + 1, h =>
    simp only [evalLet] at h
    cases hv : argVals ρ args with
    | ok vs => rw [hv] at h; exact ⟨n, vs, h⟩
    | stuck => rw [hv] at h; cases h
    | timeout => rw [hv] at h; cases h

/-- `let x := lit; return x` has `SrcOK`. -/
theorem srcOK_let_lit {R : RtCtx} [NoKinds R] {Pg : IProg} {self : Name} {d : LetDecl .impure} {l : LitValue}
    (hd : d.value = .lit l) : ∀ n ρ, SrcOK R Pg self n ρ (.let d (.return d.fvarId)) := by
  intro n ρ
  match n with
  | 0 => trivial
  | n + 1 =>
    rw [SrcOK]
    refine ⟨?_, ?_, ?_, fun v hv => ?_⟩
    · rw [hd]; trivial
    · rw [hd]; trivial
    · intro args h _; rw [hd] at h; cases h
    match n with
    | 0 => trivial
    | n + 1 =>
      rw [SrcOK]
      intro v' hv'
      simp [IEnv.find?] at hv'
      rw [hd] at hv
      rw [← hv', evalLet_lit hv]; exact fc_litVal l

/-- `let y := fap f args; return y` has `SrcOK` when the arguments are first-class, `f` is not the
    declaration itself, and the results of `f` are first-class. -/
theorem srcOK_let_fap {R : RtCtx} [NoKinds R] {Pg : IProg} {self f : Name} {d : LetDecl .impure}
    {args : Array (Arg .impure)} (hd : d.value = .fap f args) (hne : f ≠ self)
    (hres : ∀ n vs v, callDecl Pg n f vs = .ok v → IVal.FirstClass v) :
    ∀ n ρ, ArgsFC ρ args → SrcOK R Pg self n ρ (.let d (.return d.fvarId)) := by
  intro n ρ hfc
  match n with
  | 0 => trivial
  | n + 1 =>
    rw [SrcOK]
    refine ⟨?_, ?_, ?_, fun v hv => ?_⟩
    · rw [hd]; exact hfc
    · rw [hd]; trivial
    · intro args' h _; rw [hd] at h; injection h with h1; exact absurd h1 hne
    match n with
    | 0 => trivial
    | n + 1 =>
      rw [SrcOK]
      intro v' hv'
      simp [IEnv.find?] at hv'
      rw [hd] at hv
      obtain ⟨k, vs, hc⟩ := evalLet_fap hv
      rw [← hv']; exact hres _ _ _ hc

/-- The value of `let x := v; return x`. -/
theorem evalCode_let_ret {Pg : IProg} {n : Nat} {ρ : IEnv} {d : LetDecl .impure} {w : IVal}
    (h : evalCode Pg n ρ (.let d (.return d.fvarId)) = .ok w) :
    ∃ n', evalLet Pg n' ρ d.value = .ok w := by
  obtain ⟨n', v, rfl, hl, hk⟩ := evalCode_let_inv h
  match n', hk with
  | 0, hk => simp [evalCode] at hk
  | n'' + 1, hk =>
    simp [evalCode, IEnv.find?, PureVeir.Res.ofOption] at hk
    subst hk; exact ⟨_, hl⟩

/-! ## `Cases.isRed_t` -/

abbrev P : IProg := IProg.ofDecls dsCall
def g0 : Name := `PureVeirTest.Regress.cases.Cases.isRed_t._closed_0
def g1 : Name := `PureVeirTest.Regress.cases.Cases.isRed_t
def g2 : Name := `PureVeirTest.Regress.cases.Cases.isRed

theorem altForTag_mem {alts : List (Alt .impure)} {t : Nat} {code : Code .impure}
    (h : altForTag alts t = some code) : ∃ a ∈ alts, a.getCode = code := by
  unfold altForTag Option.orElse at h
  split at h
  · rename_i c hc
    cases h
    obtain ⟨a, ha, hfa⟩ := List.exists_of_findSome?_eq_some hc
    refine ⟨a, ha, ?_⟩
    cases a with
    | ctorAlt i c' _ => simp at hfa; obtain ⟨-, rfl⟩ := hfa; rfl
    | default c' => simp at hfa
    | alt _ _ _ h' => cases h'
  · obtain ⟨a, ha, hfa⟩ := List.exists_of_findSome?_eq_some h
    refine ⟨a, ha, ?_⟩
    cases a with
    | ctorAlt i c' _ => simp at hfa
    | default c' => simp at hfa; exact hfa
    | alt _ _ _ h' => cases h'

theorem decl_g2 : P.decl? g2 = some dsCall[2] := rfl
theorem decl_g0 : P.decl? g0 = some dsCall[0] := rfl
theorem decl_g1 : P.decl? g1 = some dsCall[1] := rfl

def isRedBody : Code .impure := match dsCall[2].value with
  | .code b => b
  | _ => .return default
theorem hb2 : dsCall[2].value = .code isRedBody := rfl
def isRedCs : Cases .impure := match isRedBody with
  | .cases cs => cs
  | _ => default
theorem hcs2 : isRedBody = .cases isRedCs := rfl

/-- The alternatives of `isRed`: each is `let x := lit; return x`. -/
theorem isRed_alts : ∀ a ∈ isRedCs.alts.toList, ∃ (d : LetDecl .impure) (l : LitValue),
    a.getCode = .let d (.return d.fvarId) ∧ d.value = .lit l := by
  intro a ha
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  have hlen : isRedCs.alts.toList.length = 2 := rfl
  match i, hi with
  | 0, _ => exact ⟨_, _, rfl, rfl⟩
  | 1, _ => exact ⟨_, _, rfl, rfl⟩
  | i + 2, hi => omega

theorem isRed_fc : ∀ n vs v, callDecl P n g2 vs = .ok v → IVal.FirstClass v := by
  intro n vs v h
  obtain ⟨n', -, -, he⟩ := callDecl_inv' decl_g2 hb2 h
  rw [hcs2] at he
  obtain ⟨kf1, v1, t1, code, hkf1, hfind1, htag1, halt, hc⟩ := evalCode_cases_inv he
  obtain ⟨a, ha, rfl⟩ := altForTag_mem halt
  obtain ⟨d, l, hd, hdl⟩ := isRed_alts a ha
  rw [hd] at hc
  obtain ⟨k, hk⟩ := evalCode_let_ret hc
  rw [hdl] at hk
  rw [evalLet_lit hk]; exact fc_litVal l

def c0Body : Code .impure := match dsCall[0].value with
  | .code b => b
  | _ => .return default
theorem hb0 : dsCall[0].value = .code c0Body := rfl
def c0d1 : LetDecl .impure := match c0Body with | .let d _ => d | _ => default
def c0k1 : Code .impure := match c0Body with | .let _ k => k | _ => .return default
theorem hc0 : c0Body = .let c0d1 c0k1 := rfl
def c0d2 : LetDecl .impure := match c0k1 with | .let d _ => d | _ => default
theorem hk1 : c0k1 = .let c0d2 (.return c0d2.fvarId) := rfl
theorem hv1 : c0d1.value = .lit (.uint8 2) := rfl
theorem hv2 : c0d2.value = .fap g2 #[.fvar c0d1.fvarId] := rfl

def tBody : Code .impure := match dsCall[1].value with
  | .code b => b
  | _ => .return default
theorem hb1 : dsCall[1].value = .code tBody := rfl
def te1 : LetDecl .impure := match tBody with | .let d _ => d | _ => default
theorem ht1 : tBody = .let te1 (.return te1.fvarId) := rfl
theorem htv : te1.value = .fap g0 #[] := rfl

theorem g2_ne_g0 : g2 ≠ g0 := by simp [g0, g2]
theorem g0_ne_g1 : g0 ≠ g1 := by simp [g0, g1]

theorem closed0_fc : ∀ n vs v, callDecl P n g0 vs = .ok v → IVal.FirstClass v := by
  intro n vs v h
  obtain ⟨n', -, -, he⟩ := callDecl_inv' decl_g0 hb0 h
  rw [hc0] at he
  obtain ⟨k, v1, -, -, hk⟩ := evalCode_let_inv he
  rw [hk1] at hk
  obtain ⟨k', hl⟩ := evalCode_let_ret hk
  rw [hv2] at hl
  obtain ⟨k'', vs', hc⟩ := evalLet_fap hl
  exact isRed_fc _ _ _ hc

theorem fc_find_lit {ρ : IEnv} {x : FVarId} {v : IVal} {n : Nat} {l : LitValue} {Pg : IProg}
    (hv : evalLet Pg n ρ (.lit l) = .ok v) : ∀ v', IEnv.find? ((x, v) :: ρ) x = some v' →
      IVal.FirstClass v' := by
  intro v' hv'
  simp [IEnv.find?] at hv'
  rw [← hv', evalLet_lit hv]; exact fc_litVal l

/-- **`SrcOK` of every declaration of `isRed_t`**, for every argument list on which the call
    returns: the source part of the model's guard. -/
theorem call_srcOK (R : RtCtx) [NoKinds R] : ∀ (g : Name) (d : Decl .impure) (body : Code .impure)
    (ps : List RTy) (rt : RTy) (n : Nat) (vs : List IVal) (w : IVal), SigT P g d ps rt →
    d.value = .code body → callDecl P n g vs = .ok w →
    SrcOK R P g n (bindParams [] (declParams d) vs) body := by
  intro g d body ps rt n vs w hsig hb hcd
  obtain ⟨hd, -⟩ := hsig
  obtain ⟨hmem, rfl⟩ := IProg.ofDecls_decl hd
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
  have hlen : dsCall.length = 3 := rfl
  match i, hi with
  | 0, _ =>
    rw [hb0] at hb; cases hb
    match n with
    | 0 => trivial
    | n + 1 =>
      rw [hc0, SrcOK]
      refine ⟨?_, ?_, ?_, fun v hv => ?_⟩
      · rw [hv1]; trivial
      · rw [hv1]; trivial
      · intro args h _; rw [hv1] at h; cases h
      rw [hk1]
      rw [hv1] at hv
      refine srcOK_let_fap hv2 g2_ne_g0 isRed_fc n _ ?_
      intro a ha
      simp at ha; subst ha
      exact fc_find_lit hv
  | 1, _ =>
    rw [hb1] at hb; cases hb
    rw [ht1]
    exact srcOK_let_fap htv g0_ne_g1 closed0_fc n _ (fun a ha => by simp at ha)
  | 2, _ =>
    rw [hb2] at hb; cases hb
    match n with
    | 0 => trivial
    | n + 1 =>
      obtain ⟨n', hn', -, he⟩ := callDecl_inv' decl_g2 hb2 hcd
      cases hn'
      rw [hcs2] at he
      obtain ⟨kf1, v1, t1, code1, hkf1, hfind1, htag1, halt1, hc1⟩ := evalCode_cases_inv he
      rw [hcs2, SrcOK]
      refine ⟨NoKinds.noBit, fun v hv => ?_, fun t code ht hc => ?_⟩
      · rw [hfind1] at hv; cases hv
        cases v1 with
        | ctor i os sc => exact .inl ⟨i, os, sc, rfl, NoKinds.plain i⟩
        | num k => exact .inr (.inl ⟨by simp [isRedCs, isRedBody, dsCall, scalarTypeNames, Cases.typeName], k, rfl⟩)
        | _ => simp [tagOf] at htag1
      · obtain ⟨a, ha, rfl⟩ := altForTag_mem hc
        obtain ⟨d', l, hd', hdl⟩ := isRed_alts a ha
        rw [hd']
        exact srcOK_let_lit hdl n _
  | i + 3, hi => omega

/-- At the calls of `isRed_t`, the model's guard reduces to the global objects of the memory and
    the conformance of the arguments. -/
theorem call_guard (T : MTy → TypeAttr) (R : RtCtx) [NoKinds R] (fn : MFunc) (s : ByteArray)
    (a : Array RuntimeValue) (m : MemoryState) (hg : GlobalsOK m) (hf : ArgsFitM T fn a) :
    CallGuard T R P fn s a m :=
  ⟨hg, hf, fun g d body ps rt n vs w hs _ hb _ hc => call_srcOK R g d body ps rt n vs w hs hb hc⟩

/-! ## Generic lemmas for the second program -/

theorem evalCode_ret {Pg : IProg} {n : Nat} {ρ : IEnv} {x : FVarId} {w : IVal}
    (h : evalCode Pg n ρ (.return x) = .ok w) : ρ.find? x = some w := by
  match n, h with
  | 0, h => simp [evalCode] at h
  | n + 1, h =>
    simp only [evalCode] at h
    cases hx : ρ.find? x with
    | none => rw [hx] at h; cases h
    | some v => rw [hx] at h; cases h; rfl

theorem evalLet_ctor {Pg : IProg} {n : Nat} {ρ : IEnv} {i : CtorInfo} {args : Array (Arg .impure)}
    {v : IVal} (h : evalLet Pg n ρ (.ctor i args) = .ok v) : ∃ os sc, v = .ctor i os sc := by
  match n, h with
  | 0, h => simp [evalLet] at h
  | n + 1, h =>
    simp only [evalLet] at h
    cases hv : argVals ρ args with
    | ok vs =>
      rw [hv] at h
      simp only [PureVeir.Res.bind_ok] at h
      split at h
      · cases h; exact ⟨_, _, rfl⟩
      · cases h
    | stuck => rw [hv] at h; cases h
    | timeout => rw [hv] at h; cases h

theorem evalLet_oproj {Pg : IProg} {n : Nat} {ρ : IEnv} {i : Nat} {x : FVarId} {v : IVal}
    (h : evalLet Pg n ρ (.oproj i x) = .ok v) :
    ∃ ci os sc, ρ.find? x = some (.ctor ci os sc) ∧ os[i]? = some v := by
  match n, h with
  | 0, h => simp [evalLet] at h
  | n + 1, h =>
    simp only [evalLet] at h
    split at h
    · rename_i ci os sc hx
      refine ⟨ci, os, sc, hx, ?_⟩
      cases ho : os[i]? with
      | none => rw [ho] at h; simp [PureVeir.Res.ofOption] at h
      | some u => rw [ho] at h; simp [PureVeir.Res.ofOption] at h; rw [h]
    · cases h

theorem argVals_fc {ρ : IEnv} {args : Array (Arg .impure)} {vs : List IVal}
    (hfc : ArgsFC ρ args) (h : argVals ρ args = .ok vs) : ∀ u ∈ vs, IVal.FirstClass u := by
  intro u hu
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hu
  obtain ⟨hl, hg⟩ := argVals_get h
  have hk' : k < args.size := by rw [← hl]; exact hk
  have ha := hg k hk' hk
  have hm : args[k] ∈ args.toList := by simp
  have hf := hfc _ hm
  revert ha hf
  cases args[k] with
  | fvar x =>
    intro ha hf
    simp only [argVal] at ha
    cases hx : IEnv.find? ρ x with
    | none => rw [hx] at ha; simp [PureVeir.Res.ofOption] at ha
    | some u' =>
      rw [hx] at ha; simp [PureVeir.Res.ofOption] at ha
      rw [← ha]; exact hf u' hx
  | erased => intro ha _; simp [argVal] at ha; rw [← ha]; trivial
  | type _ => intro ha _; simp [argVal] at ha; rw [← ha]; trivial

theorem find_cons_ne {ρ : IEnv} {x y : FVarId} {v : IVal} (h : x ≠ y) :
    IEnv.find? ((x, v) :: ρ) y = ρ.find? y := by
  have hb : (x == y) = false := beq_false_of_ne h
  simp only [IEnv.find?, List.find?, hb]

theorem find_cons_eq {ρ : IEnv} {x : FVarId} {v : IVal} : IEnv.find? ((x, v) :: ρ) x = some v := by
  simp [IEnv.find?, List.find?]

theorem find_bindParams_mem : ∀ {ps : List FVarId} {vs : List IVal} {x : FVarId} {w : IVal},
    IEnv.find? (bindParams [] ps vs) x = some w → w ∈ vs := by
  intro ps vs x w h
  simp only [IEnv.find?, bindParams, List.append_nil, Option.map_eq_some_iff] at h
  obtain ⟨⟨y, u⟩, hf, rfl⟩ := h
  have hm := List.mem_of_find?_eq_some hf
  rw [List.mem_reverse] at hm
  exact (List.of_mem_zip hm).2

/-- The fields of a constructor that `Rv` relates are first-class. -/
def Fields1 (v : IVal) : Prop := ∀ ci os sc, v = .ctor ci os sc → ∀ o ∈ os, IVal.FirstClass o

theorem rObj_fc {R : RtCtx} [NoKinds R] {m : MemoryState} {v : IVal} {a : Nat} (h : RObj R m v a) :
    IVal.FirstClass v := by
  cases v <;> simp_all [RObj, IVal.FirstClass]

theorem rv_fields1 {R : RtCtx} [NoKinds R] {m : MemoryState} {t : RTy} {v : IVal} {rv : RuntimeValue}
    (h : Rv R m t v rv) : Fields1 v := by
  intro ci os sc hv o ho
  subst hv
  match t, rv, h with
  | .obj, .addr (.val p), h =>
    simp only [Rv, RObj_ctorN] at h
    rcases h with ⟨-, -, -, rfl, -⟩ | ⟨-, -, -, hf, -⟩
    · cases ho
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ho
      obtain ⟨q, -, hq⟩ := (RFields_iff os _).mp hf k hk
      exact rObj_fc hq
  | .u w, .int w' (.val b), h => simp [Rv] at h

theorem rvListT_fields1 {R : RtCtx} [NoKinds R] {m : MemoryState} {ts : List RTy} {vs : List IVal}
    {rvs : List RuntimeValue} (h : RvListT R m ts vs rvs) : ∀ v ∈ vs, Fields1 v := by
  intro v hv
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
  exact rv_fields1 (h.2.2 j hj (by rw [← h.1]; exact hj) (by rw [h.2.1]; exact hj))

/-! ## `More.joinShared_t` -/

abbrev P2 : IProg := IProg.ofDecls dsRec

def bodyOf (d : Decl .impure) : Code .impure := match d.value with
  | .code b => b
  | _ => .return default
def letD : Code .impure → LetDecl .impure
  | .let d _ => d
  | _ => default
def letK : Code .impure → Code .impure
  | .let _ k => k
  | c => c
def casesC : Code .impure → Cases .impure
  | .cases c => c
  | _ => default

def nAdd : Name := `PureVeirTest.Regress.lcnf.More.add
theorem decl_add : P2.decl? nAdd = some dsRec[3] := rfl
def B3 : Code .impure := bodyOf dsRec[3]
theorem hb3 : dsRec[3].value = .code B3 := rfl
def C3 : Cases .impure := casesC B3
theorem hC3 : B3 = .cases C3 := rfl
def pB : FVarId := dsRec[3].params[1]!.fvarId
def S3 : Code .impure := match C3.alts[1]! with
  | .ctorAlt _ c _ => c
  | _ => .return default
def d31 : LetDecl .impure := letD S3
def d32 : LetDecl .impure := letD (letK S3)
def d33 : LetDecl .impure := letD (letK (letK S3))
theorem hS3 : S3 = .let d31 (.let d32 (.let d33 (.return d33.fvarId))) := rfl
theorem hd31 : d31.value = .oproj 0 C3.discr := rfl
theorem hd32 : d32.value = .fap nAdd #[.fvar d31.fvarId, .fvar pB] := rfl
theorem hd33 : ∃ ci, d33.value = .ctor ci #[.fvar d32.fvarId] := ⟨_, rfl⟩
theorem alt3_tag {t : Nat} {code : Code .impure} (h : altForTag C3.alts.toList t = some code) :
    (t = 0 ∧ code = .return pB) ∨ (t = 1 ∧ code = S3) := by
  have hl : C3.alts.toList = [C3.alts[0]!, C3.alts[1]!] := rfl
  rw [hl] at h
  have h0 : C3.alts[0]! = .ctorAlt ⟨`PureVeirTest.Regress.lcnf.More.LN.z, 0, 0, 0, 0⟩ (.return pB) := rfl
  have h1 : C3.alts[1]! = .ctorAlt ⟨`PureVeirTest.Regress.lcnf.More.LN.s, 1, 1, 0, 0⟩ S3 := rfl
  rw [h0, h1] at h
  unfold altForTag at h
  simp [List.findSome?, Option.orElse] at h
  by_cases e0 : 0 = t
  · subst e0; simp at h; exact .inl ⟨rfl, h.symm⟩
  · by_cases e1 : 1 = t
    · subst e1; simp at h; exact .inr ⟨rfl, h.symm⟩
    · simp [e0, e1] at h

theorem evalLet_fap' {Pg : IProg} {n : Nat} {ρ : IEnv} {f : Name} {args : Array (Arg .impure)}
    {v : IVal} (h : evalLet Pg n ρ (.fap f args) = .ok v) :
    ∃ k vs, argVals ρ args = .ok vs ∧ callDecl Pg k f vs = .ok v := by
  match n, h with
  | 0, h => simp [evalLet] at h
  | n + 1, h =>
    simp only [evalLet] at h
    cases hv : argVals ρ args with
    | ok vs => rw [hv] at h; exact ⟨n, vs, rfl, h⟩
    | stuck => rw [hv] at h; cases h
    | timeout => rw [hv] at h; cases h

theorem fv_ne {a b : Nat} (h : a ≠ b) : (⟨.num `_uniq a⟩ : FVarId) ≠ ⟨.num `_uniq b⟩ := by
  intro e; injection e with e; injection e with _ e; exact h e

theorem n31B : d31.fvarId ≠ pB := fv_ne (a := 268) (b := 236) (by decide)

theorem add_fc {n : Nat} {vs : List IVal} {w : IVal} (h : callDecl P2 n nAdd vs = .ok w)
    (hfc : ∀ u ∈ vs, IVal.FirstClass u) : IVal.FirstClass w := by
  obtain ⟨n', -, -, he⟩ := callDecl_inv' decl_add hb3 h
  rw [hC3] at he
  obtain ⟨kf, v0, t0, code, -, -, -, halt, hc⟩ := evalCode_cases_inv he
  rcases alt3_tag halt with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact hfc _ (find_bindParams_mem (evalCode_ret hc))
  · rw [hS3] at hc
    obtain ⟨k1, v1, -, -, hc⟩ := evalCode_let_inv hc
    obtain ⟨k2, v2, -, -, hc⟩ := evalCode_let_inv hc
    obtain ⟨k3, v3, -, h3, hc⟩ := evalCode_let_inv hc
    have := evalCode_ret hc
    rw [find_cons_eq] at this; cases this
    obtain ⟨ci, hci⟩ := hd33
    rw [hci] at h3
    obtain ⟨os, sc, rfl⟩ := evalLet_ctor h3
    trivial

/-- `SrcOK` of `add` for every returning call on first-class arguments whose constructor fields
    are first-class. -/
theorem add_srcOK (R : RtCtx) [NoKinds R] {n : Nat} {vs : List IVal} {w : IVal}
    (hcd : callDecl P2 n nAdd vs = .ok w) (hfc : ∀ u ∈ vs, IVal.FirstClass u)
    (hf1 : ∀ u ∈ vs, Fields1 u) :
    SrcOK R P2 nAdd n (bindParams [] (declParams dsRec[3]) vs) B3 := by
  obtain ⟨n', rfl, -, he⟩ := callDecl_inv' decl_add hb3 hcd
  rw [hC3] at he ⊢
  obtain ⟨kf, v0, t0, code0, rfl, hfind0, htag0, halt0, hc0⟩ := evalCode_cases_inv he
  have hv0 : (∃ ci os sc, v0 = .ctor ci os sc) ∨ v0 = .num 0 := by
    rcases alt3_tag halt0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases v0 with
      | ctor ci os sc => exact .inl ⟨ci, os, sc, rfl⟩
      | num k => simp [tagOf] at htag0; exact .inr (by rw [htag0])
      | _ => simp [tagOf] at htag0
    · rw [hS3] at hc0
      obtain ⟨k1, v1, -, h1, -⟩ := evalCode_let_inv hc0
      rw [hd31] at h1
      obtain ⟨ci, os, sc, hx, -⟩ := evalLet_oproj h1
      rw [hfind0] at hx; cases hx
      exact .inl ⟨_, _, _, rfl⟩
  have hv0fc : IVal.FirstClass v0 := hfc _ (find_bindParams_mem hfind0)
  have hv0f : Fields1 v0 := hf1 _ (find_bindParams_mem hfind0)
  rw [SrcOK]
  refine ⟨NoKinds.noBit, fun v hv => ?_, fun t code ht hc => ?_⟩
  · rw [hfind0] at hv; cases hv
    rcases hv0 with ⟨ci, os, sc, rfl⟩ | rfl
    · exact .inl ⟨ci, os, sc, rfl, NoKinds.plain ci⟩
    · exact .inr (.inr (.inl ⟨0, rfl⟩))
  rcases alt3_tag hc with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · rw [SrcOK]; intro v hv
    exact hfc _ (find_bindParams_mem hv)
  rw [hS3, SrcOK]
  refine ⟨?_, ?_, ?_, fun v1 h1 => ?_⟩
  · rw [hd31]; intro v hv; rw [hfind0] at hv; cases hv; exact hv0fc
  · rw [hd31]; exact NoKinds.varPlain _ _
  · intro args h; rw [hd31] at h; cases h
  have hv1 : IVal.FirstClass v1 := by
    rw [hd31] at h1
    obtain ⟨ci, os, sc, hx, ho⟩ := evalLet_oproj h1
    rw [hfind0] at hx; cases hx
    exact hv0f _ _ _ rfl _ (List.mem_of_getElem? ho)
  rcases kf with _ | kf
  · trivial
  rw [SrcOK]
  have hargs : ArgsFC ((d31.fvarId, v1) :: bindParams [] (declParams dsRec[3]) vs)
      #[.fvar d31.fvarId, .fvar pB] := by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · intro v hv; rw [find_cons_eq] at hv; cases hv; exact hv1
    · intro v hv; rw [find_cons_ne n31B] at hv; exact hfc _ (find_bindParams_mem hv)
  refine ⟨?_, ?_, ?_, fun v2 h2 => ?_⟩
  · rw [hd32]; exact hargs
  · rw [hd32]; trivial
  · intro args _ hk; cases hk
  have hv2 : IVal.FirstClass v2 := by
    rw [hd32] at h2
    obtain ⟨k, vs', hav, hc'⟩ := evalLet_fap' h2
    exact add_fc hc' (argVals_fc hargs hav)
  rcases kf with _ | kf
  · trivial
  obtain ⟨ci, hci⟩ := hd33
  rw [SrcOK]
  refine ⟨?_, ?_, ?_, fun v3 h3 => ?_⟩
  · rw [hci]; intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    subst ha; intro v hv; rw [find_cons_eq] at hv; cases hv; exact hv2
  · rw [hci]; exact NoKinds.plain _
  · intro args h; rw [hci] at h; cases h
  rcases kf with _ | kf
  · trivial
  rw [SrcOK]; intro v hv; rw [find_cons_eq] at hv; cases hv
  rw [hci] at h3; obtain ⟨os, sc, rfl⟩ := evalLet_ctor h3; trivial

/-- `let y := fap f args; return y` with results of `f` first-class on first-class arguments. -/
theorem srcOK_let_fap2 {R : RtCtx} [NoKinds R] {Pg : IProg} {self f : Name} {d : LetDecl .impure}
    {args : Array (Arg .impure)} (hd : d.value = .fap f args) (hne : f ≠ self)
    (hres : ∀ n vs v, (∀ u ∈ vs, IVal.FirstClass u) → callDecl Pg n f vs = .ok v →
      IVal.FirstClass v) :
    ∀ n ρ, ArgsFC ρ args → SrcOK R Pg self n ρ (.let d (.return d.fvarId)) := by
  intro n ρ hfc
  rcases n with _ | n
  · trivial
  rw [SrcOK]
  refine ⟨?_, ?_, ?_, fun v hv => ?_⟩
  · rw [hd]; exact hfc
  · rw [hd]; trivial
  · intro args' h _; rw [hd] at h; injection h with h1; exact absurd h1 hne
  rcases n with _ | n
  · trivial
  rw [SrcOK]
  intro v' hv'
  rw [find_cons_eq] at hv'; cases hv'
  rw [hd] at hv
  obtain ⟨k, vs, hav, hc⟩ := evalLet_fap' hv
  exact hres _ _ _ (argVals_fc hfc hav) hc

/-! ### `n1._closed_0`, `n1` -/

def nN1c : Name := `PureVeirTest.Regress.lcnf.More.n1._closed_0
def nN1 : Name := `PureVeirTest.Regress.lcnf.More.n1
theorem decl_n1c : P2.decl? nN1c = some dsRec[0] := rfl
theorem decl_n1 : P2.decl? nN1 = some dsRec[2] := rfl
def B0 : Code .impure := bodyOf dsRec[0]
theorem hb0' : dsRec[0].value = .code B0 := rfl
def d01 : LetDecl .impure := letD B0
def d02 : LetDecl .impure := letD (letK B0)
theorem hB0 : B0 = .let d01 (.let d02 (.return d02.fvarId)) := rfl
theorem hd01 : ∃ ci, d01.value = .ctor ci #[] := ⟨_, rfl⟩
theorem hd02 : ∃ ci, d02.value = .ctor ci #[.fvar d01.fvarId] := ⟨_, rfl⟩

theorem n1c_fc : ∀ n vs v, callDecl P2 n nN1c vs = .ok v → IVal.FirstClass v := by
  intro n vs v h
  obtain ⟨n', -, -, he⟩ := callDecl_inv' decl_n1c hb0' h
  rw [hB0] at he
  obtain ⟨k1, v1, -, -, he⟩ := evalCode_let_inv he
  obtain ⟨k2, v2, -, h2, he⟩ := evalCode_let_inv he
  have := evalCode_ret he
  rw [find_cons_eq] at this; cases this
  obtain ⟨ci, hci⟩ := hd02
  rw [hci] at h2; obtain ⟨os, sc, rfl⟩ := evalLet_ctor h2; trivial

def B2 : Code .impure := bodyOf dsRec[2]
theorem hb2' : dsRec[2].value = .code B2 := rfl
def d21 : LetDecl .impure := letD B2
theorem hB2 : B2 = .let d21 (.return d21.fvarId) := rfl
theorem hd21 : d21.value = .fap nN1c #[] := rfl

theorem n1_fc : ∀ n vs v, callDecl P2 n nN1 vs = .ok v → IVal.FirstClass v := by
  intro n vs v h
  obtain ⟨n', -, -, he⟩ := callDecl_inv' decl_n1 hb2' h
  rw [hB2] at he
  obtain ⟨k, hk⟩ := evalCode_let_ret he
  rw [hd21] at hk
  obtain ⟨k', vs', hc⟩ := evalLet_fap hk
  exact n1c_fc _ _ _ hc

theorem n1c_srcOK (R : RtCtx) [NoKinds R] (n : Nat) (ρ : IEnv) : SrcOK R P2 nN1c n ρ B0 := by
  obtain ⟨c1, hc1⟩ := hd01
  obtain ⟨c2, hc2⟩ := hd02
  rw [hB0]
  rcases n with _ | n
  · trivial
  rw [SrcOK]
  refine ⟨?_, ?_, ?_, fun v1 h1 => ?_⟩
  · rw [hc1]; intro a ha; simp at ha
  · rw [hc1]; exact NoKinds.plain _
  · intro args h; rw [hc1] at h; cases h
  rcases n with _ | n
  · trivial
  rw [SrcOK]
  refine ⟨?_, ?_, ?_, fun v2 h2 => ?_⟩
  · rw [hc2]; intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    subst ha; intro v hv; rw [find_cons_eq] at hv; cases hv
    rw [hc1] at h1; obtain ⟨os, sc, rfl⟩ := evalLet_ctor h1; trivial
  · rw [hc2]; exact NoKinds.plain _
  · intro args h; rw [hc2] at h; cases h
  rcases n with _ | n
  · trivial
  rw [SrcOK]; intro v hv; rw [find_cons_eq] at hv; cases hv
  rw [hc2] at h2; obtain ⟨os, sc, rfl⟩ := evalLet_ctor h2; trivial

theorem n1c_ne_n1 : nN1c ≠ nN1 := by simp [nN1c, nN1]

theorem n1_srcOK (R : RtCtx) [NoKinds R] (n : Nat) (ρ : IEnv) : SrcOK R P2 nN1 n ρ B2 := by
  rw [hB2]; exact srcOK_let_fap hd21 n1c_ne_n1 n1c_fc n ρ (fun a ha => by simp at ha)

/-! ### `joinShared` -/

def nJs : Name := `PureVeirTest.Regress.lcnf.More.joinShared
theorem decl_js : P2.decl? nJs = some dsRec[5] := rfl
def B5 : Code .impure := bodyOf dsRec[5]
theorem hb5 : dsRec[5].value = .code B5 := rfl
def d51 : LetDecl .impure := letD B5
def d52 : LetDecl .impure := letD (letK B5)
def C5 : Cases .impure := casesC (letK (letK B5))
theorem hB5 : B5 = .let d51 (.let d52 (.cases C5)) := rfl
def p292 : FVarId := dsRec[5].params[0]!.fvarId
def p293 : FVarId := dsRec[5].params[1]!.fvarId
def p294 : FVarId := dsRec[5].params[2]!.fvarId
theorem hd51 : d51.value = .fap nN1 #[] := rfl
theorem hd52 : d52.value = .fap nAdd #[.fvar p294, .fvar d51.fvarId] := rfl
theorem hC5d : C5.discr = p292 := rfl
theorem hC5t : C5.typeName = ``UInt8 := rfl
def C5b : Cases .impure := match C5.alts[1]! with
  | .ctorAlt _ c _ => casesC c
  | _ => default
theorem hC5bd : C5b.discr = p293 := rfl
theorem hC5bt : C5b.typeName = ``UInt8 := rfl
def d53 : LetDecl .impure := match C5b.alts[1]! with
  | .ctorAlt _ c _ => letD c
  | _ => default
theorem hd53 : d53.value = .fap nAdd #[.fvar d52.fvarId, .fvar d52.fvarId] := rfl

theorem alts5 : ∀ a ∈ C5.alts.toList, a.getCode = .return d52.fvarId ∨ a.getCode = .cases C5b := by
  intro a ha
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  have hlen : C5.alts.toList.length = 2 := rfl
  match i, hi with
  | 0, _ => exact .inl rfl
  | 1, _ => exact .inr rfl
  | i + 2, hi => omega

theorem alts5b : ∀ a ∈ C5b.alts.toList,
    a.getCode = .return d52.fvarId ∨ a.getCode = .let d53 (.return d53.fvarId) := by
  intro a ha
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  have hlen : C5b.alts.toList.length = 2 := rfl
  match i, hi with
  | 0, _ => exact .inl rfl
  | 1, _ => exact .inr rfl
  | i + 2, hi => omega

theorem n51_292 : d51.fvarId ≠ p292 := fv_ne (a := 296) (b := 292) (by decide)
theorem n52_292 : d52.fvarId ≠ p292 := fv_ne (a := 297) (b := 292) (by decide)
theorem n51_293 : d51.fvarId ≠ p293 := fv_ne (a := 296) (b := 293) (by decide)
theorem n52_293 : d52.fvarId ≠ p293 := fv_ne (a := 297) (b := 293) (by decide)
theorem n51_294 : d51.fvarId ≠ p294 := fv_ne (a := 296) (b := 294) (by decide)
theorem nAdd_ne_js : nAdd ≠ nJs := by simp [nAdd, nJs]
theorem nN1_ne_js : nN1 ≠ nJs := by simp [nN1, nJs]

theorem add_fc' : ∀ n vs v, (∀ u ∈ vs, IVal.FirstClass u) → callDecl P2 n nAdd vs = .ok v →
    IVal.FirstClass v := fun _ _ _ hfc h => add_fc h hfc

/-- The value of the variable `d52` (the result of `add`) after the two `let`s is first-class. -/
theorem js_lets {ρ : IEnv} (hfc : ∀ v, ρ.find? p294 = some v → IVal.FirstClass v) {k1 k2 : Nat}
    {v1 v2 : IVal} (h1 : evalLet P2 k1 ρ d51.value = .ok v1)
    (h2 : evalLet P2 k2 ((d51.fvarId, v1) :: ρ) d52.value = .ok v2) :
    IVal.FirstClass v1 ∧ IVal.FirstClass v2 := by
  rw [hd51] at h1
  obtain ⟨k, vs, hc⟩ := evalLet_fap h1
  have hv1 := n1_fc _ _ _ hc
  refine ⟨hv1, ?_⟩
  rw [hd52] at h2
  obtain ⟨k', vs', hav, hc'⟩ := evalLet_fap' h2
  refine add_fc hc' (argVals_fc ?_ hav)
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · intro v hv; rw [find_cons_ne n51_294] at hv; exact hfc v hv
  · intro v hv; rw [find_cons_eq] at hv; cases hv; exact hv1

theorem js_fc : ∀ n vs v, (∀ u ∈ vs, IVal.FirstClass u) → callDecl P2 n nJs vs = .ok v →
    IVal.FirstClass v := by
  intro n vs w hfc h
  obtain ⟨n', -, -, he⟩ := callDecl_inv' decl_js hb5 h
  rw [hB5] at he
  obtain ⟨k1, v1, -, h1, he⟩ := evalCode_let_inv he
  obtain ⟨k2, v2, -, h2, he⟩ := evalCode_let_inv he
  obtain ⟨hv1, hv2⟩ := js_lets (fun v hv => hfc _ (find_bindParams_mem hv)) h1 h2
  obtain ⟨k3, u0, t0, code, -, -, -, halt, hc⟩ := evalCode_cases_inv he
  obtain ⟨a, ha, rfl⟩ := altForTag_mem halt
  rcases alts5 a ha with hca | hca <;> rw [hca] at hc
  · have := evalCode_ret hc; rw [find_cons_eq] at this; cases this; exact hv2
  obtain ⟨k4, u1, t1, code', -, -, -, halt', hc'⟩ := evalCode_cases_inv hc
  obtain ⟨a', ha', rfl⟩ := altForTag_mem halt'
  rcases alts5b a' ha' with hca' | hca' <;> rw [hca'] at hc'
  · have := evalCode_ret hc'; rw [find_cons_eq] at this; cases this; exact hv2
  obtain ⟨k5, hk5⟩ := evalCode_let_ret hc'
  rw [hd53] at hk5
  obtain ⟨k6, vs', hav, hc''⟩ := evalLet_fap' hk5
  refine add_fc hc'' (argVals_fc ?_ hav)
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl <;> (intro v hv; rw [find_cons_eq] at hv; cases hv; exact hv2)

theorem js_srcOK (R : RtCtx) [NoKinds R] {n : Nat} {vs : List IVal} {w : IVal}
    (hcd : callDecl P2 n nJs vs = .ok w) (hfc : ∀ u ∈ vs, IVal.FirstClass u) :
    SrcOK R P2 nJs n (bindParams [] (declParams dsRec[5]) vs) B5 := by
  obtain ⟨n', rfl, -, he⟩ := callDecl_inv' decl_js hb5 hcd
  rw [hB5] at he ⊢
  obtain ⟨k1, a1, rfl, -, he⟩ := evalCode_let_inv he
  obtain ⟨k2, a2, rfl, -, he⟩ := evalCode_let_inv he
  obtain ⟨k3, u0, t0, code0, rfl, hf0, ht0, halt0, hc0⟩ := evalCode_cases_inv he
  rw [hC5d, find_cons_ne n52_292, find_cons_ne n51_292] at hf0
  have hρfc : ∀ x v, IEnv.find? (bindParams [] (declParams dsRec[5]) vs) x = some v →
      IVal.FirstClass v := fun _ _ hv => hfc _ (find_bindParams_mem hv)
  rw [SrcOK]
  refine ⟨?_, ?_, ?_, fun v1 h1 => ?_⟩
  · rw [hd51]; intro a ha; simp at ha
  · rw [hd51]; trivial
  · intro args h; rw [hd51] at h; injection h with h; exact absurd h nN1_ne_js
  rw [SrcOK]
  refine ⟨?_, ?_, ?_, fun v2 h2 => ?_⟩
  · rw [hd52]; intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · intro v hv; rw [find_cons_ne n51_294] at hv; exact hρfc _ _ hv
    · intro v hv; rw [find_cons_eq] at hv; cases hv
      rw [hd51] at h1; obtain ⟨k, vs', hc⟩ := evalLet_fap h1; exact n1_fc _ _ _ hc
  · rw [hd52]; trivial
  · intro args h; rw [hd52] at h; injection h with h; exact absurd h nAdd_ne_js
  have hv2 : IVal.FirstClass v2 := (js_lets (hρfc p294) h1 h2).2
  rw [SrcOK]
  refine ⟨NoKinds.noBit, fun v hv => ?_, fun t code ht hc => ?_⟩
  · rw [hC5d, find_cons_ne n52_292, find_cons_ne n51_292, hf0] at hv; cases hv
    cases u0 with
    | ctor ci os sc => exact .inl ⟨ci, os, sc, rfl, NoKinds.plain ci⟩
    | num k => exact .inr (.inl ⟨by rw [hC5t]; simp [scalarTypeNames], k, rfl⟩)
    | _ => simp [tagOf] at ht0
  rw [hC5d, find_cons_ne n52_292, find_cons_ne n51_292, hf0] at ht
  simp only [Option.bind_some] at ht
  rw [ht0] at ht; cases ht
  rw [halt0] at hc; cases hc
  obtain ⟨a, ha, hac⟩ := altForTag_mem halt0
  rcases alts5 a ha with hca | hca <;> rw [hca] at hac <;> subst hac
  · rw [SrcOK]; intro v hv; rw [find_cons_eq] at hv; cases hv; exact hv2
  obtain ⟨k4, u1, t1, code1, rfl, hf1, ht1, halt1, hc1⟩ := evalCode_cases_inv hc0
  rw [hC5bd, find_cons_ne n52_293, find_cons_ne n51_293] at hf1
  rw [SrcOK]
  refine ⟨NoKinds.noBit, fun v hv => ?_, fun t code ht hc => ?_⟩
  · rw [hC5bd, find_cons_ne n52_293, find_cons_ne n51_293, hf1] at hv; cases hv
    cases u1 with
    | ctor ci os sc => exact .inl ⟨ci, os, sc, rfl, NoKinds.plain ci⟩
    | num k => exact .inr (.inl ⟨by rw [hC5bt]; simp [scalarTypeNames], k, rfl⟩)
    | _ => simp [tagOf] at ht1
  obtain ⟨a', ha', hac'⟩ := altForTag_mem hc
  rcases alts5b a' ha' with hca' | hca' <;> rw [hca'] at hac' <;> subst hac'
  · rw [SrcOK]; intro v hv; rw [find_cons_eq] at hv; cases hv; exact hv2
  refine srcOK_let_fap2 hd53 nAdd_ne_js add_fc' _ _ ?_
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl <;> (intro v hv; rw [find_cons_eq] at hv; cases hv; exact hv2)

/-! ### `joinShared_t._closed_0`, `joinShared_t` -/

def nJsc : Name := `PureVeirTest.Regress.lcnf.More.joinShared_t._closed_0
def nJst : Name := `PureVeirTest.Regress.lcnf.More.joinShared_t
theorem decl_jsc : P2.decl? nJsc = some dsRec[4] := rfl
theorem decl_jst : P2.decl? nJst = some dsRec[1] := rfl
def B4 : Code .impure := bodyOf dsRec[4]
theorem hb4 : dsRec[4].value = .code B4 := rfl
def d41 : LetDecl .impure := letD B4
def d42 : LetDecl .impure := letD (letK B4)
def d43 : LetDecl .impure := letD (letK (letK B4))
def d44 : LetDecl .impure := letD (letK (letK (letK B4)))
theorem hB4 : B4 = .let d41 (.let d42 (.let d43 (.let d44 (.return d44.fvarId)))) := rfl
theorem hd41 : d41.value = .fap nN1 #[] := rfl
theorem hd42 : ∃ l, d42.value = .lit l := ⟨_, rfl⟩
theorem hd43 : ∃ l, d43.value = .lit l := ⟨_, rfl⟩
theorem hd44 : d44.value = .fap nJs #[.fvar d43.fvarId, .fvar d43.fvarId, .fvar d41.fvarId] := rfl
theorem n43_41 : d43.fvarId ≠ d41.fvarId := fv_ne (a := 363) (b := 361) (by decide)
theorem n42_41 : d42.fvarId ≠ d41.fvarId := fv_ne (a := 362) (b := 361) (by decide)
theorem nJs_ne_jsc : nJs ≠ nJsc := by simp [nJs, nJsc]
theorem nN1_ne_jsc : nN1 ≠ nJsc := by simp [nN1, nJsc]
theorem nJsc_ne_jst : nJsc ≠ nJst := by simp [nJsc, nJst]

theorem jsc_srcOK (R : RtCtx) [NoKinds R] (n : Nat) (ρ : IEnv) : SrcOK R P2 nJsc n ρ B4 := by
  obtain ⟨l2, hl2⟩ := hd42
  obtain ⟨l3, hl3⟩ := hd43
  rw [hB4]
  rcases n with _ | n
  · trivial
  rw [SrcOK]
  refine ⟨?_, ?_, ?_, fun v1 h1 => ?_⟩
  · rw [hd41]; intro a ha; simp at ha
  · rw [hd41]; trivial
  · intro args h; rw [hd41] at h; injection h with h; exact absurd h nN1_ne_jsc
  have hv1 : IVal.FirstClass v1 := by
    rw [hd41] at h1; obtain ⟨k, vs', hc⟩ := evalLet_fap h1; exact n1_fc _ _ _ hc
  rcases n with _ | n
  · trivial
  rw [SrcOK]
  refine ⟨?_, ?_, ?_, fun v2 h2 => ?_⟩
  · rw [hl2]; trivial
  · rw [hl2]; trivial
  · intro args h; rw [hl2] at h; cases h
  rcases n with _ | n
  · trivial
  rw [SrcOK]
  refine ⟨?_, ?_, ?_, fun v3 h3 => ?_⟩
  · rw [hl3]; trivial
  · rw [hl3]; trivial
  · intro args h; rw [hl3] at h; cases h
  refine srcOK_let_fap2 hd44 nJs_ne_jsc js_fc _ _ ?_
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl
  · intro v hv; rw [find_cons_eq] at hv; cases hv; rw [hl3] at h3; rw [evalLet_lit h3]; exact fc_litVal _
  · intro v hv; rw [find_cons_eq] at hv; cases hv; rw [hl3] at h3; rw [evalLet_lit h3]; exact fc_litVal _
  · intro v hv; rw [find_cons_ne n43_41, find_cons_ne n42_41, find_cons_eq] at hv; cases hv; exact hv1

theorem jsc_fc : ∀ n vs v, callDecl P2 n nJsc vs = .ok v → IVal.FirstClass v := by
  intro n vs w h
  obtain ⟨l2, hl2⟩ := hd42
  obtain ⟨l3, hl3⟩ := hd43
  obtain ⟨n', -, -, he⟩ := callDecl_inv' decl_jsc hb4 h
  rw [hB4] at he
  obtain ⟨k1, v1, -, h1, he⟩ := evalCode_let_inv he
  obtain ⟨k2, v2, -, h2, he⟩ := evalCode_let_inv he
  obtain ⟨k3, v3, -, h3, he⟩ := evalCode_let_inv he
  obtain ⟨k4, hk4⟩ := evalCode_let_ret he
  rw [hd44] at hk4
  obtain ⟨k5, vs', hav, hc⟩ := evalLet_fap' hk4
  refine js_fc _ _ _ (argVals_fc ?_ hav) hc
  have hv1 : IVal.FirstClass v1 := by
    rw [hd41] at h1; obtain ⟨k, vs'', hc'⟩ := evalLet_fap h1; exact n1_fc _ _ _ hc'
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl
  · intro v hv; rw [find_cons_eq] at hv; cases hv; rw [hl3] at h3; rw [evalLet_lit h3]; exact fc_litVal _
  · intro v hv; rw [find_cons_eq] at hv; cases hv; rw [hl3] at h3; rw [evalLet_lit h3]; exact fc_litVal _
  · intro v hv; rw [find_cons_ne n43_41, find_cons_ne n42_41, find_cons_eq] at hv; cases hv; exact hv1

def B1 : Code .impure := bodyOf dsRec[1]
theorem hb1' : dsRec[1].value = .code B1 := rfl
def d11 : LetDecl .impure := letD B1
theorem hB1 : B1 = .let d11 (.return d11.fvarId) := rfl
theorem hd11 : d11.value = .fap nJsc #[] := rfl

theorem jst_srcOK (R : RtCtx) [NoKinds R] (n : Nat) (ρ : IEnv) : SrcOK R P2 nJst n ρ B1 := by
  rw [hB1]; exact srcOK_let_fap hd11 nJsc_ne_jst jsc_fc n ρ (fun a ha => by simp at ha)

/-- **`SrcOK` of every declaration of `joinShared_t`** (a recursive `add` that cases on its
    first argument and projects its field, called non-tail), for every argument list related to
    the arguments of a call and on which the call returns: the source part of the model's guard.
    The `add` case uses the `num 0` disjunct of `SrcOK` (`add z b` with `z` nullary). -/
theorem rec_srcOK (R : RtCtx) [NoKinds R] (m : MemoryState) (args : List RuntimeValue) :
    ∀ (g : Name) (d : Decl .impure) (body : Code .impure) (ps : List RTy) (rt : RTy) (n : Nat)
      (vs : List IVal) (w : IVal), SigT P2 g d ps rt → d.value = .code body →
      RvListT R m ps vs args → callDecl P2 n g vs = .ok w →
      SrcOK R P2 g n (bindParams [] (declParams d) vs) body := by
  intro g d body ps rt n vs w hsig hb hrel hcd
  obtain ⟨hd, -⟩ := hsig
  obtain ⟨hmem, rfl⟩ := IProg.ofDecls_decl hd
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
  have hlen : dsRec.length = 6 := rfl
  match i, hi with
  | 0, _ => rw [hb0'] at hb; cases hb; exact n1c_srcOK R n _
  | 1, _ => rw [hb1'] at hb; cases hb; exact jst_srcOK R n _
  | 2, _ => rw [hb2'] at hb; cases hb; exact n1_srcOK R n _
  | 3, _ =>
    rw [hb3] at hb; cases hb
    exact add_srcOK R hcd hrel.firstClass (rvListT_fields1 hrel)
  | 4, _ => rw [hb4] at hb; cases hb; exact jsc_srcOK R n _
  | 5, _ => rw [hb5] at hb; cases hb; exact js_srcOK R hcd hrel.firstClass
  | i + 6, hi => omega

/-- At the calls of `joinShared_t`, the model's guard reduces to the global objects of the memory
    and the conformance of the arguments. -/
theorem rec_guard (T : MTy → TypeAttr) (R : RtCtx) [NoKinds R] (fn : MFunc) (s : ByteArray)
    (a : Array RuntimeValue) (m : MemoryState) (hg : GlobalsOK m) (hf : ArgsFitM T fn a) :
    CallGuard T R P2 fn s a m :=
  ⟨hg, hf, fun g d body ps rt n vs w hs _ hb hr hc =>
    rec_srcOK R m a.toList g d body ps rt n vs w hs hb hr hc⟩


/-! ## The closure program `dsW` -/

abbrev P3 : IProg := IProg.ofDecls dsW

theorem decl_kc : P3.decl? kcName = some kcDecl := rfl
theorem decl_main : P3.decl? mainName = some mainDecl := rfl
theorem ar_kc : P3.arity? kcName = some 2 := rfl
def BK : Code .impure := bodyOf kcDecl
theorem hbK : kcDecl.value = .code BK := rfl
theorem hBK : BK = .return (fvW 1) := rfl
def BM : Code .impure := bodyOf mainDecl
theorem hbM : mainDecl.value = .code BM := rfl
def dU : LetDecl .impure := letD BM
def dF : LetDecl .impure := letD (letK BM)
def dR : LetDecl .impure := letD (letK (letK BM))
theorem hBM : BM = .let dU (.let dF (.let dR (.return dR.fvarId))) := rfl
theorem hdU : dU.value = .ctor ciUnit #[] := rfl
theorem hdF : dF.value = .pap kcName #[.fvar dU.fvarId] := rfl
theorem hdR : dR.value = .fvar dF.fvarId #[.fvar dU.fvarId] := rfl

theorem fvW_ne {a b : Nat} (h : a ≠ b) : fvW a ≠ fvW b := by
  intro e; injection e with e; injection e with _ e; exact h e

theorem nFU : dF.fvarId ≠ dU.fvarId := fvW_ne (a := 4) (b := 3) (by decide)

theorem kc_fc : ∀ n vs v, (∀ u ∈ vs, IVal.FirstClass u) → callDecl P3 n kcName vs = .ok v →
    IVal.FirstClass v := by
  intro n vs w hfc h
  obtain ⟨n', -, -, he⟩ := callDecl_inv' decl_kc hbK h
  rw [hBK] at he
  exact hfc _ (find_bindParams_mem (evalCode_ret he))

theorem kc_srcOK (R : RtCtx) [NoKinds R] {n : Nat} {vs : List IVal} (hfc : ∀ u ∈ vs, IVal.FirstClass u) :
    SrcOK R P3 kcName n (bindParams [] (declParams kcDecl) vs) BK := by
  rw [hBK]
  rcases n with _ | n
  · trivial
  rw [SrcOK]; intro v hv; exact hfc _ (find_bindParams_mem hv)

theorem main_srcOK (R : RtCtx) [NoKinds R] (n : Nat) (ρ : IEnv) : SrcOK R P3 mainName n ρ BM := by
  rw [hBM]
  rcases n with _ | n
  · trivial
  rw [SrcOK]
  refine ⟨?_, ?_, ?_, fun vu hu => ?_⟩
  · rw [hdU]; intro a ha; simp at ha
  · rw [hdU]; exact NoKinds.plain _
  · intro args h; rw [hdU] at h; cases h
  have hvu : IVal.FirstClass vu := by
    rw [hdU] at hu; obtain ⟨os, sc, rfl⟩ := evalLet_ctor hu; trivial
  have hargsU : ∀ ρ' : IEnv, (∀ v, ρ'.find? dU.fvarId = some v → IVal.FirstClass v) →
      ArgsFC ρ' #[.fvar dU.fvarId] := by
    intro ρ' h a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    subst ha; exact h
  rcases n with _ | n
  · trivial
  rw [SrcOK]
  refine ⟨?_, ?_, ?_, fun vf hf => ?_⟩
  · rw [hdF]; exact hargsU _ (fun v hv => by rw [find_cons_eq] at hv; cases hv; exact hvu)
  · rw [hdF]; trivial
  · intro args h; rw [hdF] at h; cases h
  rw [hdF] at hf
  obtain ⟨us, ar, hus, har, hlt, rfl⟩ := evalLet_pap_inv hf
  rw [ar_kc] at har; cases har
  have husfc := argVals_fc (hargsU _ (fun v hv => by rw [find_cons_eq] at hv; cases hv; exact hvu)) hus
  have husl : us.length = 1 := by have := (argVals_get hus).1; simpa using this
  have hρU : ∀ v, IEnv.find? ((dF.fvarId, IVal.pap kcName us) :: (dU.fvarId, vu) :: ρ) dU.fvarId =
      some v → IVal.FirstClass v := by
    intro v hv; rw [find_cons_ne nFU, find_cons_eq] at hv; cases hv; exact hvu
  rcases n with _ | n
  · trivial
  rw [SrcOK]
  refine ⟨?_, ?_, ?_, fun vr hr => ?_⟩
  · rw [hdR]
    exact ⟨fun v hv => by rw [find_cons_eq] at hv; cases hv; trivial, hargsU _ hρU⟩
  · rw [hdR]
    intro v xs hv hxs
    obtain ⟨x, rfl, -⟩ := argVals_single hxs
    rw [find_cons_eq] at hv; cases hv
    simp only [ChainOK]
    exact ⟨fun _ _ _ => ⟨kcName, us, 2, rfl, rfl, by omega⟩, fun _ _ _ => trivial⟩
  · intro args h; rw [hdR] at h; cases h
  have hvr : IVal.FirstClass vr := by
    rw [hdR] at hr
    obtain ⟨k, xs, v, -, hxs, hv, hap⟩ := evalLet_fvar_inv hr
    rw [find_cons_eq] at hv; cases hv
    have hxsl : xs.length = 1 := by have := (argVals_get hxs).1; simpa using this
    have hxsfc := argVals_fc (hargsU _ hρU) hxs
    match xs, hxsl, k, hap with
    | [x], _, 0, hap => simp [applyVal] at hap
    | [x], _, k + 1, hap =>
      have hc := applyVal_pap_sat ar_kc (by omega) hap
      refine kc_fc _ _ _ ?_ hc
      intro u hu
      rcases List.mem_append.mp hu with hu | hu
      · exact husfc u hu
      · exact hxsfc u hu
  rcases n with _ | n
  · trivial
  rw [SrcOK]; intro v hv; rw [find_cons_eq] at hv; cases hv; exact hvr

/-- **`SrcOK` of both declarations of the closure program** for every related returning argument
    list: `main` builds a partial application of `kc` and applies it (`FvarOK`: the chain of
    applications is well-formed). -/
theorem w_srcOK (R : RtCtx) [NoKinds R] (m : MemoryState) (args : List RuntimeValue) :
    ∀ (g : Name) (d : Decl .impure) (body : Code .impure) (ps : List RTy) (rt : RTy) (n : Nat)
      (vs : List IVal) (w : IVal), SigT P3 g d ps rt → d.value = .code body →
      RvListT R m ps vs args → callDecl P3 n g vs = .ok w →
      SrcOK R P3 g n (bindParams [] (declParams d) vs) body := by
  intro g d body ps rt n vs w hsig hb hrel _
  obtain ⟨hd, -⟩ := hsig
  obtain ⟨hmem, rfl⟩ := IProg.ofDecls_decl hd
  simp only [dsW, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · rw [hbK] at hb; cases hb; exact kc_srcOK R hrel.firstClass
  · rw [hbM] at hb; cases hb; exact main_srcOK R n _

/-- At the calls of the closure program, the model's guard reduces to the global objects of the
    memory and the conformance of the arguments. -/
theorem w_guard (T : MTy → TypeAttr) (R : RtCtx) [NoKinds R] (fn : MFunc) (s : ByteArray)
    (a : Array RuntimeValue) (m : MemoryState) (hg : GlobalsOK m) (hf : ArgsFitM T fn a) :
    CallGuard T R P3 fn s a m :=
  ⟨hg, hf, fun g d body ps rt n vs w hs _ hb hr hc =>
    w_srcOK R m a.toList g d body ps rt n vs w hs hb hr hc⟩


/-! ## Along a run

The model's runs extend the start memory (`Extends`, part of the conclusion of the main theorem),
and `GlobalsOK` is kept by `Extends` (`GlobalsOK.mono`). From a start memory with `GlobalsOK`
(VeIR's `MemoryState.ofModule`, `ofModule_ok`), the guard of the three programs at any later
memory is the conformance of the arguments. -/

theorem call_guard_ext (T : MTy → TypeAttr) (R : RtCtx) [NoKinds R] (fn : MFunc) (s : ByteArray)
    (a : Array RuntimeValue) {m₀ m : MemoryState} (hg : GlobalsOK m₀) (he : Extends m₀ m)
    (hf : ArgsFitM T fn a) : CallGuard T R P fn s a m :=
  call_guard T R fn s a m (hg.mono he) hf

theorem rec_guard_ext (T : MTy → TypeAttr) (R : RtCtx) [NoKinds R] (fn : MFunc) (s : ByteArray)
    (a : Array RuntimeValue) {m₀ m : MemoryState} (hg : GlobalsOK m₀) (he : Extends m₀ m)
    (hf : ArgsFitM T fn a) : CallGuard T R P2 fn s a m :=
  rec_guard T R fn s a m (hg.mono he) hf

theorem w_guard_ext (T : MTy → TypeAttr) (R : RtCtx) [NoKinds R] (fn : MFunc) (s : ByteArray)
    (a : Array RuntimeValue) {m₀ m : MemoryState} (hg : GlobalsOK m₀) (he : Extends m₀ m)
    (hf : ArgsFitM T fn a) : CallGuard T R P3 fn s a m :=
  w_guard T R fn s a m (hg.mono he) hf


/-! ## Combinators for `SrcOK` (fuel-uniform) -/

section Combinators

variable {R : RtCtx} [NoKinds R] {Pg : IProg} {self : Name}

theorem sok_ret {ρ : IEnv} {x : FVarId} (hx : ∀ v, ρ.find? x = some v → IVal.FirstClass v) :
    ∀ n, SrcOK R Pg self n ρ (.return x)
  | 0 => trivial
  | _ + 1 => by rw [SrcOK]; exact hx

theorem sok_let_ctor {ρ : IEnv} {d : LetDecl .impure} {k : Code .impure} {ci : CtorInfo}
    {args : Array (Arg .impure)} (hd : d.value = .ctor ci args) (ha : ArgsFC ρ args)
    (hk : ∀ v, IVal.FirstClass v → ∀ n, SrcOK R Pg self n ((d.fvarId, v) :: ρ) k) :
    ∀ n, SrcOK R Pg self n ρ (.let d k)
  | 0 => trivial
  | n + 1 => by
    rw [SrcOK]
    refine ⟨?_, ?_, ?_, fun v hv => ?_⟩
    · rw [hd]; exact ha
    · rw [hd]; exact NoKinds.plain _
    · intro args' h; rw [hd] at h; cases h
    rw [hd] at hv
    obtain ⟨os, sc, rfl⟩ := evalLet_ctor hv
    exact hk _ (by simp [IVal.FirstClass]) n

theorem sok_let_pap {ρ : IEnv} {d : LetDecl .impure} {k : Code .impure} {f : Name}
    {args : Array (Arg .impure)} (hd : d.value = .pap f args) (ha : ArgsFC ρ args)
    (hk : ∀ v, IVal.FirstClass v → ∀ n, SrcOK R Pg self n ((d.fvarId, v) :: ρ) k) :
    ∀ n, SrcOK R Pg self n ρ (.let d k)
  | 0 => trivial
  | n + 1 => by
    rw [SrcOK]
    refine ⟨?_, ?_, ?_, fun v hv => ?_⟩
    · rw [hd]; exact ha
    · rw [hd]; trivial
    · intro args' h; rw [hd] at h; cases h
    rw [hd] at hv
    obtain ⟨vs, ar, -, -, -, rfl⟩ := evalLet_pap_inv hv
    exact hk _ (by simp [IVal.FirstClass]) n

theorem sok_let_fap {ρ : IEnv} {d : LetDecl .impure} {k : Code .impure} {f : Name}
    {args : Array (Arg .impure)} (hd : d.value = .fap f args) (hne : f ≠ self)
    (ha : ArgsFC ρ args)
    (hres : ∀ n vs v, (∀ u ∈ vs, IVal.FirstClass u) → callDecl Pg n f vs = .ok v →
      IVal.FirstClass v)
    (hk : ∀ v, IVal.FirstClass v → ∀ n, SrcOK R Pg self n ((d.fvarId, v) :: ρ) k) :
    ∀ n, SrcOK R Pg self n ρ (.let d k)
  | 0 => trivial
  | n + 1 => by
    rw [SrcOK]
    refine ⟨?_, ?_, ?_, fun v hv => ?_⟩
    · rw [hd]; exact ha
    · rw [hd]; trivial
    · intro args' h; rw [hd] at h; injection h with h1; exact absurd h1 hne
    rw [hd] at hv
    obtain ⟨k', vs, hav, hc⟩ := evalLet_fap' hv
    exact hk _ (hres _ _ _ (argVals_fc ha hav) hc) n

theorem argsFC_nil {ρ : IEnv} : ArgsFC ρ #[] := fun a ha => by simp at ha

theorem argsFC_one {ρ : IEnv} {x : FVarId} (h : ∀ v, ρ.find? x = some v → IVal.FirstClass v) :
    ArgsFC ρ #[.fvar x] := by
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  subst ha; exact h

theorem fc_head {ρ : IEnv} {x : FVarId} {v : IVal} (hv : IVal.FirstClass v) :
    ∀ w, IEnv.find? ((x, v) :: ρ) x = some w → IVal.FirstClass w := by
  intro w hw; rw [find_cons_eq] at hw; cases hw; exact hv

end Combinators

end PureVeirTest.GuardNonVacuity
