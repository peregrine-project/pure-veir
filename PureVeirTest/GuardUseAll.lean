import PureVeirTest.GuardDeep

/-!
# The guard on `auto_inline.useAll_t`

The results of the 35 declarations are deep first-class on deep first-class arguments, at every
fuel (`callDeep4`): the declarations without join points by `evalCode_deep`, checked by
`decide +kernel` (`dsClo2_nojp`), and `useAll` (a join point and a jump) by hand (`useAll_deep`).
`SrcOK` then holds for every declaration and every related returning argument list
(`useAllT_srcOK`): 27 declarations by `srcOK_simple` (checked by `decide +kernel`,
`dsClo2_simple`), the six that apply a closure parameter by `srcOK_app` (the parameter is a
partial application with fewer fixed arguments than its arity: from the run and `RObj`), and
`depthInst` and `useAll` by hand. At the calls of `useAll_t` the model's guard is the global
objects and the conformance of the arguments (`useAllT_guard`).
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof Veir Veir.Data

namespace PureVeirTest.GuardNonVacuity

open PureVeirTest.MainNonVacuity

abbrev P4 : IProg := IProg.ofDecls dsClo2

def nUseAll : Name := `PureVeirTest.Regress.auto_inline.useAll

def isCode (d : Decl .impure) : Bool := match d.value with
  | .code _ => true
  | _ => false

theorem dsClo2_code : (dsClo2.all isCode) = true := by decide +kernel

theorem dsClo2_nojp : (dsClo2.all fun d => d.name == nUseAll || noJpB (bodyOf d)) = true := by
  decide +kernel

theorem evalLet_fap_fuel {Pg : IProg} {n : Nat} {ρ : IEnv} {f : Name}
    {args : Array (Arg .impure)} {v : IVal} (h : evalLet Pg n ρ (.fap f args) = .ok v) :
    ∃ k vs, n = k + 1 ∧ argVals ρ args = .ok vs ∧ callDecl Pg k f vs = .ok v := by
  match n, h with
  | 0, h => simp [evalLet] at h
  | n + 1, h =>
    simp only [evalLet] at h
    cases hv : argVals ρ args with
    | ok vs => rw [hv] at h; exact ⟨n, vs, rfl, rfl, h⟩
    | stuck => rw [hv] at h; cases h
    | timeout => rw [hv] at h; cases h

theorem decl_useAll : P4.decl? nUseAll = some dsClo2[14] := rfl
def B14 : Code .impure := bodyOf dsClo2[14]
theorem hb14 : dsClo2[14].value = .code B14 := rfl
def jpD : FunDecl .impure := match B14 with
  | .jp d _ => d
  | _ => default
def jpK : Code .impure := match B14 with
  | .jp _ k => k
  | c => c
theorem hB14 : B14 = .jp jpD jpK := rfl
def ud78 : LetDecl .impure := letD jpK
def ud79 : LetDecl .impure := letD (letK jpK)
def C14 : Cases .impure := casesC (letK (letK jpK))
theorem hK14 : jpK = .let ud78 (.let ud79 (.cases C14)) := rfl
def nInstAppC : Name := `PureVeirTest.Regress.auto_inline.instApp._closed_0
def nDepthInst : Name := `PureVeirTest.Regress.auto_inline.depthInst
def nDbl : Name := `PureVeirTest.Regress.auto_inline.dbl
theorem uhd79 : ud79.value = .fap nInstAppC #[] := rfl
def S14 : Code .impure := match C14.alts[1]! with
  | .ctorAlt _ c _ => c
  | _ => .return default
def ud50 : LetDecl .impure := letD S14
def ud53 : LetDecl .impure := letD (letK S14)
def ud400 : LetDecl .impure := letD (letK (letK S14))
theorem hS14 : S14 = .let ud50 (.let ud53 (.let ud400 (.jmp jpD.fvarId #[.fvar ud400.fvarId]))) := rfl
def p334 : FVarId := dsClo2[14].params[0]!.fvarId
theorem uhd53 : ud53.value = .fap nDepthInst #[.fvar p334] := rfl
theorem uhd400 : ud400.value = .fap nDbl #[.fvar ud53.fvarId] := rfl
theorem jp_nojp : noJpB jpD.value = true := by decide +kernel

theorem alts14 : ∀ a ∈ C14.alts.toList, (∃ u, a.getCode = .unreach u) ∨ a.getCode = S14 := by
  intro a ha
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  have hlen : C14.alts.toList.length = 2 := rfl
  match i, hi with
  | 0, _ => exact .inl ⟨_, rfl⟩
  | 1, _ => exact .inr rfl
  | i + 2, hi => omega

theorem evalCode_jp_inv {Pg : IProg} {kf : Nat} {ρ : IEnv} {d : FunDecl .impure}
    {k : Code .impure} {w : IVal} (h : evalCode Pg kf ρ (.jp d k) = .ok w) :
    ∃ kf', kf = kf' + 1 ∧
      evalCode Pg kf' ((d.fvarId, .jp ρ (jpParams d) d.value) :: ρ) k = .ok w := by
  match kf, h with
  | 0, h => simp [evalCode] at h
  | kf + 1, h => exact ⟨kf, rfl, h⟩

theorem ne361_334 : jpD.fvarId ≠ p334 := fv_ne (a := 361) (b := 334) (by decide)
theorem ne378_334 : ud78.fvarId ≠ p334 := fv_ne (a := 378) (b := 334) (by decide)
theorem ne379_334 : ud79.fvarId ≠ p334 := fv_ne (a := 379) (b := 334) (by decide)
theorem ne350_334 : ud50.fvarId ≠ p334 := fv_ne (a := 350) (b := 334) (by decide)
theorem ne400_353 : ud400.fvarId ≠ ud53.fvarId := fv_ne (a := 400) (b := 353) (by decide)
theorem ne400_361 : ud400.fvarId ≠ jpD.fvarId := fv_ne (a := 400) (b := 361) (by decide)
theorem ne353_361 : ud53.fvarId ≠ jpD.fvarId := fv_ne (a := 353) (b := 361) (by decide)
theorem ne350_361 : ud50.fvarId ≠ jpD.fvarId := fv_ne (a := 350) (b := 361) (by decide)
theorem ne379_361 : ud79.fvarId ≠ jpD.fvarId := fv_ne (a := 379) (b := 361) (by decide)
theorem ne378_361 : ud78.fvarId ≠ jpD.fvarId := fv_ne (a := 378) (b := 361) (by decide)

theorem envDeep_bind {ps : List FVarId} {vs : List IVal} (h : ∀ u ∈ vs, DeepFC u) :
    EnvDeep (bindParams [] ps vs) := fun _ v hv => h v (find_bindParams_mem hv)

theorem envDeep_bind' {ρ : IEnv} (hρ : EnvDeep ρ) {ps : List FVarId} {vs : List IVal}
    (h : ∀ u ∈ vs, DeepFC u) : EnvDeep (bindParams ρ ps vs) := by
  intro x v hv
  simp only [IEnv.find?, bindParams, List.find?_append, Option.map_eq_some_iff] at hv
  obtain ⟨⟨y, u⟩, hf, rfl⟩ := hv
  cases hz : List.find? (fun p => p.1 == x) (ps.zip vs).reverse with
  | some q =>
    rw [hz] at hf; simp only [Option.some_or, Option.some.injEq] at hf; subst hf
    have hm := List.mem_of_find?_eq_some hz
    rw [List.mem_reverse] at hm
    exact h _ (List.of_mem_zip hm).2
  | none =>
    rw [hz] at hf; simp only [Option.none_or] at hf
    exact hρ x _ (by simp [IEnv.find?, hf])

theorem useAll_deep {n : Nat} (IH : ∀ m < n, CallDeep P4 m) {vs : List IVal} {w : IVal}
    (h : callDecl P4 n nUseAll vs = .ok w) (hvs : ∀ u ∈ vs, DeepFC u) : DeepFC w := by
  obtain ⟨n', rfl, -, he⟩ := callDecl_inv' decl_useAll hb14 h
  rw [hB14] at he
  obtain ⟨k0, rfl, he⟩ := evalCode_jp_inv he
  rw [hK14] at he
  obtain ⟨k1, v78, rfl, -, he⟩ := evalCode_let_inv he
  obtain ⟨k2, v79, rfl, -, he⟩ := evalCode_let_inv he
  obtain ⟨k3, u0, t0, code, rfl, -, -, halt, hc⟩ := evalCode_cases_inv he
  obtain ⟨a, ha, rfl⟩ := altForTag_mem halt
  rcases alts14 a ha with ⟨u, hu⟩ | hu <;> rw [hu] at hc
  · match k3, hc with
    | 0, hc => simp [evalCode] at hc
    | _ + 1, hc => simp [evalCode] at hc
  rw [hS14] at hc
  obtain ⟨k4, v50, rfl, -, hc⟩ := evalCode_let_inv hc
  obtain ⟨k5, v53, rfl, hl53, hc⟩ := evalCode_let_inv hc
  obtain ⟨k6, v400, rfl, hl400, hc⟩ := evalCode_let_inv hc
  obtain ⟨k7, vs', ρ', xs, body, rfl, hav, hfj, -, hb⟩ := evalCode_jmp_inv hc
  rw [find_cons_ne ne400_361, find_cons_ne ne353_361, find_cons_ne ne350_361,
    find_cons_ne ne379_361, find_cons_ne ne378_361, find_cons_eq] at hfj
  cases hfj
  have hρ0 : EnvDeep (bindParams [] (declParams dsClo2[14]) vs) := envDeep_bind hvs
  -- v53: `depthInst` on the parameter
  rw [uhd53] at hl53
  obtain ⟨m53, a53, hm53, ha53, hc53⟩ := evalLet_fap_fuel hl53
  obtain ⟨x53, rfl, hx53⟩ := argVals_single ha53
  simp only [argVal] at hx53
  rw [find_cons_ne ne350_334, find_cons_ne ne379_334, find_cons_ne ne378_334,
    find_cons_ne ne361_334] at hx53
  have hd53v : DeepFC v53 := by
    cases hq : IEnv.find? (bindParams [] (declParams dsClo2[14]) vs) p334 with
    | none => rw [hq] at hx53; simp [PureVeir.Res.ofOption] at hx53
    | some q =>
      rw [hq] at hx53; simp [PureVeir.Res.ofOption] at hx53; subst hx53
      exact IH m53 (by omega) _ _ _ hc53 (by simpa using hρ0 _ _ hq)
  -- v400: `dbl` on v53
  rw [uhd400] at hl400
  obtain ⟨m400, a400, hm400, ha400, hc400⟩ := evalLet_fap_fuel hl400
  obtain ⟨x400, rfl, hx400⟩ := argVals_single ha400
  simp only [argVal, find_cons_eq, PureVeir.Res.ofOption] at hx400
  cases hx400
  have hd400v : DeepFC v400 := IH m400 (by omega) _ _ _ hc400 (by simpa using hd53v)
  -- the jump
  obtain ⟨x', rfl, hx'⟩ := argVals_single hav
  simp only [argVal, find_cons_eq, PureVeir.Res.ofOption] at hx'
  cases hx'
  exact evalCode_deep k7 (fun m hm => IH m (by omega)) _ _ w
    (envDeep_bind' hρ0 (by simpa using hd400v)) jp_nojp hb

theorem body_of_isCode {d : Decl .impure} (h : isCode d = true) : d.value = .code (bodyOf d) := by
  unfold isCode at h
  unfold bodyOf
  split at h
  · rename_i b hb; rw [hb]
  · cases h

/-- The declarations of `useAll_t` return deep first-class values on deep first-class
    arguments, at every fuel. -/
theorem callDeep4 : ∀ n, CallDeep P4 n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n IH =>
    intro g vs w h hvs
    cases hd : P4.decl? g with
    | none =>
      match n, h with
      | 0, h => simp [callDecl] at h
      | n + 1, h =>
        simp only [callDecl] at h; rw [hd] at h
        simp [P4, IProg.ofDecls] at h
    | some d =>
      obtain ⟨hmem, hname⟩ := IProg.ofDecls_decl hd
      have hb := body_of_isCode (List.all_eq_true.mp dsClo2_code d hmem)
      by_cases hu : d.name = nUseAll
      · rw [← hname, hu] at h
        exact useAll_deep IH h hvs
      · have hnj := List.all_eq_true.mp dsClo2_nojp d hmem
        simp only [Bool.or_eq_true, beq_iff_eq, hu, false_or] at hnj
        obtain ⟨n', rfl, -, he⟩ := callDecl_inv' hd hb h
        exact evalCode_deep n' (fun m hm => IH m (by omega)) _ _ w (envDeep_bind hvs) hnj he

theorem res_fc4 {n : Nat} {g : Name} {vs : List IVal} {w : IVal}
    (h : callDecl P4 n g vs = .ok w) (hvs : ∀ u ∈ vs, DeepFC u) : IVal.FirstClass w :=
  (callDeep4 n g vs w h hvs).fc

/-- Straight-line code of `let`s of constructors, partial applications, calls of other
    declarations, literals and object projections, ending in a `return`. -/
def simpleB (self : Name) : Code .impure → Bool
  | .let d k => (match d.value with
      | .ctor .. | .pap .. | .lit _ | .erased | .oproj .. => true
      | .fap f _ _ => f != self
      | _ => false) && simpleB self k
  | .return _ => true
  | _ => false

theorem argsFC_of_deep {ρ : IEnv} (h : EnvDeep ρ) (args : Array (Arg .impure)) : ArgsFC ρ args := by
  intro a _
  cases a with
  | fvar x => exact fun v hv => (h x v hv).fc
  | _ => trivial

theorem srcOK_simple {R : RtCtx} [NoKinds R] {Pg : IProg} {self : Name} (hcd : ∀ n, CallDeep Pg n) :
    ∀ n ρ c, EnvDeep ρ → simpleB self c = true → SrcOK R Pg self n ρ c
  | 0, _, _, _, _ => trivial
  | n + 1, ρ, .let d k, henv, hs => by
    simp only [simpleB, Bool.and_eq_true] at hs
    obtain ⟨hv, hk⟩ := hs
    rw [SrcOK]
    refine ⟨?_, ?_, ?_, fun v hev => ?_⟩
    · revert hv; cases d.value <;> intro hv <;> simp at hv <;> simp only [LetFC]
      all_goals first | exact argsFC_of_deep henv _ | exact fun v hv => (henv _ v hv).fc | trivial
    · revert hv; cases d.value <;> intro hv <;> simp at hv <;>
        simp [FvarOK, NoKinds.varPlain, NoKinds.plain]
    · intro args hd _
      rw [hd] at hv; simp at hv
    exact srcOK_simple hcd n _ k
      (envDeep_cons henv (evalLet_deep (fun m _ => hcd m) henv hev)) hk
  | n + 1, ρ, .return x, henv, _ => by
    rw [SrcOK]; exact fun v hv => (henv x v hv).fc
  | n + 1, ρ, .cases _, _, hs => by simp [simpleB] at hs
  | n + 1, ρ, .jp .., _, hs => by simp [simpleB] at hs
  | n + 1, ρ, .jmp .., _, hs => by simp [simpleB] at hs
  | n + 1, ρ, .unreach _, _, hs => by simp [simpleB] at hs
  | n + 1, ρ, .sset .., _, hs => by simp [simpleB] at hs
  | n + 1, ρ, .uset .., _, hs => by simp [simpleB] at hs

def nC0f : Name := `PureVeirTest.Regress.auto_inline.C0.f

theorem dsClo2_simple : (dsClo2.all fun d => simpleB d.name (bodyOf d) ||
    [`PureVeirTest.Regress.auto_inline.C0.f, `PureVeirTest.Regress.auto_inline.C1.f,
     `PureVeirTest.Regress.auto_inline.C2.f, `PureVeirTest.Regress.auto_inline.C3.f,
     `PureVeirTest.Regress.auto_inline.OpNo.op, `PureVeirTest.Regress.auto_inline.Tbl.get,
     `PureVeirTest.Regress.auto_inline.depthInst, `PureVeirTest.Regress.auto_inline.useAll].contains d.name) = true := by
  decide +kernel

theorem applyVal_pap_of_ok {Pg : IProg} {k : Nat} {v x w : IVal}
    (h : applyVal Pg k v [x] = .ok w) : ∃ g us ar, v = .pap g us ∧ Pg.arity? g = some ar := by
  match k, v, h with
  | 0, _, h => simp [applyVal] at h
  | k + 1, .pap g us, h =>
    simp only [applyVal] at h
    split at h
    · rename_i ar har; exact ⟨g, us, ar, rfl, har⟩
    · cases h
  | k + 1, .erased, h => simp [applyVal] at h
  | k + 1, .num _, h => simp [applyVal] at h
  | k + 1, .str _, h => simp [applyVal] at h
  | k + 1, .ctor .., h => simp [applyVal] at h
  | k + 1, .jp .., h => simp [applyVal] at h

theorem rv_pap_lt {R : RtCtx} [NoKinds R] {m : MemoryState} {g : Name} {us : List IVal} {rv : RuntimeValue}
    (h : Rv R m .obj (.pap g us) rv) : us.length < R.arity g := by
  match rv, h with
  | .addr (.val p), h => exact h.2.2

/-- `let r := p a; return r` with `p` and `a` the two parameters: the closure parameter is a
    partial application with fewer fixed arguments than its arity (from `Rv`, and from the run,
    which applies it), so `FvarOK` holds. -/
theorem srcOK_app {R : RtCtx} [NoKinds R] {Pg : IProg} {self : Name} (hcd : ∀ n, CallDeep Pg n)
    (hrar : ∀ g ar, Pg.arity? g = some ar → R.arity g = ar)
    {dd : Decl .impure} {body : Code .impure} {d : LetDecl .impure} {p0 p1 : FVarId}
    (hdecl : Pg.decl? self = some dd) (hbody : dd.value = .code body)
    (hb : body = .let d (.return d.fvarId)) (hd : d.value = .fvar p0 #[.fvar p1])
    (hps : declParams dd = [p0, p1]) (hne : p1 ≠ p0)
    {m : MemoryState} {ps : List RTy} {vs : List IVal} {args : List RuntimeValue}
    (hrel : RvListT R m ps vs args) (hp0 : ps.head? = some .obj)
    {n : Nat} {w : IVal} (hcall : callDecl Pg n self vs = .ok w) :
    SrcOK R Pg self n (bindParams [] (declParams dd) vs) body := by
  obtain ⟨n', rfl, hlen, he⟩ := callDecl_inv' hdecl hbody hcall
  have hdeep := rvListT_deep hrel
  have henv : EnvDeep (bindParams [] (declParams dd) vs) := envDeep_bind hdeep
  have hl2 : vs.length = 2 := by
    have : (declParams dd).length = dd.params.size := by simp [declParams]
    rw [hps] at this; simp at this; omega
  match vs, hl2, hrel, hdeep, henv, he with
  | [v0, v1], _, hrel, hdeep, henv, he =>
  rw [hps] at henv he ⊢
  have hf0 : IEnv.find? (bindParams [] [p0, p1] [v0, v1]) p0 = some v0 := by
    simp [bindParams, IEnv.find?, List.find?, hne]
  have hf1 : IEnv.find? (bindParams [] [p0, p1] [v0, v1]) p1 = some v1 := by
    simp [bindParams, IEnv.find?, List.find?]
  -- the run applies `v0`
  rw [hb] at he
  obtain ⟨k, r, rfl, hl, -⟩ := evalCode_let_inv he
  rw [hd] at hl
  obtain ⟨k', avs, v, -, hav, hfv, hap⟩ := evalLet_fvar_inv hl
  rw [hf0] at hfv; cases hfv
  obtain ⟨x, rfl, -⟩ := argVals_single hav
  obtain ⟨g, us, ar, rfl, har⟩ := applyVal_pap_of_ok hap
  -- `Rv` of the closure parameter
  have hlt : us.length < ar := by
    obtain ⟨hl1, hlps, hall⟩ := hrel
    have h0 : 0 < ps.length := by rw [hlps]; simp
    have := hall 0 (by simp) (by rw [← hl1]; simp) h0
    have hps0 : ps[0] = .obj := by
      cases ps with
      | nil => simp at h0
      | cons p ps => simp at hp0; simp [hp0]
    rw [hps0] at this
    rw [← hrar g ar har]; exact rv_pap_lt this
  rw [hb]
  rw [SrcOK]
  refine ⟨?_, ?_, ?_, fun v hev => ?_⟩
  · rw [hd]
    exact ⟨fun u hu => (henv _ u hu).fc, argsFC_of_deep henv _⟩
  · rw [hd]
    intro u avs' hu havs'
    rw [hf0] at hu; cases hu
    obtain ⟨y, rfl, -⟩ := argVals_single havs'
    simp only [ChainOK]
    exact ⟨fun _ _ _ => ⟨g, us, ar, rfl, har, hlt⟩, fun _ _ _ => trivial⟩
  · intro args' h; rw [hd] at h; cases h
  exact sok_ret (fc_head (evalLet_deep (fun m' _ => hcd m') henv hev).fc) _

theorem decl_depth : P4.decl? nDepthInst = some dsClo2[12] := rfl
def B12 : Code .impure := bodyOf dsClo2[12]
theorem hb12 : dsClo2[12].value = .code B12 := rfl
def C12 : Cases .impure := casesC B12
theorem hC12 : B12 = .cases C12 := rfl
def q312 : FVarId := dsClo2[12].params[0]!.fvarId
def S12 : Code .impure := match C12.alts[1]! with
  | .ctorAlt _ c _ => c
  | _ => .return default
def e1 : LetDecl .impure := letD S12
def e2 : LetDecl .impure := letD (letK S12)
def e3 : LetDecl .impure := letD (letK (letK S12))
theorem hS12 : S12 = .let e1 (.let e2 (.let e3 (.return e3.fvarId))) := rfl
theorem he1 : e1.value = .oproj 0 C12.discr := rfl
theorem he2 : e2.value = .fap nDepthInst #[.fvar e1.fvarId] := rfl
theorem he3 : ∃ ci, e3.value = .ctor ci #[.fvar e2.fvarId] := ⟨_, rfl⟩
theorem hC12d : C12.discr = q312 := rfl

theorem alt12_tag {t : Nat} {code : Code .impure} (h : altForTag C12.alts.toList t = some code) :
    (t = 0 ∧ code = .return q312) ∨ (t = 1 ∧ code = S12) := by
  have hl : C12.alts.toList = [C12.alts[0]!, C12.alts[1]!] := rfl
  rw [hl] at h
  have h0 : C12.alts[0]! = .ctorAlt ⟨`PureVeirTest.Regress.auto_inline.N.z, 0, 0, 0, 0⟩ (.return q312) := rfl
  have h1 : C12.alts[1]! = .ctorAlt ⟨`PureVeirTest.Regress.auto_inline.N.s, 1, 1, 0, 0⟩ S12 := rfl
  rw [h0, h1] at h
  unfold altForTag at h
  simp [List.findSome?, Option.orElse] at h
  by_cases e0 : 0 = t
  · subst e0; simp at h; exact .inl ⟨rfl, h.symm⟩
  · by_cases e1' : 1 = t
    · subst e1'; simp at h; exact .inr ⟨rfl, h.symm⟩
    · simp [e0, e1'] at h

theorem ne_e1_312 : e1.fvarId ≠ q312 := fv_ne (a := 322) (b := 312) (by decide)

theorem depth_srcOK (R : RtCtx) [NoKinds R] {n : Nat} {vs : List IVal} {w : IVal}
    (hcd : callDecl P4 n nDepthInst vs = .ok w) (hvs : ∀ u ∈ vs, DeepFC u) :
    SrcOK R P4 nDepthInst n (bindParams [] (declParams dsClo2[12]) vs) B12 := by
  obtain ⟨n', rfl, -, he⟩ := callDecl_inv' decl_depth hb12 hcd
  rw [hC12] at he ⊢
  obtain ⟨kf, v0, t0, code0, rfl, hfind0, htag0, halt0, hc0⟩ := evalCode_cases_inv he
  have henv : EnvDeep (bindParams [] (declParams dsClo2[12]) vs) := envDeep_bind hvs
  have hv0 : (∃ ci os sc, v0 = .ctor ci os sc) ∨ v0 = .num 0 := by
    rcases alt12_tag halt0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases v0 with
      | ctor ci os sc => exact .inl ⟨ci, os, sc, rfl⟩
      | num k => simp [tagOf] at htag0; exact .inr (by rw [htag0])
      | _ => simp [tagOf] at htag0
    · rw [hS12] at hc0
      obtain ⟨k1, v1, -, h1, -⟩ := evalCode_let_inv hc0
      rw [he1] at h1
      obtain ⟨ci, os, sc, hx, -⟩ := evalLet_oproj h1
      rw [hfind0] at hx; cases hx
      exact .inl ⟨_, _, _, rfl⟩
  have hv0d : DeepFC v0 := henv _ _ hfind0
  rw [SrcOK]
  refine ⟨NoKinds.noBit, fun v hv => ?_, fun t code ht hc => ?_⟩
  · rw [hfind0] at hv; cases hv
    rcases hv0 with ⟨ci, os, sc, rfl⟩ | rfl
    · exact .inl ⟨ci, os, sc, rfl, NoKinds.plain ci⟩
    · exact .inr (.inr (.inl ⟨0, rfl⟩))
  rcases alt12_tag hc with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact sok_ret (fun v hv => (henv _ v hv).fc) _
  rw [hS12, SrcOK]
  refine ⟨?_, ?_, ?_, fun v1 h1 => ?_⟩
  · rw [he1]; intro v hv; rw [hfind0] at hv; cases hv; exact hv0d.fc
  · rw [he1]; exact NoKinds.varPlain _ _
  · intro args h; rw [he1] at h; cases h
  have hv1 : DeepFC v1 := evalLet_deep (fun m _ => callDeep4 m) henv h1
  have henv1 := envDeep_cons henv (x := e1.fvarId) hv1
  rcases kf with _ | kf
  · trivial
  rw [SrcOK]
  refine ⟨?_, ?_, ?_, fun v2 h2 => ?_⟩
  · rw [he2]; exact argsFC_of_deep henv1 _
  · rw [he2]; trivial
  · intro args _ hk; cases hk
  have hv2 : DeepFC v2 := evalLet_deep (fun m _ => callDeep4 m) henv1 h2
  have henv2 := envDeep_cons henv1 (x := e2.fvarId) hv2
  obtain ⟨ci, hci⟩ := he3
  rcases kf with _ | kf
  · trivial
  rw [SrcOK]
  refine ⟨?_, ?_, ?_, fun v3 h3 => ?_⟩
  · rw [hci]; exact argsFC_of_deep henv2 _
  · rw [hci]; exact NoKinds.plain _
  · intro args h; rw [hci] at h; cases h
  exact sok_ret (fc_head (evalLet_deep (fun m _ => callDeep4 m) henv2 h3).fc) _

theorem decl_dbl : P4.decl? nDbl = some dsClo2[20] := rfl
def B20 : Code .impure := bodyOf dsClo2[20]
theorem hb20 : dsClo2[20].value = .code B20 := rfl
def f1 : LetDecl .impure := letD B20
def f2 : LetDecl .impure := letD (letK B20)
theorem hB20 : B20 = .let f1 (.let f2 (.return f2.fvarId)) := rfl
theorem hf2 : ∃ ci, f2.value = .ctor ci #[.fvar f1.fvarId] := ⟨_, rfl⟩

theorem dbl_ctor {n : Nat} {vs : List IVal} {w : IVal} (h : callDecl P4 n nDbl vs = .ok w) :
    ∃ ci os sc, w = .ctor ci os sc := by
  obtain ⟨n', -, -, he⟩ := callDecl_inv' decl_dbl hb20 h
  rw [hB20] at he
  obtain ⟨k1, v1, -, -, he⟩ := evalCode_let_inv he
  obtain ⟨k2, v2, -, h2, he⟩ := evalCode_let_inv he
  have := evalCode_ret he
  rw [find_cons_eq] at this; cases this
  obtain ⟨ci, hci⟩ := hf2
  rw [hci] at h2
  obtain ⟨os, sc, rfl⟩ := evalLet_ctor h2
  exact ⟨ci, os, sc, rfl⟩

theorem decl_instAppC : P4.decl? nInstAppC = some dsClo2[6] := rfl
def B6 : Code .impure := bodyOf dsClo2[6]
theorem hb6 : dsClo2[6].value = .code B6 := rfl
def g1' : LetDecl .impure := letD B6
def g2' : LetDecl .impure := letD (letK B6)
theorem hB6 : B6 = .let g1' (.let g2' (.return g2'.fvarId)) := rfl
theorem hg2' : g2'.value = .fap nDbl #[.fvar g1'.fvarId] := rfl

theorem instAppC_ctor {n : Nat} {vs : List IVal} {w : IVal}
    (h : callDecl P4 n nInstAppC vs = .ok w) : ∃ ci os sc, w = .ctor ci os sc := by
  obtain ⟨n', -, -, he⟩ := callDecl_inv' decl_instAppC hb6 h
  rw [hB6] at he
  obtain ⟨k1, v1, -, -, he⟩ := evalCode_let_inv he
  obtain ⟨k, hk⟩ := evalCode_let_ret he
  rw [hg2'] at hk
  obtain ⟨k', vs', hc⟩ := evalLet_fap hk
  exact dbl_ctor hc

theorem hud78 : ∃ ci, ud78.value = .ctor ci #[] := ⟨_, rfl⟩
theorem hC14d : C14.discr = ud79.fvarId := rfl
theorem hud50 : ud50.value = .oproj 0 ud79.fvarId := rfl
theorem jp_simple : simpleB nUseAll jpD.value = true := by decide +kernel
theorem nInstAppC_ne : nInstAppC ≠ nUseAll := by simp [nInstAppC, nUseAll]
theorem nDepth_ne : nDepthInst ≠ nUseAll := by simp [nDepthInst, nUseAll]
theorem nDbl_ne : nDbl ≠ nUseAll := by simp [nDbl, nUseAll]
theorem ne379_350 : ud50.fvarId ≠ ud79.fvarId := fv_ne (a := 350) (b := 379) (by decide)

theorem useAll_srcOK (R : RtCtx) [NoKinds R] {ρ0 : IEnv} (henv : EnvDeep ρ0) :
    ∀ n, SrcOK R P4 nUseAll n ρ0 B14 := by
  intro n
  rw [hB14]
  rcases n with _ | n
  · trivial
  rw [SrcOK, hK14]
  obtain ⟨c78, hc78⟩ := hud78
  rcases n with _ | n
  · trivial
  rw [SrcOK]
  refine ⟨?_, ?_, ?_, fun v78 h78 => ?_⟩
  · rw [hc78]; exact argsFC_nil
  · rw [hc78]; exact NoKinds.plain _
  · intro args h; rw [hc78] at h; cases h
  rcases n with _ | n
  · trivial
  rw [SrcOK]
  refine ⟨?_, ?_, ?_, fun v79 h79 => ?_⟩
  · rw [uhd79]; exact argsFC_nil
  · rw [uhd79]; trivial
  · intro args h; rw [uhd79] at h; injection h with h; exact absurd h nInstAppC_ne
  rw [uhd79] at h79
  obtain ⟨m79, a79, -, ha79, hc79⟩ := evalLet_fap_fuel h79
  have ha79' : a79 = [] := by
    change PureVeir.Res.ok [] = _ at ha79
    cases ha79; rfl
  subst ha79'
  obtain ⟨ci, os, sc, rfl⟩ := instAppC_ctor hc79
  have hd79 : DeepFC (.ctor ci os sc) := callDeep4 _ _ _ _ hc79 (by simp)
  rcases n with _ | n
  · trivial
  rw [SrcOK]
  refine ⟨NoKinds.noBit, fun v hv => ?_, fun t code ht hc => ?_⟩
  · rw [hC14d, find_cons_eq] at hv; cases hv; exact .inl ⟨ci, os, sc, rfl, NoKinds.plain ci⟩
  obtain ⟨a, ha, rfl⟩ := altForTag_mem hc
  rcases alts14 a ha with ⟨u, hu⟩ | hu <;> rw [hu]
  · rcases n with _ | n
    · trivial
    · simp [SrcOK]
  rw [hS14]
  rcases n with _ | n
  · trivial
  rw [SrcOK]
  refine ⟨?_, ?_, ?_, fun v50 h50 => ?_⟩
  · rw [hud50]
    intro v hv; rw [find_cons_eq] at hv; cases hv; exact hd79.fc
  · rw [hud50]; exact NoKinds.varPlain _ _
  · intro args h; rw [hud50] at h; cases h
  have hv50 : DeepFC v50 := by
    rw [hud50] at h50
    obtain ⟨ci', os', sc', hx, ho⟩ := evalLet_oproj h50
    rw [find_cons_eq] at hx; cases hx
    rw [DeepFC] at hd79; exact hd79 v50 (List.mem_of_getElem? ho)
  have hp334 : ∀ v, IEnv.find? ((ud50.fvarId, v50) :: (ud79.fvarId, IVal.ctor ci os sc) ::
      (ud78.fvarId, v78) :: (jpD.fvarId, .jp ρ0 (jpParams jpD) jpD.value) :: ρ0) p334 = some v →
      DeepFC v := by
    intro v hv
    rw [find_cons_ne ne350_334, find_cons_ne ne379_334, find_cons_ne ne378_334,
      find_cons_ne ne361_334] at hv
    exact henv _ _ hv
  rcases n with _ | n
  · trivial
  rw [SrcOK]
  refine ⟨?_, ?_, ?_, fun v53 h53 => ?_⟩
  · rw [uhd53]; exact argsFC_one (fun v hv => (hp334 v hv).fc)
  · rw [uhd53]; trivial
  · intro args h; rw [uhd53] at h; injection h with h; exact absurd h nDepth_ne
  have hv53 : DeepFC v53 := by
    rw [uhd53] at h53
    obtain ⟨m53, a53, -, ha53, hc53⟩ := evalLet_fap_fuel h53
    obtain ⟨x53, rfl, hx53⟩ := argVals_single ha53
    simp only [argVal] at hx53
    cases hq : IEnv.find? ((ud50.fvarId, v50) :: (ud79.fvarId, IVal.ctor ci os sc) ::
      (ud78.fvarId, v78) :: (jpD.fvarId, .jp ρ0 (jpParams jpD) jpD.value) :: ρ0) p334 with
    | none => rw [hq] at hx53; simp [PureVeir.Res.ofOption] at hx53
    | some q =>
      rw [hq] at hx53; simp [PureVeir.Res.ofOption] at hx53; subst hx53
      exact callDeep4 _ _ _ _ hc53 (by simpa using hp334 _ hq)
  rcases n with _ | n
  · trivial
  rw [SrcOK]
  refine ⟨?_, ?_, ?_, fun v400 h400 => ?_⟩
  · rw [uhd400]; exact argsFC_one (fc_head hv53.fc)
  · rw [uhd400]; trivial
  · intro args h; rw [uhd400] at h; injection h with h; exact absurd h nDbl_ne
  have hv400 : DeepFC v400 := by
    rw [uhd400] at h400
    obtain ⟨m4, a4, -, ha4, hc4⟩ := evalLet_fap_fuel h400
    obtain ⟨x4, rfl, hx4⟩ := argVals_single ha4
    simp only [argVal, find_cons_eq, PureVeir.Res.ofOption] at hx4
    cases hx4
    exact callDeep4 _ _ _ _ hc4 (by simpa using hv53)
  rcases n with _ | n
  · trivial
  rw [SrcOK]
  refine ⟨argsFC_one (fc_head hv400.fc), fun vs ρ' ps body hvs hj => ?_⟩
  rw [find_cons_ne ne400_361, find_cons_ne ne353_361, find_cons_ne ne350_361,
    find_cons_ne ne379_361, find_cons_ne ne378_361, find_cons_eq] at hj
  cases hj
  obtain ⟨x', rfl, hx'⟩ := argVals_single hvs
  simp only [argVal, find_cons_eq, PureVeir.Res.ofOption] at hx'
  cases hx'
  exact srcOK_simple (fun m => callDeep4 m) n _ _ (envDeep_bind' henv (by simpa using hv400))
    jp_simple

/-! ### The six closure applications -/

theorem decl_C0_f : P4.decl? `PureVeirTest.Regress.auto_inline.C0.f = some dsClo2[3] := rfl
theorem app_C0_f : bodyOf dsClo2[3] = .let (letD (bodyOf dsClo2[3]))
    (.return (letD (bodyOf dsClo2[3])).fvarId) := rfl
theorem appv_C0_f : (letD (bodyOf dsClo2[3])).value =
    .fvar ⟨.num `_uniq 113⟩ #[.fvar ⟨.num `_uniq 114⟩] := rfl
theorem appp_C0_f : declParams dsClo2[3] = [⟨.num `_uniq 113⟩, ⟨.num `_uniq 114⟩] := rfl
theorem appps_C0_f : (dsClo2[3].params.toList.mapM fun p => rtyOf p.type) = .ok [.obj, .obj] := rfl

theorem decl_C1_f : P4.decl? `PureVeirTest.Regress.auto_inline.C1.f = some dsClo2[8] := rfl
theorem app_C1_f : bodyOf dsClo2[8] = .let (letD (bodyOf dsClo2[8]))
    (.return (letD (bodyOf dsClo2[8])).fvarId) := rfl
theorem appv_C1_f : (letD (bodyOf dsClo2[8])).value =
    .fvar ⟨.num `_uniq 98⟩ #[.fvar ⟨.num `_uniq 99⟩] := rfl
theorem appp_C1_f : declParams dsClo2[8] = [⟨.num `_uniq 98⟩, ⟨.num `_uniq 99⟩] := rfl
theorem appps_C1_f : (dsClo2[8].params.toList.mapM fun p => rtyOf p.type) = .ok [.obj, .obj] := rfl

theorem decl_C2_f : P4.decl? `PureVeirTest.Regress.auto_inline.C2.f = some dsClo2[16] := rfl
theorem app_C2_f : bodyOf dsClo2[16] = .let (letD (bodyOf dsClo2[16]))
    (.return (letD (bodyOf dsClo2[16])).fvarId) := rfl
theorem appv_C2_f : (letD (bodyOf dsClo2[16])).value =
    .fvar ⟨.num `_uniq 83⟩ #[.fvar ⟨.num `_uniq 84⟩] := rfl
theorem appp_C2_f : declParams dsClo2[16] = [⟨.num `_uniq 83⟩, ⟨.num `_uniq 84⟩] := rfl
theorem appps_C2_f : (dsClo2[16].params.toList.mapM fun p => rtyOf p.type) = .ok [.obj, .obj] := rfl

theorem decl_C3_f : P4.decl? `PureVeirTest.Regress.auto_inline.C3.f = some dsClo2[23] := rfl
theorem app_C3_f : bodyOf dsClo2[23] = .let (letD (bodyOf dsClo2[23]))
    (.return (letD (bodyOf dsClo2[23])).fvarId) := rfl
theorem appv_C3_f : (letD (bodyOf dsClo2[23])).value =
    .fvar ⟨.num `_uniq 68⟩ #[.fvar ⟨.num `_uniq 69⟩] := rfl
theorem appp_C3_f : declParams dsClo2[23] = [⟨.num `_uniq 68⟩, ⟨.num `_uniq 69⟩] := rfl
theorem appps_C3_f : (dsClo2[23].params.toList.mapM fun p => rtyOf p.type) = .ok [.obj, .obj] := rfl

theorem decl_OpNo_op : P4.decl? `PureVeirTest.Regress.auto_inline.OpNo.op = some dsClo2[28] := rfl
theorem app_OpNo_op : bodyOf dsClo2[28] = .let (letD (bodyOf dsClo2[28]))
    (.return (letD (bodyOf dsClo2[28])).fvarId) := rfl
theorem appv_OpNo_op : (letD (bodyOf dsClo2[28])).value =
    .fvar ⟨.num `_uniq 233⟩ #[.fvar ⟨.num `_uniq 234⟩] := rfl
theorem appp_OpNo_op : declParams dsClo2[28] = [⟨.num `_uniq 233⟩, ⟨.num `_uniq 234⟩] := rfl
theorem appps_OpNo_op : (dsClo2[28].params.toList.mapM fun p => rtyOf p.type) = .ok [.obj, .obj] := rfl

theorem decl_Tbl_get : P4.decl? `PureVeirTest.Regress.auto_inline.Tbl.get = some dsClo2[30] := rfl
theorem app_Tbl_get : bodyOf dsClo2[30] = .let (letD (bodyOf dsClo2[30]))
    (.return (letD (bodyOf dsClo2[30])).fvarId) := rfl
theorem appv_Tbl_get : (letD (bodyOf dsClo2[30])).value =
    .fvar ⟨.num `_uniq 263⟩ #[.fvar ⟨.num `_uniq 264⟩] := rfl
theorem appp_Tbl_get : declParams dsClo2[30] = [⟨.num `_uniq 263⟩, ⟨.num `_uniq 264⟩] := rfl
theorem appps_Tbl_get : (dsClo2[30].params.toList.mapM fun p => rtyOf p.type) = .ok [.obj, .obj] := rfl

theorem mem_names {n : Name} (h : [`PureVeirTest.Regress.auto_inline.C0.f, `PureVeirTest.Regress.auto_inline.C1.f,
     `PureVeirTest.Regress.auto_inline.C2.f, `PureVeirTest.Regress.auto_inline.C3.f,
     `PureVeirTest.Regress.auto_inline.OpNo.op, `PureVeirTest.Regress.auto_inline.Tbl.get,
     `PureVeirTest.Regress.auto_inline.depthInst, `PureVeirTest.Regress.auto_inline.useAll].contains n = true) :
    n = `PureVeirTest.Regress.auto_inline.C0.f ∨ n = `PureVeirTest.Regress.auto_inline.C1.f ∨
    n = `PureVeirTest.Regress.auto_inline.C2.f ∨ n = `PureVeirTest.Regress.auto_inline.C3.f ∨
    n = `PureVeirTest.Regress.auto_inline.OpNo.op ∨ n = `PureVeirTest.Regress.auto_inline.Tbl.get ∨
    n = `PureVeirTest.Regress.auto_inline.depthInst ∨ n = `PureVeirTest.Regress.auto_inline.useAll := by
  have h' := List.elem_iff.mp h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h'
  exact h'

/-- **`SrcOK` of every declaration of `useAll_t`**, for every argument list related to the
    arguments of a call and on which the call returns: the source part of the model's guard. -/
theorem useAllT_srcOK (R : RtCtx) [NoKinds R] (hrar : ∀ g ar, P4.arity? g = some ar → R.arity g = ar)
    (m : MemoryState) (args : List RuntimeValue) :
    ∀ (g : Name) (d : Decl .impure) (body : Code .impure) (ps : List RTy) (rt : RTy) (n : Nat)
      (vs : List IVal) (w : IVal), SigT P4 g d ps rt → d.value = .code body →
      RvListT R m ps vs args → callDecl P4 n g vs = .ok w →
      SrcOK R P4 g n (bindParams [] (declParams d) vs) body := by
  intro g d body ps rt n vs w hsig hb hrel hcd
  obtain ⟨hd, -, hps, -⟩ := hsig
  obtain ⟨hmem, rfl⟩ := IProg.ofDecls_decl hd
  have hb' := body_of_isCode (List.all_eq_true.mp dsClo2_code d hmem)
  rw [hb'] at hb; cases hb
  have hdeep := rvListT_deep hrel
  have henv : EnvDeep (bindParams [] (declParams d) vs) := envDeep_bind hdeep
  have hs := List.all_eq_true.mp dsClo2_simple d hmem
  simp only [Bool.or_eq_true] at hs
  rcases hs with hs | hs
  · exact srcOK_simple (fun m => callDeep4 m) n _ _ henv hs
  have hcd4 : ∀ m, CallDeep P4 m := fun m => callDeep4 m
  rcases mem_names hs with hn | hn | hn | hn | hn | hn | hn | hn <;> rw [hn] at hd hcd ⊢
  · rw [decl_C0_f] at hd; cases hd
    rw [appps_C0_f] at hps; cases hps
    exact srcOK_app hcd4 hrar decl_C0_f rfl app_C0_f appv_C0_f appp_C0_f
      (fv_ne (a := 114) (b := 113) (by decide)) hrel rfl hcd
  · rw [decl_C1_f] at hd; cases hd
    rw [appps_C1_f] at hps; cases hps
    exact srcOK_app hcd4 hrar decl_C1_f rfl app_C1_f appv_C1_f appp_C1_f
      (fv_ne (a := 99) (b := 98) (by decide)) hrel rfl hcd
  · rw [decl_C2_f] at hd; cases hd
    rw [appps_C2_f] at hps; cases hps
    exact srcOK_app hcd4 hrar decl_C2_f rfl app_C2_f appv_C2_f appp_C2_f
      (fv_ne (a := 84) (b := 83) (by decide)) hrel rfl hcd
  · rw [decl_C3_f] at hd; cases hd
    rw [appps_C3_f] at hps; cases hps
    exact srcOK_app hcd4 hrar decl_C3_f rfl app_C3_f appv_C3_f appp_C3_f
      (fv_ne (a := 69) (b := 68) (by decide)) hrel rfl hcd
  · rw [decl_OpNo_op] at hd; cases hd
    rw [appps_OpNo_op] at hps; cases hps
    exact srcOK_app hcd4 hrar decl_OpNo_op rfl app_OpNo_op appv_OpNo_op appp_OpNo_op
      (fv_ne (a := 234) (b := 233) (by decide)) hrel rfl hcd
  · rw [decl_Tbl_get] at hd; cases hd
    rw [appps_Tbl_get] at hps; cases hps
    exact srcOK_app hcd4 hrar decl_Tbl_get rfl app_Tbl_get appv_Tbl_get appp_Tbl_get
      (fv_ne (a := 264) (b := 263) (by decide)) hrel rfl hcd
  · have hd' : P4.decl? nDepthInst = some d := hd
    rw [decl_depth] at hd'; cases hd'
    exact depth_srcOK R hcd hdeep
  · have hd' : P4.decl? nUseAll = some d := hd
    rw [decl_useAll] at hd'; cases hd'
    exact useAll_srcOK R henv n

/-- At the calls of `useAll_t`, the model's guard reduces to the global objects of the memory
    and the conformance of the arguments (for a runtime context with the program's arities). -/
theorem useAllT_guard (T : MTy → TypeAttr) (R : RtCtx) [NoKinds R]
    (hrar : ∀ g ar, P4.arity? g = some ar → R.arity g = ar) (fn : MFunc) (s : ByteArray)
    (a : Array RuntimeValue) (m : MemoryState) (hg : GlobalsOK m) (hf : ArgsFitM T fn a) :
    CallGuard T R P4 fn s a m :=
  ⟨hg, hf, fun g d body ps rt n vs w hs _ hb hr hc =>
    useAllT_srcOK R hrar m a.toList g d body ps rt n vs w hs hb hr hc⟩

end PureVeirTest.GuardNonVacuity
