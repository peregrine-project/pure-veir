module

public import PureVeir.Proof.RcRet.Need
public import PureVeir.Proof.RcRet.Pass
public import PureVeir.Proof.RcFree.Src
import all Lean.Compiler.LCNF.Basic

/-!
# The source judgment from the evaluation, with bytes and a bound on the fuel

The text of `RcMain/SrcP.lean` and `RcFree/Src.lean`. Two changes. The preconditions of callees and of join points say that
the evaluation returns with a fuel below `N`: this is what the induction over calls decreases (`Knot.lean`). They also say
that the bytes stay below `2 ^ 64`; so code that builds or applies a closure has no such evaluation, and the rules of
closures are not needed.
-/

@[expose] public section

namespace PureVeir.Proof.RcRet

open PureVeir.Proof.RcMain (CValP VTy TEnv ProgP DSynP LetOK tParams tParams_find tParams_cons fv_sub fv_usesJ usesJ
  let_inv bind_ok_inv cval_evalP letOK_val)
open PureVeir.Proof.RcBig (altNB altNB_let altNB_jp altNB_cases)
open PureVeir.Proof.RcMain.Free
open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof

variable {Cs Bs : List Name} {ar : Name → Nat} {Pe Pg : IProg} {io : FVarId → Bool}
  {pf : Name → Option (List Bool)} {N : Nat}

/-- The call returns with a fuel below `N`, on values of the fragment, and its bytes are below `2 ^ 64`. -/
def PreE (P : IProg) (Cs : List Name) (ar : Name → Nat) (N : Nat) (f : Name) (vs : List IVal) : Prop :=
  (∃ n w, n < N ∧ callDecl P n f vs = .ok w) ∧ (∀ v ∈ vs, CValP Cs ar v) ∧ needN P f vs < 2 ^ 64

/-- The body `b` of a join point returns on the arguments `vs` with a fuel of at most `N`, and its bytes are below
    `2 ^ 64`: the precondition of a jump. -/
def PreJ (P : IProg) (Cs : List Name) (ar : Name → Nat) (N : Nat) (ρ : IEnv) (ps : List FVarId)
    (b : Code .impure) (vs : List IVal) : Prop :=
  (∀ v ∈ vs, CValP Cs ar v) ∧ ps.length = vs.length ∧
    (∃ n w, n ≤ N ∧ evalCode P n (bindParams ρ ps vs) b = .ok w) ∧ (budB P (bindParams ρ ps vs) b).b < 2 ^ 64

/-- The join point `j`, bound to `.jp ρ₁ xs b` in the evaluation, is the entry `s` of the
    derivation: the premises of `SrcLJ.jmp` for `s`. -/
structure JOk (Pe : IProg) (Cs : List Name) (ar : Name → Nat) (N : Nat) (C : RC.Ctx) (env : Compiler.Env)
    (ρd : IEnv) (s : JpC) (j : FVarId) (ρ₁ : IEnv) (xs : List FVarId) (b : Code .impure) : Prop where
  find : ρd.find? j = some (.jp s.ρ' s.xs s.body)
  hxs : s.xs = xs
  label : ∃ ps, env.jps[j]? = some (s.l, ps) ∧ (∀ t ∈ ps, t = .obj) ∧ ps.length = xs.length
  henv : ∀ (z : FVarId) (q : String) (t : RTy), s.envD.vars[z]? = some (q, t) → env.vars[z]? = some (q, t)
  own : ∀ z ∈ s.own, ∃ q, s.envD.vars[z]? = some (q, .obj)
  sub : ∀ x v, s.ρ'.find? x = some v → IVal.FirstClass v →
    ρd.find? x = some v ∧ ∃ e, s.envD.vars[x]? = some e
  jpFV : C.jpFV j = s.own
  jpObj : ∀ b ∈ C.jpObj j, b = true
  nodup : s.own.Nodup
  pre : ∀ vs, PreJ Pe Cs ar N ρ₁ xs b vs → s.Pre vs ∧ s.Bj vs ≤ budB Pe (bindParams ρ₁ xs vs) b

/-- The invariant of the induction: the types `Γ` are those of `env`; the first-class values of the
    evaluation's `ρe` and the derivation's `ρd` agree and have their types; the join points are
    entries of `Js`; the free variables of the join points are in scope. -/
structure InvP (Pe : IProg) (Cs : List Name) (ar : Name → Nat) (N : Nat) (C : RC.Ctx) (Js : List JpC)
    (Γ : TEnv) (env : Compiler.Env) (ρe ρd : IEnv) : Prop where
  ty : ∀ x, (env.vars[x]?).map (·.2) = Γ.find x
  val : ∀ x v, ρe.find? x = some v → IVal.FirstClass v → ∃ t, Γ.find x = some t ∧ VTy Cs ar t v
  fwd : ∀ x v, ρe.find? x = some v → IVal.FirstClass v → ρd.find? x = some v
  bwd : ∀ x v, ρd.find? x = some v → IVal.FirstClass v → ρe.find? x = some v
  jps : ∀ j ρ₁ xs b, ρe.find? j = some (.jp ρ₁ xs b) → Γ.find j = none ∧
    ∃ s ∈ Js, JOk Pe Cs ar N C env ρd s j ρ₁ xs b
  free : ∀ j, ∀ z ∈ C.jpFV j, Γ.find z ≠ none

section
variable {C : RC.Ctx} {Js : List JpC} {Γ : TEnv} {env : Compiler.Env} {ρe ρd : IEnv}

theorem InvP.some (h : InvP Pe Cs ar N C Js Γ env ρe ρd) {x : FVarId} {t : RTy}
    (hx : Γ.find x = Option.some t) : ∃ q, env.vars[x]? = Option.some (q, t) := by
  have := h.ty x
  rw [hx] at this
  cases he : env.vars[x]? with
  | none => rw [he] at this; cases this
  | some e =>
    rw [he] at this
    simp only [Option.map_some, Option.some.injEq] at this
    exact ⟨e.1, by rw [← this]⟩

theorem InvP.none (h : InvP Pe Cs ar N C Js Γ env ρe ρd) {x : FVarId}
    (hx : Γ.find x = Option.none) : env.vars[x]? = Option.none := by
  have := h.ty x
  rw [hx] at this
  simpa using this

/-- A variable with a value in the evaluation, in scope: its value is first-class. -/
theorem InvP.look (h : InvP Pe Cs ar N C Js Γ env ρe ρd) {x : FVarId} {v : IVal} {t : RTy}
    (hx : ρe.find? x = Option.some v) (hΓ : Γ.find x = Option.some t) :
    VTy Cs ar t v ∧ ρd.find? x = Option.some v ∧ IVal.FirstClass v := by
  have hfc : IVal.FirstClass v := by
    cases v with
    | jp ρ₁ xs b => have := (h.jps x ρ₁ xs b hx).1; rw [hΓ] at this; cases this
    | _ => trivial
  obtain ⟨t', ht, hv⟩ := h.val x v hx hfc
  rw [hΓ] at ht; cases ht
  exact ⟨hv, h.fwd x v hx hfc, hfc⟩

/-- `JOk` in a larger scope. -/
theorem JOk.step {C' : RC.Ctx} {env' : Compiler.Env} {ρd' : IEnv} {s : JpC} {j : FVarId}
    {ρ₁ : IEnv} {xs : List FVarId} {b : Code .impure} (h : JOk Pe Cs ar N C env ρd s j ρ₁ xs b)
    (hv : ∀ (z : FVarId) e, env.vars[z]? = Option.some e → env'.vars[z]? = Option.some e)
    (hd : ∀ (z : FVarId) e, env.vars[z]? = Option.some e → ρd'.find? z = ρd.find? z)
    (hj : ρd'.find? j = ρd.find? j) (hl : env'.jps[j]? = env.jps[j]?)
    (hfv : C'.jpFV j = C.jpFV j) (ho : C'.jpObj j = C.jpObj j) :
    JOk Pe Cs ar N C' env' ρd' s j ρ₁ xs b where
  find := hj.trans h.find
  hxs := h.hxs
  label := by rw [hl]; exact h.label
  henv := fun z q t hz => hv z _ (h.henv z q t hz)
  own := h.own
  sub := fun x v hx hfc => by
    obtain ⟨h1, e, he⟩ := h.sub x v hx hfc
    exact ⟨by rw [hd x e (h.henv x e.1 e.2 he)]; exact h1, e, he⟩
  jpFV := hfv.trans h.jpFV
  jpObj := by rw [ho]; exact h.jpObj
  nodup := h.nodup
  pre := h.pre

/-- The invariant after `let y`. -/
theorem InvP.insert (h : InvP Pe Cs ar N C Js Γ env ρe ρd) {y : FVarId} {t : RTy} {v : IVal}
    (hy : Γ.find y = Option.none) (hv : VTy Cs ar t v) {r : String} {env' : Compiler.Env}
    (h1 : env'.vars = env.vars.insert y (r, t)) (h2 : env'.jps = env.jps) :
    InvP Pe Cs ar N C Js ((y, t) :: Γ) env' ((y, v) :: ρe) ((y, v) :: ρd) := by
  have hne : ∀ z e, env.vars[z]? = Option.some e → (y == z) = false := by
    intro z e hz
    refine beq_false_of_ne fun hyz => ?_
    subst hyz
    rw [h.none hy] at hz; cases hz
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [h1, TEnv.find_cons, Std.HashMap.getElem?_insert]
    split
    · rfl
    · exact h.ty x
  · intro x u hx hfc
    rw [IEnv.find?_cons] at hx
    rw [TEnv.find_cons]
    split at hx
    · rename_i hb; cases hx; exact ⟨t, by simp [hb], hv⟩
    · rename_i hb; simp only [hb]; exact h.val x u hx hfc
  · intro x u hx hfc
    rw [IEnv.find?_cons] at hx ⊢
    split at hx
    · rename_i hb; simp only [hb, ite_true]; exact hx
    · rename_i hb; simp only [hb]; exact h.fwd x u hx hfc
  · intro x u hx hfc
    rw [IEnv.find?_cons] at hx ⊢
    split at hx
    · rename_i hb; simp only [hb, ite_true]; exact hx
    · rename_i hb; simp only [hb]; exact h.bwd x u hx hfc
  · intro j ρ₁ xs b hx
    rw [IEnv.find?_cons] at hx
    split at hx
    · cases hx; have := hv.firstClass; exact this.elim
    · rename_i hb
      have hb' : (y == j) = false := by simpa using hb
      obtain ⟨hn, s, hs, hok⟩ := h.jps j ρ₁ xs b hx
      refine ⟨by rw [TEnv.find_cons, hb']; exact hn, s, hs, hok.step ?_ ?_ ?_ (by rw [h2]) rfl rfl⟩
      · intro z e hz
        rw [h1, Std.HashMap.getElem?_insert, hne z e hz]; exact hz
      · intro z e hz
        rw [IEnv.find?_cons, hne z e hz]; rfl
      · rw [IEnv.find?_cons, hb']; rfl
  · intro j z hz
    rw [TEnv.find_cons]
    split
    · simp
    · exact h.free j z hz

/-- The invariant in the body of a join point or declaration: object parameters bound. -/
theorem InvP.params : ∀ (pl : List (Param .impure)) (names : List String) (ts : List RTy)
    (vs : List IVal) {Γ : TEnv} {env : Compiler.Env} {ρe ρd : IEnv},
    InvP Pe Cs ar N C Js Γ env ρe ρd → names.length = pl.length → ts.length = pl.length →
    vs.length = pl.length → (pl.map (·.fvarId)).Nodup → (∀ p ∈ pl.map (·.fvarId), Γ.find p = Option.none) →
    (∀ t ∈ ts, t = .obj) → (∀ v ∈ vs, CValP Cs ar v) →
    InvP Pe Cs ar N C Js (tParams Γ (pl.map (·.fvarId)))
      { env with vars := foldVars (pl.zip (names.zip ts)) env.vars }
      (bindParams ρe (pl.map (·.fvarId)) vs) (bindParams ρd (pl.map (·.fvarId)) vs)
  | [], names, ts, vs, Γ, env, ρe, ρd, h, _, _, _, _, _, _, _ => by
    simpa [tParams, bindParams, foldVars] using h
  | p :: pl, n :: names, t :: ts, v :: vs, Γ, env, ρe, ρd, h, h1, h2, h3, hnd, hf, ht, hv => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hto : t = .obj := ht t List.mem_cons_self
    subst hto
    have h0 := h.insert (r := n) (t := .obj) (v := v)
      (env' := { env with vars := env.vars.insert p.fvarId (n, .obj) })
      (hf p.fvarId (by simp)) (hv v List.mem_cons_self) rfl rfl
    have := InvP.params pl names ts vs h0 (by simpa using h1) (by simpa using h2) (by simpa using h3)
      hnd.2 (fun q hq => by
        rw [TEnv.find_cons]
        have : (p.fvarId == q) = false := beq_false_of_ne fun e => hnd.1 (e ▸ hq)
        rw [this]
        exact hf q (List.mem_cons_of_mem _ hq))
      (fun t' h' => ht t' (List.mem_cons_of_mem _ h')) (fun v' h' => hv v' (List.mem_cons_of_mem _ h'))
    rw [List.map_cons, tParams_cons]
    simpa [bindParams, foldVars] using this
  | _ :: _, [], _, _, _, _, _, _, _, h, _, _, _, _, _, _ => by simp at h
  | _ :: _, _ :: _, [], _, _, _, _, _, _, _, h, _, _, _, _, _ => by simp at h
  | _ :: _, _ :: _, _ :: _, [], _, _, _, _, _, _, _, h, _, _, _, _ => by simp at h

/-- The invariant after the definition of a join point. -/
theorem InvP.jp (h : InvP Pe Cs ar N C Js Γ env ρe ρd) {j : FVarId} {l : String} {ps : List RTy}
    {xs : List FVarId} {b body : Code .impure} {own : List FVarId} {fl : List Bool}
    {Bj : List IVal → Bud} {Pre : List IVal → Prop}
    (hj : Γ.find j = Option.none) (hps : ∀ t ∈ ps, t = .obj) (hpl : ps.length = xs.length)
    (hfl : ∀ b ∈ fl, b = true) (hnd : own.Nodup) (hown : ∀ z ∈ own, InEnv env z)
    (hpre : ∀ vs, PreJ Pe Cs ar N ρe xs b vs → Pre vs ∧ Bj vs ≤ budB Pe (bindParams ρe xs vs) b) :
    InvP Pe Cs ar N { C with jps := (j, fl, own) :: C.jps }
      ((⟨j, l, env, ρd, xs, body, own, Bj, Pre⟩ : JpC) :: Js) Γ
      { env with jps := env.jps.insert j (l, ps) }
      ((j, .jp ρe xs b) :: ρe) ((j, .jp ρd xs body) :: ρd) := by
  have hne : ∀ z t, Γ.find z = Option.some t → (j == z) = false := by
    intro z t hz
    refine beq_false_of_ne fun e => ?_
    subst e; rw [hj] at hz; cases hz
  have hne' : ∀ z e, env.vars[z]? = Option.some e → (j == z) = false := by
    intro z e hz
    refine beq_false_of_ne fun hyz => ?_
    subst hyz; rw [h.none hj] at hz; cases hz
  refine ⟨h.ty, ?_, ?_, ?_, ?_, ?_⟩
  · intro x u hx hfc
    rw [IEnv.find?_cons] at hx
    split at hx
    · cases hx; exact hfc.elim
    · exact h.val x u hx hfc
  · intro x u hx hfc
    rw [IEnv.find?_cons] at hx ⊢
    split at hx
    · cases hx; exact hfc.elim
    · rename_i hb; simp only [hb]; exact h.fwd x u hx hfc
  · intro x u hx hfc
    rw [IEnv.find?_cons] at hx ⊢
    split at hx
    · cases hx; exact hfc.elim
    · rename_i hb; simp only [hb]; exact h.bwd x u hx hfc
  · intro j' ρ₁ xs' b' hx
    rw [IEnv.find?_cons] at hx
    split at hx
    · rename_i hb
      have : j = j' := by simpa using hb
      subst this
      cases hx
      refine ⟨hj, _, List.mem_cons_self, ?_⟩
      refine { find := by rw [IEnv.find?_cons]; simp, hxs := rfl, label := ⟨ps, by simp, hps, hpl⟩,
               henv :=fun z q t hz => hz, own := hown, sub := ?_, jpFV := by simp [RC.Ctx.jpFV],
               jpObj := by simpa [RC.Ctx.jpObj] using hfl, nodup := hnd, pre := hpre }
      intro x v hx hfc
      have hx' : ρd.find? x = Option.some v := hx
      obtain ⟨t, ht, -⟩ := h.val x v (h.bwd x v hx' hfc) hfc
      obtain ⟨q, hq⟩ := h.some ht
      refine ⟨?_, _, hq⟩
      rw [IEnv.find?_cons, hne x t ht]; exact hx'
    · rename_i hb
      have hb' : (j == j') = false := by simpa using hb
      obtain ⟨hn, s, hs, hok⟩ := h.jps j' ρ₁ xs' b' hx
      refine ⟨hn, s, List.mem_cons_of_mem _ hs, hok.step (fun _ _ hz => hz) ?_ ?_ ?_ ?_ ?_⟩
      · intro z e hz
        rw [IEnv.find?_cons, hne' z e hz]; rfl
      · rw [IEnv.find?_cons, hb']; rfl
      · rw [Std.HashMap.getElem?_insert, hb']; rfl
      · simp [RC.Ctx.jpFV, hb']
      · simp [RC.Ctx.jpObj, hb']
  · intro j' z hz
    by_cases hb : (j == j') = true
    · have hz' : z ∈ own := by simpa [RC.Ctx.jpFV, hb] using hz
      obtain ⟨q, hq⟩ := hown z hz'
      have := h.ty z
      rw [hq] at this
      rw [← this]; simp
    · refine h.free j' z ?_
      simpa [RC.Ctx.jpFV, hb] using hz

/-- The values of arguments with the types `ps`. -/
theorem InvP.args (h : InvP Pe Cs ar N C Js Γ env ρe ρd) :
    ∀ {xs : List FVarId} {vs : List IVal} {ps : List RTy},
      ListRel (fun x v => ρe.find? x = Option.some v) xs vs → xs.map Γ.find = ps.map Option.some →
      ListRel (fun x v => ρd.find? x = Option.some v ∧ IVal.FirstClass v) xs vs ∧
      ListRel (fun x t => ∃ q, env.vars[x]? = Option.some (q, t)) xs ps
  | [], [], [], .nil, _ => ⟨.nil, .nil⟩
  | [], [], _ :: _, .nil, hp => by simp at hp
  | _ :: _, _ :: _, [], .cons _ _, hp => by simp at hp
  | x :: xs, v :: vs, p :: ps, .cons hx hr, hp => by
    simp only [List.map_cons, List.cons.injEq] at hp
    obtain ⟨h1, h2⟩ := h.args hr hp.2
    obtain ⟨-, hd, hfc⟩ := h.look hx hp.1
    exact ⟨.cons ⟨hd, hfc⟩ h1, .cons (h.some hp.1) h2⟩

/-- The values of arguments that are object variables. -/
theorem InvP.argsO (h : InvP Pe Cs ar N C Js Γ env ρe ρd) :
    ∀ {xs : List FVarId} {vs : List IVal},
      ListRel (fun x v => ρe.find? x = Option.some v) xs vs → (∀ x ∈ xs, Γ.find x = Option.some .obj) →
      ListRel (fun x v => ρd.find? x = Option.some v ∧ IVal.FirstClass v) xs vs ∧
      (∀ v ∈ vs, CValP Cs ar v)
  | [], [], .nil, _ => ⟨.nil, fun _ h => by cases h⟩
  | x :: xs, v :: vs, .cons hx hr, hp => by
    obtain ⟨h1, h2⟩ := h.argsO hr fun z hz => hp z (List.mem_cons_of_mem _ hz)
    obtain ⟨hv, hd, hfc⟩ := h.look hx (hp x List.mem_cons_self)
    refine ⟨.cons ⟨hd, hfc⟩ h1, fun u hu => ?_⟩
    rcases List.mem_cons.1 hu with rfl | hu
    · exact hv
    · exact h2 u hu

end

/-- The value of a `let`, its continuation, and the cost of the two. -/
theorem let_invB {P : IProg} {n : Nat} {ρ : IEnv} {d : LetDecl .impure} {k : Code .impure} {w : IVal}
    (he : evalCode P n ρ (.let d k) = .ok w) :
    ∃ n' v, evalLet P (n' + 1) ρ d.value = .ok v ∧
      evalCode P (n' + 1) ((d.fvarId, v) :: ρ) k = .ok w ∧
      budC P n ρ (.let d k) =
        budL P (n' + 1) ρ d + budC P (n' + 1) ((d.fvarId, v) :: ρ) k ∧ n = n' + 2 := by
  obtain ⟨n', v, h1, h2, h3, rfl⟩ := let_inv he
  refine ⟨n', v, h1, h2, ?_, rfl⟩
  have h4 : needCode P (n' + 2) ρ (.let d k) =
      needLet P (n' + 1) ρ d + needCode P (n' + 1) ((d.fvarId, v) :: ρ) k := by
    rw [needCode, h1]
  simp only [budC, budL, h3, h4]
  rfl

variable [NumM] [LiveB] [LimB]

/-- What the derivation needs of the runtime context, the oracle and the two programs: the specifications of the
    callees, for calls that return with a fuel below `N`, and of the builtins; that calls in `Pg` return what they return
    in `Pe`; that a builtin has no declaration. -/
structure SpecP (R : RtCtx) (Pe Pg : IProg) (call : Veir.CallOracle) (Cs Bs : List Name)
    (ar : Name → Nat) (N : Nat) : Prop where
  link : ∀ n f fd ps vs w, SigT Pg f fd ps .obj → (∀ v ∈ vs, CValP Cs ar v) →
    callDecl Pg n f vs = .ok w → ∃ n', callDecl Pe n' f vs = .ok w
  calls : ∀ f fd ps, SigT Pg f fd ps .obj → CallSpecC R Pg call f ps.length (budF Pe f) (PreE Pe Cs ar N f)
  prims : ∀ f ∈ Bs, ∀ ps rt, PrimSig Pg f ps rt → PrimSpecC R Pg call f ps rt
  primD : ∀ f ∈ Bs, ∀ ps rt, PrimSig Pg f ps rt → Pe.decl? f = none

/-- **The source judgment from the evaluation**, for an evaluation with a fuel of at most `N` and less than `2 ^ 64`
    bytes. -/
theorem srcLJ_of_evalP {R : RtCtx} {call : Veir.CallOracle} (hP : ProgP Pe Pg pf Cs Bs ar)
    (hS : SpecP R Pe Pg call Cs Bs ar N) {Γ : TEnv} {c : Code .impure}
    (hd : DSynP Pg io pf Cs Bs Γ c) : (NumM.cnt ≠ .none → altNB c = true) →
    ∀ (n : Nat) (w : IVal) (C : RC.Ctx) (Js : List JpC) (env : Compiler.Env) (ρe ρd : IEnv) (B : Bud), n ≤ N →
      C.isObj = io → C.params = pf → InvP Pe Cs ar N C Js Γ env ρe ρd → evalCode Pe n ρe c = .ok w →
      (budC Pe n ρe c).b < 2 ^ 64 → budC Pe n ρe c ≤ B → SrcLJ R Pg call C Js env ρd B c := by
  induction hd with
  | ret Γ x hx =>
    intro _ n w C Js env ρe ρd B _ _ _ hinv he _ _
    cases n with
    | zero => simp [evalCode] at he
    | succ n =>
      simp only [evalCode] at he
      cases hr : ρe.find? x with
      | none => rw [hr] at he; cases he
      | some v =>
        obtain ⟨-, hd, hfc⟩ := hinv.look hr hx
        obtain ⟨q, hq⟩ := hinv.some hx
        exact .ret C Js env ρd B x q v hq hd hfc
  | «let» Γ d k t hv hty hy hio _ ih =>
    intro hnb
    replace ih := ih fun h => altNB_let (hnb h)
    intro n w C Js env ρe ρd B hN hC hpf hinv he hlt hB
    obtain ⟨n, v, hl, hk, hcost, rfl⟩ := let_invB he
    have hval := cval_evalP hP n
    have hvt : VTy Cs ar t v := letOK_val hP hval.2.1 hval.2.2
      (fun hr ho => (hinv.argsO hr ho).2) hv hl
    rw [hcost] at hB hlt
    generalize hKB : budC Pe (n + 1) ((d.fvarId, v) :: ρe) k = KB at hB hlt
    have hyn := hinv.none hy
    have hCo : C.isObj d.fvarId = (t == .obj) := by rw [hC]; exact hio
    have hKlt : KB.b < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hlt
    have next : ∀ (r : String) (env' : Compiler.Env) (B' : Bud),
        env'.vars = env.vars.insert d.fvarId (r, t) → env'.jps = env.jps → KB ≤ B' →
        SrcLJ R Pg call C Js env' ((d.fvarId, v) :: ρd) B' k := fun r env' B' h1 h2 hB' =>
      ih _ w C Js env' _ _ B' (by omega) hC hpf (hinv.insert hy hvt h1 h2) hk (hKB ▸ hKlt) (hKB ▸ hB')
    generalize hdv : d.value = dv at hv hl
    cases hv with
    | oproj i x hx =>
      have hc1 : budL Pe (n + 1) ρe d = 1 := by simp only [budL, costLet, needLet, hdv]; rfl
      rw [hc1] at hB
      simp only [evalLet] at hl
      split at hl
      · rename_i ci objs sc hr
        obtain ⟨hcv, hdx, -⟩ := hinv.look hr hx
        obtain ⟨q, hq⟩ := hinv.some hx
        cases hcv with
        | ctor _ _ _ hlt hobjs =>
          have hw : objs[i]? = some v := by
            cases h : objs[i]? with
            | none => rw [h] at hl; cases hl
            | some u => rw [h] at hl; cases hl; rfl
          exact .oproj C Js env ρd B d k i x q ci objs sc v hdv hty hq hdx hlt hw hvt.firstClass hyn hCo
            (by bomega) fun r => next r _ _ rfl rfl (by bomega)
      · cases hl
    | ctor ci args xs ha hx hsz hlt h256 hpos hus hss =>
      have hsz' := args_size_eq ha
      have hc1 : budL Pe (n + 1) ρe d = xs.length + ctorCost ci := by
        simp only [budL, costLet, needLet, hdv, ctorB, ite_eq_right (show ¬ ci.size = 0 by omega), hsz', ctorCost]
        simp [Bud.eq_iff, Bud.add_r, Bud.add_b]
      rw [hc1] at hB
      simp only [evalLet, argVals, ha] at hl
      obtain ⟨vs, hvs, hl⟩ := bind_ok_inv hl
      split at hl
      · cases hl
        obtain ⟨hr, -⟩ := hinv.argsO (argVals_fvars_inv hvs) hx
        exact .ctor C Js env ρd xs B d k ci args vs hdv hty ha hr (fun x h => hinv.some (hx x h)) hsz hlt
          h256 hpos hus hss hyn hCo (by bomega) fun r => next r _ _ rfl rfl (by bomega)
      · cases hl
    | ctor0 ci args ha hsz hus hss hlt =>
      have hsz0 : args.size = 0 := by rw [← Array.length_toList, ha]; rfl
      have hc1 : budL Pe (n + 1) ρe d = 1 := by simp only [budL, costLet, needLet, hdv, hsz0, ctorB, hsz]; rfl
      rw [hc1] at hB
      simp only [evalLet, argVals, ha, List.mapM_nil] at hl
      obtain ⟨vs, hvs, hl⟩ := bind_ok_inv hl
      cases hvs
      split at hl
      · cases hl
        exact .ctor0 C Js env ρd B d k ci args hdv hty (by rw [hsz0, hsz]) (by simp [hsz, hus, hss])
          (by omega) hyn hCo (by bomega) fun r => next r _ _ rfl rfl (by bomega)
      · cases hl
    | erased =>
      have hc1 : budL Pe (n + 1) ρe d = 1 := by simp only [budL, costLet, needLet, hdv]; rfl
      rw [hc1] at hB
      simp only [evalLet] at hl; cases hl
      exact .erased C Js env ρd B d k hdv hty hyn hCo (by bomega) fun r => next r _ _ rfl rfl (by bomega)
    | lit m hm =>
      have hc1 : budL Pe (n + 1) ρe d = 1 := by simp only [budL, costLet, needLet, hdv, hty]; rfl
      rw [hc1] at hB
      simp only [evalLet, litVal] at hl; cases hl
      exact .lit C Js env ρd B d k m hdv hm hty hyn hCo (by bomega) fun r => next r _ _ rfl rfl (by bomega)
    | slit l m wd hlit =>
      simp only [evalLet] at hl
      rw [(litUInt_spec hlit).2] at hl; cases hl
      exact .slit C Js env ρd B d k l m wd hdv hlit hty hyn hCo fun r => next r _ _ rfl rfl (by bomega)
    | call f args xs fd ps fl ha hx hs hps hlen hfl hflt =>
      have hsz' := args_size_eq ha
      have hl0 := hl
      simp only [evalLet, argVals, ha] at hl
      obtain ⟨vs, hvs, hl⟩ := bind_ok_inv hl
      obtain ⟨hr, hvc⟩ := hinv.argsO (argVals_fvars_inv hvs) hx
      have hc1 : budL Pe (n + 1) ρe d = xs.length + budF Pe f vs := by
        simp only [budL, budF, costLet, needLet, hdv, argVals, ha, hvs, hsz']
        rw [costCall_eq_costF Pe (by rw [hl]; simp), needCall_eq_needN Pe (by rw [hl]; simp)]
        simp [Bud.eq_iff, Bud.add_r, Bud.add_b]
      rw [hc1] at hB hlt
      have hnl : needN Pe f vs < 2 ^ 64 := by
        have : (budF Pe f vs).b = needN Pe f vs := rfl
        simp only [Bud.add_b, this] at hlt; omega
      refine .callR C Js env ρd xs B (budF Pe f) (PreE Pe Cs ar N f) KB d k f args vs fd ps fl hdv hty ha hr
        (fun x h => hinv.some (hx x h)) hs hps hlen (by rw [hpf]; exact hfl) hflt (hS.calls f fd ps hs)
        ⟨⟨n, v, by omega, hl⟩, hvc, hnl⟩ hyn hCo (by bomega) ?_
      rintro r w' - ⟨m, hc⟩
      obtain ⟨m', hc'⟩ := hS.link m f fd ps vs w' hs hvc hc
      obtain rfl := callDecl_det hl hc'
      exact next r _ _ rfl rfl ⟨Nat.le_refl _, Nat.le_refl _⟩
    | prim f args xs ps rt ha hpos hx hf hs hpn =>
      have hl0 := hl
      simp only [evalLet, argVals, ha] at hl
      obtain ⟨vs, hvs, hl⟩ := bind_ok_inv hl
      obtain ⟨hr, hq⟩ := hinv.args (argVals_fvars_inv hvs) hx
      have hnb1 : needCall Pe n f vs = primB f vs := by
        cases n with
        | zero => simp [callDecl] at hl
        | succ n => simp only [needCall, hS.primD f hf ps t hs]
      have hc1 : (⟨1, primB f vs⟩ : Bud) ≤ budL Pe (n + 1) ρe d := by
        refine ⟨?_, ?_⟩
        · simp only [budL, costLet, hdv, argVals, ha, hvs]; omega
        · simp only [budL, needLet, hdv, argVals, ha, hvs, hnb1]; exact Nat.le_refl _
      have hcd := (hP.prim f hf ps t hs n vs v hl).1
      cases t with
      | obj =>
        exact .primO C Js env ρd B d k f args xs vs ps v hdv hty ha hq hr hs (hS.prims f hf ps _ hs) hcd
          (by rw [hpf]; exact hpn) hyn hCo (by bomega) fun r => next r _ _ rfl rfl (by bomega)
      | u wd =>
        exact .primS C Js env ρd B d k f args xs vs ps wd v hdv hty ha hq hr hs (hS.prims f hf ps _ hs) hcd
          (by rw [hpf]; exact hpn) hyn hCo (by bomega) fun r => next r _ _ rfl rfl (by bomega)
    | pap g args xs fd ps ha hx hg hs hlt' =>
      have hc1 : (budL Pe (n + 1) ρe d).b = 2 ^ 64 := by simp only [budL, needLet, hdv]
      simp only [Bud.add_b, hc1] at hlt; omega
    | app h x hh hx =>
      have hc1 : (budL Pe (n + 1) ρe d).b = 2 ^ 64 := by simp only [budL, needLet, hdv]
      simp only [Bud.add_b, hc1] at hlt; omega
  | casesO Γ cs hx htags _ ih =>
    intro hnb
    have hnt := fun h => (altNB_cases (hnb h)).1
    replace ih := fun a ha => ih a ha fun h => (altNB_cases (hnb h)).2 a ha
    intro n w C Js env ρe ρd B hN hC hpf hinv he hlt hB
    cases n with
    | zero => simp [evalCode] at he
    | succ n =>
      simp only [evalCode] at he
      split at he
      · rename_i tg ht
        split at he
        · rename_i code hc
          cases hr : ρe.find? cs.discr with
          | none => rw [hr] at ht; cases ht
          | some v =>
            obtain ⟨hcv, hdx, -⟩ := hinv.look hr hx
            obtain ⟨q, hq⟩ := hinv.some hx
            obtain ⟨a, ha, hac⟩ := altForTag_mem hc
            simp only [budC, costCode, needCode, ht, hc] at hB hlt
            have hk := ih a ha n w C Js env ρe ρd B (by omega) hC hpf hinv (by rw [hac]; exact he)
              (by rw [hac]; exact hlt) (by rw [hac]; exact hB)
            rw [hac] at hk
            rw [hr] at ht
            cases hcv with
            | ctor ci os sc hlt _ =>
              simp only [Option.bind_some, tagOf, Option.some.injEq] at ht
              subst ht
              exact .casesT C Js env ρd B cs q ci os sc code hq hdx htags hc hk
            | num m =>
              simp only [Option.bind_some, tagOf, Option.some.injEq] at ht
              subst ht
              exact .casesN C Js env ρd B cs q m code hq hdx htags hc
                (by rw [altForTag_tagM hnt]; exact hc) hk
            | pap g us => simp [tagOf] at ht
            | erased => simp [tagOf] at ht
        · cases he
      · cases he
  | casesS Γ cs wd hx htags _ ih =>
    intro hnb
    replace ih := fun a ha => ih a ha fun h => (altNB_cases (hnb h)).2 a ha
    intro n w C Js env ρe ρd B hN hC hpf hinv he hlt hB
    cases n with
    | zero => simp [evalCode] at he
    | succ n =>
      simp only [evalCode] at he
      split at he
      · rename_i tg ht
        split at he
        · rename_i code hc
          cases hr : ρe.find? cs.discr with
          | none => rw [hr] at ht; cases ht
          | some v =>
            obtain ⟨⟨m, rfl⟩, hdx, -⟩ := hinv.look hr hx
            obtain ⟨q, hq⟩ := hinv.some hx
            obtain ⟨a, ha, hac⟩ := altForTag_mem hc
            simp only [budC, costCode, needCode, ht, hc] at hB hlt
            have hk := ih a ha n w C Js env ρe ρd B (by omega) hC hpf hinv (by rw [hac]; exact he)
              (by rw [hac]; exact hlt) (by rw [hac]; exact hB)
            rw [hac] at hk
            rw [hr] at ht
            simp only [Option.bind_some, tagOf, Option.some.injEq] at ht
            subst ht
            exact .scasesT C Js env ρd B cs q wd m code hq hdx htags hc hk
        · cases he
      · cases he
  | jp Γ d k ps hps hpo hnd hio hpn hj hu hdb hdk ihb ihk =>
    intro hnb
    replace ihb := ihb fun h => (altNB_jp (hnb h)).1
    replace ihk := ihk fun h => (altNB_jp (hnb h)).2
    intro n w C Js env ρe ρd B hN hC hpf hinv he hlt hB
    cases n with
    | zero => simp [evalCode] at he
    | succ n =>
      simp only [evalCode] at he
      simp only [budC, costCode, needCode] at hB hlt
      have hpl : ps.length = d.params.size := by
        have := mapM_rtyOf_length _ _ hps; simpa using this
      refine .jp C Js env ρd B d k ps (fun vs => budB Pe (bindParams ρe (jpParams d) vs) d.value)
        (PreJ Pe Cs ar N ρe (jpParams d) d.value) hps hpo hnd (fun p hp => by rw [hC]; exact hio p hp)
        ?_ ?_ ?_
      · intro z hz hzp
        have hzΓ := fv_sub hdb C.jpFV (fun j u hu => by
          rw [tParams_find]; split
          · simp
          · exact hinv.free j u hu) z hz
        rw [tParams_find] at hzΓ
        simp only [hzp, ite_false] at hzΓ
        show z ∈ RC.fv C.jpFV (.jp d k)
        rw [RC.fv]
        refine fv_usesJ hdk _ d.fvarId z hu ?_ hzΓ
        simp only [beq_self_eq_true, ite_true]
        refine List.mem_filter.2 ⟨hz, ?_⟩
        rw [← any_fvarId_iff] at hzp; simpa using hzp
      · intro own body l hown hin _
        exact ihk n w _ _ _ _ _ B (by omega) hC hpf
          (hinv.jp hj hpo (by rw [hpl]; simp [jpParams]) (by
            intro b hb
            obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hb
            rw [hC]; exact hio _ (List.mem_map.2 ⟨p, hp, rfl⟩)) hown hin
            fun vs hvs => ⟨hvs, ⟨Nat.le_refl _, Nat.le_refl _⟩⟩) he hlt hB
      · intro names vs hn hpre
        obtain ⟨hcv, hlen, ⟨m, u, hmN, hm⟩, hbl⟩ := hpre
        have hl' : vs.length = d.params.toList.length := by rw [← hlen]; simp [jpParams]
        have hbe := budC_eq_budB Pe (ρ := bindParams ρe (jpParams d) vs) (c := d.value) (n := m) (by rw [hm]; simp)
        have hb1 : (budC Pe m (bindParams ρe (jpParams d) vs) d.value).b < 2 ^ 64 := by rw [hbe]; exact hbl
        have hb2 : budC Pe m (bindParams ρe (jpParams d) vs) d.value ≤
            budB Pe (bindParams ρe (jpParams d) vs) d.value := by
          rw [hbe]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
        exact ihb m u C Js _ _ _ _ hmN hC hpf
          (InvP.params d.params.toList names ps vs hinv (by simpa using hn) (by simpa using hpl) hl' hnd
            hpn hpo hcv) hm hb1 hb2
  | jmp Γ j args xs ha hx =>
    intro _ n w C Js env ρe ρd B hN _ _ hinv he hlt hB
    cases n with
    | zero => simp [evalCode] at he
    | succ n =>
      simp only [evalCode, argVals, ha] at he
      obtain ⟨vs, hvs, he⟩ := bind_ok_inv he
      obtain ⟨hr, hvc⟩ := hinv.argsO (argVals_fvars_inv hvs) hx
      split at he
      · rename_i ρ₁ ps b hj
        split at he
        · rename_i hl
          obtain ⟨-, s, hs, hok⟩ := hinv.jps j ρ₁ ps b hj
          have hl' : ps.length = vs.length := by simpa using hl
          have hbe := budC_eq_budB Pe (n := n) (by rw [he]; simp)
          simp only [budC, costCode, needCode, argVals, ha, hvs, hj, hl, ite_true] at hB hlt
          simp only [budC] at hbe
          obtain ⟨hpre, hbj⟩ := hok.pre vs ⟨hvc, hl', ⟨n, w, by omega, he⟩, by rw [← hbe]; exact hlt⟩
          rw [← hbe] at hbj
          obtain ⟨ts, hts, hto, htl⟩ := hok.label
          have hxl : xs.length = vs.length := listRel_length hr
          have hsz' := args_size_eq ha
          exact .jmp C Js env ρd B s j args xs vs ts hs hts hto (by omega) ha
            (fun x h => hinv.some (hx x h)) hr hok.find (by rw [hok.hxs]; exact hl') hpre (by bomega)
            hok.henv hok.own hok.sub hok.jpFV hok.jpObj hok.nodup
        · cases he
      · cases he

/-- The invariant at the start of a declaration's body. -/
theorem invP_decl {C : RC.Ctx} (hC : C.jps = []) {d : Decl .impure} {tys : List RTy}
    {k : Nat} {vs : List IVal} (htl : tys.length = d.params.size) (hobj : ∀ t ∈ tys, t = .obj)
    (hnd : (declParams d).Nodup) (hlen : vs.length = d.params.size) (hvs : ∀ v ∈ vs, CValP Cs ar v) :
    InvP Pe Cs ar N C [] (tParams [] (declParams d)) (paramEnv d tys k)
      (bindParams [] (declParams d) vs) (bindParams [] (declParams d) vs) := by
  have h0 : InvP Pe Cs ar N C [] ([] : TEnv) ({} : Compiler.Env) [] [] :=
    ⟨fun x => (by simp [TEnv.find]), fun _ _ h => (by cases h), fun _ _ h => (by cases h),
      fun _ _ h => (by cases h), fun _ _ _ _ h => (by cases h),
      fun j z h => (by simp [RC.Ctx.jpFV, hC] at h)⟩
  exact InvP.params d.params.toList ((List.range' k d.params.size).map (nm "x")) tys vs h0 (by simp)
    (by simpa using htl) (by simpa using hlen) hnd (fun _ _ => by simp [TEnv.find]) hobj hvs

end PureVeir.Proof.RcRet
