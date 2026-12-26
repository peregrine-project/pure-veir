module

public import PureVeir.Proof.RcMain.EvalP
import all Lean.Compiler.LCNF.Basic

/-!
# The source judgment from the evaluation

`srcLJ_of_evalP`: code of the fragment `DSynP` (`DerivP.lean`) that evaluates in the program `Pe`
has the source judgment `SrcLJ` over `Pg`, with any budget from `costCode` up. The environment of
the derivation differs from that of the evaluation in the bodies of the join points (the derivation
has the pass's output there), which `InvP` relates.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler

variable {Cs Bs : List Name} {ar : Name → Nat} {Pe Pg : IProg} {io : FVarId → Bool}
  {pf : Name → Option (List Bool)}

open Classical in
/-- The budget of the evaluation of a code, independent of the fuel (as `costF` for calls). -/
noncomputable def costB (P : IProg) (ρ : IEnv) (c : Code .impure) : Nat :=
  if h : ∃ n, evalCode P n ρ c ≠ .timeout then costCode P (Classical.choose h) ρ c else 0

theorem costCode_eq_costB (P : IProg) {n : Nat} {ρ : IEnv} {c : Code .impure}
    (h : evalCode P n ρ c ≠ .timeout) : costCode P n ρ c = costB P ρ c := by
  classical
  have he : ∃ n, evalCode P n ρ c ≠ .timeout := ⟨n, h⟩
  simp only [costB, he, dite_true]
  have h1 := costCode_mono P h (Nat.le_max_left n (Classical.choose he))
  have h2 := costCode_mono P (Classical.choose_spec he) (Nat.le_max_right n (Classical.choose he))
  rw [← h1, h2]

/-- The call returns, on values of the fragment: the precondition of the callees. -/
def PreE (P : IProg) (Cs : List Name) (ar : Name → Nat) (f : Name) (vs : List IVal) : Prop :=
  (∃ n w, callDecl P n f vs = .ok w) ∧ ∀ v ∈ vs, CValP Cs ar v

/-- The body `b` of a join point returns on the arguments `vs`: the precondition of a jump. -/
def PreJ (P : IProg) (Cs : List Name) (ar : Name → Nat) (ρ : IEnv) (ps : List FVarId)
    (b : Code .impure) (vs : List IVal) : Prop :=
  (∀ v ∈ vs, CValP Cs ar v) ∧ ps.length = vs.length ∧
    ∃ n w, evalCode P n (bindParams ρ ps vs) b = .ok w

/-- The join point `j`, bound to `.jp ρ₁ xs b` in the evaluation, is the entry `s` of the
    derivation: the premises of `SrcLJ.jmp` for `s`. -/
structure JOk (Pe : IProg) (Cs : List Name) (ar : Name → Nat) (C : RC.Ctx) (env : Compiler.Env)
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
  pre : ∀ vs, PreJ Pe Cs ar ρ₁ xs b vs → s.Pre vs ∧ s.Bj vs ≤ costB Pe (bindParams ρ₁ xs vs) b

/-- The invariant of the induction: the types `Γ` are those of `env`; the first-class values of the
    evaluation's `ρe` and the derivation's `ρd` agree and have their types; the join points are
    entries of `Js`; the free variables of the join points are in scope. -/
structure InvP (Pe : IProg) (Cs : List Name) (ar : Name → Nat) (C : RC.Ctx) (Js : List JpC)
    (Γ : TEnv) (env : Compiler.Env) (ρe ρd : IEnv) : Prop where
  ty : ∀ x, (env.vars[x]?).map (·.2) = Γ.find x
  val : ∀ x v, ρe.find? x = some v → IVal.FirstClass v → ∃ t, Γ.find x = some t ∧ VTy Cs ar t v
  fwd : ∀ x v, ρe.find? x = some v → IVal.FirstClass v → ρd.find? x = some v
  bwd : ∀ x v, ρd.find? x = some v → IVal.FirstClass v → ρe.find? x = some v
  jps : ∀ j ρ₁ xs b, ρe.find? j = some (.jp ρ₁ xs b) → Γ.find j = none ∧
    ∃ s ∈ Js, JOk Pe Cs ar C env ρd s j ρ₁ xs b
  free : ∀ j, ∀ z ∈ C.jpFV j, Γ.find z ≠ none

section
variable {C : RC.Ctx} {Js : List JpC} {Γ : TEnv} {env : Compiler.Env} {ρe ρd : IEnv}

theorem InvP.some (h : InvP Pe Cs ar C Js Γ env ρe ρd) {x : FVarId} {t : RTy}
    (hx : Γ.find x = Option.some t) : ∃ q, env.vars[x]? = Option.some (q, t) := by
  have := h.ty x
  rw [hx] at this
  cases he : env.vars[x]? with
  | none => rw [he] at this; cases this
  | some e =>
    rw [he] at this
    simp only [Option.map_some, Option.some.injEq] at this
    exact ⟨e.1, by rw [← this]⟩

theorem InvP.none (h : InvP Pe Cs ar C Js Γ env ρe ρd) {x : FVarId}
    (hx : Γ.find x = Option.none) : env.vars[x]? = Option.none := by
  have := h.ty x
  rw [hx] at this
  simpa using this

/-- A variable with a value in the evaluation, in scope: its value is first-class. -/
theorem InvP.look (h : InvP Pe Cs ar C Js Γ env ρe ρd) {x : FVarId} {v : IVal} {t : RTy}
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
    {ρ₁ : IEnv} {xs : List FVarId} {b : Code .impure} (h : JOk Pe Cs ar C env ρd s j ρ₁ xs b)
    (hv : ∀ (z : FVarId) e, env.vars[z]? = Option.some e → env'.vars[z]? = Option.some e)
    (hd : ∀ (z : FVarId) e, env.vars[z]? = Option.some e → ρd'.find? z = ρd.find? z)
    (hj : ρd'.find? j = ρd.find? j) (hl : env'.jps[j]? = env.jps[j]?)
    (hfv : C'.jpFV j = C.jpFV j) (ho : C'.jpObj j = C.jpObj j) :
    JOk Pe Cs ar C' env' ρd' s j ρ₁ xs b where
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
theorem InvP.insert (h : InvP Pe Cs ar C Js Γ env ρe ρd) {y : FVarId} {t : RTy} {v : IVal}
    (hy : Γ.find y = Option.none) (hv : VTy Cs ar t v) {r : String} {env' : Compiler.Env}
    (h1 : env'.vars = env.vars.insert y (r, t)) (h2 : env'.jps = env.jps) :
    InvP Pe Cs ar C Js ((y, t) :: Γ) env' ((y, v) :: ρe) ((y, v) :: ρd) := by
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
    InvP Pe Cs ar C Js Γ env ρe ρd → names.length = pl.length → ts.length = pl.length →
    vs.length = pl.length → (pl.map (·.fvarId)).Nodup → (∀ p ∈ pl.map (·.fvarId), Γ.find p = Option.none) →
    (∀ t ∈ ts, t = .obj) → (∀ v ∈ vs, CValP Cs ar v) →
    InvP Pe Cs ar C Js (tParams Γ (pl.map (·.fvarId)))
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
theorem InvP.jp (h : InvP Pe Cs ar C Js Γ env ρe ρd) {j : FVarId} {l : String} {ps : List RTy}
    {xs : List FVarId} {b body : Code .impure} {own : List FVarId} {fl : List Bool}
    {Bj : List IVal → Nat} {Pre : List IVal → Prop}
    (hj : Γ.find j = Option.none) (hps : ∀ t ∈ ps, t = .obj) (hpl : ps.length = xs.length)
    (hfl : ∀ b ∈ fl, b = true) (hnd : own.Nodup) (hown : ∀ z ∈ own, InEnv env z)
    (hpre : ∀ vs, PreJ Pe Cs ar ρe xs b vs → Pre vs ∧ Bj vs ≤ costB Pe (bindParams ρe xs vs) b) :
    InvP Pe Cs ar { C with jps := (j, fl, own) :: C.jps }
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
theorem InvP.args (h : InvP Pe Cs ar C Js Γ env ρe ρd) :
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
theorem InvP.argsO (h : InvP Pe Cs ar C Js Γ env ρe ρd) :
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

/-- What the derivation needs of the runtime context, the oracle and the two programs: the
    specifications of the callees, of `pg_apply_1` and of the builtins, and that calls and
    applications in `Pg` return what they return in `Pe`. -/
structure SpecP (R : RtCtx) (Pe Pg : IProg) (call : Veir.CallOracle) (Cs Bs : List Name)
    (ar : Name → Nat) : Prop where
  link : ∀ n f fd ps vs w, SigT Pg f fd ps .obj → (∀ v ∈ vs, CValP Cs ar v) →
    callDecl Pg n f vs = .ok w → ∃ n', callDecl Pe n' f vs = .ok w
  linkA : ∀ n v x w, CValP Cs ar v → CValP Cs ar x → applyVal Pg n v [x] = .ok w →
    ∃ n', applyVal Pe n' v [x] = .ok w
  calls : ∀ f fd ps, SigT Pg f fd ps .obj → CallSpecC R Pg call f ps.length (costF Pe f) (PreE Pe Cs ar f)
  app : ApplySpecC R Pg call (PapBudget ar (costF Pe)) (PapPre Cs ar (PreE Pe Cs ar))
  prims : ∀ f ∈ Bs, ∀ ps rt, PrimSig Pg f ps rt → PrimSpecC R Pg call f ps rt
  clo : ∀ g ∈ Cs, R.cloSym g = sym (mangle (nameStr g) ++ "._clo") ∧ R.arity g = ar g ∧ ar g < 2 ^ 16

theorem applyVal_det {P : IProg} {n n' : Nat} {v : IVal} {xs : List IVal} {w w' : IVal}
    (h : applyVal P n v xs = .ok w) (h' : applyVal P n' v xs = .ok w') : w = w' := by
  have e1 := applyVal_mono P h (by simp) (Nat.le_max_left n n')
  have e2 := applyVal_mono P h' (by simp) (Nat.le_max_right n n')
  rw [e1] at e2; cases e2; rfl

/-- **The source judgment from the evaluation**, for programs with number literals, builtin calls,
    scalars, join points and closures. -/
theorem srcLJ_of_evalP {R : RtCtx} {call : Veir.CallOracle} (hP : ProgP Pe Pg pf Cs Bs ar)
    (hS : SpecP R Pe Pg call Cs Bs ar) {Γ : TEnv} {c : Code .impure}
    (hd : DSynP Pg io pf Cs Bs Γ c) :
    ∀ (n : Nat) (w : IVal) (C : RC.Ctx) (Js : List JpC) (env : Compiler.Env) (ρe ρd : IEnv) (B : Nat),
      C.isObj = io → C.params = pf → InvP Pe Cs ar C Js Γ env ρe ρd → evalCode Pe n ρe c = .ok w →
      costCode Pe n ρe c ≤ B → SrcLJ R Pg call C Js env ρd B c := by
  induction hd with
  | ret Γ x hx =>
    intro n w C Js env ρe ρd B _ _ hinv he _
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
    intro n w C Js env ρe ρd B hC hpf hinv he hB
    obtain ⟨n, v, hl, hk, hcost, -⟩ := let_inv he
    have hval := cval_evalP hP n
    have hvt : VTy Cs ar t v := letOK_val hP hval.2.1 hval.2.2
      (fun hr ho => (hinv.argsO hr ho).2) hv hl
    rw [hcost] at hB
    have hyn := hinv.none hy
    have hCo : C.isObj d.fvarId = (t == .obj) := by rw [hC]; exact hio
    have next : ∀ (r : String) (env' : Compiler.Env) (B' : Nat),
        env'.vars = env.vars.insert d.fvarId (r, t) → env'.jps = env.jps →
        costCode Pe (n + 1) ((d.fvarId, v) :: ρe) k ≤ B' →
        SrcLJ R Pg call C Js env' ((d.fvarId, v) :: ρd) B' k := fun r env' B' h1 h2 hB' =>
      ih _ w C Js env' _ _ B' hC hpf (hinv.insert hy hvt h1 h2) hk hB'
    generalize hdv : d.value = dv at hv hl
    cases hv with
    | oproj i x hx =>
      have hc1 : costLet Pe (n + 1) ρe d = 1 := by simp only [costLet, hdv]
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
            (by omega) fun r => next r _ _ rfl rfl (by omega)
      · cases hl
    | ctor ci args xs ha hx hsz hlt h256 hpos hus hss =>
      have hc1 : costLet Pe (n + 1) ρe d = args.size + 1 := by simp only [costLet, hdv]
      have hsz' := args_size_eq ha
      simp only [evalLet, argVals, ha] at hl
      obtain ⟨vs, hvs, hl⟩ := bind_ok_inv hl
      split at hl
      · cases hl
        obtain ⟨hr, -⟩ := hinv.argsO (argVals_fvars_inv hvs) hx
        exact .ctor C Js env ρd xs B d k ci args vs hdv hty ha hr (fun x h => hinv.some (hx x h)) hsz hlt
          h256 hpos hus hss hyn hCo (by omega) fun r => next r _ _ rfl rfl (by omega)
      · cases hl
    | ctor0 ci args ha hsz hus hss hlt =>
      have hsz0 : args.size = 0 := by rw [← Array.length_toList, ha]; rfl
      have hc1 : costLet Pe (n + 1) ρe d = 1 := by simp only [costLet, hdv, hsz0]
      simp only [evalLet, argVals, ha, List.mapM_nil] at hl
      obtain ⟨vs, hvs, hl⟩ := bind_ok_inv hl
      cases hvs
      split at hl
      · cases hl
        exact .ctor0 C Js env ρd B d k ci args hdv hty (by rw [hsz0, hsz]) (by simp [hsz, hus, hss])
          (by omega) hyn hCo (by omega) fun r => next r _ _ rfl rfl (by omega)
      · cases hl
    | erased =>
      have hc1 : costLet Pe (n + 1) ρe d = 1 := by simp only [costLet, hdv]
      simp only [evalLet] at hl; cases hl
      exact .erased C Js env ρd B d k hdv hty hyn hCo (by omega) fun r => next r _ _ rfl rfl (by omega)
    | lit m hm =>
      have hc1 : costLet Pe (n + 1) ρe d = 1 := by simp only [costLet, hdv, hty]
      simp only [evalLet, litVal] at hl; cases hl
      exact .lit C Js env ρd B d k m hdv hm hty hyn hCo (by omega) fun r => next r _ _ rfl rfl (by omega)
    | slit l m wd hlit =>
      simp only [evalLet] at hl
      rw [(litUInt_spec hlit).2] at hl; cases hl
      exact .slit C Js env ρd B d k l m wd hdv hlit hty hyn hCo fun r => next r _ _ rfl rfl (by omega)
    | call f args xs fd ps fl ha hx hs hps hlen hfl hflt =>
      have hsz' := args_size_eq ha
      have hl0 := hl
      simp only [evalLet, argVals, ha] at hl
      obtain ⟨vs, hvs, hl⟩ := bind_ok_inv hl
      obtain ⟨hr, hvc⟩ := hinv.argsO (argVals_fvars_inv hvs) hx
      have hc1 : costLet Pe (n + 1) ρe d = args.size + costF Pe f vs := by
        simp only [costLet, hdv, argVals, ha, hvs]
        rw [costCall_eq_costF Pe (by rw [hl]; simp)]
      refine .callR C Js env ρd xs B (costF Pe f) (PreE Pe Cs ar f)
        (costCode Pe (n + 1) ((d.fvarId, v) :: ρe) k) d k f args vs fd ps fl hdv hty ha hr
        (fun x h => hinv.some (hx x h)) hs hps hlen (by rw [hpf]; exact hfl) hflt (hS.calls f fd ps hs)
        ⟨⟨n, v, hl⟩, hvc⟩ hyn hCo (by omega) ?_
      rintro r w' - ⟨m, hc⟩
      obtain ⟨m', hc'⟩ := hS.link m f fd ps vs w' hs hvc hc
      obtain rfl := callDecl_det hl hc'
      exact next r _ _ rfl rfl (Nat.le_refl _)
    | prim f args xs ps rt ha hpos hx hf hs hpn =>
      have hl0 := hl
      simp only [evalLet, argVals, ha] at hl
      obtain ⟨vs, hvs, hl⟩ := bind_ok_inv hl
      obtain ⟨hr, hq⟩ := hinv.args (argVals_fvars_inv hvs) hx
      have hc1 : args.size ≤ costLet Pe (n + 1) ρe d := by
        simp only [costLet, hdv, argVals, ha, hvs]; omega
      have hcd := (hP.prim f hf ps t hs n vs v hl).1
      cases t with
      | obj =>
        exact .primO C Js env ρd B d k f args xs vs ps v hdv hty ha hq hr hs (hS.prims f hf ps _ hs) hcd
          (by rw [hpf]; exact hpn) hyn hCo (by omega) fun r => next r _ _ rfl rfl (by omega)
      | u wd =>
        exact .primS C Js env ρd B d k f args xs vs ps wd v hdv hty ha hq hr hs (hS.prims f hf ps _ hs) hcd
          (by rw [hpf]; exact hpn) hyn hCo fun r => next r _ _ rfl rfl (by omega)
    | pap g args xs fd ps ha hx hg hs hlt =>
      have hc1 : costLet Pe (n + 1) ρe d = args.size + 1 := by simp only [costLet, hdv]
      have hsz' := args_size_eq ha
      simp only [evalLet, argVals, ha] at hl
      obtain ⟨vs, hvs, hl⟩ := bind_ok_inv hl
      obtain ⟨hr, -⟩ := hinv.argsO (argVals_fvars_inv hvs) hx
      obtain ⟨-, har, hsg⟩ := hP.clos g hg
      obtain ⟨h1, h2, h3⟩ := hS.clo g hg
      have hap := (hsg fd ps hs).2
      rw [har] at hl
      simp only at hl
      split at hl
      · cases hl
        exact .pap C Js env ρd xs B d k g fd ps .obj args vs hdv hty hs h1 (by rw [h2, hap]) (by omega) ha
          hr (fun x h => hinv.some (hx x h)) hlt hyn hCo (by omega) fun r => next r _ _ rfl rfl (by omega)
      · cases hl
    | app h x hh hx =>
      have hl0 := hl
      simp only [evalLet, argVals] at hl
      obtain ⟨vs, hvs, hl⟩ := bind_ok_inv hl
      have hr := argVals_fvars_inv (xs := [x]) (by simpa using hvs)
      cases hr with
      | cons hr1 hr2 =>
        rename_i vx vs'
        cases hr2
        split at hl
        · rename_i vh hvh
          obtain ⟨hcx, hdx, hfx⟩ := hinv.look hr1 hx
          obtain ⟨hch, hdh, hfh⟩ := hinv.look hvh hh
          have hc1 : costLet Pe (n + 1) ρe d = 2 + costApply1 Pe n vh vx := by
            simp only [costLet, hdv, argVals, hvs, hvh]
          have hbp : costApply1 Pe n vh vx = PapBudget ar (costF Pe) vh vx ∧
              PapPre Cs ar (PreE Pe Cs ar) vh vx := by
            cases n with
            | zero => simp [applyVal] at hl
            | succ n =>
              cases hch with
              | pap g us hg hlt hus =>
                obtain ⟨-, har, -⟩ := hP.clos g hg
                have hall : ∀ u ∈ us ++ [vx], CValP Cs ar u := by
                  intro u hu
                  rcases List.mem_append.1 hu with hu | hu
                  · exact hus u hu
                  · simp only [List.mem_singleton] at hu; subst hu; exact hcx
                rcases applyVal_pap1 har hlt hl with ⟨hlt', -⟩ | ⟨heq, hc⟩
                · refine ⟨by simp [costApply1, PapBudget, har, hlt'], g, hg, us, rfl, hlt, ?_⟩
                  intro h; omega
                · refine ⟨?_, g, hg, us, rfl, hlt, fun _ => ⟨⟨n, v, hc⟩, hall⟩⟩
                  have hn : ¬ us.length + 1 < ar g := by omega
                  simp only [costApply1, PapBudget, har, hn, ite_false]
                  rw [List.take_of_length_le (by simp [heq]),
                    costCall_eq_costF Pe (by rw [hc]; simp)]
                  omega
              | ctor => simp [applyVal] at hl
              | num => simp [applyVal] at hl
              | erased => simp [applyVal] at hl
          refine .appR C Js env ρd B _ _ (costCode Pe (n + 1) ((d.fvarId, v) :: ρe) k) d k h x vh vx hdv hty
            (hinv.some hh) (hinv.some hx) hdh hfh hdx hfx hS.app hbp.2 hyn hCo (by omega) ?_
          rintro r w' - ⟨m, hc⟩
          obtain ⟨m', hc'⟩ := hS.linkA m vh vx w' hch hcx hc
          obtain rfl := applyVal_det hl hc'
          exact next r _ _ rfl rfl (Nat.le_refl _)
        · cases hl
  | casesO Γ cs hx htags _ ih =>
    intro n w C Js env ρe ρd B hC hpf hinv he hB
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
            simp only [costCode, ht, hc] at hB
            have hk := ih a ha n w C Js env ρe ρd B hC hpf hinv (by rw [hac]; exact he) (by rw [hac]; exact hB)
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
              exact .casesN C Js env ρd B cs q m code hq hdx htags hc hk
            | pap g us => simp [tagOf] at ht
            | erased => simp [tagOf] at ht
        · cases he
      · cases he
  | casesS Γ cs wd hx htags _ ih =>
    intro n w C Js env ρe ρd B hC hpf hinv he hB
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
            simp only [costCode, ht, hc] at hB
            have hk := ih a ha n w C Js env ρe ρd B hC hpf hinv (by rw [hac]; exact he) (by rw [hac]; exact hB)
            rw [hac] at hk
            rw [hr] at ht
            simp only [Option.bind_some, tagOf, Option.some.injEq] at ht
            subst ht
            exact .scasesT C Js env ρd B cs q wd m code hq hdx htags hc hk
        · cases he
      · cases he
  | jp Γ d k ps hps hpo hnd hio hpn hj hu hdb hdk ihb ihk =>
    intro n w C Js env ρe ρd B hC hpf hinv he hB
    cases n with
    | zero => simp [evalCode] at he
    | succ n =>
      simp only [evalCode] at he
      simp only [costCode] at hB
      have hpl : ps.length = d.params.size := by
        have := mapM_rtyOf_length _ _ hps; simpa using this
      refine .jp C Js env ρd B d k ps (fun vs => costB Pe (bindParams ρe (jpParams d) vs) d.value)
        (PreJ Pe Cs ar ρe (jpParams d) d.value) hps hpo hnd (fun p hp => by rw [hC]; exact hio p hp)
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
        exact ihk n w _ _ _ _ _ B hC hpf
          (hinv.jp hj hpo (by rw [hpl]; simp [jpParams]) (by
            intro b hb
            obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hb
            rw [hC]; exact hio _ (List.mem_map.2 ⟨p, hp, rfl⟩)) hown hin
            fun vs hvs => ⟨hvs, Nat.le_refl _⟩) he hB
      · intro names vs hn hpre
        obtain ⟨hcv, hlen, m, u, hm⟩ := hpre
        have hl' : vs.length = d.params.toList.length := by rw [← hlen]; simp [jpParams]
        exact ihb m u C Js _ _ _ _ hC hpf
          (InvP.params d.params.toList names ps vs hinv (by simpa using hn) (by simpa using hpl) hl' hnd
            hpn hpo hcv) hm
          (Nat.le_of_eq (costCode_eq_costB Pe (ρ := bindParams ρe (jpParams d) vs) (by rw [hm]; simp)))
  | jmp Γ j args xs ha hx =>
    intro n w C Js env ρe ρd B _ _ hinv he hB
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
          simp only [costCode, argVals, ha, hvs, hj, hl, ite_true] at hB
          rw [costCode_eq_costB Pe (by rw [he]; simp)] at hB
          obtain ⟨hpre, hbj⟩ := hok.pre vs ⟨hvc, hl', n, w, he⟩
          obtain ⟨ts, hts, hto, htl⟩ := hok.label
          have hxl : xs.length = vs.length := listRel_length hr
          have hsz' := args_size_eq ha
          exact .jmp C Js env ρd B s j args xs vs ts hs hts hto (by omega) ha
            (fun x h => hinv.some (hx x h)) hr hok.find (by rw [hok.hxs]; exact hl') hpre (by omega)
            hok.henv hok.own hok.sub hok.jpFV hok.jpObj hok.nodup
        · cases he
      · cases he

end PureVeir.Proof.RcMain
