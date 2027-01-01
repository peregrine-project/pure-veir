module

public import PureVeir.Proof.RcMain.ProgKnotP
public import PureVeir.Proof.RcReuse.SVal
import all PureVeir.Compiler.RC
import all Lean.Compiler.LCNF.Basic

/-!
# The values of an evaluation and its invariant

The text of `RcMain/SrcP.lean` (`PreE`, `PreJ`, `JOk`, `InvP` and their lemmas) for a stronger predicate
`CValP`: constructor values have no scalar fields. `CValP.sval` gives `SVal`, which the memory invariant with
in-place updates needs.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Live.Reu

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler

/-- The values of the fragment: constructors without scalar fields, numbers, partial applications of
    declarations of `Cs` below their arity, erased values. -/
inductive CValP (Cs : List Name) (ar : Name → Nat) : IVal → Prop
  | ctor (ci : CtorInfo) (objs : List IVal) :
      ci.cidx < 245 → ci.usize = 0 → ci.ssize = 0 → (∀ o ∈ objs, CValP Cs ar o) → CValP Cs ar (.ctor ci objs [])
  | num (n : Nat) : CValP Cs ar (.num n)
  | pap (g : Name) (us : List IVal) : g ∈ Cs → us.length < ar g → (∀ u ∈ us, CValP Cs ar u) →
      CValP Cs ar (.pap g us)
  | erased : CValP Cs ar .erased

variable {Cs Bs : List Name} {ar : Name → Nat} {Pe Pg : IProg}

theorem CValP.firstClass {v : IVal} (h : CValP Cs ar v) : IVal.FirstClass v := by
  cases h <;> trivial

theorem CValP.sval {v : IVal} (h : CValP Cs ar v) : SVal v := by
  induction h with
  | ctor ci objs h1 h2 h3 _ ih => simp only [SVal]; refine ⟨h1, h2, h3, (by trivial), (SVals_iff _).mpr ih⟩
  | num n => trivial
  | pap g us _ _ _ ih => simp only [SVal]; exact (SVals_iff _).mpr ih
  | erased => trivial

/-- A value of the type `t`. -/
def VTy (Cs : List Name) (ar : Name → Nat) : RTy → IVal → Prop
  | .obj, v => CValP Cs ar v
  | .u _, v => ∃ n, v = .num n

theorem VTy.firstClass {t : RTy} {v : IVal} (h : VTy Cs ar t v) : IVal.FirstClass v := by
  cases t with
  | obj => exact CValP.firstClass h
  | u w => obtain ⟨n, rfl⟩ := h; trivial

theorem VTy.sval {t : RTy} {v : IVal} (h : VTy Cs ar t v) : SVal v := by
  cases t with
  | obj => exact CValP.sval h
  | u w => obtain ⟨n, rfl⟩ := h; trivial

/-- The call returns, on values of the fragment: the precondition of the callees. -/
def PreE (P : IProg) (Cs : List Name) (ar : Name → Nat) (f : Name) (vs : List IVal) : Prop :=
  (∃ n w, callDecl P n f vs = .ok w) ∧ ∀ v ∈ vs, CValP Cs ar v

/-- The body `b` of a join point returns on the arguments `vs`: the precondition of a jump. -/
def PreJ (P : IProg) (Cs : List Name) (ar : Name → Nat) (ρ : IEnv) (ps : List FVarId)
    (b : Code .impure) (vs : List IVal) : Prop :=
  (∀ v ∈ vs, CValP Cs ar v) ∧ ps.length = vs.length ∧
    ∃ n w, evalCode P n (bindParams ρ ps vs) b = .ok w

/-! ## The join points in scope -/

/-- The join points in scope of the ownership check: the name, the credit (its length), the owned free
    variables of the body, and the token variables that the body takes. -/
abbrev JCtx := List (FVarId × List Bool × List FVarId × List (FVarId × Nat))

/-- The entry of `j`. -/
def entJ (K : JCtx) (j : FVarId) : List Bool × List FVarId × List (FVarId × Nat) :=
  ((K.find? (·.1 == j)).map (·.2)).getD ([], [], [])

def crJ (K : JCtx) (j : FVarId) : List Bool := (entJ K j).1
def ownJ (K : JCtx) (j : FVarId) : List FVarId := (entJ K j).2.1
def tokJ (K : JCtx) (j : FVarId) : List (FVarId × Nat) := (entJ K j).2.2

/-- The context of the counting pass for the same join points: a token variable is an owned variable. -/
def ctxK (K : JCtx) : RC.Ctx :=
  { isObj := fun _ => true, params := fun _ => none
    jps := K.map fun e => (e.1, e.2.1, e.2.2.1 ++ e.2.2.2.map Prod.fst) }

theorem entJ_cons (K : JCtx) (i j : FVarId) (e : List Bool × List FVarId × List (FVarId × Nat)) :
    entJ ((i, e) :: K) j = if i == j then e else entJ K j := by
  unfold entJ
  rw [List.find?_cons]
  cases h : i == j <;> simp

theorem jpFV_ctxK (K : JCtx) (j : FVarId) : (ctxK K).jpFV j = ownJ K j ++ (tokJ K j).map Prod.fst := by
  unfold RC.Ctx.jpFV ctxK ownJ tokJ entJ
  dsimp only
  rw [List.find?_map]
  have e : ((fun x : FVarId × List Bool × List FVarId => x.1 == j) ∘
      fun e : FVarId × List Bool × List FVarId × List (FVarId × Nat) =>
        (e.1, e.2.1, e.2.2.1 ++ e.2.2.2.map Prod.fst)) = fun e => e.1 == j := rfl
  rw [e]
  cases K.find? (·.1 == j) <;> rfl

/-- The join point `j`, bound to `.jp ρ₁ xs b` in the evaluation, is the entry `s` of the
    derivation: the premises of `SrcLJ.jmp` for `s`. -/
structure JOk (Pe : IProg) (Cs : List Name) (ar : Name → Nat) (K : JCtx) (env : Compiler.Env)
    (ρd : IEnv) (s : JpR) (j : FVarId) (ρ₁ : IEnv) (xs : List FVarId) (b : Code .impure) : Prop where
  find : ρd.find? j = some (.jp s.ρ' s.xs s.body)
  hxs : s.xs = xs
  label : ∃ ps, env.jps[j]? = some (s.l, ps) ∧ (∀ t ∈ ps, t = .obj) ∧ ps.length = xs.length
  henv : ∀ (z : FVarId) (q : String) (t : RTy), s.envD.vars[z]? = some (q, t) → env.vars[z]? = some (q, t)
  own : ∀ z ∈ s.own, ∃ q, s.envD.vars[z]? = some (q, .obj)
  sub : ∀ x v, s.ρ'.find? x = some v → IVal.FirstClass v →
    ρd.find? x = some v ∧ ∃ e, s.envD.vars[x]? = some e
  ownW : ∀ w ∈ s.ownW, ∃ q, s.envD.vars[w.1]? = some (q, .obj)
  jpFV : ownJ K j = s.own
  jpW : tokJ K j = s.ownW
  jpObj : ∀ b ∈ crJ K j, b = true
  nodup : s.own.Nodup
  pre : ∀ vs, PreJ Pe Cs ar ρ₁ xs b vs →
    s.Pre vs ∧ s.Bj vs ≤ costB Pe (bindParams ρ₁ xs vs) b + (crJ K j).length

/-- The invariant of the induction: the types `Γ` are those of `env`; the first-class values of the
    evaluation's `ρe` and the derivation's `ρd` agree and have their types; the join points are
    entries of `Js`; the free variables of the join points are in scope. -/
structure InvP (Pe : IProg) (Cs : List Name) (ar : Name → Nat) (K : JCtx) (Js : List JpR)
    (Γ : TEnv) (env : Compiler.Env) (ρe ρd : IEnv) : Prop where
  ty : ∀ x, (env.vars[x]?).map (·.2) = Γ.find x
  val : ∀ x v, ρe.find? x = some v → IVal.FirstClass v → ∃ t, Γ.find x = some t ∧ VTy Cs ar t v
  fwd : ∀ x v, ρe.find? x = some v → IVal.FirstClass v → ρd.find? x = some v
  bwd : ∀ x v, ρd.find? x = some v → IVal.FirstClass v → ρe.find? x = some v
  jps : ∀ j ρ₁ xs b, ρe.find? j = some (.jp ρ₁ xs b) → Γ.find j = none ∧
    ∃ s ∈ Js, JOk Pe Cs ar K env ρd s j ρ₁ xs b
  free : ∀ j, ∀ z ∈ ownJ K j, Γ.find z ≠ none

section
variable {K : JCtx} {Js : List JpR} {Γ : TEnv} {env : Compiler.Env} {ρe ρd : IEnv}

theorem InvP.some (h : InvP Pe Cs ar K Js Γ env ρe ρd) {x : FVarId} {t : RTy}
    (hx : Γ.find x = Option.some t) : ∃ q, env.vars[x]? = Option.some (q, t) := by
  have := h.ty x
  rw [hx] at this
  cases he : env.vars[x]? with
  | none => rw [he] at this; cases this
  | some e =>
    rw [he] at this
    simp only [Option.map_some, Option.some.injEq] at this
    exact ⟨e.1, by rw [← this]⟩

theorem InvP.none (h : InvP Pe Cs ar K Js Γ env ρe ρd) {x : FVarId}
    (hx : Γ.find x = Option.none) : env.vars[x]? = Option.none := by
  have := h.ty x
  rw [hx] at this
  simpa using this

/-- A variable with a value in the evaluation, in scope: its value is first-class. -/
theorem InvP.look (h : InvP Pe Cs ar K Js Γ env ρe ρd) {x : FVarId} {v : IVal} {t : RTy}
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
theorem JOk.step {K' : JCtx} {env' : Compiler.Env} {ρd' : IEnv} {s : JpR} {j : FVarId}
    {ρ₁ : IEnv} {xs : List FVarId} {b : Code .impure} (h : JOk Pe Cs ar K env ρd s j ρ₁ xs b)
    (hv : ∀ (z : FVarId) e, env.vars[z]? = Option.some e → env'.vars[z]? = Option.some e)
    (hd : ∀ (z : FVarId) e, env.vars[z]? = Option.some e → ρd'.find? z = ρd.find? z)
    (hj : ρd'.find? j = ρd.find? j) (hl : env'.jps[j]? = env.jps[j]?)
    (he : entJ K' j = entJ K j) :
    JOk Pe Cs ar K' env' ρd' s j ρ₁ xs b where
  find := hj.trans h.find
  hxs := h.hxs
  label := by rw [hl]; exact h.label
  henv := fun z q t hz => hv z _ (h.henv z q t hz)
  own := h.own
  sub := fun x v hx hfc => by
    obtain ⟨h1, e, he⟩ := h.sub x v hx hfc
    exact ⟨by rw [hd x e (h.henv x e.1 e.2 he)]; exact h1, e, he⟩
  ownW := h.ownW
  jpFV := by unfold ownJ; rw [he]; exact h.jpFV
  jpW := by unfold tokJ; rw [he]; exact h.jpW
  jpObj := by unfold crJ; rw [he]; exact h.jpObj
  nodup := h.nodup
  pre := by unfold crJ; rw [he]; exact h.pre

/-- The invariant after `let y`. -/
theorem InvP.insert (h : InvP Pe Cs ar K Js Γ env ρe ρd) {y : FVarId} {t : RTy} {v : IVal}
    (hy : Γ.find y = Option.none) (hv : VTy Cs ar t v) {r : String} {env' : Compiler.Env}
    (h1 : env'.vars = env.vars.insert y (r, t)) (h2 : env'.jps = env.jps) :
    InvP Pe Cs ar K Js ((y, t) :: Γ) env' ((y, v) :: ρe) ((y, v) :: ρd) := by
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
      refine ⟨by rw [TEnv.find_cons, hb']; exact hn, s, hs, hok.step ?_ ?_ ?_ (by rw [h2]) rfl⟩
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
    InvP Pe Cs ar K Js Γ env ρe ρd → names.length = pl.length → ts.length = pl.length →
    vs.length = pl.length → (pl.map (·.fvarId)).Nodup → (∀ p ∈ pl.map (·.fvarId), Γ.find p = Option.none) →
    (∀ t ∈ ts, t = .obj) → (∀ v ∈ vs, CValP Cs ar v) →
    InvP Pe Cs ar K Js (tParams Γ (pl.map (·.fvarId)))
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
theorem InvP.jp (h : InvP Pe Cs ar K Js Γ env ρe ρd) {j : FVarId} {l : String} {ps : List RTy}
    {xs : List FVarId} {b body : Code .impure} {own : List FVarId} {Wj : List (FVarId × Nat)} {fl : List Bool}
    {Bj : List IVal → Nat} {Pre : List IVal → Prop}
    (hj : Γ.find j = Option.none) (hps : ∀ t ∈ ps, t = .obj) (hpl : ps.length = xs.length)
    (hfl : ∀ b ∈ fl, b = true) (hnd : own.Nodup) (hown : ∀ z ∈ own, InEnv env z)
    (hWj : ∀ w ∈ Wj, InEnv env w.1)
    (hpre : ∀ vs, PreJ Pe Cs ar ρe xs b vs →
      Pre vs ∧ Bj vs ≤ costB Pe (bindParams ρe xs vs) b + fl.length) :
    InvP Pe Cs ar ((j, fl, own, Wj) :: K)
      ((⟨⟨j, l, env, ρd, xs, body, own, Bj, Pre⟩, Wj⟩ : JpR) :: Js) Γ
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
               henv :=fun z q t hz => hz, own := hown, ownW := hWj, sub := ?_,
               jpFV := by simp [ownJ, entJ_cons], jpW := by simp [tokJ, entJ_cons],
               jpObj := by simpa [crJ, entJ_cons] using hfl, nodup := hnd,
               pre := by simpa [crJ, entJ_cons] using hpre }
      intro x v hx hfc
      have hx' : ρd.find? x = Option.some v := hx
      obtain ⟨t, ht, -⟩ := h.val x v (h.bwd x v hx' hfc) hfc
      obtain ⟨q, hq⟩ := h.some ht
      refine ⟨?_, _, hq⟩
      rw [IEnv.find?_cons, hne x t ht]; exact hx'
    · rename_i hb
      have hb' : (j == j') = false := by simpa using hb
      obtain ⟨hn, s, hs, hok⟩ := h.jps j' ρ₁ xs' b' hx
      refine ⟨hn, s, List.mem_cons_of_mem _ hs, hok.step (fun _ _ hz => hz) ?_ ?_ ?_ ?_⟩
      · intro z e hz
        rw [IEnv.find?_cons, hne' z e hz]; rfl
      · rw [IEnv.find?_cons, hb']; rfl
      · rw [Std.HashMap.getElem?_insert, hb']; rfl
      · rw [entJ_cons, hb']; rfl
  · intro j' z hz
    by_cases hb : (j == j') = true
    · have hz' : z ∈ own := by simpa [ownJ, entJ_cons, hb] using hz
      obtain ⟨q, hq⟩ := hown z hz'
      have := h.ty z
      rw [hq] at this
      rw [← this]; simp
    · refine h.free j' z ?_
      simpa [ownJ, entJ_cons, hb] using hz

/-- The values of arguments with the types `ps`. -/
theorem InvP.args (h : InvP Pe Cs ar K Js Γ env ρe ρd) :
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
theorem InvP.argsO (h : InvP Pe Cs ar K Js Γ env ρe ρd) :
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
/-- The invariant at the start of a declaration's body. -/
theorem invP_decl {Pe : IProg} {d : Decl .impure} {tys : List RTy}
    {k : Nat} {vs : List IVal} (htl : tys.length = d.params.size) (hobj : ∀ t ∈ tys, t = .obj)
    (hnd : (declParams d).Nodup) (hlen : vs.length = d.params.size) (hvs : ∀ v ∈ vs, CValP Cs ar v) :
    InvP Pe Cs ar [] [] (tParams [] (declParams d)) (paramEnv d tys k)
      (bindParams [] (declParams d) vs) (bindParams [] (declParams d) vs) := by
  have h0 : InvP Pe Cs ar [] [] ([] : TEnv) ({} : Compiler.Env) [] [] :=
    ⟨fun x => (by simp [TEnv.find]), fun _ _ h => (by cases h), fun _ _ h => (by cases h),
      fun _ _ h => (by cases h), fun _ _ _ _ h => (by cases h),
      fun j z h => (by cases h)⟩
  exact InvP.params d.params.toList ((List.range' k d.params.size).map (nm "x")) tys vs h0 (by simp)
    (by simpa using htl) (by simpa using hlen) hnd (fun _ _ => by simp [TEnv.find]) hobj hvs
end PureVeir.Proof.RcMain.Live.Reu
