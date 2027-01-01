module

public import PureVeir.Proof.ArrFront.Cost
public import PureVeir.Proof.ArrMain.Contract
import all PureVeir.Compiler.RC
import all PureVeir.Semantics.Builtins
import all Lean.Compiler.LCNF.Basic

/-!
# The values of an evaluation with arrays, and its invariant

The text of `RcReuse/Val.lean` for values with opaque arrays (`CValA`). The evaluation runs over opaque arrays in the
environment `ρ`; the derivation of the simulation has the environment `phiE ρ`, with λpure arrays. No constructor of a value
has the name of the constructor of `Array`, so a λpure array comes from an opaque one only.

`PreEA`, `PreJA` are on the values of the evaluation. The contracts of the calls are on the images: `PreA f us` says that
`us` is the image of arguments on which the call returns, and `BfA f us` is the least budget of such arguments.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.ArrF

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler
open PureVeir.Proof.RcMain.Live.Reu (SVal SVals SVals_iff JpR JCtx entJ entJ_cons crJ ownJ tokJ)

/-- The values of the fragment: constructors without scalar fields, numbers, partial applications of declarations of `Cs`
    below their arity, opaque arrays and byte arrays, erased values. -/
inductive CValA (Cs : List Name) (ar : Name → Nat) : IVal → Prop
  | ctor (ci : CtorInfo) (objs : List IVal) : seqCtor ci.name = false →
      ci.cidx < 245 → ci.usize = 0 → ci.ssize = 0 → (∀ o ∈ objs, CValA Cs ar o) → CValA Cs ar (.ctor ci objs [])
  | num (n : Nat) : CValA Cs ar (.num n)
  | pap (g : Name) (us : List IVal) : g ∈ Cs → opN g = false → us.length < ar g → (∀ u ∈ us, CValA Cs ar u) →
      CValA Cs ar (.pap g us)
  | arr (us : List IVal) : (∀ u ∈ us, CValA Cs ar u) → CValA Cs ar (.pap arrN us)
  | byt (bs : List Nat) : CValA Cs ar (bytO bs)
  | erased : CValA Cs ar .erased

variable {Cs Bs : List Name} {ar : Name → Nat} {Pe : IProg} {pc : Name → List IVal → Nat}

theorem CValA.firstClass {v : IVal} (h : CValA Cs ar v) : IVal.FirstClass v := by
  cases h <;> trivial

theorem CValA.sval {v : IVal} (h : CValA Cs ar v) : SVal (phi v) := by
  induction h with
  | ctor ci objs _ h1 h2 h3 _ ih =>
    simp only [phi_ctor, SVal]
    refine ⟨h1, h2, h3, (by trivial), (SVals_iff _).mpr fun v hv => ?_⟩
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv; exact ih u hu
  | num n => simp only [phi_num]; trivial
  | pap g us _ hg _ _ ih =>
    rw [phi_pap hg]; simp only [SVal]
    refine (SVals_iff _).mpr fun v hv => ?_
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv; exact ih u hu
  | arr us _ ih =>
    rw [phi_arr]
    refine PureVeir.Proof.RcMain.Free.Arr.sVal_arrI ((SVals_iff _).mpr fun v hv => ?_)
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv; exact ih u hu
  | byt bs => rw [phi_byt]; exact PureVeir.Proof.RcMain.Free.Arr.sVal_bytesI bs
  | erased => simp only [phi_erased]; trivial

/-- A value of the type `t`. -/
def VTyA (Cs : List Name) (ar : Name → Nat) : RTy → IVal → Prop
  | .obj, v => CValA Cs ar v
  | .u _, v => ∃ n, v = .num n

theorem VTyA.firstClass {t : RTy} {v : IVal} (h : VTyA Cs ar t v) : IVal.FirstClass v := by
  cases t with
  | obj => exact CValA.firstClass h
  | u w => obtain ⟨n, rfl⟩ := h; trivial

theorem VTyA.sval {t : RTy} {v : IVal} (h : VTyA Cs ar t v) : SVal (phi v) := by
  cases t with
  | obj => exact CValA.sval h
  | u w => obtain ⟨n, rfl⟩ := h; simp only [phi_num]; trivial

/-- The call returns, on values of the fragment. -/
def PreEA (P : IProg) (Cs : List Name) (ar : Name → Nat) (f : Name) (vs : List IVal) : Prop :=
  (∃ n w, callDecl P n f vs = .ok w) ∧ ∀ v ∈ vs, CValA Cs ar v

/-- The body `b` of a join point returns on the arguments `vs`. -/
def PreJA (P : IProg) (Cs : List Name) (ar : Name → Nat) (ρ : IEnv) (ps : List FVarId)
    (b : Code .impure) (vs : List IVal) : Prop :=
  (∀ v ∈ vs, CValA Cs ar v) ∧ ps.length = vs.length ∧
    ∃ n w, evalCode P n (bindParams ρ ps vs) b = .ok w

/-- **The precondition of a callee**: the arguments are the images of values on which the call returns. -/
def PreA (P : IProg) (Cs : List Name) (ar : Name → Nat) (f : Name) (us : List IVal) : Prop :=
  ∃ vs, us = vs.map phi ∧ PreEA P Cs ar f vs

/-- **The budget of a call**: the least budget of such values. -/
noncomputable def BfA (pc : Name → List IVal → Nat) (P : IProg) (Cs : List Name) (ar : Name → Nat) (f : Name)
    (us : List IVal) : Nat :=
  minB fun n => ∃ vs, us = vs.map phi ∧ PreEA P Cs ar f vs ∧ costFA pc P f vs = n

theorem BfA_le {f : Name} {vs : List IVal} (h : PreEA Pe Cs ar f vs) :
    BfA pc Pe Cs ar f (vs.map phi) ≤ costFA pc Pe f vs := minB_le ⟨vs, rfl, h, rfl⟩

theorem BfA_mem {f : Name} {us : List IVal} (h : PreA Pe Cs ar f us) :
    ∃ vs, us = vs.map phi ∧ PreEA Pe Cs ar f vs ∧ costFA pc Pe f vs = BfA pc Pe Cs ar f us := by
  obtain ⟨vs, rfl, h⟩ := h
  exact minB_mem (S := fun n => ∃ vs', vs.map phi = vs'.map phi ∧ PreEA Pe Cs ar f vs' ∧ costFA pc Pe f vs' = n)
    ⟨vs, rfl, h, rfl⟩

/-- The precondition of a jump. -/
def PreJP (P : IProg) (Cs : List Name) (ar : Name → Nat) (ρ : IEnv) (ps : List FVarId) (b : Code .impure)
    (us : List IVal) : Prop := ∃ vs, us = vs.map phi ∧ PreJA P Cs ar ρ ps b vs

/-- The budget of a jump. -/
noncomputable def BjA (pc : Name → List IVal → Nat) (P : IProg) (Cs : List Name) (ar : Name → Nat) (ρ : IEnv)
    (ps : List FVarId) (b : Code .impure) (us : List IVal) : Nat :=
  minB fun n => ∃ vs, us = vs.map phi ∧ PreJA P Cs ar ρ ps b vs ∧ costBA pc P (bindParams ρ ps vs) b = n

theorem BjA_mem {ρ : IEnv} {ps : List FVarId} {b : Code .impure} {us : List IVal} (h : PreJP Pe Cs ar ρ ps b us) :
    ∃ vs, us = vs.map phi ∧ PreJA Pe Cs ar ρ ps b vs ∧
      costBA pc Pe (bindParams ρ ps vs) b = BjA pc Pe Cs ar ρ ps b us := by
  obtain ⟨vs, rfl, h⟩ := h
  exact minB_mem (S := fun n => ∃ vs', vs.map phi = vs'.map phi ∧ PreJA Pe Cs ar ρ ps b vs' ∧
    costBA pc Pe (bindParams ρ ps vs') b = n) ⟨vs, rfl, h, rfl⟩

/-- The join point `j`, bound to `.jp ρ₁ xs b` in the evaluation, is the entry `s` of the derivation. -/
structure JOkA (pc : Name → List IVal → Nat) (Pe : IProg) (Cs : List Name) (ar : Name → Nat) (C : JCtx)
    (env : Compiler.Env) (ρd : IEnv) (s : JpR) (j : FVarId) (ρ₁ : IEnv) (xs : List FVarId) (b : Code .impure) :
    Prop where
  find : ρd.find? j = some (.jp s.ρ' s.xs s.body)
  hxs : s.xs = xs
  label : ∃ ps, env.jps[j]? = some (s.l, ps) ∧ (∀ t ∈ ps, t = .obj) ∧ ps.length = xs.length
  henv : ∀ (z : FVarId) (q : String) (t : RTy), s.envD.vars[z]? = some (q, t) → env.vars[z]? = some (q, t)
  own : ∀ z ∈ s.own, ∃ q, s.envD.vars[z]? = some (q, .obj)
  sub : ∀ x v, s.ρ'.find? x = some v → IVal.FirstClass v →
    ρd.find? x = some v ∧ ∃ e, s.envD.vars[x]? = some e
  ownW : ∀ w ∈ s.ownW, ∃ q, s.envD.vars[w.1]? = some (q, .obj)
  jpFV : ownJ C j = s.own
  jpW : tokJ C j = s.ownW
  jpObj : ∀ b ∈ crJ C j, b = true
  nodup : s.own.Nodup
  pre : ∀ vs, PreJA Pe Cs ar ρ₁ xs b vs →
    s.Pre (vs.map phi) ∧ s.Bj (vs.map phi) ≤ costBA pc Pe (bindParams ρ₁ xs vs) b + (crJ C j).length

/-- The invariant of the induction, over the evaluation's environment `ρ`; the derivation's is `phiE ρ`. -/
structure InvA (pc : Name → List IVal → Nat) (Pe : IProg) (Cs : List Name) (ar : Name → Nat) (C : JCtx)
    (Js : List JpR) (Γ : TEnv) (env : Compiler.Env) (ρ : IEnv) : Prop where
  ty : ∀ x, (env.vars[x]?).map (·.2) = Γ.find x
  val : ∀ x v, ρ.find? x = some v → IVal.FirstClass v → ∃ t, Γ.find x = some t ∧ VTyA Cs ar t v
  jps : ∀ j ρ₁ xs b, ρ.find? j = some (.jp ρ₁ xs b) → Γ.find j = none ∧
    ∃ s ∈ Js, JOkA pc Pe Cs ar C env (phiE ρ) s j ρ₁ xs b
  free : ∀ j, ∀ z ∈ ownJ C j, Γ.find z ≠ none

section
variable {C : JCtx} {Js : List JpR} {Γ : TEnv} {env : Compiler.Env} {ρ : IEnv}

theorem InvA.some (h : InvA pc Pe Cs ar C Js Γ env ρ) {x : FVarId} {t : RTy}
    (hx : Γ.find x = Option.some t) : ∃ q, env.vars[x]? = Option.some (q, t) := by
  have := h.ty x
  rw [hx] at this
  cases he : env.vars[x]? with
  | none => rw [he] at this; cases this
  | some e =>
    rw [he] at this
    simp only [Option.map_some, Option.some.injEq] at this
    exact ⟨e.1, by rw [← this]⟩

theorem InvA.none (h : InvA pc Pe Cs ar C Js Γ env ρ) {x : FVarId}
    (hx : Γ.find x = Option.none) : env.vars[x]? = Option.none := by
  have := h.ty x
  rw [hx] at this
  simpa using this

/-- A variable with a value in the evaluation, in scope: its value is first-class. -/
theorem InvA.look (h : InvA pc Pe Cs ar C Js Γ env ρ) {x : FVarId} {v : IVal} {t : RTy}
    (hx : ρ.find? x = Option.some v) (hΓ : Γ.find x = Option.some t) :
    VTyA Cs ar t v ∧ IEnv.find? (phiE ρ) x = Option.some (phi v) ∧ IVal.FirstClass (phi v) := by
  have hfc : IVal.FirstClass v := by
    cases v with
    | jp ρ₁ xs b => have := (h.jps x ρ₁ xs b hx).1; rw [hΓ] at this; cases this
    | _ => trivial
  obtain ⟨t', ht, hv⟩ := h.val x v hx hfc
  rw [hΓ] at ht; cases ht
  exact ⟨hv, by rw [phiE_find, hx]; rfl, phi_firstClass.2 hfc⟩

/-- `JOkA` in a larger scope. -/
theorem JOkA.step {C' : JCtx} {env' : Compiler.Env} {ρd ρd' : IEnv} {s : JpR} {j : FVarId}
    {ρ₁ : IEnv} {xs : List FVarId} {b : Code .impure} (h : JOkA pc Pe Cs ar C env ρd s j ρ₁ xs b)
    (hv : ∀ (z : FVarId) e, env.vars[z]? = Option.some e → env'.vars[z]? = Option.some e)
    (hd : ∀ (z : FVarId) e, env.vars[z]? = Option.some e → ρd'.find? z = ρd.find? z)
    (hj : ρd'.find? j = ρd.find? j) (hl : env'.jps[j]? = env.jps[j]?)
    (he : entJ C' j = entJ C j) :
    JOkA pc Pe Cs ar C' env' ρd' s j ρ₁ xs b where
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
theorem InvA.insert (h : InvA pc Pe Cs ar C Js Γ env ρ) {y : FVarId} {t : RTy} {v : IVal}
    (hy : Γ.find y = Option.none) (hv : VTyA Cs ar t v) {r : String} {env' : Compiler.Env}
    (h1 : env'.vars = env.vars.insert y (r, t)) (h2 : env'.jps = env.jps) :
    InvA pc Pe Cs ar C Js ((y, t) :: Γ) env' ((y, v) :: ρ) := by
  have hne : ∀ z e, env.vars[z]? = Option.some e → (y == z) = false := by
    intro z e hz
    refine beq_false_of_ne fun hyz => ?_
    subst hyz
    rw [h.none hy] at hz; cases hz
  refine ⟨?_, ?_, ?_, ?_⟩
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
        rw [phiE_cons, IEnv.find?_cons, hne z e hz]; rfl
      · rw [phiE_cons, IEnv.find?_cons, hb']; rfl
  · intro j z hz
    rw [TEnv.find_cons]
    split
    · simp
    · exact h.free j z hz

/-- The invariant in the body of a join point or declaration: object parameters bound. -/
theorem InvA.params : ∀ (pl : List (Param .impure)) (names : List String) (ts : List RTy)
    (vs : List IVal) {Γ : TEnv} {env : Compiler.Env} {ρ : IEnv},
    InvA pc Pe Cs ar C Js Γ env ρ → names.length = pl.length → ts.length = pl.length →
    vs.length = pl.length → (pl.map (·.fvarId)).Nodup → (∀ p ∈ pl.map (·.fvarId), Γ.find p = Option.none) →
    (∀ t ∈ ts, t = .obj) → (∀ v ∈ vs, CValA Cs ar v) →
    InvA pc Pe Cs ar C Js (tParams Γ (pl.map (·.fvarId)))
      { env with vars := foldVars (pl.zip (names.zip ts)) env.vars }
      (bindParams ρ (pl.map (·.fvarId)) vs)
  | [], names, ts, vs, Γ, env, ρ, h, _, _, _, _, _, _, _ => by
    simpa [tParams, bindParams, foldVars] using h
  | p :: pl, n :: names, t :: ts, v :: vs, Γ, env, ρ, h, h1, h2, h3, hnd, hf, ht, hv => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hto : t = .obj := ht t List.mem_cons_self
    subst hto
    have h0 := h.insert (r := n) (t := .obj) (v := v)
      (env' := { env with vars := env.vars.insert p.fvarId (n, .obj) })
      (hf p.fvarId (by simp)) (hv v List.mem_cons_self) rfl rfl
    have := InvA.params pl names ts vs h0 (by simpa using h1) (by simpa using h2) (by simpa using h3)
      hnd.2 (fun q hq => by
        rw [TEnv.find_cons]
        have : (p.fvarId == q) = false := beq_false_of_ne fun e => hnd.1 (e ▸ hq)
        rw [this]
        exact hf q (List.mem_cons_of_mem _ hq))
      (fun t' h' => ht t' (List.mem_cons_of_mem _ h')) (fun v' h' => hv v' (List.mem_cons_of_mem _ h'))
    rw [List.map_cons, tParams_cons]
    simpa [bindParams, foldVars] using this
  | _ :: _, [], _, _, _, _, _, _, h, _, _, _, _, _, _ => by simp at h
  | _ :: _, _ :: _, [], _, _, _, _, _, _, h, _, _, _, _, _ => by simp at h
  | _ :: _, _ :: _, _ :: _, [], _, _, _, _, _, _, h, _, _, _, _ => by simp at h

/-- The invariant after the definition of a join point. -/
theorem InvA.jp (h : InvA pc Pe Cs ar C Js Γ env ρ) {j : FVarId} {l : String} {ps : List RTy}
    {xs : List FVarId} {b : Code .impure} {own : List FVarId} {Wj : List (FVarId × Nat)} {fl : List Bool}
    {Bj : List IVal → Nat} {Pre : List IVal → Prop}
    (hj : Γ.find j = Option.none) (hps : ∀ t ∈ ps, t = .obj) (hpl : ps.length = xs.length)
    (hfl : ∀ b ∈ fl, b = true) (hnd : own.Nodup) (hown : ∀ z ∈ own, InEnv env z)
    (hWj : ∀ w ∈ Wj, InEnv env w.1)
    (hpre : ∀ vs, PreJA Pe Cs ar ρ xs b vs →
      Pre (vs.map phi) ∧ Bj (vs.map phi) ≤ costBA pc Pe (bindParams ρ xs vs) b + fl.length) :
    InvA pc Pe Cs ar ((j, fl, own, Wj) :: C)
      ((⟨⟨j, l, env, phiE ρ, xs, b, own, Bj, Pre⟩, Wj⟩ : JpR) :: Js) Γ
      { env with jps := env.jps.insert j (l, ps) }
      ((j, .jp ρ xs b) :: ρ) := by
  have hne : ∀ z t, Γ.find z = Option.some t → (j == z) = false := by
    intro z t hz
    refine beq_false_of_ne fun e => ?_
    subst e; rw [hj] at hz; cases hz
  have hne' : ∀ z e, env.vars[z]? = Option.some e → (j == z) = false := by
    intro z e hz
    refine beq_false_of_ne fun hyz => ?_
    subst hyz; rw [h.none hj] at hz; cases hz
  refine ⟨h.ty, ?_, ?_, ?_⟩
  · intro x u hx hfc
    rw [IEnv.find?_cons] at hx
    split at hx
    · cases hx; exact hfc.elim
    · exact h.val x u hx hfc
  · intro j' ρ₁ xs' b' hx
    rw [IEnv.find?_cons] at hx
    split at hx
    · rename_i hb
      have : j = j' := by simpa using hb
      subst this
      cases hx
      refine ⟨hj, _, List.mem_cons_self, ?_⟩
      refine { find := by rw [phiE_cons, IEnv.find?_cons]; simp, hxs := rfl, label := ⟨ps, by simp, hps, hpl⟩,
               henv := fun z q t hz => hz, own := hown, ownW := hWj, sub := ?_,
               jpFV := by simp [ownJ, entJ_cons], jpW := by simp [tokJ, entJ_cons],
               jpObj := by simpa [crJ, entJ_cons] using hfl, nodup := hnd,
               pre := by simpa [crJ, entJ_cons] using hpre }
      intro x v hx hfc
      have hx' : IEnv.find? (phiE ρ) x = Option.some v := hx
      have hx2 := hx'
      rw [phiE_find] at hx2
      obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 hx2
      obtain ⟨t, ht, -⟩ := h.val x u hu (phi_firstClass.1 hfc)
      obtain ⟨q, hq⟩ := h.some ht
      refine ⟨?_, _, hq⟩
      rw [phiE_cons, IEnv.find?_cons, hne x t ht]; exact hx'
    · rename_i hb
      have hb' : (j == j') = false := by simpa using hb
      obtain ⟨hn, s, hs, hok⟩ := h.jps j' ρ₁ xs' b' hx
      refine ⟨hn, s, List.mem_cons_of_mem _ hs, hok.step (fun _ _ hz => hz) ?_ ?_ ?_ ?_⟩
      · intro z e hz
        rw [phiE_cons, IEnv.find?_cons, hne' z e hz]; rfl
      · rw [phiE_cons, IEnv.find?_cons, hb']; rfl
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
theorem InvA.args (h : InvA pc Pe Cs ar C Js Γ env ρ) :
    ∀ {xs : List FVarId} {vs : List IVal} {ps : List RTy},
      ListRel (fun x v => ρ.find? x = Option.some v) xs vs → xs.map Γ.find = ps.map Option.some →
      ListRel (fun x v => IEnv.find? (phiE ρ) x = Option.some v ∧ IVal.FirstClass v) xs (vs.map phi) ∧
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
theorem InvA.argsO (h : InvA pc Pe Cs ar C Js Γ env ρ) :
    ∀ {xs : List FVarId} {vs : List IVal},
      ListRel (fun x v => ρ.find? x = Option.some v) xs vs → (∀ x ∈ xs, Γ.find x = Option.some .obj) →
      ListRel (fun x v => IEnv.find? (phiE ρ) x = Option.some v ∧ IVal.FirstClass v) xs (vs.map phi) ∧
      (∀ v ∈ vs, CValA Cs ar v)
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
theorem invA_decl {d : Decl .impure} {tys : List RTy}
    {k : Nat} {vs : List IVal} (htl : tys.length = d.params.size) (hobj : ∀ t ∈ tys, t = .obj)
    (hnd : (declParams d).Nodup) (hlen : vs.length = d.params.size) (hvs : ∀ v ∈ vs, CValA Cs ar v) :
    InvA pc Pe Cs ar [] [] (tParams [] (declParams d)) (paramEnv d tys k)
      (bindParams [] (declParams d) vs) := by
  have h0 : InvA pc Pe Cs ar [] [] ([] : TEnv) ({} : Compiler.Env) [] :=
    ⟨fun x => (by simp [TEnv.find]), fun _ _ h => (by cases h),
      fun _ _ _ _ h => (by cases h),
      fun j z h => (by cases h)⟩
  exact InvA.params d.params.toList ((List.range' k d.params.size).map (nm "x")) tys vs h0 (by simp)
    (by simpa using htl) (by simpa using hlen) hnd (fun _ _ => by simp [TEnv.find]) hobj hvs

end PureVeir.Proof.RcMain.ArrF
