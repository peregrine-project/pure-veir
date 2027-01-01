module

public import PureVeir.Proof.RcMain.ErasedP
public import PureVeir.Proof.RcMain.EmitEff
import all PureVeir.Compiler.RC
import all Lean.Compiler.LCNF.Basic

/-!
# Two programs that agree on the names a run can reach

`callDecl_agree`: if `P` and `Q` have the same declarations and builtins at every name of a set `S`
that is closed under the references of the bodies, a successful run in `P` of a name of `S` is a
run in `Q`. The set is needed in the values too: a closure carries a name, a join point carries
code (`VIn`).

Two uses: the full builtin table against the 13 builtins of `progC` (`natPrimsC`), when the
program calls no other builtin; and dropping the declarations that the root does not reach.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler

variable {S : Name → Prop}

/-- The references of `c` are in `S`. -/
def CodeIn (S : Name → Prop) (c : Code .impure) : Prop := ∀ f, .ref f ∈ effC c → S f

/-- The names in a value (closures, the code of join points) are in `S`. -/
inductive VIn (S : Name → Prop) : IVal → Prop
  | num (n : Nat) : VIn S (.num n)
  | str (s : String) : VIn S (.str s)
  | erased : VIn S .erased
  | ctor (ci : CtorInfo) (os : List IVal) (sc : List (Nat × Nat)) :
      (∀ u ∈ os, VIn S u) → VIn S (.ctor ci os sc)
  | pap (f : Name) (us : List IVal) : S f → (∀ u ∈ us, VIn S u) → VIn S (.pap f us)
  | jp (ρ : List (FVarId × IVal)) (ps : List FVarId) (c : Code .impure) :
      (∀ p ∈ ρ, VIn S p.2) → CodeIn S c → VIn S (.jp ρ ps c)

def EnvIn (S : Name → Prop) (ρ : IEnv) : Prop := ∀ p ∈ ρ, VIn S p.2

theorem EnvIn.find {ρ : IEnv} (h : EnvIn S ρ) {x : FVarId} {v : IVal} (hx : ρ.find? x = some v) :
    VIn S v := by
  unfold IEnv.find? at hx
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 hx
  exact h p (List.mem_of_find?_eq_some hp)

theorem EnvIn.cons {ρ : IEnv} (h : EnvIn S ρ) {x : FVarId} {v : IVal} (hv : VIn S v) :
    EnvIn S ((x, v) :: ρ) := by
  intro p hp
  rcases List.mem_cons.1 hp with rfl | hp
  · exact hv
  · exact h p hp

theorem EnvIn.bind {ρ : IEnv} (h : EnvIn S ρ) (ps : List FVarId) {vs : List IVal}
    (hv : ∀ v ∈ vs, VIn S v) : EnvIn S (bindParams ρ ps vs) := by
  intro p hp
  unfold bindParams at hp
  rcases List.mem_append.1 hp with hp | hp
  · exact hv _ (List.of_mem_zip (List.mem_reverse.1 hp)).2
  · exact h p hp

theorem ofOption_ok {α : Type} {o : Option α} {a : α} (h : Res.ofOption o = .ok a) : o = some a := by
  cases o with
  | none => cases h
  | some b => cases h; rfl

theorem argVals_in {ρ : IEnv} (h : EnvIn S ρ) {args : Array (Arg .impure)} {vs : List IVal}
    (ha : argVals ρ args = .ok vs) : ∀ v ∈ vs, VIn S v := by
  unfold argVals at ha
  generalize args.toList = l at ha
  induction l generalizing vs with
  | nil => simp only [List.mapM_nil] at ha; cases ha; intro v hv; cases hv
  | cons a l ih =>
    rw [List.mapM_cons] at ha
    obtain ⟨v, hv, ha⟩ := RCPass.Res.bind_eq_ok' ha
    obtain ⟨ws, hw, ha⟩ := RCPass.Res.bind_eq_ok' ha
    cases ha
    intro u hu
    rcases List.mem_cons.1 hu with rfl | hu
    · cases a with
      | fvar x => exact h.find (ofOption_ok hv)
      | erased => cases hv; exact .erased
      | type _ => cases hv; exact .erased
    · exact ih hw u hu

theorem scalarAt_in {v : Option IVal} {k : Nat} {w : IVal} (h : scalarAt v k = .ok w) : VIn S w := by
  unfold scalarAt at h
  split at h
  · have := ofOption_ok h
    obtain ⟨p, -, rfl⟩ := Option.map_eq_some_iff.1 this
    exact .num _
  · cases h

theorem setScalar_in {ρ ρ' : IEnv} (hρ : EnvIn S ρ) {x y : FVarId} {k : Nat}
    (h : setScalar ρ x y k = .ok ρ') : EnvIn S ρ' := by
  unfold setScalar at h
  split at h
  · rename_i i objs sc m hx hy
    cases h
    refine hρ.cons ?_
    cases hρ.find hx with
    | ctor _ _ _ ho => exact .ctor _ _ _ ho
  · cases h

theorem litVal_in (l : LitValue) : VIn S (litVal l) := by
  cases l <;> first | exact .num _ | exact .str _

/-- `P` and `Q` agree on `S`, which is closed under the references of the bodies; the builtins of
    `S` return values in `S` on values in `S`. -/
structure Agree (S : Name → Prop) (P Q : IProg) : Prop where
  decl : ∀ f, S f → P.decl? f = Q.decl? f
  prim : ∀ f, S f → P.decl? f = none → P.prim? f = Q.prim? f
  closed : ∀ f d b, S f → P.decl? f = some d → d.value = .code b → CodeIn S b
  res : ∀ f, S f → P.decl? f = none → ∀ ar g, P.prim? f = some (ar, g) → ∀ vs w,
    (∀ v ∈ vs, VIn S v) → g vs = some w → VIn S w

theorem Agree.arity {P Q : IProg} (h : Agree S P Q) {f : Name} (hf : S f) : P.arity? f = Q.arity? f := by
  unfold IProg.arity?
  rw [← h.decl f hf]
  cases hd : P.decl? f with
  | some d => rfl
  | none => simp only [h.prim f hf hd]

theorem agree_aux {P Q : IProg} (hA : Agree S P Q) : ∀ n,
    (∀ ρ c v, EnvIn S ρ → CodeIn S c → evalCode P n ρ c = .ok v → evalCode Q n ρ c = .ok v ∧ VIn S v) ∧
    (∀ ρ l v, EnvIn S ρ → (∀ f, .ref f ∈ effL l → S f) → evalLet P n ρ l = .ok v →
      evalLet Q n ρ l = .ok v ∧ VIn S v) ∧
    (∀ f vs v, S f → (∀ u ∈ vs, VIn S u) → callDecl P n f vs = .ok v →
      callDecl Q n f vs = .ok v ∧ VIn S v) ∧
    (∀ u vs v, VIn S u → (∀ u ∈ vs, VIn S u) → applyVal P n u vs = .ok v →
      applyVal Q n u vs = .ok v ∧ VIn S v) := by
  intro n
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro _ _ _ _ _ h <;> simp [evalCode, evalLet, callDecl, applyVal] at h
  | succ n ih =>
    obtain ⟨ihC, ihL, ihD, ihA⟩ := ih
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro ρ c v hρ hc h
      cases c with
      | «let» d k =>
        have hc' : ∀ f, .ref f ∈ effL d.value ∨ .ref f ∈ effC k → S f := fun f hf =>
          hc f (by rw [effC]; exact List.mem_append.2 hf)
        rw [evalCode_let] at h
        obtain ⟨a, ha, hk⟩ := RCPass.Res.bind_eq_ok' h
        obtain ⟨h1, h2⟩ := ihL _ _ _ hρ (fun f hf => hc' f (.inl hf)) ha
        rw [evalCode_let, h1, Res.bind_ok]
        exact ihC _ _ _ (hρ.cons h2) (fun f hf => hc' f (.inr hf)) hk
      | jp d k =>
        have hc' : ∀ f, .ref f ∈ effC k ∨ .ref f ∈ effC d.value → S f := fun f hf =>
          hc f (by rw [effC]; exact List.mem_append.2 hf)
        rw [evalCode_jp] at h ⊢
        exact ihC _ _ _ (hρ.cons (.jp _ _ _ hρ fun f hf => hc' f (.inr hf))) (fun f hf => hc' f (.inl hf)) h
      | jmp j args =>
        rw [evalCode_jmp] at h ⊢
        obtain ⟨vs, hvs, hb⟩ := RCPass.Res.bind_eq_ok' h
        rw [hvs, Res.bind_ok]
        have hin := argVals_in hρ hvs
        revert hb
        cases hj : IEnv.find? ρ j with
        | none => intro hb; cases hb
        | some w =>
          cases w with
          | jp ρ' ps body =>
            intro hb
            simp only at hb ⊢
            cases hρ.find hj with
            | jp _ _ _ h1 h2 =>
              split at hb
              · rw [ite_eq_left ‹_›]
                exact ihC _ _ _ (EnvIn.bind h1 ps hin) h2 hb
              · cases hb
          | _ => intro hb; cases hb
      | cases cs =>
        rw [evalCode_cases] at h ⊢
        revert h
        cases (IEnv.find? ρ cs.discr).bind tagOf with
        | none => intro h; cases h
        | some t =>
          simp only
          cases ha : altForTag cs.alts.toList t with
          | none => intro h; cases h
          | some code =>
            intro h
            refine ihC _ _ _ hρ (fun f hf => hc f ?_) h
            obtain ⟨a, ham, rfl⟩ := altForTag_mem ha
            obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.1 (Array.mem_toList_iff.1 ham)
            exact mem_effC_cases.2 ⟨j, hj, hf⟩
      | «return» x =>
        rw [evalCode_return] at h ⊢
        exact ⟨h, hρ.find (ofOption_ok h)⟩
      | unreach ty => rw [evalCode_unreach] at h; cases h
      | uset x i y k =>
        rw [evalCode_uset] at h ⊢
        obtain ⟨ρ', h1, h2⟩ := RCPass.Res.bind_eq_ok' h
        rw [h1, Res.bind_ok]
        exact ihC _ _ _ (setScalar_in hρ h1) (fun f hf => hc f (by rw [effC]; exact hf)) h2
      | sset x i off y ty k =>
        rw [evalCode_sset] at h ⊢
        obtain ⟨ρ', h1, h2⟩ := RCPass.Res.bind_eq_ok' h
        rw [h1, Res.bind_ok]
        exact ihC _ _ _ (setScalar_in hρ h1) (fun f hf => hc f (by rw [effC]; exact hf)) h2
      | inc x m c p k =>
        rw [evalCode_inc] at h ⊢
        exact ihC _ _ _ hρ (fun f hf => hc f (by rw [effC]; exact hf)) h
      | dec x m c p o k =>
        rw [evalCode_dec] at h ⊢
        exact ihC _ _ _ hρ (fun f hf => hc f (by rw [effC]; exact hf)) h
      | _ => simp [evalCode] at h
    · intro ρ l v hρ hl h
      cases l with
      | lit l => rw [Impure.evalLet_lit] at h ⊢; exact ⟨h, by cases h; exact litVal_in l⟩
      | erased => rw [Impure.evalLet_erased] at h ⊢; exact ⟨h, by cases h; exact .erased⟩
      | ctor i args =>
        rw [Impure.evalLet_ctor] at h ⊢
        refine ⟨h, ?_⟩
        obtain ⟨vs, hvs, hb⟩ := RCPass.Res.bind_eq_ok' h
        split at hb
        · cases hb; exact .ctor _ _ _ (argVals_in hρ hvs)
        · cases hb
      | oproj i x =>
        rw [Impure.evalLet_oproj] at h ⊢
        refine ⟨h, ?_⟩
        revert h
        cases hx : IEnv.find? ρ x with
        | none => intro h; cases h
        | some w =>
          cases w with
          | ctor ci os sc =>
            intro h
            cases hρ.find hx with
            | ctor _ _ _ ho => exact ho _ (List.mem_of_getElem? (ofOption_ok h))
          | _ => intro h; cases h
      | uproj i x => rw [Impure.evalLet_uproj] at h ⊢; exact ⟨h, scalarAt_in h⟩
      | sproj m off x => rw [Impure.evalLet_sproj] at h ⊢; exact ⟨h, scalarAt_in h⟩
      | fap f args =>
        rw [Impure.evalLet_fap] at h ⊢
        obtain ⟨vs, hvs, hb⟩ := RCPass.Res.bind_eq_ok' h
        rw [hvs, Res.bind_ok]
        exact ihD _ _ _ (hl f (by simp [effL])) (argVals_in hρ hvs) hb
      | pap f args =>
        have hf := hl f (by simp [effL])
        rw [evalLet_pap] at h ⊢
        rw [← hA.arity hf]
        refine ⟨h, ?_⟩
        obtain ⟨vs, hvs, hb⟩ := RCPass.Res.bind_eq_ok' h
        revert hb
        cases P.arity? f with
        | none => intro hb; cases hb
        | some ar =>
          intro hb
          simp only at hb
          split at hb
          · cases hb; exact .pap _ _ hf (argVals_in hρ hvs)
          · cases hb
      | fvar f args =>
        rw [evalLet_fvar] at h ⊢
        obtain ⟨vs, hvs, hb⟩ := RCPass.Res.bind_eq_ok' h
        rw [hvs, Res.bind_ok]
        revert hb
        cases hx : IEnv.find? ρ f with
        | none => intro hb; cases hb
        | some u => intro hb; exact ihA _ _ _ (hρ.find hx) (argVals_in hρ hvs) hb
      | _ => simp [evalLet] at h
    · intro f vs v hf hvs h
      rw [callDecl_succ] at h ⊢
      rw [← hA.decl f hf]
      cases hd : P.decl? f with
      | some d =>
        rw [hd] at h
        cases hv : d.value with
        | code body =>
          simp only [hv] at h ⊢
          split at h
          · rw [ite_eq_left ‹_›]
            exact ihC _ _ _ (EnvIn.bind (fun _ h => by cases h) _ hvs) (hA.closed f d body hf hd hv) h
          · cases h
        | extern e => simp only [hv] at h; cases h
      | none =>
        rw [hd] at h
        simp only at h ⊢
        rw [← hA.prim f hf hd]
        refine ⟨h, ?_⟩
        cases hp : P.prim? f with
        | none => rw [hp] at h; cases h
        | some p =>
          obtain ⟨ar, g⟩ := p
          rw [hp] at h
          simp only at h
          split at h
          · exact hA.res f hf hd ar g hp vs v hvs (ofOption_ok h)
          · cases h
    · intro u vs v hu hvs h
      cases vs with
      | nil => rw [applyVal_nil] at h ⊢; exact ⟨h, by cases h; exact hu⟩
      | cons w ws =>
        cases hu with
        | pap f us hf hus =>
          rw [applyVal_cons] at h ⊢
          rw [← hA.arity hf]
          have hall : ∀ x ∈ us ++ w :: ws, VIn S x := fun x hx =>
            (List.mem_append.1 hx).elim (hus x) (hvs x)
          revert h
          cases P.arity? f with
          | none => intro h; cases h
          | some ar =>
            intro h
            simp only at h ⊢
            split at h
            · rw [ite_eq_left ‹_›]; exact ⟨h, by cases h; exact .pap _ _ hf hall⟩
            · rw [ite_eq_right ‹_›]
              obtain ⟨r, hr, hk⟩ := RCPass.Res.bind_eq_ok' h
              obtain ⟨h1, h2⟩ := ihD _ _ _ hf (fun x hx => hall x (List.mem_of_mem_take hx)) hr
              rw [h1, Res.bind_ok]
              exact ihA _ _ _ h2 (fun x hx => hall x (List.mem_of_mem_drop hx)) hk
        | _ => simp [applyVal] at h

/-- **A run in `P` of a name of `S` is a run in `Q`.** -/
theorem callDecl_agree {P Q : IProg} (hA : Agree S P Q) {n : Nat} {f : Name} {v : IVal} (hf : S f)
    (h : callDecl P n f [] = .ok v) : callDecl Q n f [] = .ok v :=
  ((agree_aux hA n).2.2.1 f [] v hf (fun _ h => by cases h) h).1

/-! ## The full builtin table -/

/-- A program given by its declarations, **with the full table of builtins**. -/
def progFull (ds : List (Decl .impure)) : IProg :=
  { decl? := (IProg.ofDecls ds).decl?, prim? := impurePrims false }

/-- The names of `S` are reached and closed: the declarations of `ds` at names of `S` are those
    of `ds'`, their references are in `S`, and the other names of `S` are builtins of `natPrimsC`. -/
theorem agree_progC {ds ds' : List (Decl .impure)}
    (hd : ∀ f, S f → (progC ds).decl? f = (progC ds').decl? f)
    (hcl : ∀ f d b, S f → (progC ds).decl? f = some d → d.value = .code b → CodeIn S b)
    (hb : ∀ f, S f → (progC ds).decl? f = none → f ∈ natPrimsC) :
    Agree S (progFull ds) (progC ds') where
  decl := hd
  prim f hf hn := by
    have := hb f hf hn
    simp only [progFull, progC, this, ite_true]
  closed := hcl
  res f hf hn ar g hp vs w _ hw := by
    have hm := hb f hf hn
    obtain ⟨-, m, rfl⟩ := primNum_progC ds f ar g (by simp only [progC, hm, ite_true]; exact hp) vs w hw
    exact .num m

end PureVeir.Proof.RcMain
