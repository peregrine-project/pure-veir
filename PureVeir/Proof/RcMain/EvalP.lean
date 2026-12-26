module

public import PureVeir.Proof.RcMain.DerivP
import all Lean.Compiler.LCNF.Basic

/-!
# Source derivations from an evaluation: the values and the main lemma

See `DerivP.lean` for the fragment. `cval_evalP`: the values of a program of the fragment.
`srcLJ_of_evalP`: the source judgment `SrcLJ` from the evaluation.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler

variable {Cs Bs : List Name} {ar : Name → Nat} {Pg : IProg} {io : FVarId → Bool}
  {pf : Name → Option (List Bool)}

/-! ## The values of a program -/

/-- The environments of an evaluation of code of the fragment: values of their types, and join
    points whose bodies are in the fragment. -/
inductive GEnv (Pg : IProg) (io : FVarId → Bool) (pf : Name → Option (List Bool))
    (Cs Bs : List Name) (ar : Name → Nat) : TEnv → IEnv → Prop
  | nil : GEnv Pg io pf Cs Bs ar [] []
  | val (Γ : TEnv) (ρ : IEnv) (y : FVarId) (t : RTy) (v : IVal) : GEnv Pg io pf Cs Bs ar Γ ρ →
      VTy Cs ar t v → GEnv Pg io pf Cs Bs ar ((y, t) :: Γ) ((y, v) :: ρ)
  | jp (Γ : TEnv) (ρ : IEnv) (j : FVarId) (ps : List FVarId) (b : Code .impure) :
      GEnv Pg io pf Cs Bs ar Γ ρ → Γ.find j = none → DSynP Pg io pf Cs Bs (tParams Γ ps) b →
      GEnv Pg io pf Cs Bs ar Γ ((j, .jp ρ ps b) :: ρ)

theorem GEnv.look {Γ : TEnv} {ρ : IEnv} (h : GEnv Pg io pf Cs Bs ar Γ ρ) {x : FVarId} {v : IVal}
    (hx : ρ.find? x = some v) :
    (∃ t, Γ.find x = some t ∧ VTy Cs ar t v) ∨
      (Γ.find x = none ∧ ∃ Γ₁ ρ₁ ps b, v = .jp ρ₁ ps b ∧ GEnv Pg io pf Cs Bs ar Γ₁ ρ₁ ∧
        DSynP Pg io pf Cs Bs (tParams Γ₁ ps) b) := by
  induction h with
  | nil => cases hx
  | val Γ ρ y t u hg hv ih =>
    rw [IEnv.find?_cons] at hx
    rw [TEnv.find_cons]
    by_cases hy : (y == x) = true
    · simp only [hy, ite_true, Option.some.injEq] at hx ⊢
      subst hx; exact .inl ⟨t, rfl, hv⟩
    · simp only [hy] at hx ⊢; exact ih hx
  | jp Γ ρ j ps b hg hj hb ih =>
    rw [IEnv.find?_cons] at hx
    by_cases hy : (j == x) = true
    · simp only [hy, ite_true, Option.some.injEq] at hx
      have : j = x := by simpa using hy
      subst this hx
      exact .inr ⟨hj, Γ, ρ, ps, b, rfl, hg, hb⟩
    · simp only [hy] at hx; exact ih hx

theorem GEnv.obj {Γ : TEnv} {ρ : IEnv} (h : GEnv Pg io pf Cs Bs ar Γ ρ) {x : FVarId} {v : IVal}
    (hx : ρ.find? x = some v) (hΓ : Γ.find x = some .obj) : CValP Cs ar v := by
  rcases h.look hx with ⟨t, ht, hv⟩ | ⟨hn, -⟩
  · rw [hΓ] at ht; cases ht; exact hv
  · rw [hΓ] at hn; cases hn

theorem GEnv.params : ∀ {ps : List FVarId} {vs : List IVal} {Γ : TEnv} {ρ : IEnv},
    GEnv Pg io pf Cs Bs ar Γ ρ → ps.length = vs.length → (∀ v ∈ vs, CValP Cs ar v) →
    GEnv Pg io pf Cs Bs ar (tParams Γ ps) (bindParams ρ ps vs)
  | [], [], Γ, ρ, h, _, _ => by simpa [tParams, bindParams] using h
  | p :: ps, v :: vs, Γ, ρ, h, hl, hv => by
    have := GEnv.params (ps := ps) (vs := vs) (GEnv.val Γ ρ p .obj v h (hv v List.mem_cons_self))
      (by simpa using hl) (fun u hu => hv u (List.mem_cons_of_mem _ hu))
    rw [tParams_cons]
    simpa [bindParams] using this
  | [], _ :: _, _, _, _, hl, _ => by simp at hl
  | _ :: _, [], _, _, _, hl, _ => by simp at hl

/-- The values of arguments that are object variables. -/
theorem GEnv.args {Γ : TEnv} {ρ : IEnv} (h : GEnv Pg io pf Cs Bs ar Γ ρ) :
    ∀ {xs : List FVarId} {vs : List IVal}, ListRel (fun x v => ρ.find? x = some v) xs vs →
      (∀ x ∈ xs, Γ.find x = some .obj) → ∀ v ∈ vs, CValP Cs ar v
  | [], [], .nil, _, _, hv => by cases hv
  | x :: xs, v :: vs, .cons hx hr, ho, u, hu => by
    rcases List.mem_cons.1 hu with rfl | hu
    · exact h.obj hx (ho x List.mem_cons_self)
    · exact GEnv.args h hr (fun z hz => ho z (List.mem_cons_of_mem _ hz)) u hu

/-- What the lemmas need of the program `P` before the pass, whose calls are the evaluation; `Pg`
    is the program of the signatures (for the pass: its output). -/
structure ProgP (P Pg : IProg) (pf : Name → Option (List Bool)) (Cs Bs : List Name)
    (ar : Name → Nat) : Prop where
  body : ∀ f fd ps, SigT Pg f fd ps .obj → ∃ d b io, P.decl? f = some d ∧ d.value = .code b ∧
    DSynP Pg io pf Cs Bs (tParams [] (declParams d)) b
  clos : ∀ g ∈ Cs, (∃ fd ps, SigT Pg g fd ps .obj) ∧ P.arity? g = some (ar g) ∧
    ∀ fd ps, SigT Pg g fd ps .obj → (∀ t ∈ ps, t = .obj) ∧ ar g = ps.length
  prim : ∀ f ∈ Bs, ∀ ps rt, PrimSig Pg f ps rt → ∀ n vs w, callDecl P n f vs = .ok w →
    (∃ n', callDecl Pg n' f vs = .ok w) ∧ ∃ m, w = .num m

/-- The value of a `let` of the fragment has its type, when calls and applications at the same
    fuel return values of the fragment. -/
theorem letOK_val {P : IProg} (hP : ProgP P Pg pf Cs Bs ar) {n : Nat}
    (hD : ∀ f fd ps vs w, SigT Pg f fd ps .obj → (∀ v ∈ vs, CValP Cs ar v) →
      callDecl P n f vs = .ok w → CValP Cs ar w)
    (hA : ∀ v x w, CValP Cs ar v → CValP Cs ar x → applyVal P n v [x] = .ok w → CValP Cs ar w)
    {Γ : TEnv} {ρ : IEnv} {v : LetValue .impure} {t : RTy} {w : IVal}
    (hargs : ∀ {xs : List FVarId} {vs : List IVal}, ListRel (fun x v => ρ.find? x = some v) xs vs →
      (∀ x ∈ xs, Γ.find x = some .obj) → ∀ v ∈ vs, CValP Cs ar v)
    (hl : LetOK Pg pf Cs Bs Γ v t) (he : evalLet P (n + 1) ρ v = .ok w) : VTy Cs ar t w := by
  cases hl with
  | oproj i x hx =>
    simp only [evalLet] at he
    split at he
    · rename_i ci objs sc hr
      have hcv := hargs (xs := [x]) (.cons hr .nil) (by simpa using hx) _ List.mem_cons_self
      cases hcv with
      | ctor _ _ _ _ hobjs =>
        cases h : objs[i]? with
        | none => rw [h] at he; cases he
        | some u => rw [h] at he; cases he; exact hobjs _ (List.mem_of_getElem? h)
    · cases he
  | ctor ci args xs ha hx hsz hlt =>
    simp only [evalLet, argVals, ha] at he
    obtain ⟨vs, hvs, he⟩ := bind_ok_inv he
    split at he
    · cases he; exact .ctor ci vs [] hlt (hargs (argVals_fvars_inv hvs) hx)
    · cases he
  | ctor0 ci args ha hsz _ _ hlt =>
    simp only [evalLet, argVals, ha, List.mapM_nil] at he
    obtain ⟨vs, hvs, he⟩ := bind_ok_inv he
    cases hvs
    split at he
    · cases he; exact .ctor ci [] [] hlt (fun _ h => by cases h)
    · cases he
  | erased => simp only [evalLet] at he; cases he; exact .erased
  | lit m hm => simp only [evalLet, litVal] at he; cases he; exact .num m
  | slit l m wd hl =>
    simp only [evalLet] at he
    rw [(litUInt_spec hl).2] at he; cases he; exact ⟨m, rfl⟩
  | call f args xs fd ps fl ha hx hs =>
    simp only [evalLet, argVals, ha] at he
    obtain ⟨vs, hvs, he⟩ := bind_ok_inv he
    exact hD f fd ps vs w hs (hargs (argVals_fvars_inv hvs) hx) he
  | prim f args xs ps rt ha _ hx hf hs =>
    simp only [evalLet, argVals, ha] at he
    obtain ⟨vs, hvs, he⟩ := bind_ok_inv he
    obtain ⟨-, m, rfl⟩ := hP.prim f hf ps t hs n vs w he
    cases t with
    | obj => exact .num m
    | u wd => exact ⟨m, rfl⟩
  | pap g args xs fd ps ha hx hg hs hlt =>
    simp only [evalLet, argVals, ha] at he
    obtain ⟨vs, hvs, he⟩ := bind_ok_inv he
    have hr := argVals_fvars_inv hvs
    obtain ⟨-, har, hsg⟩ := hP.clos g hg
    rw [har] at he
    simp only at he
    split at he
    · rename_i h; cases he; exact .pap g vs hg h (hargs hr hx)
    · cases he
  | app h x hh hx =>
    simp only [evalLet, argVals] at he
    obtain ⟨vs, hvs, he⟩ := bind_ok_inv he
    have hr := argVals_fvars_inv (xs := [x]) (by simpa using hvs)
    cases hr with
    | cons hr1 hr2 =>
      cases hr2
      split at he
      · rename_i vh hvh
        exact hA _ _ w (hargs (xs := [h]) (.cons hvh .nil) (by simpa using hh) _ List.mem_cons_self)
          (hargs (xs := [x]) (.cons hr1 .nil) (by simpa using hx) _ List.mem_cons_self) he
      · cases he

/-- An application of a closure of the fragment to one argument. -/
theorem applyVal_pap1 {P : IProg} {n : Nat} {g : Name} {us : List IVal} {x w : IVal}
    (har : P.arity? g = some (ar g)) (hlt : us.length < ar g)
    (h : applyVal P (n + 1) (.pap g us) [x] = .ok w) :
    (us.length + 1 < ar g ∧ w = .pap g (us ++ [x])) ∨
      (us.length + 1 = ar g ∧ callDecl P n g (us ++ [x]) = .ok w) := by
  simp only [applyVal, har, List.length_append, List.length_cons, List.length_nil] at h
  split at h
  · rename_i hl; cases h; exact .inl ⟨by simpa using hl, rfl⟩
  · rename_i hl
    have he : us.length + 1 = ar g := by omega
    obtain ⟨r, hr, h⟩ := bind_ok_inv h
    rw [List.take_of_length_le (by simp [he])] at hr
    rw [List.drop_of_length_le (by simp [he])] at h
    cases n with
    | zero => simp [callDecl] at hr
    | succ n => rw [applyVal_nil] at h; cases h; exact .inr ⟨he, hr⟩

/-- **The values of a program of the fragment**: its code, its calls and its closure applications
    return values of the fragment. -/
theorem cval_evalP {P : IProg} (hP : ProgP P Pg pf Cs Bs ar) :
    ∀ n, (∀ io Γ ρ c w, DSynP Pg io pf Cs Bs Γ c → GEnv Pg io pf Cs Bs ar Γ ρ →
        evalCode P n ρ c = .ok w → CValP Cs ar w) ∧
      (∀ f fd ps vs w, SigT Pg f fd ps .obj → (∀ v ∈ vs, CValP Cs ar v) →
        callDecl P n f vs = .ok w → CValP Cs ar w) ∧
      (∀ v x w, CValP Cs ar v → CValP Cs ar x → applyVal P n v [x] = .ok w → CValP Cs ar w) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  cases n with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro _ _ _ _ _ _ _ h; simp [evalCode] at h
    · intro _ _ _ _ _ _ _ h; simp [callDecl] at h
    · intro _ _ _ _ _ h; simp [applyVal] at h
  | succ n =>
    have ihn := ih n (Nat.lt_succ_self n)
    refine ⟨?_, ?_, ?_⟩
    · intro io Γ ρ c w hd hg he
      cases hd with
      | ret _ x hx =>
        simp only [evalCode] at he
        cases hr : ρ.find? x with
        | none => rw [hr] at he; cases he
        | some v => rw [hr] at he; cases he; exact hg.obj hr hx
      | «let» _ d k t hv _ _ _ hk =>
        obtain ⟨m, v, hl, hc, -, hn⟩ := let_inv he
        have hm := ih m (by omega)
        have hvt := letOK_val hP hm.2.1 hm.2.2 (fun hr ho => hg.args hr ho) hv hl
        exact (ih (m + 1) (by omega)).1 io _ _ k w hk (.val _ _ _ _ _ hg hvt) hc
      | casesO _ cs _ _ ha | casesS _ cs _ _ _ ha =>
        simp only [evalCode] at he
        split at he
        · split at he
          · rename_i code hc
            obtain ⟨a, hm, hac⟩ := altForTag_mem hc
            have := ha a hm
            rw [hac] at this
            exact ihn.1 io _ _ _ w this hg he
          · cases he
        · cases he
      | jp _ d k ps _ _ _ _ _ hj _ hb hk =>
        simp only [evalCode] at he
        exact ihn.1 io _ _ k w hk (.jp _ _ _ _ _ hg hj hb) he
      | jmp _ j args xs ha hx =>
        simp only [evalCode, argVals, ha] at he
        obtain ⟨vs, hvs, he⟩ := bind_ok_inv he
        have hva := hg.args (argVals_fvars_inv hvs) hx
        split at he
        · rename_i ρ₁ ps b hj
          split at he
          · rename_i hl
            rcases hg.look hj with ⟨t, -, hv⟩ | ⟨-, Γ₁, ρ₂, ps', b', heq, hg₁, hb⟩
            · have := hv.firstClass; exact this.elim
            · cases heq
              exact ihn.1 io _ _ b w hb (hg₁.params (by simpa using hl) hva) he
          · cases he
        · cases he
    · intro f fd ps vs w hs hv h
      obtain ⟨d, b, io, hd, hb, hds⟩ := hP.body f fd ps hs
      simp only [callDecl, hd, hb] at h
      split at h
      · rename_i hl
        exact ihn.1 io _ _ b w hds (GEnv.nil.params (by simpa [declParams] using hl) hv) h
      · cases h
    · intro v x w hv hx h
      cases hv with
      | pap g us hg hlt hus =>
        obtain ⟨⟨fd, ps, hs⟩, har, hsg⟩ := hP.clos g hg
        have hall : ∀ u ∈ us ++ [x], CValP Cs ar u := by
          intro u hu
          rcases List.mem_append.1 hu with hu | hu
          · exact hus u hu
          · simp only [List.mem_singleton] at hu; subst hu; exact hx
        rcases applyVal_pap1 har hlt h with ⟨hl, rfl⟩ | ⟨-, hc⟩
        · exact .pap g _ hg (by simpa using hl) hall
        · exact ihn.2.1 g fd ps _ w hs hall hc
      | ctor => simp [applyVal] at h
      | num => simp [applyVal] at h
      | erased => simp [applyVal] at h

end PureVeir.Proof.RcMain
