module

public import PureVeir.Proof.ArrFront.FwdA
import all PureVeir.Compiler.ArrMain
import all PureVeir.Semantics.Builtins
import all PureVeir.Compiler.RC
import all PureVeir.Compiler.RCReuse
import all Lean.Compiler.LCNF.Basic

/-!
# Every run of the source over opaque arrays has a budget

The text of `RcRlink/Total.lean` for programs with arrays. `totA`: for a source `ds` that the counted program follows
(`FSimA`), every result of the evaluator over opaque arrays is a result of the evaluator with a budget (`callDeclS`).
-/

@[expose] public section

namespace PureVeir.Proof.ArrFront

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain PureVeir.Proof.RcMain.ArrF
open PureVeir.Proof.RcMain.Live.Reu PureVeir.Proof.ArrFront.Fl
open PureVeir.Proof.RcRlink (Szs LF CF GOK ES VSl vsl_of altOf altOf_code altOf_sim altSz altKS evalCodeS evalLetS
  callDeclS applyValS callDeclS_sound cfB cfB_sound mapM_len Crd mem_argsVars)

variable {ds dr : List (Decl .impure)} {ss : List Sk}

/-- What the induction says of code, calls and applications at the fuel `n`. -/
structure TotA (ds dr : List (Decl .impure)) (ss : List Sk) (n : Nat) : Prop where
  code : ∀ {J : Crd} Γ T cr ρ ρ' c c' w, CF (dsA ds) dr ss J Γ T cr c c' → ES (dsA ds) dr ss J ρ ρ' → GOK Γ T ρ' →
    evalCode (progS ds) n ρ c = .ok w → ∃ b, evalCodeS (progS ds) n ρ c = .ok (w, b)
  call : ∀ f vs vs' w, NameOK (dsA ds) dr ss f → VSl (dsA ds) dr ss vs vs' →
    callDecl (progS ds) n f vs = .ok w → ∃ b, callDeclS (progS ds) n f vs = .ok (w, b)
  app : ∀ v v' us us' w, RcRlink.VS (dsA ds) dr ss v v' → VSl (dsA ds) dr ss us us' →
    applyVal (progS ds) n v us = .ok w → ∃ b, applyValS (progS ds) n v us = .ok (w, b)

/-- The value of a `let`. -/
theorem totA_let {n : Nat} (ih : ∀ m, m < n → TotA ds dr ss m) {Γ : Szs} {T : List FVarId} {J : Crd} {ρ ρ' : IEnv}
    {l l' : LetValue .impure} (hl : LF (dsA ds) dr ss Γ T l l') (hJ : ∀ x ∈ RC.letVars l, J x = 0)
    (he : ES (dsA ds) dr ss J ρ ρ') {u : IVal}
    (hu : evalLet (progS ds) n ρ l = .ok u) : ∃ b, evalLetS (progS ds) n ρ l = .ok (u, b) := by
  have hct : ∀ {n : Nat} {ci : CtorInfo} {args : Array (Arg .impure)} {h : Purity.impure = .impure},
      evalLet (progS ds) (n + 1) ρ (.ctor ci args h) = .ok u →
        ∃ b, evalLetS (progS ds) (n + 1) ρ (.ctor ci args h) = .ok (u, b) := by
    intro n ci args _ hu
    simp only [evalLet] at hu
    obtain ⟨vs, hvs, hu⟩ := bind_ok_inv hu
    split at hu
    · rename_i hl; cases hu; exact ⟨_, by simp only [evalLetS, hvs, bind, Res.bind, hl, ite_true] <;> rfl⟩
    · cases hu
  cases n with
  | zero => simp [evalLet] at hu
  | succ n =>
  have ihm := ih n (Nat.lt_succ_self n)
  cases hl with
  | oproj i x hx =>
    simp only [evalLet] at hu
    split at hu
    · rename_i ci objs sc hr
      exact ⟨_, by simp only [evalLetS, hr, ofOption_ok hu] <;> rfl⟩
    · cases hu
  | erased => simp only [evalLet] at hu; cases hu; exact ⟨_, by simp only [evalLetS] <;> rfl⟩
  | lit l => simp only [evalLet] at hu; cases hu; exact ⟨_, by simp only [evalLetS] <;> rfl⟩
  | ctor ci args ha => exact hct hu
  | reuse ci args args' w ha hargs hw hsem => exact hct hu
  | reuseD ci args args' x ha hargs hx hsem => exact hct hu
  | fap f args ha hf =>
    simp only [evalLet] at hu
    obtain ⟨vs, hvs, hu⟩ := bind_ok_inv hu
    obtain ⟨vs', -, h2⟩ := he.args ha (fun x hx => hJ x (mem_argsVars hx)) hvs
    obtain ⟨b, hb⟩ := ihm.call f vs vs' u hf h2 hu
    exact ⟨_, by simp only [evalLetS, hvs, bind, Res.bind, hb] <;> rfl⟩
  | pap f args ha hf =>
    simp only [evalLet] at hu
    obtain ⟨vs, hvs, hu⟩ := bind_ok_inv hu
    split at hu
    · rename_i ar har
      split at hu
      · rename_i hl; cases hu; exact ⟨_, by simp only [evalLetS, hvs, bind, Res.bind, har, hl, ite_true] <;> rfl⟩
      · cases hu
    · cases hu
  | app h args hh ha =>
    have hJ0 := hJ h List.mem_cons_self
    have hJ : ∀ x ∈ RC.argsVars args, J x = 0 := fun x hx => hJ x (List.mem_cons_of_mem _ hx)
    simp only [evalLet] at hu
    obtain ⟨vs, hvs, hu⟩ := bind_ok_inv hu
    obtain ⟨vs', -, h2⟩ := he.args ha (fun x hx => hJ x (mem_argsVars hx)) hvs
    split at hu
    · rename_i vh hr
      obtain ⟨v', -, h4⟩ := he.look hh hJ0 hr
      obtain ⟨b, hb⟩ := ihm.app vh v' vs vs' u h4 h2 hu
      exact ⟨_, by simp only [evalLetS, hvs, bind, Res.bind, hr, hb] <;> rfl⟩
    · cases hu

/-- Code. -/
theorem totA_code (hP : FSimA ds dr ss) {n : Nat} (ih : ∀ m, m < n + 1 → TotA ds dr ss m) {Γ : Szs} {T : List FVarId}
    {J : Crd} {cr : Nat} {c c' : Code .impure} (hc : CF (dsA ds) dr ss J Γ T cr c c') :
    ∀ {ρ ρ' : IEnv} {w : IVal}, ES (dsA ds) dr ss J ρ ρ' → GOK Γ T ρ' → evalCode (progS ds) (n + 1) ρ c = .ok w →
      ∃ b, evalCodeS (progS ds) (n + 1) ρ c = .ok (w, b) := by
  have ihn := ih n (Nat.lt_succ_self n)
  induction hc with
  | ret Γ T cr x hx hJ =>
    intro ρ ρ' w he hG hev
    simp only [evalCode] at hev
    exact ⟨_, by simp only [evalCodeS, ofOption_ok hev] <;> rfl⟩
  | jmp Γ T cr j args hj ha hJ hcr =>
    intro ρ ρ' w he hG hev
    simp only [evalCode] at hev
    obtain ⟨vs, hvs, hev⟩ := bind_ok_inv hev
    obtain ⟨vs', -, h2⟩ := he.args ha (fun x hx => hJ x (mem_argsVars hx)) hvs
    split at hev
    · rename_i ρ₁ ps b₁ hr
      obtain ⟨J₁, ρ₁', b₁', Γ₁, T₁, m₁, -, h5, hG₁, hn, h6, -⟩ := he.lookJ hj hr
      split at hev
      · rename_i hl
        obtain ⟨b, hb⟩ := ihn.code _ _ _ _ _ _ _ _ h6 (h5.params (beq_iff_eq.1 hl) h2) (hG₁.params hn) hev
        exact ⟨_, by simp only [evalCodeS, hvs, bind, Res.bind, hr, hl, ite_true, hb] <;> rfl⟩
      · cases hev
    · cases hev
  | inc Γ T cr c x N cc pp k' h hk ihk => intro ρ ρ' w he hG hev; exact ihk he hG hev
  | dec Γ T cr c x N cc pp o k' h hk ihk => intro ρ ρ' w he hG hev; exact ihk he hG hev
  | tok Γ Γ' T cr c d' k' x N Mk args hd hv hargs hsem hx hxM hΓ hk ihk =>
    intro ρ ρ' w he hG hev
    exact ihk (.tok ρ ρ' d'.fvarId .erased he hd) ((hG.cons hΓ).tokCons) hev
  | «let» Γ Γ' T cr d d' k k' hd hl hJ hΓ hk ihk =>
    intro ρ ρ' w he hG hev
    simp only [evalCode] at hev
    obtain ⟨u, hu, hev⟩ := bind_ok_inv hev
    obtain ⟨b, hb⟩ := totA_let (fun m hm => ih m (by omega)) hl hJ he hu
    obtain ⟨u', h1, -⟩ := fwd_let hP (fun m _ => fwd hP m) hl hJ he hG hb
    obtain ⟨b', hb'⟩ := ihn.code _ _ _ _ _ _ _ _ hk (.val ρ ρ' d.fvarId u u' he h1) (hG.letK he hl hJ hb hΓ) hev
    exact ⟨_, by simp only [evalCodeS, hb, bind, Res.bind, hb'] <;> rfl⟩
  | jp Γ Γb Γk T cr mb d d' k k' hd hps hΓb hΓk hb hk ihb ihk =>
    intro ρ ρ' w he hG hev
    simp only [evalCode] at hev
    have hGb : GOK Γb T ρ' := ⟨fun q hq => hG.obj q (hΓb q hq).1, hG.tok⟩
    obtain ⟨b, hb⟩ := ihn.code _ _ _ _ _ _ _ _ hk
      (.jp ρ ρ' d.fvarId (jpParams d) _ _ Γb T mb he hGb (fun q hq => (hΓb q hq).2) hb)
      (hG.cons hΓk) hev
    exact ⟨_, by simp only [evalCodeS]; exact hb⟩
  | cases Γ T cr cs cs' Γs crs hdi hx hJ htag hΓ halt ihalt =>
    intro ρ ρ' w he hG hev
    simp only [evalCode] at hev
    split at hev
    · rename_i t ht
      obtain ⟨v, hv, ht'⟩ := Option.bind_eq_some_iff.1 ht
      rw [altOf_code] at hev
      cases ha : altOf cs.alts.toList t with
      | none => rw [ha] at hev; cases hev
      | some a =>
        rw [ha] at hev
        obtain ⟨v', h1, h2⟩ := he.look hx hJ hv
        obtain ⟨i, a', q1, q2, -⟩ := altOf_sim htag ha
        have hGi : GOK (Γs i) T ρ' := by
          refine ⟨fun q hq => ?_, hG.tok⟩
          rcases (hΓ i a q1).1 q hq with hq | ⟨hne, rfl⟩
          · exact hG.obj q hq
          · exact ⟨v', h1, .alt h2 ht' ha hne⟩
        obtain ⟨b, hb⟩ := ihn.code _ _ _ _ _ _ _ _ (halt i a a' q1 q2) he hGi hev
        exact ⟨_, by simp only [evalCodeS, hv, ht', Option.bind_some, ha, hb, bind, Res.bind] <;> rfl⟩
    · cases hev

/-- **Every result of the evaluator over opaque arrays is one of the evaluator with a budget**, for a source that a counted
    program follows. -/
theorem totA (hP : FSimA ds dr ss) : ∀ n, TotA ds dr ss n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  cases n with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro _ _ _ _ _ _ _ _ _ _ _ _ h; simp [evalCode] at h
    · intro _ _ _ _ _ _ h; simp [callDecl] at h
    · intro _ _ _ _ _ _ _ h; simp [applyVal] at h
  | succ n =>
    have ihn := ih n (Nat.lt_succ_self n)
    refine ⟨fun Γ T cr ρ ρ' c c' w hc he hG hev => totA_code hP ih hc he hG hev, ?_, ?_⟩
    · intro f vs vs' w hf hvs hev
      have hprim : (progS ds).decl? f = none → ∃ b, callDeclS (progS ds) (n + 1) f vs = .ok (w, b) := fun hd => by
        simp only [callDecl, hd] at hev
        split at hev
        · rename_i ar g hp
          split at hev
          · rename_i hl
            exact ⟨0, by simp only [callDeclS, hd, hp, hl, ite_true, ofOption_ok hev] <;> rfl⟩
          · cases hev
        · cases hev
      cases hd : (progS ds).decl? f with
      | none => exact hprim hd
      | some d0 =>
        have hf : f ∈ ds.map (·.name) := by
          obtain ⟨h1, h2⟩ := IProg.ofDecls_decl hd
          exact List.mem_map.2 ⟨d0, h1, h2⟩
        obtain ⟨d, d', b₁, b₁', e1, e2, e3, e4, e5, e6, e7⟩ := hP.decl f hf
        simp only [callDecl, e1, e3] at hev
        split at hev
        · rename_i hl
          obtain ⟨b, hb⟩ := ihn.code _ _ _ _ _ _ _ _ e7 (ES.call hl hvs)
            (GOK.params (Γ := []) (T := []) (ρ' := [])
              ⟨fun q hq => (by cases hq), fun q hq => (by cases hq)⟩ fun q hq => (by cases hq)) hev
          exact ⟨b, by simp only [callDeclS, e1, e3, hl, ite_true, hb] <;> rfl⟩
        · cases hev
    · intro v v' us us' w hv hus hev
      cases hus with
      | nil => simp only [applyVal] at hev; cases hev; exact ⟨0, by simp only [applyValS] <;> rfl⟩
      | cons h1 h2 =>
        rename_i u u' us us'
        cases hv with
        | pap f ps ps' hf hl hps =>
          have hall := VSl.append (vsl_of hl hps) (ListRel.cons h1 h2)
          simp only [applyVal] at hev
          split at hev
          · rename_i ar har
            split at hev
            · rename_i hlt; cases hev; exact ⟨_, by simp only [applyValS, har, hlt, ite_true] <;> rfl⟩
            · rename_i hlt
              obtain ⟨r, hr, hev⟩ := bind_ok_inv hev
              obtain ⟨b, hb⟩ := ihn.call f _ _ _ ⟨.inl hf⟩ (VSl.take _ hall) hr
              obtain ⟨z, h3, -⟩ := (fwd hP n).call f _ _ _ _ ⟨.inl hf⟩ (VSl.take _ hall) hb
              obtain ⟨b', hb'⟩ := ihn.app r z _ _ _ h3 (VSl.drop _ hall) hev
              exact ⟨_, by simp only [applyValS, har, hlt, ite_false, bind, Res.bind, hb, hb'] <;> rfl⟩
          · cases hev
        | _ => simp [applyVal] at hev

/-- **The counted program returns the number that the source returns over opaque arrays.** -/
theorem ret_of_opq (hP : FSimA ds dr ss) {root : Name} (hroot : root ∈ ds.map (·.name)) {n k : Nat}
    (h : callDecl (progS ds) n root [] = .ok (.num k)) : ∃ m, callDecl (progO dr ss) m root [] = .ok (.num k) := by
  obtain ⟨b, hb⟩ := (totA hP n).call root [] [] _
    ⟨.inl (by rw [dsA_names]; exact List.mem_append_left _ hroot)⟩ .nil h
  exact ret_of_sourceA hP hroot hb

end PureVeir.Proof.ArrFront
