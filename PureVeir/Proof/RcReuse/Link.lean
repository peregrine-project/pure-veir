module

public import PureVeir.Proof.RcReuse.LinkRel
import all PureVeir.Compiler.RC
import all PureVeir.Compiler.RCReuse
import all Lean.Compiler.LCNF.Basic

/-!
# The result of the counted program is the result of the source

`callDecl_link`: when the counted program `dr` is the source `ds` with counting code (`PSim`, computed by
`simProgB` of `LinkB.lean`) and a call returns in the counted program, it returns in the source, and the two
values are equal up to the names of constructors (`VSim`). So a number is the same number.

The other direction is false without a premise on the source: `cases` selects an alternative by the tag of
the value alone, so in a program with ill-typed data an alternative for `n` fields can be taken with an
object of another size; there the counted program does not return, because a reset for `n` fields of that
object has no meaning (`resetOnWrongSize` in `PureVeirTest/RcReuse/LinkEx.lean`).
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Live.Reu

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler

variable {ds dr : List (Decl .impure)} {ss : List Sk}

/-- **When the counted program returns, the source returns the same value** up to the names of
    constructors, with the same fuel. -/
theorem link_aux (hP : PSim ds dr ss) :
    ∀ n, (∀ ρ ρ' c c' w', CSim ds dr ss c c' → ESim ds dr ss ρ ρ' →
        evalCode (progR dr ss) n ρ' c' = .ok w' → ∃ w, evalCode (progC ds) n ρ c = .ok w ∧ VSim ds dr ss w w') ∧
      (∀ f vs vs' w', NameOK ds dr ss f → VSims ds dr ss vs vs' →
        callDecl (progR dr ss) n f vs' = .ok w' →
          ∃ w, callDecl (progC ds) n f vs = .ok w ∧ VSim ds dr ss w w') ∧
      (∀ v v' us us' w', VSim ds dr ss v v' → VSims ds dr ss us us' →
        applyVal (progR dr ss) n v' us' = .ok w' →
          ∃ w, applyVal (progC ds) n v us = .ok w ∧ VSim ds dr ss w w') := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  cases n with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro _ _ _ _ _ _ _ h; simp [evalCode] at h
    · intro _ _ _ _ _ _ h; simp [callDecl] at h
    · intro _ _ _ _ _ _ _ h; simp [applyVal] at h
  | succ n =>
    have ihn := ih n (Nat.lt_succ_self n)
    refine ⟨?_, ?_, ?_⟩
    · intro ρ ρ' c c' w' hc he hev
      cases hc with
      | ret x hx =>
        simp only [evalCode] at hev ⊢
        cases hr : IEnv.find? ρ' x with
        | none => rw [hr] at hev; cases hev
        | some v =>
          rw [hr] at hev; cases hev
          obtain ⟨u, h1, h2⟩ := he.look hx hr
          exact ⟨u, by rw [h1]; rfl, h2⟩
      | jmp j args hj ha =>
        simp only [evalCode, argVals] at hev ⊢
        obtain ⟨vs', hvs, hev⟩ := bind_ok_inv hev
        obtain ⟨vs, h1, h2⟩ := he.args ha hvs
        split at hev
        · rename_i ρ₁' ps b' hr
          obtain ⟨u, h3, h4⟩ := he.look hj hr
          cases h4 with
          | jp ρ₁ _ _ b _ h5 h6 =>
            split at hev
            · rename_i hl
              obtain ⟨w, h7, h8⟩ := ihn.1 _ _ b b' w' h6 (h5.params h2) hev
              refine ⟨w, ?_, h8⟩
              have hl' : (ps.length == vs.length) = true := by rw [listRel_length h2]; exact hl
              simp only [h1, bind, Res.bind, h3, hl', ite_true]; exact h7
            · cases hev
        · cases hev
      | inc c x N cc pp k' h hk =>
        simp only [evalCode] at hev
        obtain ⟨w, h1, h2⟩ := ihn.1 _ _ _ _ _ hk he hev
        exact ⟨w, evalCode_mono _ h1 (by simp) (Nat.le_succ n), h2⟩
      | dec c x N cc pp o k' h hk =>
        simp only [evalCode] at hev
        obtain ⟨w, h1, h2⟩ := ihn.1 _ _ _ _ _ hk he hev
        exact ⟨w, evalCode_mono _ h1 (by simp) (Nat.le_succ n), h2⟩
      | tok c d' k' hd hk =>
        simp only [evalCode] at hev
        obtain ⟨u, -, hev⟩ := bind_ok_inv hev
        obtain ⟨w, h1, h2⟩ := ihn.1 _ _ _ _ _ hk (.tok ρ ρ' d'.fvarId u he hd) hev
        exact ⟨w, evalCode_mono _ h1 (by simp) (Nat.le_succ n), h2⟩
      | «let» d d' k k' hd hl hk =>
        simp only [evalCode] at hev ⊢
        obtain ⟨u', hu, hev⟩ := bind_ok_inv hev
        have hlet : ∃ u, evalLet (progC ds) n ρ d.value = .ok u ∧ VSim ds dr ss u u' := by
          cases n with
          | zero => simp [evalLet] at hu
          | succ n =>
            have ihm := ih n (by omega)
            generalize d.value = dv at hl
            generalize d'.value = dv' at hl hu
            cases hl with
            | oproj i x hx =>
              simp only [evalLet] at hu ⊢
              split at hu
              · rename_i ci objs sc hr
                obtain ⟨u, h1, h2⟩ := he.look hx hr
                cases h2 with
                | ctor ci0 _ os _ hci hlen hos =>
                  cases ho : objs[i]? with
                  | none => rw [ho] at hu; cases hu
                  | some o' =>
                    rw [ho] at hu; cases hu
                    have hi : i < os.length := by
                      rw [hlen]; exact (List.getElem?_eq_some_iff.1 ho).1
                    refine ⟨os[i], ?_, hos i _ _ (List.getElem?_eq_getElem hi) ho⟩
                    simp only [h1, List.getElem?_eq_getElem hi]; rfl
              · cases hu
            | erased => simp only [evalLet] at hu ⊢; cases hu; exact ⟨_, rfl, .erased⟩
            | lit l =>
              simp only [evalLet] at hu ⊢; cases hu
              refine ⟨_, rfl, ?_⟩
              cases l <;> first | exact .num _ | exact .str _
            | ctor ci args ha =>
              simp only [evalLet, argVals] at hu ⊢
              obtain ⟨vs', hvs, hu⟩ := bind_ok_inv hu
              obtain ⟨vs, h1, h2⟩ := he.args ha hvs
              split at hu
              · rename_i hl
                cases hu
                have hl' : (vs.length == ci.size) = true := by rw [listRel_length h2]; exact hl
                refine ⟨.ctor ci vs [], by simp only [h1, bind, Res.bind, hl', ite_true], ?_⟩
                exact .ctor ci ci vs vs' rfl (listRel_length h2) h2.get
              · cases hu
            | reuse ci args args' a s ha hargs hs hsem hsk =>
              simp only [evalLet, argVals, hargs] at hu ⊢
              obtain ⟨vs', hvs, hu⟩ := bind_ok_inv hu
              rw [List.mapM_cons] at hvs
              obtain ⟨a', -, hvs⟩ := bind_ok_inv hvs
              obtain ⟨us', hus, hvs⟩ := bind_ok_inv hvs
              cases hvs
              obtain ⟨us, h1, h2⟩ := he.args ha hus
              obtain ⟨hlen, hw⟩ := callDecl_sem_inv hsem hu
              have hres : us'.length = ci.size ∧ u' = .ctor (RCB.reuseCI ci.cidx ci.size) us' [] := by
                rcases hsk with rfl | rfl
                · simp only [skArity, List.length_cons, Nat.add_right_cancel_iff] at hlen
                  simp only [semF, Option.some.injEq] at hw
                  exact ⟨hlen, hw.symm⟩
                · simp only [skArity, List.length_cons, Nat.add_right_cancel_iff] at hlen
                  refine ⟨hlen, ?_⟩
                  cases a' with
                  | ctor ci1 os1 sc1 =>
                    simp only [semF] at hw
                    split at hw
                    · cases hw; rfl
                    · cases hw
                  | _ => cases hw
              obtain ⟨hl, rfl⟩ := hres
              have hl' : (us.length == ci.size) = true := by rw [listRel_length h2, hl]; simp
              refine ⟨.ctor ci us [], by simp only [h1, bind, Res.bind, hl', ite_true], ?_⟩
              exact .ctor ci _ us us' rfl (listRel_length h2) h2.get
            | fap f args ha hf =>
              simp only [evalLet, argVals] at hu ⊢
              obtain ⟨vs', hvs, hu⟩ := bind_ok_inv hu
              obtain ⟨vs, h1, h2⟩ := he.args ha hvs
              obtain ⟨u, h3, h4⟩ := ihm.2.1 f vs vs' u' hf h2 hu
              exact ⟨u, by simp only [h1, bind, Res.bind]; exact h3, h4⟩
            | pap f args ha hf =>
              simp only [evalLet, argVals] at hu ⊢
              obtain ⟨vs', hvs, hu⟩ := bind_ok_inv hu
              obtain ⟨vs, h1, h2⟩ := he.args ha hvs
              obtain ⟨d1, d2, b1, b2, e1, e2, -, -, -, e3, -⟩ := hP.decl f hf
              simp only [IProg.arity?, e2] at hu
              split at hu
              · rename_i hl
                cases hu
                have hl' : vs.length < d1.params.size := by rw [listRel_length h2, ← e3]; exact hl
                refine ⟨.pap f vs, by simp only [h1, bind, Res.bind, IProg.arity?, e1, hl', ite_true], ?_⟩
                exact .pap f vs vs' hf (listRel_length h2) h2.get
              · cases hu
            | app h args hh ha =>
              simp only [evalLet, argVals] at hu ⊢
              obtain ⟨vs', hvs, hu⟩ := bind_ok_inv hu
              obtain ⟨vs, h1, h2⟩ := he.args ha hvs
              split at hu
              · rename_i vh hr
                obtain ⟨v, h3, h4⟩ := he.look hh hr
                obtain ⟨u, h5, h6⟩ := ihm.2.2 v vh vs vs' u' h4 h2 hu
                exact ⟨u, by simp only [h1, bind, Res.bind, h3]; exact h5, h6⟩
              · cases hu
        obtain ⟨u, h1, h2⟩ := hlet
        rw [hd] at hev
        obtain ⟨w, h3, h4⟩ := ihn.1 _ _ _ _ _ hk (.val ρ ρ' d.fvarId u u' he h2) hev
        exact ⟨w, by simp only [h1, bind, Res.bind]; exact h3, h4⟩
      | jp d d' k k' hd hps hb hk =>
        simp only [evalCode] at hev ⊢
        rw [hd, hps] at hev
        exact ihn.1 _ _ _ _ _ hk (.val ρ ρ' d.fvarId _ _ he (.jp ρ ρ' (jpParams d) _ _ he hb)) hev
      | cases cs cs' hdi hx htag halt =>
        simp only [evalCode] at hev ⊢
        rw [hdi] at hev
        split at hev
        · rename_i t ht
          split at hev
          · rename_i code' hc'
            cases hr : IEnv.find? ρ' cs.discr with
            | none => rw [hr] at ht; cases ht
            | some v' =>
              rw [hr] at ht
              obtain ⟨v, h1, h2⟩ := he.look hx hr
              obtain ⟨i, a, a', q1, q2, rfl, q4⟩ := altForTag_sim t htag hc'
              obtain ⟨w, h3, h4⟩ := ihn.1 _ _ _ _ _ (halt i a a' q1 q2) he hev
              have ht' : (IEnv.find? ρ cs.discr).bind tagOf = some t := by
                rw [h1]; simp only [Option.bind_some] at ht ⊢; rw [← h2.tag]; exact ht
              exact ⟨w, by simp only [ht', q4]; exact h3, h4⟩
          · cases hev
        · cases hev
    · intro f vs vs' w' hf hvs hev
      rcases hf.ok with hf | ⟨hf, hd, hd'⟩
      · obtain ⟨d, d', b, b', e1, e2, e3, e4, e5, e6, e7⟩ := hP.decl f hf
        simp only [callDecl, e1, e2, e3, e4, e5, e6] at hev ⊢
        rw [listRel_length hvs]
        split at hev
        · rename_i hl
          rw [ite_eq_left hl]
          exact ihn.1 _ _ _ _ _ e7 (ESim.nil.params hvs) hev
        · cases hev
      · have hp : (progR dr ss).prim? f = impurePrims false f := by simp [progR, hf]
        have hp' : (progC ds).prim? f = impurePrims false f := by simp [progC, hf]
        obtain ⟨⟨ns, rfl⟩, m, rfl⟩ := primRes_nums hf (callDecl_prim hd' hp hev)
        have e : vs = ns.map IVal.num := by
          clear hev
          induction ns generalizing vs with
          | nil => cases hvs; rfl
          | cons n ns ih =>
            cases hvs with
            | cons h1 h2 => cases h1; rw [ih _ h2]; rfl
        subst e
        refine ⟨.num m, ?_, .num m⟩
        simp only [callDecl, hd, hd', hp, hp'] at hev ⊢
        exact hev
    · intro v v' us us' w' hv hus hev
      cases hus with
      | nil => simp only [applyVal] at hev ⊢; cases hev; exact ⟨v, rfl, hv⟩
      | cons h1 h2 =>
        rename_i u u' us us'
        cases hv with
        | pap f ps ps' hf hl hps =>
          obtain ⟨d1, d2, b1, b2, e1, e2, -, -, -, e3, -⟩ := hP.decl f hf
          have hall := (vsims_of hl hps).append (ListRel.cons h1 h2)
          have hlen := listRel_length hall
          simp only [applyVal, IProg.arity?, e2] at hev
          simp only [applyVal, IProg.arity?, e1]
          rw [← e3, hlen]
          split at hev
          · rename_i hlt
            rw [ite_eq_left hlt]; cases hev
            exact ⟨_, rfl, .pap f _ _ hf hlen hall.get⟩
          · rename_i hlt
            rw [ite_eq_right hlt]
            obtain ⟨r', hr, hev⟩ := bind_ok_inv hev
            obtain ⟨r, h3, h4⟩ := ihn.2.1 f _ _ r' ⟨.inl hf⟩ (hall.take _) hr
            obtain ⟨w, h5, h6⟩ := ihn.2.2 r r' _ _ w' h4 (hall.drop _) hev
            exact ⟨w, by simp only [h3, bind, Res.bind]; exact h5, h6⟩
        | _ => simp [applyVal] at hev

/-- **The result of the counted program is the result of the source.** -/
theorem callDecl_link (hP : PSim ds dr ss) {root : Name} (hroot : root ∈ ds.map (·.name)) {n₀ n₁ k : Nat}
    {w : IVal} (hsrc : callDecl (progC ds) n₀ root [] = .ok (.num k))
    (hret : callDecl (progR dr ss) n₁ root [] = .ok w) :
    callDecl (progR dr ss) n₁ root [] = .ok (.num k) := by
  obtain ⟨u, h1, h2⟩ := (link_aux hP n₁).2.1 root [] [] w ⟨.inl hroot⟩ .nil hret
  obtain rfl := callDecl_det h1 hsrc
  cases h2
  exact hret

end PureVeir.Proof.RcMain.Live.Reu
