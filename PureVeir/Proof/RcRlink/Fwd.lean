module

public import PureVeir.Proof.RcRlink.FwdRel
import all PureVeir.Compiler.RC
import all PureVeir.Compiler.RCReuse
import all Lean.Compiler.LCNF.Basic

/-!
# The counted program returns when the source does

`fwd`: when the evaluator with sizes returns a value of the source with the budget `b`, the counted
program returns a related value, and its budget is at most `b`. `ret_of_source` is the case of a main
function that returns a number: it gives the two premises `hrun` and `hcost` of `knotR_level`.
-/

@[expose] public section

namespace PureVeir.Proof.RcRlink

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain
open PureVeir.Proof.RcMain.Live.Reu

/-! ## Runs from some fuel on -/

/-- From some fuel on, the code returns `w` within the budget `B`. -/
def EvC (Q : IProg) (ρ : IEnv) (c : Code .impure) (w : IVal) (B : Nat) : Prop :=
  ∃ m, ∀ M, m ≤ M → evalCode Q M ρ c = .ok w ∧ costCode Q M ρ c ≤ B

/-- From some fuel on, the value of the `let` is `w` within the budget `B`. -/
def EvL (Q : IProg) (ρ : IEnv) (d : LetDecl .impure) (w : IVal) (B : Nat) : Prop :=
  ∃ m, ∀ M, m ≤ M → evalLet Q M ρ d.value = .ok w ∧ costLet Q M ρ d ≤ B

/-- From some fuel on, the call returns `w` within the budget `B`. -/
def EvD (Q : IProg) (f : Name) (vs : List IVal) (w : IVal) (B : Nat) : Prop :=
  ∃ m, ∀ M, m ≤ M → callDecl Q M f vs = .ok w ∧ costCall Q M f vs ≤ B

/-- From some fuel on, the application returns `w` within the budget `B`. -/
def EvA (Q : IProg) (v : IVal) (vs : List IVal) (w : IVal) (B : Nat) : Prop :=
  ∃ m, ∀ M, m ≤ M → applyVal Q M v vs = .ok w ∧ ∀ x, vs = [x] → costApply1 Q M v x ≤ B

/-- A bound that holds from `m + 1` on. -/
theorem from_succ {p : Nat → Prop} (m : Nat) (h : ∀ M, m ≤ M → p (M + 1)) : ∃ m, ∀ M, m ≤ M → p M :=
  ⟨m + 1, fun M hM => by
    obtain ⟨M, rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
    exact h M (by omega)⟩

variable {ds dr : List (Decl .impure)} {ss : List Sk}

/-- The budget of a call of a reset or reuse function. -/
theorem costCall_sem {s : Sk} (h : semOK dr ss s = true) (vs : List IVal) (n : Nat) :
    costCall (progR dr ss) (n + 4) (skName s) vs ≤ skArity s := by
  have hd := progR_sem h
  simp only [semOK, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, -⟩, -⟩, -⟩ := h
  have hd0 : (progR dr ss).decl? (semName s) = none := by
    show (dr ++ ss.map semDecl).find? (fun d => d.name == semName s) = _
    rw [List.find?_eq_none]
    intro d hd
    rcases List.mem_append.1 hd with hd | hd
    · simpa using (h1 d hd).2
    · obtain ⟨s', hs', rfl⟩ := List.mem_map.1 hd
      simpa [semDecl] using h2 s' hs'
  have hcc : ∀ m us, costCall (progR dr ss) m (semName s) us = 0 := by
    intro m us; cases m <;> simp only [costCall, hd0]
  have hsz : ((semPs s).map (Arg.fvar (pu := .impure))).toArray.size = skArity s := by simp [semPs]
  have hret : ∀ m ρ x, costCode (progR dr ss) m ρ (.return x) = 0 := by
    intro m ρ x; cases m <;> simp only [costCode]
  simp only [costCall, hd]
  show (if (semDecl s).params.size == vs.length then costCode _ (n + 3) _ _ else _) ≤ _
  split
  · simp only [semDecl, costCode_let, costLet, hcc, hret, hsz]
    split <;> split <;> omega
  · exact Nat.zero_le _

/-- **A call of a reset or reuse function that has a meaning returns.** -/
theorem evD_sem {s : Sk} (h : semOK dr ss s = true) {vs : List IVal} (hl : vs.length = skArity s)
    {w : IVal} (hw : semF s vs = some w) : EvD (progR dr ss) (skName s) vs w (skArity s) :=
  ⟨4, fun M hM => by
    obtain ⟨n, rfl⟩ : ∃ n, M = n + 4 := ⟨M - 4, by omega⟩
    exact ⟨by rw [callDecl_sem h hl, hw]; rfl, costCall_sem h vs n⟩⟩

/-- The value of a call. -/
theorem evL_fap {Q : IProg} {ρ : IEnv} {d : LetDecl .impure} {f : Name} {args : Array (Arg .impure)}
    (hd : d.value = .fap f args) {vs : List IVal} (ha : argVals ρ args = .ok vs) {w : IVal} {B : Nat}
    (h : EvD Q f vs w B) : EvL Q ρ d w (args.size + B) := by
  obtain ⟨m, h⟩ := h
  refine from_succ m fun M hM => ?_
  obtain ⟨h1, h2⟩ := h M hM
  rw [hd]
  refine ⟨by simp only [evalLet, ha, bind, Res.bind, h1], ?_⟩
  simp only [costLet, hd, ha]; omega

/-- A `let`. -/
theorem evC_let {Q : IProg} {ρ : IEnv} {d : LetDecl .impure} {k : Code .impure} {u w : IVal} {B B' : Nat}
    (h : EvL Q ρ d u B) (h' : EvC Q ((d.fvarId, u) :: ρ) k w B') : EvC Q ρ (.let d k) w (B + B') := by
  obtain ⟨m, h⟩ := h
  obtain ⟨m', h'⟩ := h'
  refine from_succ (max m m') fun M hM => ?_
  obtain ⟨h1, h2⟩ := h M (by omega)
  obtain ⟨h3, h4⟩ := h' M (by omega)
  refine ⟨by simp only [evalCode, h1, bind, Res.bind, h3], ?_⟩
  rw [costCode_let, h1]; simp only; omega

theorem mapM_len {ρ : IEnv} : ∀ {as : List (Arg .impure)} {vs : List IVal},
    as.mapM (argVal ρ) = .ok vs → vs.length = as.length
  | [], vs, h => by simp only [List.mapM_nil] at h; cases h; rfl
  | a :: as, vs, h => by
    rw [List.mapM_cons] at h
    obtain ⟨u, -, h⟩ := bind_ok_inv h
    obtain ⟨us, hus, h⟩ := bind_ok_inv h
    cases h
    simp [mapM_len hus]

/-- What the induction says of code, calls and applications at the fuel `n`. -/
structure Fwd (ds dr : List (Decl .impure)) (ss : List Sk) (n : Nat) : Prop where
  code : ∀ {J : Crd} Γ T cr ρ ρ' c c' w b, CF ds dr ss J Γ T cr c c' → ES ds dr ss J ρ ρ' → GOK Γ T ρ' →
    evalCodeS (progC ds) n ρ c = .ok (w, b) →
      ∃ w', VS ds dr ss w w' ∧ EvC (progR dr ss) ρ' c' w' (b + 2 * cr)
  call : ∀ f vs vs' w b, NameOK ds dr ss f → VSl ds dr ss vs vs' →
    callDeclS (progC ds) n f vs = .ok (w, b) → ∃ w', VS ds dr ss w w' ∧ EvD (progR dr ss) f vs' w' b
  app : ∀ v v' us us' w b, VS ds dr ss v v' → VSl ds dr ss us us' →
    applyValS (progC ds) n v us = .ok (w, b) → ∃ w', VS ds dr ss w w' ∧ EvA (progR dr ss) v' us' w' b

/-- The value of a `let`. -/
theorem fwd_let (hP : FSim ds dr ss) {n : Nat} (ih : ∀ m, m < n → Fwd ds dr ss m) {Γ : Szs}
    {T : List FVarId} {J : Crd} {ρ ρ' : IEnv} {l : LetValue .impure} {d' : LetDecl .impure}
    (hl : LF ds dr ss Γ T l d'.value) (hJ : ∀ x ∈ RC.letVars l, J x = 0) (he : ES ds dr ss J ρ ρ') (hG : GOK Γ T ρ') {u : IVal} {b : Nat}
    (hu : evalLetS (progC ds) n ρ l = .ok (u, b)) :
    ∃ u', VS ds dr ss u u' ∧ EvL (progR dr ss) ρ' d' u' b := by
  cases n with
  | zero => simp [evalLetS] at hu
  | succ n =>
  have ihm := ih n (Nat.lt_succ_self n)
  generalize hdv : d'.value = dv' at hl
  cases hl with
  | oproj i x hx =>
    simp only [evalLetS] at hu
    split at hu
    · rename_i ci objs sc hr
      split at hu
      · rename_i v hv
        cases hu
        obtain ⟨u', h1, h2⟩ := he.look hx (hJ _ (List.mem_singleton.2 rfl)) hr
        cases h2 with
        | ctor _ ci' _ os' hci hsz hlen hos =>
          have hi : i < os'.length := by rw [← hlen]; exact (List.getElem?_eq_some_iff.1 hv).1
          refine ⟨os'[i], hos i _ _ hv (List.getElem?_eq_getElem hi), from_succ 0 fun M _ => ?_⟩
          rw [hdv]
          exact ⟨by simp only [evalLet, h1, List.getElem?_eq_getElem hi]; rfl,
            by simp only [costLet, hdv]; exact Nat.le_refl _⟩
      · cases hu
    · cases hu
  | erased =>
    simp only [evalLetS] at hu; cases hu
    refine ⟨.erased, .erased, from_succ 0 fun M _ => ?_⟩
    rw [hdv]
    exact ⟨by simp only [evalLet], by simp only [costLet, hdv]; exact Nat.le_refl _⟩
  | lit l =>
    simp only [evalLetS] at hu; cases hu
    refine ⟨litVal l, by cases l <;> first | exact .num _ | exact .str _, from_succ 0 fun M _ => ?_⟩
    rw [hdv]
    refine ⟨by simp only [evalLet], ?_⟩
    simp only [costLet, hdv]; split <;> omega
  | ctor ci args ha =>
    simp only [evalLetS] at hu
    obtain ⟨vs, hvs, hu⟩ := bind_ok_inv hu
    split at hu
    · rename_i hl
      cases hu
      obtain ⟨vs', h1, h2⟩ := he.args ha (fun x hx => hJ x (mem_argsVars hx)) hvs
      have hl' : (vs'.length == ci.size) = true := by rw [← listRel_length h2]; exact hl
      refine ⟨.ctor ci vs' [], .ctor ci ci vs vs' rfl rfl (listRel_length h2) h2.get,
        from_succ 0 fun M _ => ?_⟩
      rw [hdv]
      exact ⟨by simp only [evalLet, argVals, h1, bind, Res.bind, hl', ite_true],
        by simp only [costLet, hdv]; omega⟩
    · cases hu
  | reuse ci args args' w ha hargs hw hsem =>
    simp only [evalLetS] at hu
    obtain ⟨vs, hvs, hu⟩ := bind_ok_inv hu
    split at hu
    · rename_i hl
      cases hu
      obtain ⟨vs', h1, h2⟩ := he.args ha (fun x hx => hJ x (mem_argsVars hx)) hvs
      obtain ⟨tv, htv⟩ := hG.tok w hw
      have hl' : vs'.length = ci.size := by rw [← listRel_length h2]; exact beq_iff_eq.1 hl
      have hav : argVals ρ' args' = .ok (tv :: vs') := by
        simp only [argVals, hargs, List.mapM_cons, argVal, htv, h1]; rfl
      have hsz : args'.size = args.size + 1 := by
        rw [← Array.length_toList, hargs, List.length_cons, Array.length_toList]
      have hlen : vs'.length = args.size := by rw [mapM_len h1, Array.length_toList]
      have hev := evL_fap hdv hav (evD_sem hsem (w := .ctor (RCB.reuseCI ci.cidx ci.size) vs' [])
        (by simp [skArity, hl']) rfl)
      refine ⟨_, .ctor ci (RCB.reuseCI ci.cidx ci.size) vs vs' rfl rfl (listRel_length h2) h2.get, ?_⟩
      have e : args'.size + skArity (.reuse ci.cidx ci.size) = 2 * (args.size + 1) := by
        simp only [skArity]; omega
      rw [← e]; exact hev
    · cases hu
  | reuseD ci args args' x ha hargs hx hsem =>
    simp only [evalLetS] at hu
    obtain ⟨vs, hvs, hu⟩ := bind_ok_inv hu
    split at hu
    · rename_i hl
      cases hu
      obtain ⟨vs', h1, h2⟩ := he.args ha (fun x hx => hJ x (mem_argsVars hx)) hvs
      obtain ⟨v1, hx1, hx2⟩ := hG.obj _ hx
      have hx2 : skArg 0 0 v1 = true := hx2
      have hl' : vs'.length = ci.size := by rw [← listRel_length h2]; exact beq_iff_eq.1 hl
      have hav : argVals ρ' args' = .ok (v1 :: vs') := by
        simp only [argVals, hargs, List.mapM_cons, argVal, hx1, h1]; rfl
      have hsz : args'.size = args.size + 1 := by
        rw [← Array.length_toList, hargs, List.length_cons, Array.length_toList]
      have hlen : vs'.length = args.size := by rw [mapM_len h1, Array.length_toList]
      have hev := evL_fap hdv hav (evD_sem hsem (w := .ctor (RCB.reuseCI ci.cidx ci.size) vs' [])
        (by simp [skArity, hl']) (by simp only [semF]; exact ite_eq_left hx2))
      refine ⟨_, .ctor ci (RCB.reuseCI ci.cidx ci.size) vs vs' rfl rfl (listRel_length h2) h2.get, ?_⟩
      have e : args'.size + skArity (.reuseD ci.cidx ci.size) = 2 * (args.size + 1) := by
        simp only [skArity]; omega
      rw [← e]; exact hev
    · cases hu
  | fap f args ha hf =>
    simp only [evalLetS] at hu
    obtain ⟨vs, hvs, hu⟩ := bind_ok_inv hu
    obtain ⟨⟨r, b'⟩, hr, hu⟩ := bind_ok_inv hu
    cases hu
    obtain ⟨vs', h1, h2⟩ := he.args ha (fun x hx => hJ x (mem_argsVars hx)) hvs
    obtain ⟨u', h3, h4⟩ := ihm.call f vs vs' _ _ hf h2 hr
    exact ⟨u', h3, evL_fap hdv h1 h4⟩
  | pap f args ha hf =>
    simp only [evalLetS] at hu
    obtain ⟨vs, hvs, hu⟩ := bind_ok_inv hu
    obtain ⟨vs', h1, h2⟩ := he.args ha (fun x hx => hJ x (mem_argsVars hx)) hvs
    obtain ⟨d1, d2, b1, b2, e1, e2, -, -, -, e3, -⟩ := hP.decl f hf
    simp only [IProg.arity?, e1] at hu
    split at hu
    · rename_i hl
      cases hu
      have hl' : vs'.length < d2.params.size := by rw [← listRel_length h2, e3]; exact hl
      refine ⟨.pap f vs', .pap f vs vs' hf (listRel_length h2) h2.get, from_succ 0 fun M _ => ?_⟩
      rw [hdv]
      exact ⟨by simp only [evalLet, argVals, h1, bind, Res.bind, IProg.arity?, e2, hl', ite_true],
        by simp only [costLet, hdv]; exact Nat.le_refl _⟩
    · cases hu
  | app h args hh ha =>
    have hJ0 := hJ h List.mem_cons_self
    have hJ : ∀ x ∈ RC.argsVars args, J x = 0 := fun x hx => hJ x (List.mem_cons_of_mem _ hx)
    simp only [evalLetS] at hu
    obtain ⟨vs, hvs, hu⟩ := bind_ok_inv hu
    obtain ⟨vs', h1, h2⟩ := he.args ha (fun x hx => hJ x (mem_argsVars hx)) hvs
    split at hu
    · rename_i vh hr
      obtain ⟨⟨r, b'⟩, hr', hu⟩ := bind_ok_inv hu
      cases hu
      obtain ⟨v', h3, h4⟩ := he.look hh hJ0 hr
      obtain ⟨u', h5, m, h6⟩ := ihm.app vh v' vs vs' _ _ h4 h2 hr'
      refine ⟨u', h5, from_succ m fun M hM => ?_⟩
      obtain ⟨h7, h8⟩ := h6 M hM
      rw [hdv]
      have h1' : argVals ρ' args = .ok vs' := h1
      refine ⟨by simp only [evalLet, h1', bind, Res.bind, h3, h7], ?_⟩
      simp only [costLet, hdv, h1', h3]
      split
      · rename_i x v e1 e2
        cases e1; cases e2
        have := h8 x rfl
        omega
      · exact Nat.zero_le _
    · cases hu

/-- Code. -/
theorem fwd_code (hP : FSim ds dr ss) {n : Nat} (ih : ∀ m, m < n + 1 → Fwd ds dr ss m) {Γ : Szs}
    {T : List FVarId} {J : Crd} {cr : Nat} {c c' : Code .impure} (hc : CF ds dr ss J Γ T cr c c') :
    ∀ {ρ ρ' : IEnv} {w : IVal} {b : Nat}, ES ds dr ss J ρ ρ' → GOK Γ T ρ' →
      evalCodeS (progC ds) (n + 1) ρ c = .ok (w, b) →
        ∃ w', VS ds dr ss w w' ∧ EvC (progR dr ss) ρ' c' w' (b + 2 * cr) := by
  have ihn := ih n (Nat.lt_succ_self n)
  induction hc with
  | ret Γ T cr x hx hJ =>
    intro ρ ρ' w b he hG hev
    simp only [evalCodeS] at hev
    split at hev
    · rename_i v hv
      cases hev
      obtain ⟨v', h1, h2⟩ := he.look hx hJ hv
      refine ⟨v', h2, from_succ 0 fun M _ => ?_⟩
      exact ⟨by simp only [evalCode, h1]; rfl, by rw [costCode_return]; exact Nat.zero_le _⟩
    · cases hev
  | jmp Γ T cr j args hj ha hJ hcr =>
    intro ρ ρ' w b he hG hev
    simp only [evalCodeS] at hev
    obtain ⟨vs, hvs, hev⟩ := bind_ok_inv hev
    obtain ⟨vs', h1, h2⟩ := he.args ha (fun x hx => hJ x (mem_argsVars hx)) hvs
    have h1' : argVals ρ' args = .ok vs' := h1
    split at hev
    · rename_i ρ₁ ps b₁ hr
      obtain ⟨J₁, ρ₁', b₁', Γ₁, T₁, m₁, h3, h5, hG₁, hn, h6, hm⟩ := he.lookJ hj hr
      split at hev
      · rename_i hl
        obtain ⟨⟨r, b'⟩, hr', hev⟩ := bind_ok_inv hev
        cases hev
        obtain ⟨w', h7, m, h8⟩ := ihn.code _ _ _ _ _ _ _ _ _ h6 (h5.params (beq_iff_eq.1 hl) h2) (hG₁.params hn) hr'
        refine ⟨w', h7, from_succ m fun M hM => ?_⟩
        obtain ⟨h9, h10⟩ := h8 M hM
        have hl' : (ps.length == vs'.length) = true := by rw [← listRel_length h2]; exact hl
        refine ⟨by simp only [evalCode, h1', bind, Res.bind, h3, hl', ite_true, h9], ?_⟩
        simp only [costCode, h1', h3, hl', ite_true]; omega
      · cases hev
    · cases hev
  | inc Γ T cr c x N cc pp k' h hk ihk =>
    intro ρ ρ' w b he hG hev
    obtain ⟨w', h1, m, h2⟩ := ihk he hG hev
    refine ⟨w', h1, from_succ m fun M hM => ?_⟩
    simp only [evalCode, costCode]; exact h2 M hM
  | dec Γ T cr c x N cc pp o k' h hk ihk =>
    intro ρ ρ' w b he hG hev
    obtain ⟨w', h1, m, h2⟩ := ihk he hG hev
    refine ⟨w', h1, from_succ m fun M hM => ?_⟩
    simp only [evalCode, costCode]; exact h2 M hM
  | tok Γ Γ' T cr c d' k' x N Mk args hd hv hargs hsem hx hxM hΓ hk ihk =>
    intro ρ ρ' w b he hG hev
    obtain ⟨v1, hx1, hx2⟩ := hG.reset hx hxM
    have hav : argVals ρ' args = .ok [v1] := by
      simp only [argVals, hargs, List.mapM_cons, List.mapM_nil, argVal, hx1]; rfl
    have hsz : args.size = 1 := by rw [← Array.length_toList, hargs]; rfl
    have hL := evL_fap hv hav (evD_sem hsem (w := .erased) rfl (by simp only [semF]; exact ite_eq_left hx2))
    obtain ⟨w', h1, h2⟩ := ihk (.tok ρ ρ' d'.fvarId .erased he hd) ((hG.cons hΓ).tokCons) hev
    refine ⟨w', h1, ?_⟩
    have e : b + 2 * (cr + 1) = args.size + skArity (.reset N Mk) + (b + 2 * cr) := by
      simp only [skArity]; omega
    rw [e]; exact evC_let hL h2
  | «let» Γ Γ' T cr d d' k k' hd hl hJ hΓ hk ihk =>
    intro ρ ρ' w b he hG hev
    simp only [evalCodeS] at hev
    obtain ⟨⟨u, b1⟩, hu, hev⟩ := bind_ok_inv hev
    obtain ⟨⟨r, b2⟩, hr, hev⟩ := bind_ok_inv hev
    cases hev
    obtain ⟨u', h1, h2⟩ := fwd_let hP (fun m hm => ih m (by omega)) hl hJ he hG hu
    obtain ⟨w', h3, h4⟩ := ihn.code _ _ _ _ _ _ _ _ _ hk (.val ρ ρ' d.fvarId u u' he h1)
      (hG.letK he hl hJ hu hΓ) hr
    refine ⟨w', h3, ?_⟩
    rw [Nat.add_assoc]
    exact evC_let h2 (by rw [hd]; exact h4)
  | jp Γ Γb Γk T cr mb d d' k k' hd hps hΓb hΓk hb hk ihb ihk =>
    intro ρ ρ' w b he hG hev
    simp only [evalCodeS] at hev
    have hGb : GOK Γb T ρ' := ⟨fun q hq => hG.obj q (hΓb q hq).1, hG.tok⟩
    obtain ⟨w', h1, m, h2⟩ := ihn.code _ _ _ _ _ _ _ _ _ hk
      (.jp ρ ρ' d.fvarId (jpParams d) _ _ Γb T mb he hGb (fun q hq => (hΓb q hq).2) hb)
      (hG.cons hΓk) hev
    refine ⟨w', h1, from_succ m fun M hM => ?_⟩
    simp only [evalCode, costCode, hd, hps]; exact h2 M hM
  | cases Γ T cr cs cs' Γs crs hdi hx hJ htag hΓ halt ihalt =>
    intro ρ ρ' w b he hG hev
    simp only [evalCodeS] at hev
    split at hev
    · rename_i v hv
      split at hev
      · rename_i a ha
        obtain ⟨⟨r, b'⟩, hr, hev⟩ := bind_ok_inv hev
        cases hev
        obtain ⟨v', h1, h2⟩ := he.look hx hJ hv
        obtain ⟨t, ht, hal⟩ := Option.bind_eq_some_iff.1 ha
        obtain ⟨i, a', q1, q2, q3⟩ := altOf_sim htag hal
        obtain ⟨g1, g2⟩ := hΓ i a q1
        have hGi : GOK (Γs i) T ρ' := by
          refine ⟨fun q hq => ?_, hG.tok⟩
          rcases g1 q hq with hq | ⟨hne, rfl⟩
          · exact hG.obj q hq
          · exact ⟨v', h1, .alt h2 ht hal hne⟩
        obtain ⟨w', h3, m, h4⟩ := ihn.code _ _ _ _ _ _ _ _ _ (halt i a a' q1 q2) he hGi hr
        refine ⟨w', h3, from_succ m fun M hM => ?_⟩
        obtain ⟨h5, h6⟩ := h4 M hM
        have ht' : (IEnv.find? ρ' cs'.discr).bind tagOf = some t := by
          rw [hdi, h1]; simp only [Option.bind_some]; rw [h2.tag]; exact ht
        refine ⟨by simp only [evalCode, ht', altOf_code, q3, Option.map_some, h5], ?_⟩
        simp only [costCode, ht', altOf_code, q3, Option.map_some]; omega
      · cases hev
    · cases hev

/-- **The counted program follows the source**: at every fuel of the source. -/
theorem fwd (hP : FSim ds dr ss) : ∀ n, Fwd ds dr ss n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  cases n with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro _ _ _ _ _ _ _ _ _ _ _ _ _ h; simp [evalCodeS] at h
    · intro _ _ _ _ _ _ _ h; simp [callDeclS] at h
    · intro _ _ _ _ _ _ _ _ h; simp [applyValS] at h
  | succ n =>
    have ihn := ih n (Nat.lt_succ_self n)
    refine ⟨fun Γ T cr ρ ρ' c c' w b hc he hG hev => fwd_code hP ih hc he hG hev, ?_, ?_⟩
    · intro f vs vs' w b hf hvs hev
      rcases hf.ok with hf | ⟨hf, hd, hd'⟩
      · obtain ⟨d, d', b₁, b₁', e1, e2, e3, e4, e5, e6, e7⟩ := hP.decl f hf
        simp only [callDeclS, e1, e3] at hev
        split at hev
        · rename_i hl
          obtain ⟨w', h1, m, h2⟩ := ihn.code _ _ _ _ _ _ _ _ _ e7 (ES.call hl hvs)
            (GOK.params (Γ := []) (T := []) (ρ' := [])
              ⟨fun q hq => (by cases hq), fun q hq => (by cases hq)⟩ fun q hq => (by cases hq)) hev
          refine ⟨w', h1, from_succ m fun M hM => ?_⟩
          obtain ⟨h3, h4⟩ := h2 M hM
          have hl' : (d'.params.size == vs'.length) = true := by rw [e6, ← listRel_length hvs]; exact hl
          exact ⟨by simp only [callDecl, e2, e4, hl', ite_true, e5, h3],
            by simp only [costCall, e2, e4, hl', ite_true, e5]; omega⟩
        · cases hev
      · have hp : (progR dr ss).prim? f = impurePrims false f := by simp [progR, hf]
        have hp' : (progC ds).prim? f = impurePrims false f := by simp [progC, hf]
        have hev' := callDeclS_sound hev
        obtain ⟨⟨ns, rfl⟩, m, rfl⟩ := primRes_nums hf (callDecl_prim hd hp' hev')
        have e : vs' = ns.map IVal.num := by
          clear hev hev'
          induction ns generalizing vs' with
          | nil => cases hvs; rfl
          | cons n ns ih =>
            cases hvs with
            | cons h1 h2 => cases h1; rw [ih _ h2]; rfl
        subst e
        refine ⟨.num m, .num m, from_succ 0 fun M _ => ?_⟩
        refine ⟨?_, by simp only [costCall, hd']; exact Nat.zero_le _⟩
        simp only [callDecl, hd, hd', hp, hp'] at hev' ⊢
        exact hev'
    · intro v v' us us' w b hv hus hev
      cases hus with
      | nil =>
        simp only [applyValS] at hev; cases hev
        refine ⟨v', hv, from_succ 0 fun M _ => ?_⟩
        exact ⟨by simp only [applyVal], fun x h => (by cases h)⟩
      | cons h1 h2 =>
        rename_i u u' us us'
        cases hv with
        | pap f ps ps' hf hl hps =>
          obtain ⟨d1, d2, b1, b2, e1, e2, -, -, -, e3, -⟩ := hP.decl f hf
          have hall := (vsl_of hl hps).append (ListRel.cons h1 h2)
          have hlen := listRel_length hall
          simp only [applyValS, IProg.arity?, e1] at hev
          split at hev
          · rename_i hlt
            cases hev
            rw [hlen, ← e3] at hlt
            refine ⟨_, .pap f _ _ hf hlen hall.get, from_succ 0 fun M _ => ?_⟩
            refine ⟨by simp only [applyVal, IProg.arity?, e2, hlt, ite_true], fun x hx => ?_⟩
            cases hx
            have hlt' : ps'.length + 1 < d2.params.size := by simpa using hlt
            simp only [costApply1, IProg.arity?, e2, hlt', ite_true]; omega
          · rename_i hlt
            rw [hlen, ← e3] at hlt
            obtain ⟨⟨r, br⟩, hr, hev⟩ := bind_ok_inv hev
            obtain ⟨⟨r', br'⟩, hr', hev⟩ := bind_ok_inv hev
            cases hev
            obtain ⟨z, h3, m, h4⟩ := ihn.call f _ _ _ _ ⟨.inl hf⟩ (hall.take _) hr
            obtain ⟨z', h5, m', h6⟩ := ihn.app r z _ _ _ _ h3 (hall.drop _) hr'
            rw [← e3] at h4 h6
            refine ⟨z', h5, from_succ (max m m') fun M hM => ?_⟩
            obtain ⟨h7, h8⟩ := h4 M (by omega)
            obtain ⟨h9, -⟩ := h6 M (by omega)
            refine ⟨by simp only [applyVal, IProg.arity?, e2, hlt, ite_false, bind, Res.bind, h7, h9],
              fun x hx => ?_⟩
            cases hx
            have hlt' : ¬ ps'.length + 1 < d2.params.size := by simpa using hlt
            simp only [costApply1, IProg.arity?, e2, hlt', ite_false]; omega
        | _ => simp [applyValS] at hev

/-- **The premises of the reuse theorem from the source**: when the evaluator with sizes gives the number
    `k` for the main function of the source, within the budget `b`, the counted program returns `k`, and
    its budget is at most `b`. -/
theorem ret_of_source (hP : FSim ds dr ss) {root : Name} (hroot : root ∈ ds.map (·.name)) {n k b : Nat}
    (h : callDeclS (progC ds) n root [] = .ok (.num k, b)) :
    (∃ m, callDecl (progR dr ss) m root [] = .ok (.num k)) ∧ costF (progR dr ss) root [] ≤ b := by
  obtain ⟨w', h1, m, h2⟩ := (fwd hP n).call root [] [] _ _ ⟨.inl hroot⟩ .nil h
  cases h1
  obtain ⟨h3, h4⟩ := h2 m (Nat.le_refl m)
  exact ⟨⟨m, h3⟩, by rw [← costCall_eq_costF _ (n := m) (by rw [h3]; simp)]; exact h4⟩

end PureVeir.Proof.RcRlink
