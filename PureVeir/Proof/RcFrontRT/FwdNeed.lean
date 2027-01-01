module

public import PureVeir.Proof.RcFrontRT.Prog
public import PureVeir.Proof.RcRlink.FwdB
import all PureVeir.Compiler.RC
import all PureVeir.Compiler.RCReuse
import all Lean.Compiler.LCNF.Basic

/-!
# The bytes of the counted program with reset and reuse are at most those of the source

`fwdN`: the text of `RcRlink/Fwd.lean` with bytes for references. When the evaluator with sizes returns a value of the
source, the counted program returns a related value, and its bytes, where a reuse costs a new object (`xR ss`), are at most
the bytes `RcRet.needCode` of the source at the same fuel. A reuse stands for a constructor of the source of the same size.
Applications of closures count `2 ^ 64` on both sides; their values are those of `fwd`.

`need_of_source`: the case of a main function that returns a number.
-/

@[expose] public section

namespace PureVeir.Proof.RcRlink

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain
open PureVeir.Proof.RcMain.Live.Reu PureVeir.Proof.RcRet.Tok
open PureVeir.Proof.RcRet (cell ctorB primB primNB)

variable {ds dr : List (Decl .impure)} {ss : List Sk}

/-! ## The names -/

/-- What the check says of the functions of `ss`. -/
def SkGood (dr : List (Decl .impure)) (ss : List Sk) : Prop :=
  ∀ s ∈ ss, semOK dr ss s = true ∧ ∀ t n, s = .reuse t n ∨ s = .reuseD t n → 0 < n

theorem semOK_mem {s : Sk} (h : semOK dr ss s = true) : s ∈ ss := by
  simp only [semOK, Bool.and_eq_true, decide_eq_true_eq] at h
  exact List.mem_of_find?_eq_some h.1.1.2

theorem semOK_none {s : Sk} (h : semOK dr ss s = true) : (progR dr ss).decl? (semName s) = none := by
  simp only [semOK, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, -⟩, -⟩, -⟩ := h
  show (dr ++ ss.map semDecl).find? (fun d => d.name == semName s) = _
  rw [List.find?_eq_none]
  intro d hd
  rcases List.mem_append.1 hd with hd | hd
  · simpa using (h1 d hd).2
  · obtain ⟨s', hs', rfl⟩ := List.mem_map.1 hd
    simpa [semDecl] using h2 s' hs'

/-- A name that a call of the source uses is no name of `ss`. -/
theorem nameOK_ne (hP : FSim ds dr ss) (hS : SkGood dr ss) {f : Name} (hf : NameOK ds dr ss f) :
    ∀ s ∈ ss, skName s ≠ f := by
  rintro s hs rfl
  have hd := progR_sem (hS s hs).1
  rcases hf.ok with hf | ⟨-, -, hf⟩
  · obtain ⟨d, d', b, b', -, e2, -, e4, -, -, e7⟩ := hP.decl _ hf
    rw [hd] at e2; cases e2
    simp only [semDecl] at e4
    cases e4
    have hn := semOK_none (hS s hs).1
    have key : ∀ l, LF ds dr ss [] [] l (.fap (semName s) ((semPs s).map Arg.fvar).toArray) → False := by
      intro l hl
      generalize hv : (LetValue.fap (semName s) ((semPs s).map Arg.fvar).toArray : LetValue .impure) = v at hl
      cases hl with
      | reuse _ _ _ w _ _ hw => cases hw
      | reuseD _ _ _ w _ _ hw => cases hw
      | fap f args _ hf =>
        cases hv
        rcases hf.ok with hf | ⟨hf, -, -⟩
        · obtain ⟨_, _, _, _, -, e, -⟩ := hP.decl _ hf
          rw [hn] at e; cases e
        · have h := (hS s hs).1
          simp only [semOK, Bool.and_eq_true, decide_eq_true_eq] at h
          exact h.2 hf
      | _ => cases hv
    cases e7 with
    | «let» _ _ _ _ _ _ _ _ _ hl => exact key _ hl
  · rw [hd] at hf; cases hf

/-- The bytes of a builtin that the runtime does not have. -/
theorem primB_none {f : Name} (hf : f ∉ natPrimsC) (vs : List IVal) : primB f vs = 0 := by
  have hn : natCall? f = none := by
    cases h : natCall? f with
    | none => rfl
    | some e =>
      obtain ⟨he, rfl⟩ := natCall?_spec h
      exact absurd (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem he))) hf
  have hi : f ∉ natPrimsI := fun h => hf (List.mem_append_left _ (List.mem_append_left _ h))
  simp only [natPrimsI, List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
  simp only [primB, hn]
  split
  · unfold primNB; split <;> first | rfl | simp_all
  · rfl

/-! ## Runs from some fuel on -/

/-- From some fuel on, the code returns `w` within the bytes `B`. -/
def EnC (dr : List (Decl .impure)) (ss : List Sk) (ρ : IEnv) (c : Code .impure) (w : IVal) (B : Nat) : Prop :=
  letI := xR ss
  ∃ m, ∀ M, m ≤ M → evalCode (progR dr ss) M ρ c = .ok w ∧ needCode (progR dr ss) M ρ c ≤ B

/-- From some fuel on, the value of the `let` is `w` within the bytes `B`. -/
def EnL (dr : List (Decl .impure)) (ss : List Sk) (ρ : IEnv) (d : LetDecl .impure) (w : IVal) (B : Nat) : Prop :=
  letI := xR ss
  ∃ m, ∀ M, m ≤ M → evalLet (progR dr ss) M ρ d.value = .ok w ∧ needLet (progR dr ss) M ρ d ≤ B

/-- From some fuel on, the call returns `w` within the bytes `B`. -/
def EnD (dr : List (Decl .impure)) (ss : List Sk) (f : Name) (vs : List IVal) (w : IVal) (B : Nat) : Prop :=
  letI := xR ss
  ∃ m, ∀ M, m ≤ M → callDecl (progR dr ss) M f vs = .ok w ∧ needCall (progR dr ss) M f vs ≤ B

/-- The bytes of a call of a reset or reuse function are its extra bytes. -/
theorem needCall_sem {s : Sk} (h : semOK dr ss s = true) (vs : List IVal) (n : Nat) :
    letI := xR ss
    needCall (progR dr ss) (n + 4) (skName s) vs = (xR ss).x (skName s) vs := by
  letI := xR ss
  have hd := progR_sem h
  have hd0 := semOK_none h
  have h0 := h
  simp only [semOK, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨-, h2⟩, -⟩, -⟩, h4⟩ := h
  have hcc : ∀ m us, needCall (progR dr ss) m (semName s) us = 0 := by
    intro m us
    cases m with
    | zero => rfl
    | succ m =>
      simp only [needCall, hd0]
      rw [show XtraB.x (semName s) us = 0 from xR_none h2 us, primB_none h4]
  simp only [needCall, hd]
  show (xR ss).x _ _ + (if (semDecl s).params.size == vs.length then needCode _ (n + 3) _ _ else _) = _
  split
  · simp only [semDecl, needCode, needLet, hcc]
    split <;> split <;> rfl
  · rfl

/-- **A call of a reset or reuse function that has a meaning returns**, within its extra bytes. -/
theorem enD_sem {s : Sk} (h : semOK dr ss s = true) {vs : List IVal} (hl : vs.length = skArity s)
    {w : IVal} (hw : semF s vs = some w) {B : Nat} (hB : (xR ss).x (skName s) vs ≤ B) :
    EnD dr ss (skName s) vs w B :=
  ⟨4, fun M hM => by
    obtain ⟨n, rfl⟩ : ∃ n, M = n + 4 := ⟨M - 4, by omega⟩
    exact ⟨by rw [callDecl_sem h hl, hw]; rfl, by rw [needCall_sem h vs n]; exact hB⟩⟩

theorem xR_sk {s : Sk} (h : semOK dr ss s = true) (vs : List IVal) : (xR ss).x (skName s) vs = match s with
    | .reuse _ n => cell (ctorBytes n 0 0)
    | .reuseD _ n => cell (ctorBytes n 0 0)
    | .reset _ _ => 0 := by
  simp only [semOK, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [xR_eq, h.1.1.2]
  cases s <;> rfl

/-- A new object of `n` fields costs at most what the constructor of the source costs. -/
theorem ctorB_ge {ci : CtorInfo} (h : 0 < ci.size) : cell (ctorBytes ci.size 0 0) ≤ ctorB ci := by
  unfold ctorB cell ctorBytes
  rw [ite_eq_right (by omega)]
  omega

/-- The value of a call. -/
theorem enL_fap {ρ : IEnv} {d : LetDecl .impure} {f : Name} {args : Array (Arg .impure)}
    (hd : d.value = .fap f args) {vs : List IVal} (ha : argVals ρ args = .ok vs) {w : IVal} {B : Nat}
    (h : EnD dr ss f vs w B) : EnL dr ss ρ d w B := by
  obtain ⟨m, h⟩ := h
  refine from_succ m fun M hM => ?_
  obtain ⟨h1, h2⟩ := h M hM
  rw [hd]
  refine ⟨by simp only [evalLet, ha, bind, Res.bind, h1], ?_⟩
  simp only [needLet, hd, ha]; exact h2

/-- A `let`. -/
theorem enC_let {ρ : IEnv} {d : LetDecl .impure} {k : Code .impure} {u w : IVal} {B B' : Nat}
    (h : EnL dr ss ρ d u B) (h' : EnC dr ss ((d.fvarId, u) :: ρ) k w B') : EnC dr ss ρ (.let d k) w (B + B') := by
  obtain ⟨m, h⟩ := h
  obtain ⟨m', h'⟩ := h'
  refine from_succ (max m m') fun M hM => ?_
  obtain ⟨h1, h2⟩ := h M (by omega)
  obtain ⟨h3, h4⟩ := h' M (by omega)
  refine ⟨by simp only [evalCode, h1, bind, Res.bind, h3], ?_⟩
  simp only [needCode, h1]; omega

/-- What the induction says of code and calls at the fuel `n`. -/
structure FwdN (ds dr : List (Decl .impure)) (ss : List Sk) (n : Nat) : Prop where
  code : ∀ {J : Crd} Γ T cr ρ ρ' c c' w b, CF ds dr ss J Γ T cr c c' → ES ds dr ss J ρ ρ' → GOK Γ T ρ' →
    evalCodeS (progC ds) n ρ c = .ok (w, b) →
      ∃ w', VS ds dr ss w w' ∧ EnC dr ss ρ' c' w' (RcRet.needCode (progC ds) n ρ c)
  call : ∀ f vs vs' w b, NameOK ds dr ss f → VSl ds dr ss vs vs' →
    callDeclS (progC ds) n f vs = .ok (w, b) →
      ∃ w', VS ds dr ss w w' ∧ EnD dr ss f vs' w' (RcRet.needCall (progC ds) n f vs)

/-- The value of a `let`. -/
theorem fwdN_let (hP : FSim ds dr ss) (hS : SkGood dr ss) {n : Nat} (ih : ∀ m, m < n → FwdN ds dr ss m) {Γ : Szs}
    {T : List FVarId} {J : Crd} {ρ ρ' : IEnv} {d d' : LetDecl .impure}
    (hl : LF ds dr ss Γ T d.value d'.value) (hJ : ∀ x ∈ RC.letVars d.value, J x = 0) (he : ES ds dr ss J ρ ρ') (hG : GOK Γ T ρ') {u : IVal} {b : Nat}
    (hu : evalLetS (progC ds) n ρ d.value = .ok (u, b)) :
    ∃ u', VS ds dr ss u u' ∧ EnL dr ss ρ' d' u' (RcRet.needLet (progC ds) n ρ d) := by
  cases n with
  | zero => simp [evalLetS] at hu
  | succ n =>
  have ihm := ih n (Nat.lt_succ_self n)
  have hu0 := hu
  have hJ0 := hJ
  generalize hdv : d'.value = dv' at hl
  generalize hdv0 : d.value = dv at hl hu hJ
  cases hl with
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
      refine ⟨_, .ctor ci (RCB.reuseCI ci.cidx ci.size) vs vs' rfl rfl (listRel_length h2) h2.get, ?_⟩
      refine enL_fap hdv hav (enD_sem hsem (w := .ctor (RCB.reuseCI ci.cidx ci.size) vs' [])
        (by simp [skArity, hl']) rfl ?_)
      rw [xR_sk hsem]
      simp only [RcRet.needLet, hdv0]
      exact ctorB_ge ((hS _ (semOK_mem hsem)).2 _ _ (.inl rfl))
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
      refine ⟨_, .ctor ci (RCB.reuseCI ci.cidx ci.size) vs vs' rfl rfl (listRel_length h2) h2.get, ?_⟩
      refine enL_fap hdv hav (enD_sem hsem (w := .ctor (RCB.reuseCI ci.cidx ci.size) vs' [])
        (by simp [skArity, hl']) (by simp only [semF]; exact ite_eq_left hx2) ?_)
      rw [xR_sk hsem]
      simp only [RcRet.needLet, hdv0]
      exact ctorB_ge ((hS _ (semOK_mem hsem)).2 _ _ (.inr rfl))
    · cases hu
  | fap f args ha hf =>
    simp only [evalLetS] at hu
    obtain ⟨vs, hvs, hu⟩ := bind_ok_inv hu
    obtain ⟨⟨r, b'⟩, hr, hu⟩ := bind_ok_inv hu
    cases hu
    obtain ⟨vs', h1, h2⟩ := he.args ha (fun x hx => hJ x (mem_argsVars hx)) hvs
    obtain ⟨u', h3, h4⟩ := ihm.call f vs vs' _ _ hf h2 hr
    refine ⟨u', h3, ?_⟩
    have hvs' : argVals ρ args = .ok vs := hvs
    have e : RcRet.needLet (progC ds) (n + 1) ρ d = RcRet.needCall (progC ds) n f vs := by
      simp only [RcRet.needLet, hdv0, hvs']
    rw [e]; exact enL_fap hdv h1 h4
  | oproj i x hx =>
    obtain ⟨u', h1, m, h2⟩ := (fwd_let (d' := d') hP (fun m _ => fwd hP m) (by rw [hdv, hdv0]; exact .oproj i x hx) hJ0 he hG hu0)
    exact ⟨u', h1, from_succ m fun M hM => ⟨(h2 _ (by omega)).1, by simp only [needLet, hdv]; exact Nat.zero_le _⟩⟩
  | erased =>
    obtain ⟨u', h1, m, h2⟩ := (fwd_let (d' := d') hP (fun m _ => fwd hP m) (by rw [hdv, hdv0]; exact .erased) hJ0 he hG hu0)
    exact ⟨u', h1, from_succ m fun M hM => ⟨(h2 _ (by omega)).1, by simp only [needLet, hdv]; exact Nat.zero_le _⟩⟩
  | lit l =>
    obtain ⟨u', h1, m, h2⟩ := (fwd_let (d' := d') hP (fun m _ => fwd hP m) (by rw [hdv, hdv0]; exact .lit l) hJ0 he hG hu0)
    exact ⟨u', h1, from_succ m fun M hM => ⟨(h2 _ (by omega)).1, by simp only [needLet, hdv]; exact Nat.zero_le _⟩⟩
  | ctor ci args ha =>
    obtain ⟨u', h1, m, h2⟩ := (fwd_let (d' := d') hP (fun m _ => fwd hP m) (by rw [hdv, hdv0]; exact .ctor ci args ha) hJ0 he hG hu0)
    exact ⟨u', h1, from_succ m fun M hM => ⟨(h2 _ (by omega)).1, by
      simp only [needLet, RcRet.needLet, hdv, hdv0]; exact Nat.le_refl _⟩⟩
  | pap f args ha hf =>
    obtain ⟨u', h1, m, h2⟩ := (fwd_let (d' := d') hP (fun m _ => fwd hP m) (by rw [hdv, hdv0]; exact .pap f args ha hf) hJ0 he hG hu0)
    exact ⟨u', h1, from_succ m fun M hM => ⟨(h2 _ (by omega)).1, by
      simp only [needLet, RcRet.needLet, hdv, hdv0]; exact Nat.le_refl _⟩⟩
  | app h args hh ha =>
    obtain ⟨u', h1, m, h2⟩ := (fwd_let (d' := d') hP (fun m _ => fwd hP m) (by rw [hdv, hdv0]; exact .app h args hh ha) hJ0 he hG hu0)
    exact ⟨u', h1, from_succ m fun M hM => ⟨(h2 _ (by omega)).1, by
      simp only [needLet, RcRet.needLet, hdv, hdv0]; exact Nat.le_refl _⟩⟩

/-- Code. -/
theorem fwdN_code (hP : FSim ds dr ss) (hS : SkGood dr ss) {n : Nat} (ih : ∀ m, m < n + 1 → FwdN ds dr ss m) {Γ : Szs}
    {T : List FVarId} {J : Crd} {cr : Nat} {c c' : Code .impure} (hc : CF ds dr ss J Γ T cr c c') :
    ∀ {ρ ρ' : IEnv} {w : IVal} {b : Nat}, ES ds dr ss J ρ ρ' → GOK Γ T ρ' →
      evalCodeS (progC ds) (n + 1) ρ c = .ok (w, b) →
        ∃ w', VS ds dr ss w w' ∧ EnC dr ss ρ' c' w' (RcRet.needCode (progC ds) (n + 1) ρ c) := by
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
      exact ⟨by simp only [evalCode, h1]; rfl, by simp only [needCode]; exact Nat.zero_le _⟩
    · cases hev
  | jmp Γ T cr j args hj ha hJ _ =>
    intro ρ ρ' w b he hG hev
    simp only [evalCodeS] at hev
    obtain ⟨vs, hvs, hev⟩ := bind_ok_inv hev
    obtain ⟨vs', h1, h2⟩ := he.args ha (fun x hx => hJ x (mem_argsVars hx)) hvs
    have h1' : argVals ρ' args = .ok vs' := h1
    have hvs' : argVals ρ args = .ok vs := hvs
    split at hev
    · rename_i ρ₁ ps b₁ hr
      obtain ⟨J₁, ρ₁', b₁', Γ₁, T₁, m₁, h3, h5, hG₁, hn, h6, -⟩ := he.lookJ hj hr
      split at hev
      · rename_i hl
        obtain ⟨⟨r, b'⟩, hr', hev⟩ := bind_ok_inv hev
        cases hev
        obtain ⟨w', h7, m, h8⟩ := ihn.code _ _ _ _ _ _ _ _ _ h6 (h5.params (beq_iff_eq.1 hl) h2) (hG₁.params hn) hr'
        refine ⟨w', h7, from_succ m fun M hM => ?_⟩
        obtain ⟨h9, h10⟩ := h8 M hM
        have hl' : (ps.length == vs'.length) = true := by rw [← listRel_length h2]; exact hl
        refine ⟨by simp only [evalCode, h1', bind, Res.bind, h3, hl', ite_true, h9], ?_⟩
        simp only [needCode, RcRet.needCode, h1', hvs', hr, h3, hl, hl', ite_true]; exact h10
      · cases hev
    · cases hev
  | inc Γ T cr c x N cc pp k' h hk ihk =>
    intro ρ ρ' w b he hG hev
    obtain ⟨w', h1, m, h2⟩ := ihk he hG hev
    refine ⟨w', h1, from_succ m fun M hM => ?_⟩
    simp only [evalCode, needCode]; exact h2 M hM
  | dec Γ T cr c x N cc pp o k' h hk ihk =>
    intro ρ ρ' w b he hG hev
    obtain ⟨w', h1, m, h2⟩ := ihk he hG hev
    refine ⟨w', h1, from_succ m fun M hM => ?_⟩
    simp only [evalCode, needCode]; exact h2 M hM
  | tok Γ Γ' T cr c d' k' x N Mk args hd hv hargs hsem hx hxM hΓ hk ihk =>
    intro ρ ρ' w b he hG hev
    obtain ⟨v1, hx1, hx2⟩ := hG.reset hx hxM
    have hav : argVals ρ' args = .ok [v1] := by
      simp only [argVals, hargs, List.mapM_cons, List.mapM_nil, argVal, hx1]; rfl
    have hL := enL_fap hv hav (enD_sem (B := 0) hsem (w := .erased) rfl (by simp only [semF]; exact ite_eq_left hx2)
      (by rw [xR_sk hsem]; exact Nat.le_refl _))
    obtain ⟨w', h1, h2⟩ := ihk (.tok ρ ρ' d'.fvarId .erased he hd) ((hG.cons hΓ).tokCons) hev
    refine ⟨w', h1, ?_⟩
    rw [← Nat.zero_add (RcRet.needCode _ _ _ _)]; exact enC_let hL h2
  | «let» Γ Γ' T cr d d' k k' hd hl hJ hΓ hk ihk =>
    intro ρ ρ' w b he hG hev
    simp only [evalCodeS] at hev
    obtain ⟨⟨u, b1⟩, hu, hev⟩ := bind_ok_inv hev
    obtain ⟨⟨r, b2⟩, hr, hev⟩ := bind_ok_inv hev
    cases hev
    obtain ⟨u', h1, h2⟩ := fwdN_let hP hS (fun m hm => ih m (by omega)) hl hJ he hG hu
    obtain ⟨w', h3, h4⟩ := ihn.code _ _ _ _ _ _ _ _ _ hk (.val ρ ρ' d.fvarId u u' he h1)
      (hG.letK he hl hJ hu hΓ) hr
    refine ⟨w', h3, ?_⟩
    simp only [RcRet.needCode, (evalS_sound (progC ds) n).2.1 _ _ _ hu]
    exact enC_let h2 (by rw [hd]; exact h4)
  | jp Γ Γb Γk T cr mb d d' k k' hd hps hΓb hΓk hb hk ihb ihk =>
    intro ρ ρ' w b he hG hev
    simp only [evalCodeS] at hev
    have hGb : GOK Γb T ρ' := ⟨fun q hq => hG.obj q (hΓb q hq).1, hG.tok⟩
    obtain ⟨w', h1, m, h2⟩ := ihn.code _ _ _ _ _ _ _ _ _ hk
      (.jp ρ ρ' d.fvarId (jpParams d) _ _ Γb T mb he hGb (fun q hq => (hΓb q hq).2) hb)
      (hG.cons hΓk) hev
    refine ⟨w', h1, from_succ m fun M hM => ?_⟩
    simp only [evalCode, needCode, RcRet.needCode, hd, hps]; exact h2 M hM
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
        have ht0 : (IEnv.find? ρ cs.discr).bind tagOf = some t := by rw [hv]; exact ht
        refine ⟨by simp only [evalCode, ht', altOf_code, q3, Option.map_some, h5], ?_⟩
        simp only [needCode, RcRet.needCode, ht', ht0, altOf_code, q3, hal, Option.map_some]; exact h6
      · cases hev
    · cases hev

/-- **The bytes of the counted program are at most those of the source**: at every fuel of the source. -/
theorem fwdN (hP : FSim ds dr ss) (hS : SkGood dr ss) : ∀ n, FwdN ds dr ss n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  cases n with
  | zero =>
    refine ⟨?_, ?_⟩
    · intro _ _ _ _ _ _ _ _ _ _ _ _ _ h; simp [evalCodeS] at h
    · intro _ _ _ _ _ _ _ h; simp [callDeclS] at h
  | succ n =>
    have ihn := ih n (Nat.lt_succ_self n)
    refine ⟨fun Γ T cr ρ ρ' c c' w b hc he hG hev => fwdN_code hP hS ih hc he hG hev, ?_⟩
    intro f vs vs' w b hf hvs hev
    letI := xR ss
    have hx : ∀ us, (xR ss).x f us = 0 := xR_none (nameOK_ne hP hS hf)
    rcases hf.ok with hf' | ⟨hf', hd, hd'⟩
    · obtain ⟨d, d', b₁, b₁', e1, e2, e3, e4, e5, e6, e7⟩ := hP.decl f hf'
      simp only [callDeclS, e1, e3] at hev
      split at hev
      · rename_i hl
        obtain ⟨w', h1, m, h2⟩ := ihn.code _ _ _ _ _ _ _ _ _ e7 (ES.call hl hvs)
          (GOK.params (Γ := []) (T := []) (ρ' := [])
            ⟨fun q hq => (by cases hq), fun q hq => (by cases hq)⟩ fun q hq => (by cases hq)) hev
        refine ⟨w', h1, from_succ m fun M hM => ?_⟩
        obtain ⟨h3, h4⟩ := h2 M hM
        have hl' : (d'.params.size == vs'.length) = true := by rw [e6, ← listRel_length hvs]; exact hl
        refine ⟨by simp only [callDecl, e2, e4, hl', ite_true, e5, h3], ?_⟩
        simp only [needCall, RcRet.needCall, e1, e3, e2, e4, hl, hl', ite_true, e5]
        rw [show XtraB.x f vs' = 0 from hx vs', Nat.zero_add]; exact h4
      · cases hev
    · have hp : (progR dr ss).prim? f = impurePrims false f := by simp [progR, hf']
      have hp' : (progC ds).prim? f = impurePrims false f := by simp [progC, hf']
      have hev' := callDeclS_sound hev
      obtain ⟨⟨ns, rfl⟩, m, rfl⟩ := primRes_nums hf' (callDecl_prim hd hp' hev')
      have e : vs' = ns.map IVal.num := by
        clear hev hev'
        induction ns generalizing vs' with
        | nil => cases hvs; rfl
        | cons n ns ih =>
          cases hvs with
          | cons h1 h2 => cases h1; rw [ih _ h2]; rfl
      subst e
      refine ⟨.num m, .num m, from_succ 0 fun M _ => ?_⟩
      refine ⟨?_, ?_⟩
      · simp only [callDecl, hd, hd', hp, hp'] at hev' ⊢
        exact hev'
      · simp only [needCall, RcRet.needCall, hd, hd']
        rw [show XtraB.x f (ns.map IVal.num) = 0 from hx _, Nat.zero_add]; exact Nat.le_refl _

/-- **The bytes of the main function**: those of the counted program, where a reuse costs a new object, are at most those of
    the source. -/
theorem need_of_source (hP : FSim ds dr ss) (hS : SkGood dr ss) {root : Name} (hroot : root ∈ ds.map (·.name))
    {n k b : Nat} (h : callDeclS (progC ds) n root [] = .ok (.num k, b)) :
    letI := xR ss
    needN (progR dr ss) root [] ≤ RcRet.needN (progC ds) root [] := by
  letI := xR ss
  obtain ⟨w', -, m, h2⟩ := (fwdN hP hS n).call root [] [] _ _ ⟨.inl hroot⟩ .nil h
  obtain ⟨h3, h4⟩ := h2 m (Nat.le_refl m)
  rw [← needCall_eq_needN _ (n := m) (by rw [h3]; simp),
    ← RcRet.needCall_eq_needN _ (n := n) (by rw [callDeclS_sound h]; simp)]
  exact h4

end PureVeir.Proof.RcRlink
