module

public import PureVeir.Proof.RcReuse.Own
public import PureVeir.Proof.ReuseInv.HeaderD
import all PureVeir.Compiler.RC
import all Lean.Compiler.LCNF.Basic

/-!
# The values of a checked counted program

`cval_own`: code that passes the ownership check returns values of the fragment, when it is evaluated in
the counted program `Pg` itself. The program contains declarations for the runtime functions of reset and
reuse, whose meaning is a premise (`TypR`):

* a reset for `n` fields returns only on an object with `n` fields, and returns the erased value;
* a reuse for the constructor `t` with `n` fields ignores its first argument and returns the constructor
  with the other arguments.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Live.Reu

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler
open PureVeir.Proof.RcMain.Live.Bor (pfT initK)

variable {Cs Bs : List Name} {ar : Name → Nat} {Pg : IProg} {F : Name → List Bool}
  {sp : Name → Option Sp}

/-- `initK` changes neither the evaluation nor its cost, and needs no more fuel. -/
theorem initK_inv {v : LetValue .impure} {y : FVarId} {k : Code .impure} {n : Nat} {ρ : IEnv} {w : IVal}
    (h : evalCode Pg n ρ (initK v y k) = .ok w) :
    ∃ n', n' ≤ n ∧ evalCode Pg n' ρ k = .ok w ∧ costCode Pg n' ρ k = costCode Pg n ρ (initK v y k) := by
  unfold initK at h ⊢
  split at h
  · cases n with
    | zero => simp [evalCode] at h
    | succ n =>
      simp only [RC.mkInit, evalCode] at h
      exact ⟨n, by omega, h, by simp only [RC.mkInit, costCode]⟩
  · exact ⟨n, Nat.le_refl _, h, rfl⟩

/-- Code that passes the check, for some state of the check. -/
def TOK (Pg : IProg) (F : Name → List Bool) (Cs Bs : List Name) (sp : Name → Option Sp) (Γ : TEnv)
    (c : Code .impure) : Prop :=
  ∃ Y K O V W Z σ δ, OSyn Pg F Cs Bs sp Y K Γ O V W Z σ δ c

/-- The environments of an evaluation of checked code: values of their types, and join points whose bodies
    are checked. -/
inductive GEnv (Pg : IProg) (F : Name → List Bool) (Cs Bs : List Name) (sp : Name → Option Sp)
    (ar : Name → Nat) : TEnv → IEnv → Prop
  | nil : GEnv Pg F Cs Bs sp ar [] []
  | val (Γ : TEnv) (ρ : IEnv) (y : FVarId) (t : RTy) (v : IVal) : GEnv Pg F Cs Bs sp ar Γ ρ →
      VTy Cs ar t v → GEnv Pg F Cs Bs sp ar ((y, t) :: Γ) ((y, v) :: ρ)
  | jp (Γ : TEnv) (ρ : IEnv) (j : FVarId) (ps : List FVarId) (b : Code .impure) :
      GEnv Pg F Cs Bs sp ar Γ ρ → Γ.find j = none → TOK Pg F Cs Bs sp (tParams Γ ps) b →
      GEnv Pg F Cs Bs sp ar Γ ((j, .jp ρ ps b) :: ρ)

theorem GEnv.look {Γ : TEnv} {ρ : IEnv} (h : GEnv Pg F Cs Bs sp ar Γ ρ) {x : FVarId} {v : IVal}
    (hx : ρ.find? x = some v) :
    (∃ t, Γ.find x = some t ∧ VTy Cs ar t v) ∨
      (Γ.find x = none ∧ ∃ Γ₁ ρ₁ ps b, v = .jp ρ₁ ps b ∧ GEnv Pg F Cs Bs sp ar Γ₁ ρ₁ ∧
        TOK Pg F Cs Bs sp (tParams Γ₁ ps) b) := by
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

theorem GEnv.obj {Γ : TEnv} {ρ : IEnv} (h : GEnv Pg F Cs Bs sp ar Γ ρ) {x : FVarId} {v : IVal}
    (hx : ρ.find? x = some v) (hΓ : Γ.find x = some .obj) : CValP Cs ar v := by
  rcases h.look hx with ⟨t, ht, hv⟩ | ⟨hn, -⟩
  · rw [hΓ] at ht; cases ht; exact hv
  · rw [hΓ] at hn; cases hn

theorem GEnv.params : ∀ {ps : List FVarId} {vs : List IVal} {Γ : TEnv} {ρ : IEnv},
    GEnv Pg F Cs Bs sp ar Γ ρ → ps.length = vs.length → (∀ v ∈ vs, CValP Cs ar v) →
    GEnv Pg F Cs Bs sp ar (tParams Γ ps) (bindParams ρ ps vs)
  | [], [], Γ, ρ, h, _, _ => by simpa [tParams, bindParams] using h
  | p :: ps, v :: vs, Γ, ρ, h, hl, hv => by
    have := GEnv.params (ps := ps) (vs := vs) (GEnv.val Γ ρ p .obj v h (hv v List.mem_cons_self))
      (by simpa using hl) (fun u hu => hv u (List.mem_cons_of_mem _ hu))
    rw [tParams_cons]
    simpa [bindParams] using this
  | [], _ :: _, _, _, _, hl, _ => by simp at hl
  | _ :: _, [], _, _, _, hl, _ => by simp at hl

/-- The values of arguments that are object variables. -/
theorem GEnv.args {Γ : TEnv} {ρ : IEnv} (h : GEnv Pg F Cs Bs sp ar Γ ρ) :
    ∀ {xs : List FVarId} {vs : List IVal}, ListRel (fun x v => ρ.find? x = some v) xs vs →
      (∀ x ∈ xs, Γ.find x = some .obj) → ∀ v ∈ vs, CValP Cs ar v
  | [], [], .nil, _, _, hv => by cases hv
  | x :: xs, v :: vs, .cons hx hr, ho, u, hu => by
    rcases List.mem_cons.1 hu with rfl | hu
    · exact h.obj hx (ho x List.mem_cons_self)
    · exact GEnv.args h hr (fun z hz => ho z (List.mem_cons_of_mem _ hz)) u hu

/-- A value of the fragment that passes the check of a reset. -/
theorem CValP.rarg {v : IVal} (h : CValP Cs ar v) {n M : Nat} (hv : skArg n M v = true) : RArg n M v :=
  skArg.rarg hv fun ci os sc he => by subst he; cases h with | ctor _ _ h1 => exact ⟨h1, rfl⟩

/-- The meaning of the runtime functions of reset and reuse in the counted program. -/
structure SpV (Pg : IProg) (sp : Name → Option Sp) : Prop where
  reset : ∀ f n M, sp f = some (.reset n M) → ∀ k vs w, callDecl Pg k f vs = .ok w →
    w = .erased ∧ ∃ v, vs = [v] ∧ skArg n M v = true
  reuse : ∀ f t n, sp f = some (.reuse t n) → t < 245 ∧ ∀ k v us w, callDecl Pg k f (v :: us) = .ok w →
    w = .ctor (RCB.reuseCI t n) us []

/-- What the typing of the values needs of the counted program: its declarations are checked, or return
    values of the fragment for another reason; the meaning of reset and reuse. -/
structure TypR (Pg : IProg) (F : Name → List Bool) (Cs Bs : List Name) (sp : Name → Option Sp)
    (ar : Name → Nat) : Prop where
  body : ∀ f fd ps, SigT Pg f fd ps .obj → sp f = none →
    (∃ b, fd.value = .code b ∧ TOK Pg F Cs Bs sp (tParams [] (declParams fd)) b) ∨
    ∀ n vs w, (∀ v ∈ vs, CValP Cs ar v) → callDecl Pg n f vs = .ok w → CValP Cs ar w
  clos : ∀ g ∈ Cs, sp g = none ∧ (∃ fd ps, SigT Pg g fd ps .obj) ∧ Pg.arity? g = some (ar g) ∧
    ∀ fd ps, SigT Pg g fd ps .obj → ar g = ps.length
  prim : ∀ f ∈ Bs, ∀ ps rt, PrimSig Pg f ps rt → ∀ n vs w, callDecl Pg n f vs = .ok w → ∃ m, w = .num m
  spv : SpV Pg sp

/-- The value of a `let` of the fragment has its type, when calls and applications at the same fuel return
    values of the fragment. -/
theorem letOK_valR (hP : TypR Pg F Cs Bs sp ar) {n : Nat}
    (hD : ∀ f fd ps vs w, SigT Pg f fd ps .obj → sp f = none → (∀ v ∈ vs, CValP Cs ar v) →
      callDecl Pg n f vs = .ok w → CValP Cs ar w)
    (hA : ∀ v x w, CValP Cs ar v → CValP Cs ar x → applyVal Pg n v [x] = .ok w → CValP Cs ar w)
    {Γ : TEnv} {ρ : IEnv} {v : LetValue .impure} {t : RTy} {w : IVal}
    (hargs : ∀ {xs : List FVarId} {vs : List IVal}, ListRel (fun x v => ρ.find? x = some v) xs vs →
      (∀ x ∈ xs, Γ.find x = some .obj) → ∀ v ∈ vs, CValP Cs ar v)
    (hl : LetOK Pg (pfT Pg) Cs Bs Γ v t) (hsp : spOf sp v = none)
    (he : evalLet Pg (n + 1) ρ v = .ok w) : VTy Cs ar t w := by
  cases hl with
  | oproj i x hx =>
    simp only [evalLet] at he
    split at he
    · rename_i ci objs sc hr
      have hcv := hargs (xs := [x]) (.cons hr .nil) (by simpa using hx) _ List.mem_cons_self
      cases hcv with
      | ctor _ _ _ _ _ hobjs =>
        cases h : objs[i]? with
        | none => rw [h] at he; cases he
        | some u => rw [h] at he; cases he; exact hobjs _ (List.mem_of_getElem? h)
    · cases he
  | ctor ci args xs ha hx hsz hlt _ _ hu hs =>
    simp only [evalLet, argVals, ha] at he
    obtain ⟨vs, hvs, he⟩ := bind_ok_inv he
    split at he
    · cases he; exact .ctor ci vs hlt hu hs (hargs (argVals_fvars_inv hvs) hx)
    · cases he
  | ctor0 ci args ha hsz hu hs hlt =>
    simp only [evalLet, argVals, ha, List.mapM_nil] at he
    obtain ⟨vs, hvs, he⟩ := bind_ok_inv he
    cases hvs
    split at he
    · cases he; exact .ctor ci [] hlt hu hs (fun _ h => by cases h)
    · cases he
  | erased => simp only [evalLet] at he; cases he; exact .erased
  | lit m hm => simp only [evalLet, litVal] at he; cases he; exact .num m
  | slit l m wd hl =>
    simp only [evalLet] at he
    rw [(litUInt_spec hl).2] at he; cases he; exact ⟨m, rfl⟩
  | call f args xs fd ps fl ha hx hs =>
    simp only [evalLet, argVals, ha] at he
    obtain ⟨vs, hvs, he⟩ := bind_ok_inv he
    exact hD f fd ps vs w hs hsp (hargs (argVals_fvars_inv hvs) hx) he
  | prim f args xs ps rt ha _ hx hf hs =>
    simp only [evalLet, argVals, ha] at he
    obtain ⟨vs, hvs, he⟩ := bind_ok_inv he
    obtain ⟨m, rfl⟩ := hP.prim f hf ps t hs n vs w he
    cases t with
    | obj => exact .num m
    | u wd => exact ⟨m, rfl⟩
  | pap g args xs fd ps ha hx hg hs hlt =>
    simp only [evalLet, argVals, ha] at he
    obtain ⟨vs, hvs, he⟩ := bind_ok_inv he
    have hr := argVals_fvars_inv hvs
    obtain ⟨-, -, har, hsg⟩ := hP.clos g hg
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

/-- **The values of a checked counted program**: its code, its calls and its closure applications return
    values of the fragment. -/
theorem cval_own (hP : TypR Pg F Cs Bs sp ar) :
    ∀ n, (∀ Γ ρ c w, TOK Pg F Cs Bs sp Γ c → GEnv Pg F Cs Bs sp ar Γ ρ →
        evalCode Pg n ρ c = .ok w → CValP Cs ar w) ∧
      (∀ f fd ps vs w, SigT Pg f fd ps .obj → sp f = none → (∀ v ∈ vs, CValP Cs ar v) →
        callDecl Pg n f vs = .ok w → CValP Cs ar w) ∧
      (∀ v x w, CValP Cs ar v → CValP Cs ar x → applyVal Pg n v [x] = .ok w → CValP Cs ar w) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  cases n with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro _ _ _ _ _ _ h; simp [evalCode] at h
    · intro _ _ _ _ _ _ _ _ h; simp [callDecl] at h
    · intro _ _ _ _ _ h; simp [applyVal] at h
  | succ n =>
    have ihn := ih n (Nat.lt_succ_self n)
    refine ⟨?_, ?_, ?_⟩
    · rintro Γ ρ c w ⟨Y, K, O, V, W, Z, σ, δ, hd⟩ hg he
      cases hd with
      | ret _ _ _ _ _ _ x hx =>
        simp only [evalCode] at he
        cases hr : ρ.find? x with
        | none => rw [hr] at he; cases he
        | some v => rw [hr] at he; cases he; exact hg.obj hr hx
      | inc _ _ _ _ _ _ _ _ x N cc pp k h _ _ _ _ hk =>
        simp only [evalCode] at he
        exact ihn.1 _ _ k w ⟨_, _, _, _, _, _, _, _, hk⟩ hg he
      | dec _ _ _ O' _ _ _ _ _ x N cc pp o k h _ _ hk =>
        simp only [evalCode] at he
        exact ihn.1 _ _ k w ⟨_, _, _, _, _, _, _, _, hk⟩ hg he
      | decTok _ _ _ _ _ W' _ _ _ x N cc pp o k h _ _ hk =>
        simp only [evalCode] at he
        exact ihn.1 _ _ k w ⟨_, _, _, _, _, _, _, _, hk⟩ hg he
      | «let» _ _ _ _ O' V' _ _ _ _ a d k t hsp hv _ _ _ _ _ _ _ _ hk =>
        obtain ⟨m, v, hl, hc, -, hn⟩ := let_inv he
        have hm := ih m (by omega)
        have hvt := letOK_valR hP hm.2.1 hm.2.2 (fun hr ho => hg.args hr ho) hv hsp hl
        obtain ⟨m', hm', hc', -⟩ := initK_inv hc
        exact (ih m' (by omega)).1 _ _ k w ⟨_, _, _, _, _, _, _, _, hk⟩ (.val _ _ _ _ _ hg hvt) hc'
      | reset _ _ _ _ O' zs _ _ _ _ n' M d k f x fd hdv hsp _ _ _ _ _ _ _ _ _ _ _ _ hk =>
        obtain ⟨m, v, hl, hc, -, hn⟩ := let_inv he
        have hvt : VTy Cs ar .obj v := by
          rw [hdv] at hl
          simp only [evalLet] at hl
          obtain ⟨vs, -, hl⟩ := bind_ok_inv hl
          rw [(hP.spv.reset f n' M hsp _ _ _ hl).1]; exact .erased
        exact (ih (m + 1) (by omega)).1 _ _ k w ⟨_, _, _, _, _, _, _, _, hk⟩ (.val _ _ _ _ _ hg hvt) hc
      | reuse _ _ _ _ O' ys _ W' _ _ _ t n' d k f args x fd ps hdv hsp _ _ _ ha _ hx _ _ _ _ _ _ _ _ _ hk =>
        obtain ⟨m, v, hl, hc, -, hn⟩ := let_inv he
        have hvt : VTy Cs ar .obj v := by
          rw [hdv] at hl
          simp only [evalLet, argVals, ha] at hl
          obtain ⟨vs, hvs, hl⟩ := bind_ok_inv hl
          have hr := argVals_fvars_inv hvs
          have hva := hg.args hr hx
          cases hr with
          | cons h1 h2 =>
            obtain ⟨ht, h⟩ := hP.spv.reuse f t n' hsp
            rw [h _ _ _ _ hl]
            exact .ctor _ _ ht rfl rfl fun o ho => hva o (List.mem_cons_of_mem _ ho)
        exact (ih (m + 1) (by omega)).1 _ _ k w ⟨_, _, _, _, _, _, _, _, hk⟩ (.val _ _ _ _ _ hg hvt) hc
      | casesO _ _ _ _ _ _ _ _ cs _ _ _ ha | casesS _ _ _ _ _ _ _ _ cs _ _ _ ha =>
        simp only [evalCode] at he
        split at he
        · split at he
          · rename_i code hc
            obtain ⟨a, hm, hac⟩ := altForTag_mem hc
            have := ha a hm
            rw [hac] at this
            exact ihn.1 _ _ _ w ⟨_, _, _, _, _, _, _, _, this⟩ hg he
          · cases he
        · cases he
      | jp _ _ _ _ own _ _ _ _ _ _ d k ps _ _ _ _ hj _ _ _ _ hb hk =>
        simp only [evalCode] at he
        exact ihn.1 _ _ k w ⟨_, _, _, _, _, _, _, _, hk⟩
          (.jp _ _ _ _ _ hg hj ⟨_, _, _, _, _, _, _, _, hb⟩) he
      | jmp _ _ _ _ _ _ _ _ j args xs ha hx =>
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
              exact ihn.1 _ _ b w hb (hg₁.params (by simpa using hl) hva) he
          · cases he
        · cases he
    · intro f fd ps vs w hs hsp hv h
      rcases hP.body f fd ps hs hsp with ⟨b, hb, hds⟩ | hb
      · simp only [callDecl, hs.1, hb] at h
        split at h
        · rename_i hl
          exact ihn.1 _ _ b w hds (GEnv.nil.params (by simpa [declParams] using hl) hv) h
        · cases h
      · exact hb _ vs w hv h
    · intro v x w hv hx h
      cases hv with
      | pap g us hg hlt hus =>
        obtain ⟨hsp, ⟨fd, ps, hs⟩, har, hsg⟩ := hP.clos g hg
        have hall : ∀ u ∈ us ++ [x], CValP Cs ar u := by
          intro u hu
          rcases List.mem_append.1 hu with hu | hu
          · exact hus u hu
          · simp only [List.mem_singleton] at hu; subst hu; exact hx
        rcases applyVal_pap1 har hlt h with ⟨hl, rfl⟩ | ⟨-, hc⟩
        · exact .pap g _ hg (by simpa using hl) hall
        · exact ihn.2.1 g fd ps _ w hs hsp hall hc
      | ctor => simp [applyVal] at h
      | num => simp [applyVal] at h
      | erased => simp [applyVal] at h

end PureVeir.Proof.RcMain.Live.Reu
