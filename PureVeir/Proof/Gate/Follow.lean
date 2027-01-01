module

public import PureVeir.Proof.Gate.Bound
public import PureVeir.Proof.RcRlink.FwdB
import all PureVeir.Compiler.RC
import all PureVeir.Compiler.RCReuse
import all Lean.Compiler.LCNF.Basic

/-!
# The check of the simulation accepts what the passes make

`Fw rrd V J Γ T cr c c'`: the counted code `c'` follows the source code `c`, with the contexts that `cfB` computes: the
known fields `Γ`, the tokens `T`, the number `cr` of resets that are allowed, and the resets `J` that the bodies of the
join points in scope need (a jump needs that many). `V`: the variables in scope that are values, so that no join point
is an argument. Each pass keeps the relation:

* `Fw.rrCode`: the reset/reuse pass gives code that follows its input;
* `Fw.of_erase`: the counting pass (it only adds `inc` and `dec`);
* `Fw.rm`: the masked resets and the marked tail calls.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Gate

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler
open PureVeir.Proof.RcMain.Live.Reu
open PureVeir.Proof.RcRlink (Szs szsA szsL crA altKS altSz altTg Crd noC upC zpC upC_self upC_ne zpC_noC)

/-- The value of a source `let` that the counted program keeps. -/
def SameV : LetValue .impure → Prop
  | .oproj _ x _ => isTok x = false
  | .erased => True
  | .lit _ => True
  | .ctor _ as _ => as.toList.all argNT = true
  | .fap f as _ => as.toList.all argNT = true ∧ ¬ RtName f
  | .pap _ as _ => as.toList.all argNT = true
  | .fvar h as => isTok h = false ∧ as.toList.all argNT = true
  | _ => False

/-- The variable `w` can be the first argument of a reuse. -/
def WIn (rrd : Bool) (Γ : Szs) (T : List FVarId) (w : FVarId) : Prop :=
  if rrd then (w, 0) ∈ Γ else w ∈ T

/-- The value of a source `let` and that of the counted program. -/
inductive LW (rrd : Bool) (Γ : Szs) (T : List FVarId) : LetValue .impure → LetValue .impure → Prop
  | same (v : LetValue .impure) : SameV v → LW rrd Γ T v v
  | reuse (ci : CtorInfo) (args args' : Array (Arg .impure)) (w : FVarId) : args.toList.all argNT = true →
      args'.toList = .fvar w :: args.toList → WIn rrd Γ T w →
      LW rrd Γ T (.ctor ci args) (.fap (RCB.reuseName ci.cidx ci.size) args')

/-- The values in scope after a binding of `y`. -/
def upV (V : FVarId → Bool) (y : FVarId) : FVarId → Bool := fun x => x == y || V x

/-- The values in scope in the body of a join point. -/
def upVs (V : FVarId → Bool) (ps : List FVarId) : FVarId → Bool := fun x => ps.contains x || V x

/-- **The counted code follows the source code.** -/
inductive Fw (rrd : Bool) : (FVarId → Bool) → Crd → Szs → List FVarId → Nat → Code .impure → Code .impure → Prop
  | ret {V : FVarId → Bool} {J : Crd} (Γ : Szs) (T : List FVarId) (cr : Nat) (x : FVarId) : isTok x = false → V x = true →
      Fw rrd V J Γ T cr (.return x) (.return x)
  | jmp {V : FVarId → Bool} {J : Crd} (Γ : Szs) (T : List FVarId) (cr : Nat) (j : FVarId) (as : Array (Arg .impure)) :
      isTok j = false → as.toList.all argNT = true → (∀ x ∈ RC.argsVars as, V x = true) → J j ≤ cr →
      Fw rrd V J Γ T cr (.jmp j as) (.jmp j as)
  | inc {V : FVarId → Bool} {J : Crd} (Γ : Szs) (T : List FVarId) (cr : Nat) (c k' : Code .impure) (x : FVarId) (n : Nat)
      (cc pp : Bool) (h : Purity.impure = .impure) : Fw rrd V J Γ T cr c k' → Fw rrd V J Γ T cr c (.inc x n cc pp k' h)
  | dec {V : FVarId → Bool} {J : Crd} (Γ : Szs) (T : List FVarId) (cr : Nat) (c k' : Code .impure) (x : FVarId) (n : Nat)
      (cc pp : Bool) (o : Option Nat) (h : Purity.impure = .impure) : Fw rrd V J Γ T cr c k' →
      Fw rrd V J Γ T cr c (.dec x n cc pp o k' h)
  | tok {V : FVarId → Bool} {J : Crd} (Γ : Szs) (T : List FVarId) (cr : Nat) (c : Code .impure) (d' : LetDecl .impure)
      (k' : Code .impure) (n M : Nat) (args : Array (Arg .impure)) (x : FVarId) : isTok d'.fvarId = true →
      d'.value = .fap (skName (.reset n M)) args → args.toList = [.fvar x] → (x, 0) ∈ Γ →
      (∀ i, i < n → M.testBit i = true → (x, i + 1) ∈ Γ) →
      Fw rrd V J (Γ.filter fun q => q.1 != d'.fvarId) (d'.fvarId :: T) cr c k' → Fw rrd V J Γ T (cr + 1) c (.let d' k')
  | «let» {V : FVarId → Bool} {J : Crd} (Γ : Szs) (T : List FVarId) (cr : Nat) (d d' : LetDecl .impure) (k k' : Code .impure) :
      isTok d'.fvarId = false → d'.fvarId = d.fvarId → LW rrd Γ T d.value d'.value →
      (∀ i h, d.value ≠ .oproj i d.fvarId h) → (∀ x ∈ RC.letVars d.value, V x = true) →
      Fw rrd (upV V d.fvarId) (upC J d.fvarId 0) ((szsL Γ d.value).filter fun q => q.1 != d.fvarId) T cr k k' →
      Fw rrd V J Γ T cr (.let d k) (.let d' k')
  | jp {V : FVarId → Bool} {J : Crd} (Γ : Szs) (T : List FVarId) (cr m : Nat) (d d' : FunDecl .impure) (k k' : Code .impure) :
      d'.fvarId = d.fvarId → jpParams d' = jpParams d → V d.fvarId = false →
      Fw rrd (upVs V (jpParams d)) (zpC J (jpParams d)) (Γ.filter fun q => !(jpParams d).contains q.1) T m d.value d'.value →
      Fw rrd V (upC J d.fvarId m) (Γ.filter fun q => q.1 != d.fvarId) T cr k k' → Fw rrd V J Γ T cr (.jp d k) (.jp d' k')
  | cases {V : FVarId → Bool} {J : Crd} (Γ : Szs) (T : List FVarId) (cr : Nat) (cs cs' : Cases .impure) :
      cs'.discr = cs.discr → isTok cs.discr = false → V cs.discr = true →
      cs'.alts.toList.map altKS = cs.alts.toList.map altKS →
      (∀ (i : Nat) (a a' : Alt .impure), cs.alts.toList[i]? = some a → cs'.alts.toList[i]? = some a' →
        Fw rrd V J (szsA Γ cs.discr a) T (crA cr a) a.getCode a'.getCode) → Fw rrd V J Γ T cr (.cases cs) (.cases cs')

section
variable {rrd : Bool} {V : FVarId → Bool} {J J' : Crd} {Γ Γ' : Szs} {T T' : List FVarId} {cr cr' : Nat} {c c' : Code .impure}

/-! ## Larger contexts -/

theorem filter_sub {p : FVarId × Nat → Bool} (h : ∀ q ∈ Γ, q ∈ Γ') : ∀ q ∈ Γ.filter p, q ∈ Γ'.filter p := by
  intro q hq
  obtain ⟨h1, h2⟩ := List.mem_filter.1 hq
  exact List.mem_filter.2 ⟨h q h1, h2⟩

theorem szsA_sub (h : ∀ q ∈ Γ, q ∈ Γ') (x : FVarId) (a : Alt .impure) : ∀ q ∈ szsA Γ x a, q ∈ szsA Γ' x a := by
  intro q hq
  unfold szsA at hq ⊢
  split
  · rename_i ht
    rw [if_pos ht] at hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (h q hq)
  · rename_i ht
    rw [if_neg ht] at hq
    exact h q hq

theorem szsL_sub (h : ∀ q ∈ Γ, q ∈ Γ') (v : LetValue .impure) : ∀ q ∈ szsL Γ v, q ∈ szsL Γ' v := by
  intro q hq
  cases v with
  | oproj i x _ =>
    rcases List.mem_cons.1 hq with rfl | hq
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (h q hq)
  | _ => exact h q hq

theorem szsL_mem {q : FVarId × Nat} (h : q ∈ Γ) {v : LetValue .impure} : q ∈ szsL Γ v := by
  cases v with
  | oproj i x _ => exact List.mem_cons_of_mem _ h
  | _ => exact h

theorem szsA_mem {q : FVarId × Nat} (h : q ∈ Γ) {x : FVarId} {a : Alt .impure} : q ∈ szsA Γ x a := by
  unfold szsA; split
  · exact List.mem_cons_of_mem _ h
  · exact h

theorem crA_le (h : cr ≤ cr') (a : Alt .impure) : crA cr a ≤ crA cr' a := by
  unfold crA; split <;> omega

theorem crA_succ (cr : Nat) (a : Alt .impure) : crA (cr + 1) a = crA cr a + 1 := by
  unfold crA; split <;> rfl

theorem WIn.mono (hΓ : ∀ q ∈ Γ, q ∈ Γ') (hT : ∀ x ∈ T, x ∈ T') {w : FVarId} (h : WIn rrd Γ T w) :
    WIn rrd Γ' T' w := by
  unfold WIn at h ⊢
  split
  · rename_i e; rw [if_pos e] at h; exact hΓ _ h
  · rename_i e; rw [if_neg e] at h; exact hT _ h

theorem LW.mono (hΓ : ∀ q ∈ Γ, q ∈ Γ') (hT : ∀ x ∈ T, x ∈ T') {v v' : LetValue .impure} (h : LW rrd Γ T v v') :
    LW rrd Γ' T' v v' := by
  cases h with
  | same _ h => exact .same _ h
  | reuse ci args args' w h1 h2 h3 => exact .reuse ci args args' w h1 h2 (h3.mono hΓ hT)

theorem crA_add (cr e : Nat) (a : Alt .impure) : crA (cr + e) a = crA cr a + e := by
  unfold crA; split <;> omega

theorem upC_le {e : Nat} (h : ∀ j, J' j ≤ J j + e) (y : FVarId) {m m' : Nat} (hm : m' ≤ m + e) :
    ∀ j, upC J' y m' j ≤ upC J y m j + e := by
  intro j; unfold upC; split
  · exact hm
  · exact h j

theorem zpC_le {e : Nat} (h : ∀ j, J' j ≤ J j + e) (ps : List FVarId) : ∀ j, zpC J' ps j ≤ zpC J ps j + e := by
  intro j; unfold zpC; split
  · exact Nat.zero_le _
  · exact h j

/-- **More resets**: `e` more for each join point and for the code. -/
theorem Fw.up (h : Fw rrd V J Γ T cr c c') : ∀ {J' : Crd} {Γ' : Szs} {T' : List FVarId} {cr' : Nat} (e : Nat),
    (∀ q ∈ Γ, q ∈ Γ') → (∀ x ∈ T, x ∈ T') → (∀ j, J' j ≤ J j + e) → cr + e ≤ cr' → Fw rrd V J' Γ' T' cr' c c' := by
  induction h with
  | ret Γ T cr x h hV => intro _ _ _ _ _ _ _ _ _; exact .ret _ _ _ _ h hV
  | jmp Γ T cr j as h1 h2 hV h3 =>
    intro _ _ _ _ e _ _ hJ hc
    exact .jmp _ _ _ _ _ h1 h2 hV (Nat.le_trans (hJ j) (Nat.le_trans (Nat.add_le_add_right h3 e) hc))
  | inc Γ T cr c k' x n cc pp h _ ih => intro _ _ _ _ e hΓ hT hJ hc; exact .inc _ _ _ _ _ _ _ _ _ _ (ih e hΓ hT hJ hc)
  | dec Γ T cr c k' x n cc pp o h _ ih => intro _ _ _ _ e hΓ hT hJ hc; exact .dec _ _ _ _ _ _ _ _ _ _ _ (ih e hΓ hT hJ hc)
  | tok Γ T cr c d' k' n M args x h1 h2 h3 h4 h5 _ ih =>
    intro J' Γ' T' cr' e hΓ hT hJ hc
    obtain ⟨m, rfl⟩ : ∃ m, cr' = m + 1 := ⟨cr' - 1, by omega⟩
    refine .tok _ _ _ _ _ _ n M args x h1 h2 h3 (hΓ _ h4) (fun i hi hb => hΓ _ (h5 i hi hb))
      (ih e (filter_sub hΓ) (fun y hy => ?_) hJ (by omega))
    rcases List.mem_cons.1 hy with rfl | hy
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hT y hy)
  | «let» Γ T cr d d' k k' h1 h2 h3 h4 hV _ ih =>
    intro J' Γ' T' cr' e hΓ hT hJ hc
    exact .let _ _ _ _ _ _ _ h1 h2 (h3.mono hΓ hT) h4 hV
      (ih e (filter_sub (szsL_sub hΓ _)) hT (upC_le hJ _ (Nat.zero_le _)) hc)
  | jp Γ T cr m d d' k k' h1 h2 hV _ _ ihb ihk =>
    intro J' Γ' T' cr' e hΓ hT hJ hc
    exact .jp _ _ _ (m + e) _ _ _ _ h1 h2 hV (ihb e (filter_sub hΓ) hT (zpC_le hJ _) (Nat.le_refl _))
      (ihk e (filter_sub hΓ) hT (upC_le hJ _ (Nat.le_refl _)) hc)
  | cases Γ T cr cs cs' h1 h2 hV h3 _ ih =>
    intro J' Γ' T' cr' e hΓ hT hJ hc
    exact .cases _ _ _ _ _ h1 h2 hV h3 fun i a a' ha ha' => ih i a a' ha ha' e (szsA_sub hΓ _ a) hT hJ
      (by rw [← crA_add]; exact crA_le hc a)

theorem Fw.mono (h : Fw rrd V J Γ T cr c c') {Γ' : Szs} {T' : List FVarId} {cr' : Nat} (hΓ : ∀ q ∈ Γ, q ∈ Γ')
    (hT : ∀ x ∈ T, x ∈ T') (hc : cr ≤ cr') : Fw rrd V J Γ' T' cr' c c' :=
  h.up 0 hΓ hT (fun _ => Nat.le_refl _) hc

/-! ## `cases` with new code in the alternatives -/

theorem altKS_altWith (a : Alt .impure) (c : Code .impure) : altKS (RC.altWith a c) = altKS a := by
  cases a <;> first | rfl | (rename_i h; cases h)

theorem altKS_szs {a a' : Alt .impure} (h : altKS a' = altKS a) (Γ : Szs) (x : FVarId) : szsA Γ x a' = szsA Γ x a := by
  cases a <;> cases a' <;> simp_all [altKS, szsA, altTg]

theorem altKS_cr {a a' : Alt .impure} (h : altKS a' = altKS a) (cr : Nat) : crA cr a' = crA cr a := by
  have : altSz a' = altSz a := by cases a <;> cases a' <;> simp_all [altKS, altSz]
  unfold crA; rw [this]

theorem alts_map (G : Alt .impure → Code .impure) (cs : Cases .impure) :
    (Gate.mapAlts G cs).alts.toList = cs.alts.toList.map fun a => RC.altWith a (G a) := by
  unfold Gate.mapAlts; rw [RCPass.updateAlts_alts, Array.toList_map]

theorem map_get {α β : Type} {f : α → β} : ∀ {l l' : List α}, l'.map f = l.map f → ∀ (i : Nat) (a a' : α),
    l[i]? = some a → l'[i]? = some a' → f a' = f a := by
  intro l l' h i a a' h1 h2
  have := congrArg (fun m : List β => m[i]?) h
  simpa [h1, h2] using this

theorem Fw.mapAlts {cs cs' : Cases .impure} {G : Alt .impure → Code .impure} {Γ₂ : Szs} {T₂ : List FVarId} {cr₂ : Nat}
    (h : Fw rrd V J Γ T cr (.cases cs) (.cases cs'))
    (hG : ∀ a' ∈ cs'.alts.toList, ∀ c₀, Fw rrd V J (szsA Γ cs'.discr a') T (crA cr a') c₀ a'.getCode →
      Fw rrd V J' (szsA Γ₂ cs'.discr a') T₂ (crA cr₂ a') c₀ (G a')) :
    Fw rrd V J' Γ₂ T₂ cr₂ (.cases cs) (.cases (Gate.mapAlts G cs')) := by
  cases h with
  | cases _ _ _ _ _ h1 h2 hV h3 h4 =>
    refine .cases _ _ _ _ _ ((mapAlts_discr _ _).trans h1) h2 hV ?_ fun i a a' ha ha' => ?_
    · rw [alts_map, List.map_map, ← h3]
      exact List.map_congr_left fun a _ => altKS_altWith a _
    · rw [alts_map, List.getElem?_map] at ha'
      obtain ⟨a₁, h5, rfl⟩ := Option.map_eq_some_iff.1 ha'
      have hk := map_get h3 i a a₁ ha h5
      have := hG a₁ (List.mem_of_getElem? h5) a.getCode (by rw [altKS_szs hk, altKS_cr hk, h1]; exact h4 i a a₁ ha h5)
      rwa [altKS_szs hk, altKS_cr hk, h1, ← RCPass.altWith_getCode a₁ (G a₁)] at this

theorem Fw.cases_inv {c₀ : Code .impure} {cs' : Cases .impure} (h : Fw rrd V J Γ T cr c₀ (.cases cs')) :
    ∃ cs, c₀ = .cases cs := by
  cases h; exact ⟨_, rfl⟩

/-! ## The reuse -/

/-- Code that no pass treats and that is not in the fragment. -/
def OtherC : Code .impure → Prop
  | .uset .. | .sset .. | .unreach _ | .oset .. | .setTag .. | .del .. => True
  | _ => False

theorem Fw.not_other {c₀ : Code .impure} (h : Fw rrd V J Γ T cr c₀ c) : ¬ OtherC c := by
  cases h <;> exact id

/-- Induction on code, with one case for the code outside the fragment. -/
theorem code_ind' {m : Code .impure → Prop} (hl : ∀ d k, m k → m (.let d k))
    (hj : ∀ d k, m d.value → m k → m (.jp d k)) (hc : ∀ cs, (∀ a ∈ cs.alts.toList, m a.getCode) → m (.cases cs))
    (hi : ∀ x n cc pp k h, m k → m (.inc x n cc pp k h)) (hd : ∀ x n cc pp o k h, m k → m (.dec x n cc pp o k h))
    (hm : ∀ j as, m (.jmp j as)) (hr : ∀ x, m (.return x)) (ho : ∀ c, OtherC c → m c) : ∀ c, m c
  | .let d k => hl d k (code_ind' hl hj hc hi hd hm hr ho k)
  | .jp d k => hj d k (code_ind' hl hj hc hi hd hm hr ho d.value) (code_ind' hl hj hc hi hd hm hr ho k)
  | .cases cs => hc cs fun a ha => code_ind' hl hj hc hi hd hm hr ho a.getCode
  | .uset .. => ho _ trivial
  | .sset .. => ho _ trivial
  | .inc x n cc pp k h => hi x n cc pp k h (code_ind' hl hj hc hi hd hm hr ho k)
  | .dec x n cc pp o k h => hd x n cc pp o k h (code_ind' hl hj hc hi hd hm hr ho k)
  | .jmp j as => hm j as
  | .return x => hr x
  | .unreach _ => ho _ trivial
  | .oset .. => ho _ trivial
  | .setTag .. => ho _ trivial
  | .del .. => ho _ trivial
  | .fun _ _ h => by cases h
termination_by c => sizeOf c
decreasing_by
  all_goals first
    | (simp_wf <;> omega)
    | (have := sizeOf_value_lt d; simp_wf; omega)
    | (have := Array.sizeOf_lt_of_mem (Array.mem_toList_iff.1 ha); have := Alt.sizeOf_getCode_lt a
       have := Cases.sizeOf_alts_lt cs; simp_wf; omega)

theorem WIn.filter {w y : FVarId} (h : WIn rrd Γ T w) (hw : rrd = true → w ≠ y) :
    WIn rrd (Γ.filter fun q => q.1 != y) T w := by
  unfold WIn at h ⊢
  split
  · rename_i e; rw [if_pos e] at h; exact List.mem_filter.2 ⟨h, by simpa using hw e⟩
  · rename_i e; rw [if_neg e] at h; exact h

theorem WIn.szsL {w : FVarId} (h : WIn rrd Γ T w) (v : LetValue .impure) : WIn rrd (szsL Γ v) T w := by
  exact h.mono (fun q hq => szsL_mem hq) fun _ h => h

theorem WIn.szsA {w : FVarId} (h : WIn rrd Γ T w) (x : FVarId) (a : Alt .impure) : WIn rrd (szsA Γ x a) T w := by
  exact h.mono (fun q hq => szsA_mem hq) fun _ h => h

/-- The variable stays in scope in the body of a join point that does not bind it. -/
theorem WIn.params {w : FVarId} (h : WIn rrd Γ T w) {ps : List FVarId} (hw : rrd = true → w ∉ ps) :
    WIn rrd (Γ.filter fun q => !ps.contains q.1) T w := by
  unfold WIn at h ⊢
  split
  · rename_i e; rw [if_pos e] at h; exact List.mem_filter.2 ⟨h, by simpa using hw e⟩
  · rename_i e; rw [if_neg e] at h; exact h

theorem Fw.rrS (jr : Bool) (w : FVarId) (n : Nat) : ∀ (c : Code .impure) (B : List FVarId) {V : FVarId → Bool} {J : Crd} {Γ : Szs}
    {T : List FVarId} {cr : Nat} {c₀ : Code .impure}, (rrd = true → w ∉ binds c) → WIn rrd Γ T w →
      Fw rrd V J Γ T cr c₀ c → Fw rrd V J Γ T cr c₀ (RCB.rrS jr w n B c).1 := by
  refine code_ind' (fun d k ih => ?_) (fun d k ihb ih => ?_) (fun cs ih => ?_) (fun x n cc pp k h _ => ?_)
    (fun x n cc pp o k h _ => ?_) (fun j as => ?_) (fun x => ?_) fun c ho => ?_
  · intro B V J Γ T cr c₀ hb hw h
    rw [binds] at hb
    simp only [List.mem_cons, not_or] at hb
    have hb1 := fun e => (hb e).1
    have hb2 := fun e => (hb e).2
    rcases rrS_let jr w n B d k with e | ⟨ci, args, hv, rfl, hci, -, e⟩
    · rw [e]
      cases h with
      | tok _ _ _ _ _ _ m M as x h1 h2 h3 h4 h5 h6 =>
        exact .tok _ _ _ _ _ _ m M as x h1 h2 h3 h4 h5
          (ih B hb2 ((hw.filter hb1).mono (fun _ h => h) fun _ h => List.mem_cons_of_mem _ h) h6)
      | «let» _ _ _ d0 _ k0 _ h1 h2 h3 h4 hV h5 =>
        exact .let _ _ _ _ _ _ _ h1 h2 h3 h4 hV (ih B hb2 ((hw.szsL _).filter (h2 ▸ hb1)) h5)
    · rw [e]
      cases h with
      | tok _ _ _ _ _ _ m M as x h1 h2 h3 h4 h5 h6 => rw [hv] at h2; cases h2
      | «let» _ _ _ d0 _ k0 _ h1 h2 h3 h4 hV h5 =>
        rw [hv] at h3
        generalize hv0 : d0.value = v0 at h3
        cases h3 with
        | same _ h3 =>
          refine .let _ _ _ _ _ _ _ h1 h2 ?_ h4 hV h5
          rw [hv0]
          exact .reuse ci args _ w h3 (by simp) hw
  · intro B V J Γ T cr c₀ hb hw h
    rw [binds] at hb
    simp only [List.mem_cons, List.mem_append, not_or] at hb
    obtain ⟨b, hb', e⟩ := rrS_jp jr w n B d k
    rw [e]
    cases h with
    | jp _ _ _ m d0 _ k0 _ h1 h2 hV h3 h4 =>
      refine .jp _ _ _ m _ _ _ _ ((funWith_fvarId _ _).trans h1) ((jpParams_funWith _ _).trans h2) hV ?_
        (ih _ (fun e => (hb e).2.2.2) (hw.filter fun e => h1 ▸ (hb e).1) h4)
      rw [RCPass.funWith_value]
      rcases hb' with ⟨-, rfl⟩ | ⟨-, rfl⟩
      case inr => exact h3
      exact ihb B (fun e => (hb e).2.2.1) (hw.params fun e => h2 ▸ (hb e).2.1) h3
  · intro B V J Γ T cr c₀ hb hw h
    rw [rrS_cases]
    obtain ⟨cs0, rfl⟩ := h.cases_inv
    exact h.mapAlts fun a ha c₁ h1 => ih a ha B (fun e h2 => hb e (mem_binds_cases.2 ⟨a, ha, h2⟩)) (hw.szsA _ a) h1
  · intro B V J Γ T cr c₀ _ _ h; rw [RCB.rrS] <;> first | exact h | simp
  · intro B V J Γ T cr c₀ _ _ h; rw [RCB.rrS] <;> first | exact h | simp
  · intro B V J Γ T cr c₀ _ _ h; rw [RCB.rrS] <;> first | exact h | simp
  · intro B V J Γ T cr c₀ _ _ h; rw [RCB.rrS] <;> first | exact h | simp
  · intro B V J Γ T cr c₀ _ _ h; exact absurd ho h.not_other

end

/-! ## The reset -/

variable {rrd : RCB.RMode} {V : FVarId → Bool} {J J' : Crd} {Γ Γ' : Szs} {T T' : List FVarId} {cr cr' : Nat} {c c' : Code .impure}

/-- No token has a known field. -/
def NoTok (Γ : Szs) : Prop := ∀ q ∈ Γ, isTok q.1 = false

theorem NoTok.filter (h : NoTok Γ) (p : FVarId × Nat → Bool) : NoTok (Γ.filter p) := fun q hq =>
  h q (List.mem_filter.1 hq).1

theorem NoTok.szsA (h : NoTok Γ) {x : FVarId} (hx : isTok x = false) (a : Alt .impure) : NoTok (szsA Γ x a) := by
  intro q hq
  unfold RcRlink.szsA at hq
  split at hq
  · rcases List.mem_cons.1 hq with rfl | hq
    · exact hx
    · exact h q hq
  · exact h q hq

theorem NoTok.szsL (h : NoTok Γ) {v v' : LetValue .impure} (hv : LW rrd Γ T v v') : NoTok (szsL Γ v) := by
  intro q hq
  cases hv with
  | same _ hs =>
    cases v with
    | oproj i x _ =>
      rcases List.mem_cons.1 hq with rfl | hq
      · exact hs
      · exact h q hq
    | _ => exact h q hq
  | reuse => exact h q hq

theorem isTok_tokN (z : FVarId) : isTok (tokN z) = true := rfl

theorem isTok_eq (x : FVarId) : isTok x = tkB x := by
  obtain ⟨n⟩ := x
  cases n with
  | str p s =>
    show (s == "rcbw") = tkB ⟨.str p s⟩
    by_cases h : s = "rcbw"
    · subst h; exact beq_self_eq_true _
    · rw [beq_eq_false_iff_ne.2 h]
      unfold tkB
      split
      · rename_i h'; cases h'; exact absurd rfl h
      · rfl
  | anonymous => rfl
  | num p n => rfl

theorem tryReset_eq (z : FVarId) (n : Nat) (c : Code .impure) : RCB.tryReset false z n c rrd =
    if rrd.d then (RCB.rrS rrd.jp z n [] c).1 else
      if (RCB.rrS rrd.jp (tokN z) n [] c).2 then .let (resetD z n) (RCB.rrS rrd.jp (tokN z) n [] c).1 else c := by
  unfold RCB.tryReset; rfl

theorem Fw.tryReset {z : FVarId} {n : Nat} (hn : NoTok Γ) (hz : (z, 0) ∈ Γ) (hb : z ∉ binds c)
    (h : Fw rrd V J Γ T cr c' c) : Fw rrd V J Γ T (cr + 1) c' (RCB.tryReset false z n c rrd) := by
  have hs : ∀ q ∈ Γ, q ∈ Γ := fun _ h => h
  have ht : ∀ q ∈ T, q ∈ T := fun _ h => h
  rw [tryReset_eq]
  obtain ⟨rrd, jp⟩ := rrd
  cases rrd with
  | true =>
    rw [if_pos rfl]
    exact Fw.rrS jp z n c [] (fun _ => hb) (by unfold WIn; rw [if_pos rfl]; exact hz) (h.mono hs ht (Nat.le_succ _))
  | false =>
    rw [if_neg Bool.false_ne_true]
    split
    · refine .tok _ _ _ _ _ _ n 0 #[.fvar z] z rfl rfl rfl hz (fun i _ hb => by simp at hb) ?_
      refine Fw.rrS jp (tokN z) n c [] (fun e => by cases e) (by unfold WIn; rw [if_neg Bool.false_ne_true]; exact List.mem_cons_self)
        (h.mono (fun q hq => List.mem_filter.2 ⟨hq, ?_⟩) (fun _ h => List.mem_cons_of_mem _ h) (Nat.le_refl _))
      have := hn q hq
      simp only [bne_iff_ne, ne_eq]
      intro e
      rw [e] at this; cases this
    · exact h.mono hs ht (Nat.le_succ _)

/-- `J'` allows one reset more than `J` in the bodies in which `z` is free. -/
def CrZ (z : FVarId) (F : FVarId → List FVarId) (J J' : Crd) : Prop := ∀ j, J' j ≤ J j + if (F j).contains z then 1 else 0

theorem CrZ.one {z : FVarId} {F : FVarId → List FVarId} (h : CrZ z F J J') : ∀ j, J' j ≤ J j + 1 := fun j =>
  Nat.le_trans (h j) (Nat.add_le_add_left (by split <;> omega) _)

theorem CrZ.val {z : FVarId} {F : FVarId → List FVarId} (h : CrZ z F J J') (y : FVarId) : CrZ z F (upC J y 0) (upC J' y 0) := by
  intro j; unfold upC; split
  · exact Nat.zero_le _
  · exact h j

theorem CrZ.params {z : FVarId} {F : FVarId → List FVarId} (h : CrZ z F J J') (ps : List FVarId) :
    CrZ z F (zpC J ps) (zpC J' ps) := by
  intro j; unfold zpC; split
  · exact Nat.zero_le _
  · exact h j

theorem CrZ.jp {z : FVarId} {F : FVarId → List FVarId} (h : CrZ z F J J') (y : FVarId) (b : List FVarId) (m : Nat) :
    CrZ z (fun j => if j == y then b else F j) (upC J y m) (upC J' y (m + if b.contains z then 1 else 0)) := by
  intro j; unfold upC
  dsimp only
  split
  · exact Nat.le_refl _
  · exact h j

/-- **Code in which `z` is not free** needs no reset more: it jumps to no join point with `z` in the body. -/
theorem Fw.dead {z : FVarId} (h : Fw rrd V J Γ T cr c c') : ∀ {F : FVarId → List FVarId} {J' : Crd}, z ∉ RC.fv F c' →
    z ∉ binds c' → CrZ z F J J' → Fw rrd V J' Γ T cr c c' := by
  induction h with
  | ret Γ T cr x h hV => intro _ _ _ _ _; exact .ret _ _ _ _ h hV
  | jmp Γ T cr j as h1 h2 hV h3 =>
    intro F J' hz _ hJ
    rw [RC.fv, List.mem_append, not_or] at hz
    refine .jmp _ _ _ _ _ h1 h2 hV (Nat.le_trans (hJ j) ?_)
    rw [if_neg (by simpa using hz.2)]; exact h3
  | inc Γ T cr c k' x n cc pp h _ ih =>
    intro F J' hz hb hJ
    rw [RC.fv, List.mem_cons, not_or] at hz
    rw [Gate.binds] at hb
    exact .inc _ _ _ _ _ _ _ _ _ _ (ih hz.2 hb hJ)
  | dec Γ T cr c k' x n cc pp o h _ ih =>
    intro F J' hz hb hJ
    rw [RC.fv, List.mem_cons, not_or] at hz
    rw [Gate.binds] at hb
    exact .dec _ _ _ _ _ _ _ _ _ _ _ (ih hz.2 hb hJ)
  | tok Γ T cr c d' k' n M args x h1 h2 h3 h4 h5 _ ih =>
    intro F J' hz hb hJ
    rw [Gate.binds, List.mem_cons, not_or] at hb
    exact .tok _ _ _ _ _ _ n M args x h1 h2 h3 h4 h5 (ih (fun h => hz (mem_fv_let.2 (.inr ⟨h, hb.1⟩))) hb.2 hJ)
  | «let» Γ T cr d d' k k' h1 h2 h3 h4 hV _ ih =>
    intro F J' hz hb hJ
    rw [Gate.binds, List.mem_cons, not_or] at hb
    exact .let _ _ _ _ _ _ _ h1 h2 h3 h4 hV (ih (fun h => hz (mem_fv_let.2 (.inr ⟨h, hb.1⟩))) hb.2 (hJ.val _))
  | jp Γ T cr m d d' k k' h1 h2 hV hb0 _ ihb ihk =>
    intro F J' hz hb hJ
    rw [Gate.binds] at hb
    simp only [List.mem_cons, List.mem_append, not_or] at hb
    rw [fv_jp] at hz
    refine .jp _ _ _ (m + if (bodyFV F d').contains z then 1 else 0) _ _ _ _ h1 h2 hV ?_
      (ihk hz hb.2.2.2 (h1 ▸ hJ.jp d'.fvarId _ m))
    split
    · exact hb0.up 1 (fun _ h => h) (fun _ h => h) (hJ.params _).one (Nat.le_refl _)
    · rename_i h
      exact ihb (fun h' => h (List.contains_iff_mem.2 (mem_bodyFV.2 ⟨h', hb.2.1⟩))) hb.2.2.1 (hJ.params _)
  | cases Γ T cr cs cs' h1 h2 hV h3 _ ih =>
    intro F J' hz hb hJ
    refine .cases _ _ _ _ _ h1 h2 hV h3 fun i a a' ha ha' => ?_
    have hm := List.mem_of_getElem? ha'
    exact ih i a a' ha ha' (fun h => hz (mem_fv_cases.2 (.inr ⟨a', hm, h⟩))) (fun h => hb (mem_binds_cases.2 ⟨a', hm, h⟩)) hJ

/-- **The pass follows its input with one reset more**, for the code and for the bodies in which `z` is free. -/
theorem Fw.rrD {z : FVarId} {n : Nat} : ∀ (c : Code .impure) (F : FVarId → List FVarId) {V : FVarId → Bool} {J J' : Crd}
    {Γ : Szs} {T : List FVarId} {cr : Nat} {c₀ : Code .impure}, NoTok Γ → (z, 0) ∈ Γ → z ∉ binds c → CrZ z F J J' →
    Fw rrd V J Γ T cr c₀ c → Fw rrd V J' Γ T (cr + 1) c₀ (RCB.rrD false z n F rrd c) := by
  have hf : ∀ {Γ : Szs} {y : FVarId}, (z, 0) ∈ Γ → z ≠ y → (z, 0) ∈ Γ.filter fun q => q.1 != y := fun h hy =>
    List.mem_filter.2 ⟨h, by simpa using hy⟩
  have up : ∀ {F : FVarId → List FVarId} {V : FVarId → Bool} {J J' : Crd} {Γ : Szs} {T : List FVarId} {cr : Nat}
      {c c₀ : Code .impure}, CrZ z F J J' → Fw rrd V J Γ T cr c₀ c → Fw rrd V J' Γ T (cr + 1) c₀ c :=
    fun hJ h => h.up 1 (fun _ h => h) (fun _ h => h) hJ.one (Nat.le_refl _)
  have tr : ∀ {F : FVarId → List FVarId} {V : FVarId → Bool} {J J' : Crd} {Γ : Szs} {T : List FVarId} {cr : Nat}
      {c c₀ : Code .impure}, NoTok Γ → (z, 0) ∈ Γ → z ∉ binds c → CrZ z F J J' → Fw rrd V J Γ T cr c₀ c →
        z ∉ RC.fv F c → Fw rrd V J' Γ T (cr + 1) c₀ (RCB.tryReset false z n c rrd) :=
    fun hn hz hb hJ h hd => (h.dead hd hb hJ).tryReset hn hz hb
  refine code_ind' (fun d k ih => ?_) (fun d k ihb ih => ?_) (fun cs ih => ?_) (fun x n cc pp k h _ => ?_)
    (fun x n cc pp o k h _ => ?_) (fun j as => ?_) (fun x => ?_) fun c ho => ?_
  · intro F V J J' Γ T cr c₀ hn hz hb hJ h
    rw [RCB.rrD]
    split
    · exact up hJ h
    · split
      · rw [binds, List.mem_cons, not_or] at hb
        cases h with
        | tok _ _ _ _ _ _ m M as x h1 h2 h3 h4 h5 h6 =>
          exact .tok _ _ _ _ _ _ m M as x h1 h2 h3 h4 h5 (ih F (hn.filter _) (hf hz hb.1) hb.2 hJ h6)
        | «let» _ _ _ d0 _ k0 _ h1 h2 h3 h4 hV h5 =>
          refine .let _ _ _ _ _ _ _ h1 h2 h3 h4 hV
            (ih F ((hn.szsL h3).filter _) (hf ?_ (h2 ▸ hb.1)) hb.2 (hJ.val _) h5)
          exact szsL_mem hz
      · rename_i hd
        simp only [Bool.or_eq_true, List.contains_iff_mem, not_or] at hd
        exact tr hn hz hb hJ h fun h' => (mem_fv_let.1 h').elim hd.1 fun h' => hd.2 h'.1
  · intro F V J J' Γ T cr c₀ hn hz hb hJ h
    have hb0 := hb
    rw [binds] at hb
    simp only [List.mem_cons, List.mem_append, not_or] at hb
    rw [RCB.rrD]
    dsimp only
    split
    · rename_i hc
      split
      case isFalse => exact up hJ h
      cases h with
      | jp _ _ _ m d0 _ k0 _ h1 h2 hV h3 h4 =>
        have hJk := hJ.jp d.fvarId (bodyFV F d) m
        rw [show (bodyFV F d).contains z = true from hc] at hJk
        refine .jp _ _ _ (m + 1) _ _ _ _ ((funWith_fvarId _ _).trans h1) ((jpParams_funWith _ _).trans h2) hV ?_
          (ih _ (hn.filter _) (hf hz (h1 ▸ hb.1)) hb.2.2.2 (h1 ▸ hJk) h4)
        rw [RCPass.funWith_value]
        exact ihb F (hn.filter _) (List.mem_filter.2 ⟨hz, by simpa [← h2] using hb.2.1⟩) hb.2.2.1 (hJ.params _) h3
    · rename_i hc
      split
      · cases h with
        | jp _ _ _ m d0 _ k0 _ h1 h2 hV h3 h4 =>
          have hJk := hJ.jp d.fvarId (bodyFV F d) m
          rw [if_neg (show ¬ (bodyFV F d).contains z = true from hc)] at hJk
          refine .jp _ _ _ m _ _ _ _ h1 h2 hV (h3.dead (F := F) (fun h' => hc ?_) hb.2.2.1 (hJ.params _))
            (ih _ (hn.filter _) (hf hz (h1 ▸ hb.1)) hb.2.2.2 (h1 ▸ hJk) h4)
          exact List.contains_iff_mem.2 (mem_bodyFV.2 ⟨h', hb.2.1⟩)
      · rename_i hd
        refine tr hn hz hb0 hJ h fun h' => hd (Bool.or_eq_true_iff.2 (.inr ?_))
        rw [fv_jp] at h'
        exact List.contains_iff_mem.2 h'
  · intro F V J J' Γ T cr c₀ hn hz hb hJ h
    rw [RCB.rrD]
    split
    · rw [mapAlts_attach fun a => RCB.rrD false z n F rrd a.getCode]
      obtain ⟨cs0, rfl⟩ := h.cases_inv
      have hx : isTok cs.discr = false := by
        cases h with
        | cases _ _ _ _ _ h1 h2 => rw [h1]; exact h2
      refine h.mapAlts fun a ha c₁ h1 => ?_
      rw [crA_succ]
      exact ih a ha F (hn.szsA hx a) (szsA_mem hz) (fun h2 => hb (mem_binds_cases.2 ⟨a, ha, h2⟩)) hJ h1
    · rename_i hd
      exact tr hn hz hb hJ h (by simpa using fun h' => hd (Bool.or_eq_true_iff.2 (.inr h')))
  · intro F V J J' Γ T cr c₀ hn hz hb hJ h
    rw [RCB.rrD] <;> first | (split; exact up hJ h; rename_i hd; exact tr hn hz hb hJ h (by simpa using hd)) | simp
  · intro F V J J' Γ T cr c₀ hn hz hb hJ h
    rw [RCB.rrD] <;> first | (split; exact up hJ h; rename_i hd; exact tr hn hz hb hJ h (by simpa using hd)) | simp
  · intro F V J J' Γ T cr c₀ hn hz hb hJ h
    rw [RCB.rrD] <;> first | (split; exact up hJ h; rename_i hd; exact tr hn hz hb hJ h (by simpa using hd)) | simp
  · intro F V J J' Γ T cr c₀ hn hz hb hJ h
    rw [RCB.rrD] <;> first | (split; exact up hJ h; rename_i hd; exact tr hn hz hb hJ h (by simpa using hd)) | simp
  · intro F V J J' Γ T cr c₀ _ _ _ _ h; exact absurd ho h.not_other

/-! ## The reset/reuse pass -/

/-- The pass binds only token variables anew. -/
theorem Rr.binds {c c' : Code .impure} (h : Rr c c') : ∀ y ∈ binds c', y ∈ binds c ∨ ∃ z, y = tokN z := by
  induction h with
  | refl c => intro y h; exact .inl h
  | trans _ _ ih1 ih2 => intro y h; exact (ih2 y h).elim (ih1 y) .inr
  | «let» d k k' _ ih =>
    intro y h
    rw [Gate.binds, List.mem_cons] at h ⊢
    rcases h with h | h
    · exact .inl (.inl h)
    · exact (ih y h).imp .inr id
  | jp d b' k k' _ _ ihb ihk =>
    intro y h
    have e1 : (RC.funWith d b').fvarId = d.fvarId := by cases d; rfl
    have e2 : jpParams (RC.funWith d b') = jpParams d := by cases d; rfl
    rw [Gate.binds, e1, e2, RCPass.funWith_value] at h
    rw [Gate.binds]
    simp only [List.mem_cons, List.mem_append] at h ⊢
    rcases h with h | h | h | h
    · exact .inl (.inl h)
    · exact .inl (.inr (.inl h))
    · exact (ihb y h).imp (fun h => .inr (.inr (.inl h))) id
    · exact (ihk y h).imp (fun h => .inr (.inr (.inr h))) id
  | cases cs G _ ih =>
    intro y h
    obtain ⟨a', ha', h⟩ := mem_binds_cases.1 h
    obtain ⟨a, ha, rfl⟩ := mem_mapAlts.1 ha'
    rw [RCPass.altWith_getCode] at h
    exact (ih a ha y h).imp (fun h => mem_binds_cases.2 ⟨a, ha, h⟩) id
  | uset => intro y h; simp [Gate.binds] at h
  | sset => intro y h; simp [Gate.binds] at h
  | ins z n k _ _ =>
    intro y h
    rw [Gate.binds, List.mem_cons] at h
    exact h.elim (fun h => .inr ⟨z, h⟩) .inl
  | repl d k ci args w _ _ _ => intro y h; rw [Gate.binds] at h ⊢; exact .inl h

variable {Pg : IProg} {io : FVarId → Bool} {pf : Name → Option (List Bool)} {Cs Bs : List Name} {Δ : TEnv}

/-- A binder of typed code is new. -/
theorem DSynP.new (h : DSynP Pg io pf Cs Bs Δ c) : ∀ y ∈ Gate.binds c, Δ.find y = none := by
  have hc : ∀ {Δ : TEnv} {x y : FVarId} {t : RTy}, TEnv.find ((x, t) :: Δ) y = none → Δ.find y = none := by
    intro Δ x y t h
    rw [TEnv.find_cons] at h
    split at h
    · cases h
    · exact h
  have hp : ∀ {Δ : TEnv} {ps : List FVarId} {y : FVarId}, (tParams Δ ps).find y = none → Δ.find y = none := by
    intro Δ ps y h
    rw [tParams_find] at h
    split at h
    · cases h
    · exact h
  induction h with
  | ret => intro y h; simp [Gate.binds] at h
  | jmp => intro y h; simp [Gate.binds] at h
  | «let» Δ d k t _ _ hy _ _ ih =>
    intro y h
    rw [Gate.binds, List.mem_cons] at h
    exact h.elim (fun h => h ▸ hy) fun h => hc (ih y h)
  | casesO Δ cs _ _ _ ih =>
    intro y h; obtain ⟨a, ha, h⟩ := mem_binds_cases.1 h; exact ih a ha y h
  | casesS Δ cs w _ _ _ ih =>
    intro y h; obtain ⟨a, ha, h⟩ := mem_binds_cases.1 h; exact ih a ha y h
  | jp Δ d k ps _ _ _ _ hpn hj _ _ _ ihb ihk =>
    intro y h
    rw [Gate.binds] at h
    simp only [List.mem_cons, List.mem_append] at h
    rcases h with rfl | h | h | h
    · exact hj
    · exact hpn y h
    · exact hp (ihb y h)
    · exact ihk y h

theorem args_nt {args : Array (Arg .impure)} {xs : List FVarId} (ha : args.toList = xs.map Arg.fvar)
    (h : ∀ x ∈ xs, isTok x = false) : args.toList.all argNT = true := by
  rw [ha, List.all_map, List.all_eq_true]
  intro x hx
  simp [argNT, h x hx]

/-- A typed value has no token, and it calls no function that the compiler reserves. -/
theorem LetOK.sameV {v : LetValue .impure} {t : RTy} (h : LetOK Pg pf Cs Bs Δ v t)
    (hx : ∀ x, Δ.find x ≠ none → isTok x = false) (hf : ∀ f args, v = .fap f args → ¬ RtName f) : SameV v := by
  have some_ne : ∀ {x : FVarId} {t : RTy}, Δ.find x = some t → isTok x = false := fun h => hx _ (by rw [h]; simp)
  cases h with
  | oproj i x h => exact some_ne h
  | ctor ci args xs ha h => exact args_nt ha fun x hx => some_ne (h x hx)
  | ctor0 ci args ha => exact args_nt (xs := []) ha (by simp)
  | erased => trivial
  | lit n => trivial
  | slit l => trivial
  | call f args xs fd ps fl ha h => exact ⟨args_nt ha fun x hx => some_ne (h x hx), hf _ _ rfl⟩
  | prim f args xs ps _ ha _ h => exact ⟨args_nt ha fun x hm => hx x (mem_of_map_find h x hm), hf _ _ rfl⟩
  | pap g args xs fd ps ha h => exact args_nt ha fun x hx => some_ne (h x hx)
  | app g y hg hy => exact ⟨some_ne hg, args_nt (xs := [y]) rfl (by simpa using some_ne hy)⟩

/-- The targets of the jumps. -/
def jumps : Code .impure → List FVarId
  | .let _ k => jumps k
  | .jp d k => jumps d.value ++ jumps k
  | .cases cs => cs.alts.attach.toList.flatMap fun ⟨a, _⟩ => jumps a.getCode
  | .jmp j _ => [j]
  | _ => []
termination_by c => sizeOf c
decreasing_by
  · simp_wf; omega
  · simp_wf; cases d; simp [FunDecl.value]; omega
  · simp_wf; omega
  · rename_i hm
    have := Array.sizeOf_lt_of_mem hm; have := Alt.sizeOf_getCode_lt a
    have := Cases.sizeOf_alts_lt cs; simp_wf; omega

/-- The variables of a typing context are values. -/
def valV (Δ : TEnv) : FVarId → Bool := fun x => (Δ.find x).isSome

theorem valV_iff {x : FVarId} : valV Δ x = true ↔ Δ.find x ≠ none := by
  unfold valV; cases Δ.find x <;> simp

theorem valV_cons (y : FVarId) (t : RTy) : valV ((y, t) :: Δ) = upV (valV Δ) y := by
  funext x
  unfold valV upV
  rw [TEnv.find_cons]
  by_cases h : y = x
  · simp [h]
  · simp [h, show ¬ x = y from fun e => h e.symm]

theorem valV_params (ps : List FVarId) : valV (tParams Δ ps) = upVs (valV Δ) ps := by
  funext x
  unfold valV upVs
  rw [tParams_find]
  by_cases h : x ∈ ps <;> simp [h]

theorem upC_noC (y : FVarId) : upC noC y 0 = noC := by funext x; simp [upC, noC]

/-- **The reset/reuse pass follows its input.** No join point of the source needs a reset. -/
theorem Fw.rrCode {isObj : FVarId → Bool} (hd : DSynP Pg io pf Cs Bs Δ c) : ∀ (J : FVarId → List FVarId),
    (∀ x, Δ.find x ≠ none → isTok x = false) → (∀ x ∈ Gate.binds c, isTok x = false) →
    (∀ j ∈ jumps c, isTok j = false) → (∀ f ∈ RCB.callees c, ¬ RtName f) →
    Fw rrd (valV Δ) noC [] [] 0 c (RCB.rrCode false isObj J rrd c) := by
  have hcs : ∀ {Δ : TEnv} {cs : Cases .impure} (J : FVarId → List FVarId), Δ.find cs.discr ≠ none →
      (∀ x, Δ.find x ≠ none → isTok x = false) → (∀ a ∈ cs.alts.toList, DSynP Pg io pf Cs Bs Δ a.getCode) →
      (∀ a ∈ cs.alts.toList, Fw rrd (valV Δ) noC [] [] 0 a.getCode (RCB.rrCode false isObj J rrd a.getCode)) →
      Fw rrd (valV Δ) noC [] [] 0 (.cases cs) (RCB.rrCode false isObj J rrd (.cases cs)) := by
    intro Δ cs J hx h1 hty h
    rw [rrCode_cases]
    refine .cases _ _ _ _ _ (mapAlts_discr _ _) (h1 _ hx) (valV_iff.2 hx) ?_ fun i a a' ha ha' => ?_
    · rw [alts_map, List.map_map]; exact List.map_congr_left fun a _ => altKS_altWith a _
    · rw [alts_map, List.getElem?_map, ha] at ha'
      cases ha'
      have hm := List.mem_of_getElem? ha
      have h0 := h a hm
      have hup : ∀ {Γ : Szs} {cr : Nat}, Fw rrd (valV Δ) noC Γ [] cr a.getCode (RCB.rrCode false isObj J rrd a.getCode) :=
        h0.mono (fun q hq => by cases hq) (fun _ h => h) (Nat.zero_le _)
      rw [RCPass.altWith_getCode]
      unfold rrAlt
      dsimp only
      split
      · rename_i n hn
        split
        · obtain ⟨h2, h3⟩ : szsA [] cs.discr a = [(cs.discr, 0)] ∧ crA 0 a = 0 + 1 := by
            unfold RCB.altObjSize at hn
            split at hn
            · split at hn
              · rename_i h
                simp only [Bool.and_eq_true, decide_eq_true_eq] at h
                refine ⟨by simp [szsA, altTg, h.2], ?_⟩
                unfold crA altSz
                rw [if_neg (by omega)]
              · cases hn
            · cases hn
          rw [h2, h3]
          refine Fw.rrD _ J (fun q hq => ?_) List.mem_cons_self (fun hb => ?_) (fun j => Nat.zero_le _) hup
          · rw [List.mem_singleton.1 hq]; exact h1 _ hx
          · rcases (rr_rrCode isObj J a.getCode).binds _ hb with h4 | ⟨z, h4⟩
            · exact hx (DSynP.new (hty a hm) _ h4)
            · have := h1 _ hx; rw [h4] at this; cases this
        · exact hup
      · exact hup
  induction hd with
  | ret Δ x hx =>
    intro J h1 _ _ _
    have hx' : Δ.find x ≠ none := by rw [hx]; simp
    rw [RCB.rrCode] <;> first | exact .ret _ _ _ _ (h1 x hx') (valV_iff.2 hx') | simp
  | jmp Δ j args xs ha hx =>
    intro J h1 _ h3 _
    have h := args_nt ha fun x h => h1 x (by rw [hx x h]; simp)
    have hV : ∀ x ∈ RC.argsVars args, valV Δ x = true := fun x h =>
      valV_iff.2 (by rw [hx x (argsVars_fvar ha h)]; simp)
    rw [RCB.rrCode] <;> first | exact .jmp _ _ _ _ _ (h3 j (by simp [jumps])) h hV (Nat.zero_le _) | simp
  | «let» Δ d k t hv hty hy hio _ ih =>
    intro J h1 h2 h3 h4
    rw [Gate.binds] at h2
    rw [jumps] at h3
    rw [RCB.callees] at h4
    have ht := h2 _ List.mem_cons_self
    rw [RCB.rrCode]
    refine .let _ _ _ _ _ _ _ ht rfl (.same _ (LetOK.sameV hv h1 fun f args e => ?_)) (fun i h e => ?_)
      (fun x h => valV_iff.2 (LetOK.vars hv x h)) (valV_cons (Δ := Δ) d.fvarId t ▸ (upC_noC d.fvarId).symm ▸
        (ih J (fun x hx => ?_) (fun y h => h2 y (List.mem_cons_of_mem _ h)) h3
        fun f h => h4 f (List.mem_append_right _ h)).mono (fun q hq => by cases hq) (fun _ h => h) (Nat.le_refl _))
    · exact h4 f (List.mem_append_left _ (by rw [e]; exact List.mem_singleton.2 rfl))
    · exact LetOK.vars hv d.fvarId (by rw [e]; exact List.mem_singleton.2 rfl) hy
    · by_cases e : d.fvarId = x
      · exact e ▸ ht
      · refine h1 x fun h => hx ?_
        rw [TEnv.find_cons, if_neg (by simpa using e)]; exact h
  | casesO Δ cs hx _ hty ih =>
    intro J h1 h2 h3 h4
    refine hcs J (by rw [hx]; simp) h1 hty fun a ha => ih a ha J h1 (fun y h => h2 y (mem_binds_cases.2 ⟨a, ha, h⟩))
      (fun j h => h3 j ?_) fun f h => h4 f ?_
    · rw [jumps]; exact mem_flatMap_alts.2 ⟨a, ha, h⟩
    · rw [RCB.callees]; exact mem_flatMap_alts.2 ⟨a, ha, h⟩
  | casesS Δ cs w hx _ hty ih =>
    intro J h1 h2 h3 h4
    refine hcs J (by rw [hx]; simp) h1 hty fun a ha => ih a ha J h1 (fun y h => h2 y (mem_binds_cases.2 ⟨a, ha, h⟩))
      (fun j h => h3 j ?_) fun f h => h4 f ?_
    · rw [jumps]; exact mem_flatMap_alts.2 ⟨a, ha, h⟩
    · rw [RCB.callees]; exact mem_flatMap_alts.2 ⟨a, ha, h⟩
  | jp Δ d k ps hps hpo hnd hpio hpn hj hu _ _ ihb ihk =>
    intro J h1 h2 h3 h4
    rw [Gate.binds] at h2
    simp only [List.mem_cons, List.mem_append] at h2
    rw [jumps] at h3
    rw [RCB.callees] at h4
    rw [RCB.rrCode]
    refine .jp _ _ _ 0 _ _ _ _ (by cases d; rfl) (by cases d; rfl) (by simp [valV, hj]) ?_
      ((upC_noC d.fvarId).symm ▸
        (ihk _ h1 (fun y h => h2 y (.inr (.inr (.inr h)))) (fun j h => h3 j (List.mem_append_right _ h))
        fun f h => h4 f (List.mem_append_right _ h)).mono (fun q hq => by cases hq) (fun _ h => h) (Nat.le_refl _))
    rw [RCPass.funWith_value, zpC_noC, ← valV_params]
    refine (ihb J (fun x hx => ?_) (fun y h => h2 y (.inr (.inr (.inl h)))) (fun j h => h3 j (List.mem_append_left _ h))
        fun f h => h4 f (List.mem_append_left _ h)).mono (fun q hq => by cases hq) (fun _ h => h) (Nat.le_refl _)
    by_cases e : x ∈ jpParams d
    · exact h2 x (.inr (.inl e))
    · refine h1 x fun h => hx ?_
      rw [tParams_find, if_neg e]; exact h

/-! ## The counting pass -/

/-- **`inc` and `dec` change nothing.** -/
theorem Fw.of_erase : ∀ (c : Code .impure) {V : FVarId → Bool} {J : Crd} {Γ : Szs} {T : List FVarId} {cr : Nat}
    {c₀ : Code .impure}, Fw rrd V J Γ T cr c₀ (RC.eraseRC c) → Fw rrd V J Γ T cr c₀ c := by
  refine code_ind' (fun d k ih => ?_) (fun d k ihb ih => ?_) (fun cs ih => ?_) (fun x n cc pp k h ih => ?_)
    (fun x n cc pp o k h ih => ?_) (fun j as => ?_) (fun x => ?_) fun c ho => ?_
  · intro V J Γ T cr c₀ h
    rw [RCPass.eraseRC_let] at h
    cases h with
    | tok _ _ _ _ _ _ m M as x h1 h2 h3 h4 h5 h6 => exact .tok _ _ _ _ _ _ m M as x h1 h2 h3 h4 h5 (ih h6)
    | «let» _ _ _ d0 _ k0 _ h1 h2 h3 h4 hV h5 => exact .let _ _ _ _ _ _ _ h1 h2 h3 h4 hV (ih h5)
  · intro V J Γ T cr c₀ h
    rw [RCPass.eraseRC_jp] at h
    cases h with
    | jp _ _ _ m d0 _ k0 _ h1 h2 hV h3 h4 =>
      rw [RCPass.funWith_value] at h3
      exact .jp _ _ _ m _ _ _ _ (.trans (by cases d; rfl) h1) (.trans (by cases d; rfl) h2) hV (ihb h3) (ih h4)
  · intro V J Γ T cr c₀ h
    rw [eraseRC_mapAlts] at h
    cases h with
    | cases _ _ _ cs0 _ h1 h2 hV h3 h4 =>
      rw [alts_map, List.map_map] at h3
      refine .cases _ _ _ _ _ ((mapAlts_discr _ _).symm.trans h1) h2 hV ?_ fun i a a' ha ha' => ?_
      · rw [← h3]; exact List.map_congr_left fun a _ => (altKS_altWith a _).symm
      · refine ih a' (List.mem_of_getElem? ha') ?_
        have := h4 i a _ ha (by rw [alts_map, List.getElem?_map, ha']; rfl)
        rwa [RCPass.altWith_getCode] at this
  · intro V J Γ T cr c₀ h; rw [RCPass.eraseRC_inc] at h; exact .inc _ _ _ _ _ _ _ _ _ _ (ih h)
  · intro V J Γ T cr c₀ h; rw [RCPass.eraseRC_dec] at h; exact .dec _ _ _ _ _ _ _ _ _ _ _ (ih h)
  · intro V J Γ T cr c₀ h; rwa [RCPass.eraseRC_jmp] at h
  · intro V J Γ T cr c₀ h; rwa [RCPass.eraseRC_return] at h
  · intro V J Γ T cr c₀ h
    refine absurd ?_ h.not_other
    cases c <;> first | exact absurd ho id | (rw [RC.eraseRC] <;> first | trivial | simp)

/-! ## The masked resets -/

theorem skName_reset {n n' M : Nat} (h : skName (.reset n' M) = RCB.resetName n) : n' = n ∧ M = 0 := by
  change (if M = 0 then RCB.resetName n' else RCB.resetMName n' M) = _ at h
  split at h
  · rename_i e
    simp only [RCB.resetName, Name.num.injEq, true_and] at h
    exact ⟨h, e⟩
  · simp [RCB.resetName, RCB.resetMName] at h

theorem Fw.blk {x : FVarId} {d : LetDecl .impure} {k : Code .impure} {n M : Nat} {args : Array (Arg .impure)}
    (hv : d.value = .fap (RCB.resetName n) args) (ha : args.toList = [.fvar x]) (hM : M ≠ 0) :
    ∀ (l : List PB) (is : List Nat) {V : FVarId → Bool} {J : Crd} {Γ : Szs} {T : List FVarId} {cr : Nat}
      {c₀ : Code .impure}, PRel x l is → (∀ i, M.testBit i = true → (x, i + 1) ∈ Γ ∨ i ∈ is) →
      Fw rrd V J Γ T cr c₀ (blkI l (.let d k)) → Fw rrd V J Γ T cr c₀ (blkP l (.let (maskD d n M args) k))
  | [], is, V, J, Γ, T, cr, c₀, hl, hb, h => by
    cases hl
    rw [blkI] at h
    rw [blkP]
    cases h with
    | tok _ _ _ _ _ _ m M' as y h1 h2 h3 h4 h5 h6 =>
      rw [hv] at h2
      injection h2 with e1 e2
      obtain ⟨rfl, -⟩ := skName_reset e1.symm
      subst e2
      rw [ha] at h3
      cases h3
      refine .tok _ _ _ _ _ _ m M args x h1 ?_ ha h4 (fun i _ hi => (hb i hi).resolve_right (by simp)) h6
      show LetValue.fap _ _ = _
      rw [show skName (.reset m M) = RCB.resetMName m M from skName_mask (q := (m, M)) hM]
    | «let» _ _ _ d0 _ k0 _ h1 h2 h3 h4 _ h5 =>
      rw [hv] at h3
      generalize d0.value = v0 at h3
      cases h3 with
      | same _ h3 => exact absurd (.inl ⟨n, rfl⟩) h3.2
  | (d1, cc, pp) :: l, is, V, J, Γ, T, cr, c₀, hl, hb, h => by
    cases hl with
    | cons h0 hl =>
      rename_i i is
      obtain ⟨hh, h0⟩ := h0
      dsimp only at h0
      rw [blkI] at h
      rw [blkP]
      cases h with
      | tok _ _ _ _ _ _ m M' as y h1 h2 => rw [h0] at h2; cases h2
      | «let» _ _ _ d0 _ k0 _ h1 h2 h3 h4 hV h5 =>
        have e : d0.value = .oproj i x hh := by
          rw [h0] at h3
          generalize d0.value = v0 at h3
          cases h3 with
          | same => rfl
        have hx : x ≠ d0.fvarId := by rintro rfl; exact h4 i hh e
        refine .let _ _ _ _ _ _ _ h1 h2 h3 h4 hV (Fw.blk hv ha hM l is hl (fun j hj => ?_) ?_)
        · have hin : ∀ {j : Nat}, (x, j + 1) ∈ szsL Γ d0.value →
              (x, j + 1) ∈ (szsL Γ d0.value).filter fun q => q.1 != d0.fvarId := fun h =>
            List.mem_filter.2 ⟨h, by simpa using hx⟩
          rcases hb j hj with h | h
          · exact .inl (hin (szsL_mem h))
          · rcases List.mem_cons.1 h with rfl | h
            · refine .inl (hin ?_); rw [e]; exact List.mem_cons_self
            · exact .inr h
        · cases h5 with
          | inc _ _ _ _ _ _ _ _ _ _ h5 => exact h5

/-- **The masked resets and the marked tail calls** follow the same source. -/
theorem Fw.rm {Y : List FVarId} (hr : Rm Y c c') : ∀ {V : FVarId → Bool} {J : Crd} {Γ : Szs} {T : List FVarId} {cr : Nat}
    {c₀ : Code .impure}, Fw rrd V J Γ T cr c₀ c → Fw rrd V J Γ T cr c₀ c' := by
  induction hr with
  | refl c => intro _ _ _ _ _ _ h; exact h
  | trans _ _ ih1 ih2 => intro _ _ _ _ _ _ h; exact ih2 (ih1 h)
  | «let» d k k' _ _ ih =>
    intro V J Γ T cr c₀ h
    cases h with
    | tok _ _ _ _ _ _ m M as x h1 h2 h3 h4 h5 h6 => exact .tok _ _ _ _ _ _ m M as x h1 h2 h3 h4 h5 (ih h6)
    | «let» _ _ _ d0 _ k0 _ h1 h2 h3 h4 hV h5 => exact .let _ _ _ _ _ _ _ h1 h2 h3 h4 hV (ih h5)
  | letInc d y N cc pp k k' hh _ ih =>
    intro V J Γ T cr c₀ h
    have hi : ∀ {V : FVarId → Bool} {J : Crd} {Γ : Szs} {T : List FVarId} {cr : Nat} {c₀ : Code .impure},
        Fw rrd V J Γ T cr c₀ (.inc y N cc pp k hh) → Fw rrd V J Γ T cr c₀ (.inc y N cc pp k' hh) := by
      intro V J Γ T cr c₀ h
      cases h with
      | inc _ _ _ _ _ _ _ _ _ _ h => exact .inc _ _ _ _ _ _ _ _ _ _ (ih h)
    cases h with
    | tok _ _ _ _ _ _ m M as x h1 h2 h3 h4 h5 h6 => exact .tok _ _ _ _ _ _ m M as x h1 h2 h3 h4 h5 (hi h6)
    | «let» _ _ _ d0 _ k0 _ h1 h2 h3 h4 hV h5 => exact .let _ _ _ _ _ _ _ h1 h2 h3 h4 hV (hi h5)
  | inc y N cc pp k k' hh _ ih =>
    intro V J Γ T cr c₀ h
    cases h with
    | inc _ _ _ _ _ _ _ _ _ _ h => exact .inc _ _ _ _ _ _ _ _ _ _ (ih h)
  | dec y N cc pp o k k' hh _ ih =>
    intro V J Γ T cr c₀ h
    cases h with
    | dec _ _ _ _ _ _ _ _ _ _ _ h => exact .dec _ _ _ _ _ _ _ _ _ _ _ (ih h)
  | jp d b' k k' _ _ ihb ihk =>
    intro V J Γ T cr c₀ h
    cases h with
    | jp _ _ _ m d0 _ k0 _ h1 h2 hV h3 h4 =>
      exact .jp _ _ _ m _ _ _ _ (.trans (by cases d; rfl) h1) (.trans (by cases d; rfl) h2) hV
        (by rw [RCPass.funWith_value]; exact ihb h3) (ihk h4)
  | cases cs G _ ih =>
    intro V J Γ T cr c₀ h
    obtain ⟨cs0, rfl⟩ := h.cases_inv
    exact h.mapAlts fun a ha c₁ h1 => ih a ha h1
  | uset => intro _ _ _ _ _ _ h; cases h
  | sset => intro _ _ _ _ _ _ h; cases h
  | mask l is d k n M x args ha hl hp _ _ hM hv _ =>
    intro V J Γ T cr c₀ h
    refine Fw.blk hv ha (fun h0 => ?_) l is hp (fun i hi => .inr ?_) h
    · match l, is, hp, hl with
      | _ :: _, i :: is, _, _ => have := hM i; rw [h0] at this; simp at this
    · rw [hM i] at hi; exact of_decide_eq_true hi
  | tail d x f args _ =>
    intro V J Γ T cr c₀ h
    unfold RC.mkInc
    cases h with
    | tok _ _ _ _ _ _ m M as x h1 h2 h3 h4 h5 h6 =>
      exact .tok _ _ _ _ _ _ m M as x h1 h2 h3 h4 h5 (.inc _ _ _ _ _ _ _ _ _ _ h6)
    | «let» _ _ _ d0 _ k0 _ h1 h2 h3 h4 hV h5 =>
      exact .let _ _ _ _ _ _ _ h1 h2 h3 h4 hV (.inc _ _ _ _ _ _ _ _ _ _ h5)

end PureVeir.Proof.RcMain.Gate
