module

public import PureVeir.Proof.Gate.Move
import all PureVeir.Compiler.RC
import all PureVeir.Compiler.RCBorrow
import all Lean.Compiler.LCNF.Basic

/-!
# The ownership check depends on the program only through the called names

`ownB_congr`: `Reu.ownB` accepts code in the program `Q` if it accepts it in `P` and the two agree on the names
that the code calls: the signature, the kind (declaration or builtin), the meaning as a reset or a reuse, the
ownership flags.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Gate

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler
open PureVeir.Proof.RcMain.Live.Bor (takeL rdB pfT stepO lbC initK)
open PureVeir.Proof.RcMain.Live.Reu (Sp spOf rdV stepZ zsOf resetO reuseO isObjTy ownB JCtx)

/-- What two programs have in common for a call of `f`. -/
structure CallEq (P Q : IProg) (sp sp' : Name → Option Sp) (F F' : Name → List Bool) (Bs Bs' : List Name)
    (f : Name) : Prop where
  spe : sp' f = sp f
  sig : sigO Q f = sigO P f
  dec : (Q.decl? f).isSome = (P.decl? f).isSome
  fl : sp f = none → (P.decl? f).isSome = true → F' f = F f
  bs : P.decl? f = none → f ∈ Bs → f ∈ Bs'

variable {Cs Bs Cs' Bs' : List Name} {P Q : IProg} {F F' : Name → List Bool} {Y : List FVarId}
  {sp sp' : Name → Option Sp} {Γ : TEnv} {O V : List FVarId} {W : List (FVarId × Nat)}

/-- The name that a value calls or stores in a closure. -/
def refV : LetValue .impure → List Name
  | .fap f _ _ | .pap f _ _ => [f]
  | _ => []

theorem callees_let {d : LetDecl .impure} {k : Code .impure} : RCB.callees (.let d k) = refV d.value ++ RCB.callees k := by
  rw [RCB.callees]; rfl

theorem isSome_none {α : Type} {a b : Option α} (h : a.isSome = b.isSome) (hb : b = none) : a = none := by
  subst hb; simpa using h

theorem isSome_some {α : Type} {a b : Option α} (h : a.isSome = b.isSome) {x : α} (hb : b = some x) :
    ∃ y, a = some y := by
  subst hb; exact Option.isSome_iff_exists.1 (by simpa using h)

theorem letT_congr {v : LetValue .impure} {t : RTy}
    (h : ∀ f ∈ refV v, CallEq P Q sp sp' F F' Bs Bs' f) (hC : ∀ f args hh, v = .pap f args hh → f ∈ Cs → f ∈ Cs')
    (ht : letT P (pfT P) Cs Bs Γ v = some t) : letT Q (pfT Q) Cs' Bs' Γ v = some t := by
  cases v with
  | fap f args =>
    have hf := h f (List.mem_singleton.2 rfl)
    simp only [letT] at ht ⊢
    split at ht
    · split at ht
      · rename_i fd hd
        obtain ⟨fd', hd'⟩ := isSome_some hf.dec hd
        rw [hd']
        simp only [pfT, hd, hd', hf.sig, Option.map_some] at ht ⊢
        exact ht
      · rename_i hd
        have hd' := isSome_none hf.dec hd
        rw [hd']
        simp only [pfT, hd, hd', Option.map_none] at ht ⊢
        split at ht
        · split at ht
          · rename_i hc
            cases ht
            rw [if_pos]
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hc ⊢
            exact ⟨⟨hc.1.1, hf.bs hd hc.1.2⟩, hc.2⟩
          · cases ht
        · cases ht
    · cases ht
  | pap f args =>
    have hf := h f (List.mem_singleton.2 rfl)
    simp only [letT, hf.sig] at ht ⊢
    split at ht
    · split at ht
      · rename_i hc
        cases ht
        rw [if_pos]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc ⊢
        exact ⟨⟨hc.1.1, hC f args _ rfl hc.1.2⟩, hc.2⟩
      · cases ht
    · cases ht
  | _ => exact ht

theorem rdV_congr {v : LetValue .impure} (h : ∀ f ∈ refV v, CallEq P Q sp sp' F F' Bs Bs' f) :
    rdV Q Γ Y O V v = rdV P Γ Y O V v := by
  cases v with
  | fap f args => simp only [rdV, (h f (List.mem_singleton.2 rfl)).dec]
  | _ => rfl

theorem stepO_congr {v : LetValue .impure} {y : FVarId} {t : RTy}
    (h : ∀ f ∈ refV v, CallEq P Q sp sp' F F' Bs Bs' f) (hs : spOf sp v = none) :
    stepO Q F' Y O V y v t = stepO P F Y O V y v t := by
  cases v with
  | fap f args =>
    have hf := h f (List.mem_singleton.2 rfl)
    simp only [stepO]
    cases hd : P.decl? f with
    | none => rw [isSome_none hf.dec hd]
    | some fd =>
      obtain ⟨fd', hd'⟩ := isSome_some hf.dec hd
      rw [hd', hf.fl hs (by rw [hd]; rfl)]
  | _ => rfl

theorem spOf_congr {v : LetValue .impure} (h : ∀ f ∈ refV v, CallEq P Q sp sp' F F' Bs Bs' f) :
    spOf sp' v = spOf sp v := by
  cases v with
  | fap f args => exact (h f (List.mem_singleton.2 rfl)).spe
  | _ => rfl

theorem resetO_congr {v : LetValue .impure} {y : FVarId} {n M σ δ : Nat} {Z : List (FVarId × FVarId × Nat)}
    (h : ∀ f ∈ refV v, CallEq P Q sp sp' F F' Bs Bs' f) :
    resetO Q Y Γ O V W Z σ δ n M y v = resetO P Y Γ O V W Z σ δ n M y v := by
  cases v with
  | fap f args => simp only [resetO, (h f (List.mem_singleton.2 rfl)).sig]
  | _ => rfl

theorem reuseO_congr {v : LetValue .impure} {y : FVarId} {n σ δ : Nat}
    (h : ∀ f ∈ refV v, CallEq P Q sp sp' F F' Bs Bs' f) :
    reuseO Q Y Γ O V W σ δ n y v = reuseO P Y Γ O V W σ δ n y v := by
  cases v with
  | fap f args => simp only [reuseO, (h f (List.mem_singleton.2 rfl)).sig]
  | _ => rfl

theorem mem_callees_cases {cs : Cases .impure} {f : Name} {a : Alt .impure} (ha : a ∈ cs.alts)
    (h : f ∈ RCB.callees a.getCode) : f ∈ RCB.callees (.cases cs) := by
  rw [RCB.callees]
  exact List.mem_flatMap.2 ⟨⟨a, ha⟩, Array.mem_toList_iff.2 (Array.mem_attach _ _), h⟩

theorem mem_papNames_cases {cs : Cases .impure} {f : Name} {a : Alt .impure} (ha : a ∈ cs.alts)
    (h : f ∈ RCB.papNames a.getCode) : f ∈ RCB.papNames (.cases cs) := by
  rw [RCB.papNames]
  exact List.mem_flatMap.2 ⟨⟨a, ha⟩, Array.mem_toList_iff.2 (Array.mem_attach _ _), h⟩

/-- **The check in two programs that agree on the called names.** -/
theorem ownB_congr : ∀ (c : Code .impure) {K : JCtx} {Γ : TEnv} {O V : List FVarId} {W : List (FVarId × Nat)}
    {Z : List (FVarId × FVarId × Nat)} {σ δ : Nat}, (∀ f ∈ RCB.callees c, CallEq P Q sp sp' F F' Bs Bs' f) →
    (∀ f ∈ RCB.papNames c, f ∈ Cs → f ∈ Cs') →
    ownB P F Cs Bs sp Y K Γ O V W Z σ δ c = true → ownB Q F' Cs' Bs' sp' Y K Γ O V W Z σ δ c = true
  | .return x, _, _, _, _, _, _, _, _, _, _, h => by rw [ownB] at h ⊢; exact h
  | .jmp j args, _, _, _, _, _, _, _, _, _, _, h => by rw [ownB] at h ⊢; exact h
  | .inc x N cc pp k _, K, Γ, O, V, W, Z, σ, δ, hc, hp, h => by
    rw [RCB.callees] at hc
    rw [RCB.papNames] at hp
    rw [ownB] at h ⊢
    simp only [Bool.and_eq_true] at h ⊢
    exact ⟨h.1, ownB_congr k hc hp h.2⟩
  | .dec x N cc pp o k _, K, Γ, O, V, W, Z, σ, δ, hc, hp, h => by
    rw [RCB.callees] at hc
    rw [RCB.papNames] at hp
    rw [ownB] at h ⊢
    simp only [Bool.and_eq_true] at h ⊢
    refine ⟨h.1, ?_⟩
    have h2 := h.2
    split at h2
    · simp only [Bool.and_eq_true] at h2 ⊢
      exact ⟨h2.1, ownB_congr k hc hp h2.2⟩
    · split at h2
      · exact ownB_congr k hc hp h2
      · cases h2
  | .let d k, K, Γ, O, V, W, Z, σ, δ, hc, hp, h => by
    rw [callees_let] at hc
    have hv : ∀ f ∈ refV d.value, CallEq P Q sp sp' F F' Bs Bs' f := fun f hf => hc f (List.mem_append_left _ hf)
    have hk : ∀ f ∈ RCB.callees k, CallEq P Q sp sp' F F' Bs Bs' f := fun f hf => hc f (List.mem_append_right _ hf)
    rw [RCB.papNames] at hp
    have hpk : ∀ f ∈ RCB.papNames k, f ∈ Cs → f ∈ Cs' := fun f hf => hp f (List.mem_append_right _ hf)
    rw [ownB] at h ⊢
    rw [spOf_congr hv]
    split at h
    · simp only [Bool.and_eq_true] at h ⊢
      refine ⟨h.1, ?_⟩
      have h2 := h.2
      rw [resetO_congr hv]
      split at h2
      · exact ownB_congr k hk hpk h2
      · cases h2
    · simp only [Bool.and_eq_true] at h ⊢
      refine ⟨h.1, ?_⟩
      have h2 := h.2
      rw [reuseO_congr hv]
      split at h2
      · exact ownB_congr k hk hpk h2
      · cases h2
    · rename_i hsp
      split at h
      · rename_i t t' ht ht'
        rw [letT_congr hv (fun f args hh e hf => hp f (List.mem_append_left _ (by
          rw [e]; exact List.mem_singleton.2 rfl)) hf) ht, ht']
        dsimp only
        rw [rdV_congr hv, stepO_congr hv hsp]
        simp only [Bool.and_eq_true] at h ⊢
        refine ⟨h.1, ?_⟩
        have h5 := h.2
        split at h5
        · simp only [Bool.and_eq_true] at h5 ⊢
          refine ⟨h5.1, ?_⟩
          have h6 := h5.2
          split at h6
          · split at h6
            · rename_i x N cc pp k' _
              simp only [Bool.and_eq_true] at h6 ⊢
              rw [RCB.callees] at hk
              rw [RCB.papNames] at hpk
              exact ⟨h6.1, ownB_congr k' hk hpk h6.2⟩
            · cases h6
          · exact ownB_congr k hk hpk h6
        · cases h5
      · cases h
  | .cases cs, K, Γ, O, V, W, Z, σ, δ, hc, hp, h => by
    rw [ownB] at h ⊢
    simp only [Bool.and_eq_true] at h ⊢
    refine ⟨h.1, List.all_eq_true.2 fun a ha => ?_⟩
    have := List.all_eq_true.1 h.2 a ha
    obtain ⟨a, ham⟩ := a
    exact ownB_congr a.getCode (fun f hf => hc f (mem_callees_cases ham hf)) (fun f hf => hp f (mem_papNames_cases ham hf)) this
  | .jp d k, K, Γ, O, V, W, Z, σ, δ, hc, hp, h => by
    rw [RCB.callees] at hc
    rw [RCB.papNames] at hp
    rw [ownB] at h ⊢
    simp only [Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1.1, ownB_congr d.value (fun f hf => hc f (List.mem_append_left _ hf))
      (fun f hf => hp f (List.mem_append_left _ hf)) h.1.2⟩,
      ownB_congr k (fun f hf => hc f (List.mem_append_right _ hf)) (fun f hf => hp f (List.mem_append_right _ hf)) h.2⟩
  | .unreach _, _, _, _, _, _, _, _, _, _, _, h => by simp [ownB] at h
  | .uset .., _, _, _, _, _, _, _, _, _, _, h => by simp [ownB] at h
  | .sset .., _, _, _, _, _, _, _, _, _, _, h => by simp [ownB] at h
  | .oset .., _, _, _, _, _, _, _, _, _, _, h => by simp [ownB] at h
  | .setTag .., _, _, _, _, _, _, _, _, _, _, h => by simp [ownB] at h
  | .del .., _, _, _, _, _, _, _, _, _, _, h => by simp [ownB] at h
  | .fun .., _, _, _, _, _, _, _, _, _, _, h => by simp [ownB] at h
termination_by c => sizeOf c
decreasing_by
  all_goals first
    | (simp_wf <;> omega)
    | (have := sizeOf_value_lt d; simp_wf; omega)
    | (have := Array.sizeOf_lt_of_mem ham; have := Alt.sizeOf_getCode_lt a
       have := Cases.sizeOf_alts_lt cs; simp_wf; omega)
    | (subst_vars; simp_wf <;> omega)

end PureVeir.Proof.RcMain.Gate
