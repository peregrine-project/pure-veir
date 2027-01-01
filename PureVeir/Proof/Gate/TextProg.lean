module

public import PureVeir.Proof.Gate.TextComm
public import PureVeir.Proof.Gate.EmitAll
import all PureVeir.Compiler.RC
import all PureVeir.Compiler.RCReuse
import all PureVeir.Compiler.ArrMain
import all Lean.Compiler.LCNF.Basic

/-!
# Every join point of the counted program has a jump

The class asks that every join point is used (`usesJ`) and that the alternatives of a `cases` have distinct tags. `JU.fw`:
the passes keep both. `ProgOK.ju`: so the counted program of the class has them.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Gate

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Compiler.Uniq PureVeir.Proof
open PureVeir.Proof.RcRlink (Kd cntOf altKS Szs)
open PureVeir.Proof.RcMain.Live.Reu (Sk isTok)
open PureVeir.Proof.RcMain.ArrF (arrMem)

variable {j : FVarId} {c c' : Code .impure}

theorem HitJ.of_uses (j : FVarId) : ∀ c : Code .impure, usesJ j c = true → HitJ j c := by
  refine code_ind' (fun d k ih h => ?_) (fun d k ih1 ih2 h => ?_) (fun cs ih h => ?_) (fun x n cc pp k h _ h1 => ?_)
    (fun x n cc pp o k h _ h1 => ?_) (fun i as h => ?_) (fun x h => ?_) fun c ho h => ?_
  · rw [usesJ] at h; exact .let _ _ (ih h)
  · rw [usesJ, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne] at h
    exact h.2.elim (fun h1 => .jpk _ _ h.1 (ih2 h1)) fun h1 => .jpv _ _ h.1 (ih1 h1)
  · rw [usesJ_cases, List.any_eq_true] at h
    obtain ⟨a, ha, h1⟩ := h
    exact .cases _ a ha (ih a ha h1)
  · rw [usesJ] at h1 <;> first | cases h1 | simp
  · rw [usesJ] at h1 <;> first | cases h1 | simp
  · rw [usesJ, beq_iff_eq] at h; subst h; exact .jmp _
  · rw [usesJ] at h; cases h
  · cases c <;> first | exact absurd ho id | (rw [usesJ] at h <;> first | cases h | simp)

/-- The source has a jump for every join point, and distinct tags. -/
theorem JU.of_syn {Pg : IProg} {io : FVarId → Bool} {pf : Name → Option (List Bool)} {Cs Bs : List Name} {Γ : TEnv}
    (h : DSynP Pg io pf Cs Bs Γ c) : distC c = true → JU c := by
  induction h with
  | ret Γ x _ => intro _; exact .ret x
  | «let» Γ d k t _ _ _ _ _ ih => intro hd; rw [distC] at hd; exact .let _ _ (ih hd)
  | casesO Γ cs _ _ _ ih | casesS Γ cs w _ _ _ ih =>
    intro hd
    obtain ⟨h1, h2⟩ := distC_cases hd
    refine .cases cs h1 fun a ha => ih a ha ?_
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    simpa using h2 i (by simpa using hi)
  | jp Γ d k ps _ _ _ _ _ _ hu _ _ ih1 ih2 =>
    intro hd
    rw [distC, Bool.and_eq_true] at hd
    exact .jp _ _ (.of_uses _ _ hu) (ih1 hd.2) (ih2 hd.1)
  | jmp Γ j args xs _ _ => intro _; exact .jmp j args

/-! ## The passes -/

theorem ks_tag {a a' : Alt .impure} (h : altKS a' = altKS a) : ctorTag? a' = ctorTag? a := by
  cases a with
  | alt _ _ _ hh => cases hh
  | ctorAlt i k =>
    cases a' with
    | alt _ _ _ hh => cases hh
    | ctorAlt i' k' => simp only [altKS, Option.some.injEq, Prod.mk.injEq] at h; simp [ctorTag?, h.1]
    | default k' => simp [altKS] at h
  | default k =>
    cases a' with
    | alt _ _ _ hh => cases hh
    | ctorAlt i' k' => simp [altKS] at h
    | default k' => rfl

theorem ks_tags {l l' : List (Alt .impure)} (h : l'.map altKS = l.map altKS) : l'.map ctorTag? = l.map ctorTag? := by
  induction l generalizing l' with
  | nil => cases l' with
    | nil => rfl
    | cons => simp at h
  | cons a l ih => cases l' with
    | nil => simp at h
    | cons a' l' =>
      rw [List.map_cons, List.map_cons, List.cons.injEq] at h
      rw [List.map_cons, List.map_cons, ks_tag h.1, ih h.2]

theorem HitJ.fw {rrd : Bool} {V : FVarId → Bool} {J : RcRlink.Crd} {Γ : Szs} {T : List FVarId} {cr : Nat}
    (h : Fw rrd V J Γ T cr c c') : HitJ j c → HitJ j c' := by
  induction h with
  | ret => exact id
  | jmp => exact id
  | inc Γ T cr c k' x n cc pp h _ ih => intro h1; exact .inc _ _ _ _ _ _ (ih h1)
  | dec Γ T cr c k' x n cc pp o h _ ih => intro h1; exact .dec _ _ _ _ _ _ _ (ih h1)
  | tok Γ T cr c d' k' n M args x _ _ _ _ _ _ ih => intro h1; exact .let _ _ (ih h1)
  | «let» Γ T cr d d' k k' _ _ _ _ _ _ ih => intro h1; cases h1 with | «let» _ _ h1 => exact .let _ _ (ih h1)
  | jp Γ T cr m d d' k k' h1 _ _ _ _ ih1 ih2 =>
    intro h2
    cases h2 with
    | jpk _ _ h3 h4 => exact .jpk _ _ (by rw [h1]; exact h3) (ih2 h4)
    | jpv _ _ h3 h4 => exact .jpv _ _ (by rw [h1]; exact h3) (ih1 h4)
  | cases Γ T cr cs cs' _ _ _ h3 _ ih =>
    intro h4
    cases h4 with
    | cases _ a ha h5 =>
      obtain ⟨i, hi⟩ := List.getElem?_of_mem ha
      have h6 := congrArg (·[i]?) h3
      simp only [List.getElem?_map, hi, Option.map_some] at h6
      obtain ⟨a', ha', -⟩ := Option.map_eq_some_iff.1 h6
      exact .cases _ a' (List.mem_of_getElem? ha') (ih i a a' hi ha' h5)

/-- **The passes keep the jumps and the tags.** -/
theorem JU.fw {rrd : Bool} {V : FVarId → Bool} {J : RcRlink.Crd} {Γ : Szs} {T : List FVarId} {cr : Nat}
    (h : Fw rrd V J Γ T cr c c') : JU c → JU c' := by
  induction h with
  | ret => exact id
  | jmp => exact id
  | inc Γ T cr c k' x n cc pp h _ ih => intro h1; exact .inc _ _ _ _ _ _ (ih h1)
  | dec Γ T cr c k' x n cc pp o h _ ih => intro h1; exact .dec _ _ _ _ _ _ _ (ih h1)
  | tok Γ T cr c d' k' n M args x _ _ _ _ _ _ ih => intro h1; exact .let _ _ (ih h1)
  | «let» Γ T cr d d' k k' _ _ _ _ _ _ ih => intro h1; cases h1 with | «let» _ _ h1 => exact .let _ _ (ih h1)
  | jp Γ T cr m d d' k k' h1 _ _ _ h2 ih1 ih2 =>
    intro h3
    cases h3 with | jp _ _ h4 h5 h6 => exact .jp _ _ (by rw [h1]; exact h4.fw h2) (ih1 h5) (ih2 h6)
  | cases Γ T cr cs cs' _ _ _ h3 _ ih =>
    intro h4
    cases h4 with
    | cases _ h5 h6 =>
      refine .cases _ (by rw [ks_tags h3]; exact h5) fun a' ha' => ?_
      obtain ⟨i, hi⟩ := List.getElem?_of_mem ha'
      have h7 := congrArg (·[i]?) h3
      simp only [List.getElem?_map, hi, Option.map_some] at h7
      obtain ⟨a, ha, -⟩ := Option.map_eq_some_iff.1 h7.symm
      exact ih i a a' ha hi (h6 a (List.mem_of_getElem? ha))

/-- **The counted program has a jump for every join point.** -/
theorem ProgOK.ju {Es : List MemCall} {Ds : List (Decl .impure)} {root : Name} {Bs : List Name} {K : Kd} (hp : K.projB = true)
    (h : ProgOK Es Ds root Bs K.rrd) (hj : JmpOK Ds) : ∀ d ∈ (cntX Es Ds root K).dr, JU (bodyD d) := by
  intro d' hd'
  rw [h.dr_eq hp] at hd'
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hd'
  exact (JU.of_syn (h.decl d hd).syn (h.dist d hd)).fw (h.follows hj hd)

end PureVeir.Proof.RcMain.Gate
