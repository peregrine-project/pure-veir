import PureVeirTest.GuardNonVacuity

/-!
# Deep first-class values (`useAll_t`)

`DeepFC`: first-class, and so are the fields of constructors and the fixed arguments of partial
applications. `Rv` implies it (`rv_deep`), and the evaluation of code without join points keeps
it, given that the callees return such values on such arguments at smaller fuel
(`evalLet_deep`, `applyVal_deep`, `evalCode_deep`).
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof Veir Veir.Data

namespace PureVeirTest.GuardNonVacuity

/-- First-class, and so are the fields of constructors and the arguments of partial
    applications, recursively. -/
def DeepFC : IVal → Prop
  | .jp .. => False
  | .ctor _ os _ => ∀ o ∈ os, DeepFC o
  | .pap _ us => ∀ u ∈ us, DeepFC u
  | _ => True

theorem DeepFC.fc {v : IVal} (h : DeepFC v) : IVal.FirstClass v := by
  cases v <;> simp_all [DeepFC, IVal.FirstClass]

mutual
theorem rObj_deep {R : RtCtx} [NoKinds R] {m : MemoryState} : ∀ (v : IVal) (a : Nat), RObj R m v a → DeepFC v
  | .erased, _, _ => by simp [DeepFC]
  | .num _, _, _ => by simp [DeepFC]
  | .str _, _, h => by simp [RObj] at h
  | .ctor i os sc, a, h => by
    rw [RObj_ctorN] at h
    rcases h with ⟨-, -, -, rfl, -⟩ | ⟨-, -, -, hf, -⟩
    · simp [DeepFC]
    · rw [DeepFC]; exact rFields_deep os _ hf
  | .pap f us, a, h => by
    rw [RObj] at h
    rw [DeepFC]; exact rFields_deep us _ h.2.1
  | .jp .., _, h => by simp [RObj] at h

theorem rFields_deep {R : RtCtx} [NoKinds R] {m : MemoryState} : ∀ (vs : List IVal) (a : Nat),
    RFields R m vs a → ∀ v ∈ vs, DeepFC v
  | [], _, _ => by simp
  | v :: vs, a, h => by
    rw [RFields] at h
    obtain ⟨⟨q, -, hr⟩, hs⟩ := h
    have h1 := rObj_deep v q hr
    have h2 := rFields_deep vs _ hs
    intro u hu
    rcases List.mem_cons.mp hu with h | hu
    · rw [h]; exact h1
    · exact h2 u hu
end

theorem rv_deep {R : RtCtx} [NoKinds R] {m : MemoryState} {t : RTy} {v : IVal} {rv : RuntimeValue}
    (h : Rv R m t v rv) : DeepFC v := by
  cases v
  case ctor i os sc =>
    cases t <;> cases rv <;> try simp [Rv] at h
    rename_i p; cases p <;> simp [Rv] at h ⊢; exact rObj_deep _ _ h
  case pap f us =>
    cases t <;> cases rv <;> try simp [Rv] at h
    rename_i p; cases p <;> simp [Rv] at h ⊢; exact rObj_deep _ _ h
  case jp =>
    cases t <;> cases rv <;> try simp [Rv] at h
    rename_i p; cases p <;> simp [Rv] at h ⊢; exact rObj_deep _ _ h
  all_goals simp [DeepFC]

theorem rvListT_deep {R : RtCtx} [NoKinds R] {m : MemoryState} {ts : List RTy} {vs : List IVal}
    {rvs : List RuntimeValue} (h : RvListT R m ts vs rvs) : ∀ v ∈ vs, DeepFC v := by
  intro v hv
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
  exact rv_deep (h.2.2 j hj (by rw [← h.1]; exact hj) (by rw [h.2.1]; exact hj))

/-! ## Deep first-class values along the evaluation of code without join points -/

def EnvDeep (ρ : IEnv) : Prop := ∀ x v, ρ.find? x = some v → DeepFC v

/-- Code without join points, jumps and scalar stores. -/
def noJpB : Code .impure → Bool
  | .let _ k => noJpB k
  | .cases cs => (List.finRange cs.alts.size).all fun j => noJpB cs.alts[j].getCode
  | .return _ => true
  | .unreach _ => true
  | _ => false
termination_by c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals first | omega | (apply sizeOf_alt_lt)

theorem noJpB_alt {cs : Cases .impure} (h : noJpB (.cases cs) = true) {t : Nat}
    {code : Code .impure} (hc : altForTag cs.alts.toList t = some code) : noJpB code = true := by
  obtain ⟨a, ha, rfl⟩ := altForTag_mem hc
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
  rw [noJpB] at h
  have hj' : j < cs.alts.size := by simpa using hj
  have := List.all_eq_true.mp h ⟨j, hj'⟩ (List.mem_finRange _)
  simpa using this

def CallDeep (Pg : IProg) (n : Nat) : Prop :=
  ∀ g vs w, callDecl Pg n g vs = .ok w → (∀ u ∈ vs, DeepFC u) → DeepFC w

theorem res_bind_ok {α β : Type} {x : PureVeir.Res α} {f : α → PureVeir.Res β} {b : β}
    (h : x.bind f = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | ok a => exact ⟨a, rfl, h⟩
  | stuck => cases h
  | timeout => cases h

theorem applyVal_deep {Pg : IProg} : ∀ n, (∀ m < n, CallDeep Pg m) →
    ∀ v vs w, applyVal Pg n v vs = .ok w → DeepFC v → (∀ u ∈ vs, DeepFC u) → DeepFC w
  | 0, _, v, vs, w, h, _, _ => by simp [applyVal] at h
  | n + 1, IH, v, [], w, h, hv, _ => by
    have := applyVal_nil_ok h; subst this; exact hv
  | n + 1, IH, v, x :: xs, w, h, hv, hvs => by
    cases v with
    | pap f us =>
      simp only [applyVal] at h
      split at h
      · rename_i ar har
        have hall : ∀ u ∈ us ++ x :: xs, DeepFC u := by
          intro u hu
          rcases List.mem_append.mp hu with hu | hu
          · rw [DeepFC] at hv; exact hv u hu
          · exact hvs u hu
        split at h
        · cases h; rw [DeepFC]; exact hall
        · obtain ⟨r, hr, h⟩ := res_bind_ok h
          have hrd := IH n (Nat.lt_succ_self n) f _ r hr
            (fun u hu => hall u (List.mem_of_mem_take hu))
          exact applyVal_deep n (fun m hm => IH m (by omega)) r _ w h hrd
            (fun u hu => hall u (List.mem_of_mem_drop hu))
      · cases h
    | _ => simp [applyVal] at h

theorem argVals_deep {ρ : IEnv} (henv : EnvDeep ρ) {args : Array (Arg .impure)} {vs : List IVal}
    (h : argVals ρ args = .ok vs) : ∀ u ∈ vs, DeepFC u := by
  intro u hu
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hu
  obtain ⟨hl, hg⟩ := argVals_get h
  have hk' : k < args.size := by rw [← hl]; exact hk
  have ha := hg k hk' hk
  revert ha
  cases args[k] with
  | fvar x =>
    intro ha
    simp only [argVal] at ha
    cases hx : IEnv.find? ρ x with
    | none => rw [hx] at ha; simp [PureVeir.Res.ofOption] at ha
    | some u' =>
      rw [hx] at ha; simp [PureVeir.Res.ofOption] at ha
      rw [← ha]; exact henv x u' hx
  | erased => intro ha; simp [argVal] at ha; rw [← ha]; simp [DeepFC]
  | type _ => intro ha; simp [argVal] at ha; rw [← ha]; simp [DeepFC]

theorem evalLet_deep {Pg : IProg} {n : Nat} (IH : ∀ m < n, CallDeep Pg m) {ρ : IEnv}
    (henv : EnvDeep ρ) {lv : LetValue .impure} {w : IVal} (h : evalLet Pg n ρ lv = .ok w) :
    DeepFC w := by
  match n, lv, h with
  | 0, _, h => simp [evalLet] at h
  | n + 1, .lit l, h => simp [evalLet] at h; subst h; cases l <;> simp [litVal, DeepFC]
  | n + 1, .erased, h => simp [evalLet] at h; subst h; simp [DeepFC]
  | n + 1, .ctor i args _, h =>
    simp only [evalLet] at h
    obtain ⟨vs, hvs, h⟩ := res_bind_ok h
    split at h
    · cases h; rw [DeepFC]; exact argVals_deep henv hvs
    · cases h
  | n + 1, .oproj i x _, h =>
    simp only [evalLet] at h
    split at h
    · rename_i ci os sc hx
      have hd := henv x _ hx
      rw [DeepFC] at hd
      cases ho : os[i]? with
      | none => rw [ho] at h; simp [PureVeir.Res.ofOption] at h
      | some u =>
        rw [ho] at h; simp [PureVeir.Res.ofOption] at h
        rw [← h]; exact hd u (List.mem_of_getElem? ho)
    · cases h
  | n + 1, .uproj i x _, h =>
    simp only [evalLet, scalarAt] at h
    split at h
    · rename_i ci os sc hx
      cases hf : sc.find? (·.1 == i) with
      | none => rw [hf] at h; simp [PureVeir.Res.ofOption] at h
      | some p => rw [hf] at h; simp [PureVeir.Res.ofOption] at h; rw [← h]; simp [DeepFC]
    · cases h
  | n + 1, .sproj m off x _, h =>
    simp only [evalLet, scalarAt] at h
    split at h
    · rename_i ci os sc hx
      cases hf : sc.find? (·.1 == m + off) with
      | none => rw [hf] at h; simp [PureVeir.Res.ofOption] at h
      | some p => rw [hf] at h; simp [PureVeir.Res.ofOption] at h; rw [← h]; simp [DeepFC]
    · cases h
  | n + 1, .fap f args _, h =>
    simp only [evalLet] at h
    obtain ⟨vs, hvs, h⟩ := res_bind_ok h
    exact IH n (Nat.lt_succ_self n) f vs w h (argVals_deep henv hvs)
  | n + 1, .pap f args _, h =>
    simp only [evalLet] at h
    obtain ⟨vs, hvs, h⟩ := res_bind_ok h
    split at h
    · split at h
      · cases h; rw [DeepFC]; exact argVals_deep henv hvs
      · cases h
    · cases h
  | n + 1, .fvar f args, h =>
    simp only [evalLet] at h
    obtain ⟨vs, hvs, h⟩ := res_bind_ok h
    split at h
    · rename_i v hv
      exact applyVal_deep n (fun m hm => IH m (by omega)) v vs w h (henv f v hv)
        (argVals_deep henv hvs)
    · cases h
  | n + 1, .const .., h => simp [evalLet] at h
  | n + 1, .proj .., h => simp [evalLet] at h

theorem envDeep_cons {ρ : IEnv} (h : EnvDeep ρ) {x : FVarId} {v : IVal} (hv : DeepFC v) :
    EnvDeep ((x, v) :: ρ) := by
  intro y u hu
  by_cases hxy : x = y
  · subst hxy; rw [find_cons_eq] at hu; cases hu; exact hv
  · rw [find_cons_ne hxy] at hu; exact h y u hu

theorem evalCode_deep {Pg : IProg} : ∀ n, (∀ m < n, CallDeep Pg m) →
    ∀ (ρ : IEnv) (c : Code .impure) (w : IVal), EnvDeep ρ → noJpB c = true →
      evalCode Pg n ρ c = .ok w → DeepFC w
  | 0, _, ρ, c, w, _, _, h => by simp [evalCode] at h
  | n + 1, IH, ρ, .let d k, w, henv, hnj, h => by
    obtain ⟨n', v, hn, hl, hk⟩ := evalCode_let_inv h
    cases hn
    rw [noJpB] at hnj
    exact evalCode_deep n (fun m hm => IH m (by omega)) _ k w
      (envDeep_cons henv (evalLet_deep (fun m hm => IH m (by omega)) henv hl)) hnj hk
  | n + 1, IH, ρ, .cases cs, w, henv, hnj, h => by
    obtain ⟨kf, v, t, code, hn, -, -, halt, hc⟩ := evalCode_cases_inv h
    cases hn
    exact evalCode_deep n (fun m hm => IH m (by omega)) ρ code w henv (noJpB_alt hnj halt) hc
  | n + 1, IH, ρ, .return x, w, henv, _, h => henv x w (evalCode_ret h)
  | n + 1, IH, ρ, .unreach _, w, _, _, h => by simp [evalCode] at h
  | n + 1, IH, ρ, .jp _ _, w, _, hnj, _ => by simp [noJpB] at hnj
  | n + 1, IH, ρ, .jmp _ _, w, _, hnj, _ => by simp [noJpB] at hnj
  | n + 1, IH, ρ, .sset .., w, _, hnj, _ => by simp [noJpB] at hnj
  | n + 1, IH, ρ, .uset .., w, _, hnj, _ => by simp [noJpB] at hnj
  | n + 1, IH, ρ, .inc .., w, _, hnj, _ => by simp [noJpB] at hnj
  | n + 1, IH, ρ, .dec .., w, _, hnj, _ => by simp [noJpB] at hnj

end PureVeirTest.GuardNonVacuity
