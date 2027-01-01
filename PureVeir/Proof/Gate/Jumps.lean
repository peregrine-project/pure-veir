module

public import PureVeir.Proof.Gate.ArrCode
import all PureVeir.Compiler.RC
import all PureVeir.Compiler.RCReuse
import all Lean.Compiler.LCNF.Basic

/-!
# Jumps with the right number of arguments

`arC K c`: each jump of `c` goes to a join point in scope and has as many arguments as the join point has parameters. `K` gives
the number of parameters of the join points in scope; a variable with the same name hides a join point. The emitter refuses
a program without this property, and no check of the gate asks for it. `arC_outD`: `uqP` and `subD e` keep the property.
`arC_fw`: code that follows such code has it.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Gate

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Compiler.Uniq
open PureVeir.Proof.RcRlink (altKS Szs)
open PureVeir.Proof.RcMain.Live.Reu (isTok)

/-- The join points in scope, with the number of their parameters. -/
abbrev JAr := FVarId → Option Nat

/-- The variables `xs` hide join points. -/
def JAr.off (K : JAr) (xs : List FVarId) : JAr := fun i => if xs.contains i then none else K i

/-- A new join point `j` with `a` parameters. -/
def JAr.on (K : JAr) (j : FVarId) (a : Nat) : JAr := fun i => if i == j then some a else K i

mutual
/-- Each jump goes to a join point in scope, with as many arguments as the join point has parameters. -/
def arC (K : JAr) : Code .impure → Bool
  | .let d k => arC (K.off [d.fvarId]) k
  | .jp (.mk j _ ps _ v) k => arC (K.off (ps.toList.map (·.fvarId))) v && arC (K.on j ps.size) k
  | .cases (.mk _ _ _ alts) => arAs K alts
  | .jmp j as => decide (K j = some as.size)
  | .inc _ _ _ _ k _ => arC K k
  | .dec _ _ _ _ _ k _ => arC K k
  | _ => true

def arAs (K : JAr) : Array (Alt .impure) → Bool
  | ⟨l⟩ => arAl K l

def arAl (K : JAr) : List (Alt .impure) → Bool
  | [] => true
  | a :: l => arA K a && arAl K l

def arA (K : JAr) : Alt .impure → Bool
  | .ctorAlt _ c _ => arC K c
  | .default c => arC K c
  | .alt _ _ _ _ => false
end

variable {K K' : JAr}

theorem arA_code : ∀ a : Alt .impure, arA K a = arC K a.getCode
  | .ctorAlt _ _ _ => by rw [arA]; rfl
  | .default _ => by rw [arA]; rfl
  | .alt _ _ _ h => by cases h

theorem arAl_iff : ∀ l : List (Alt .impure), arAl K l = true ↔ ∀ a ∈ l, arC K a.getCode = true
  | [] => by rw [arAl]; simp
  | a :: l => by rw [arAl, Bool.and_eq_true, arA_code, arAl_iff l, List.forall_mem_cons]

theorem arC_cases {cs : Cases .impure} : arC K (.cases cs) = true ↔ ∀ a ∈ cs.alts.toList, arC K a.getCode = true := by
  obtain ⟨_, _, _, ⟨l⟩⟩ := cs
  rw [arC, arAs]
  exact arAl_iff l

theorem arC_jp {d : FunDecl .impure} {k : Code .impure} :
    arC K (.jp d k) = true ↔ arC (K.off (jpParams d)) d.value = true ∧ arC (K.on d.fvarId d.params.size) k = true := by
  obtain ⟨j, b, ps, t, v⟩ := d
  rw [arC, Bool.and_eq_true]
  exact Iff.rfl

theorem off_some {xs : List FVarId} {i : FVarId} {a : Nat} : K.off xs i = some a ↔ i ∉ xs ∧ K i = some a := by
  unfold JAr.off
  by_cases h : i ∈ xs <;> simp [h]

theorem on_some {j i : FVarId} {n a : Nat} : K.on j n i = some a ↔ (i = j ∧ n = a) ∨ (i ≠ j ∧ K i = some a) := by
  unfold JAr.on
  by_cases h : i = j <;> simp [h]

/-! ## Larger scopes -/

theorem off_mono {xs : List FVarId} {i : FVarId} {a : Nat} (h : K i = some a → K' i = some a) :
    K.off xs i = some a → K'.off xs i = some a := fun h1 => off_some.2 ⟨(off_some.1 h1).1, h (off_some.1 h1).2⟩

theorem on_mono {j i : FVarId} {n a : Nat} (h : K i = some a → K' i = some a) :
    K.on j n i = some a → K'.on j n i = some a := fun h1 => on_some.2 ((on_some.1 h1).imp id fun h2 => ⟨h2.1, h h2.2⟩)

mutual
/-- Only the join points that the code names count. -/
theorem arC_mono (K K' : JAr) : ∀ c : Code .impure, (∀ i a, occC i c = true → K i = some a → K' i = some a) →
    arC K c = true → arC K' c = true
  | .let d k, h, hc => by
    rw [arC] at hc ⊢
    exact arC_mono _ _ k (fun i a hi => off_mono (h i a (by rw [occC, hi, Bool.or_true]))) hc
  | .jp (.mk j b ps t v) k, h, hc => by
    rw [arC, Bool.and_eq_true] at hc ⊢
    exact ⟨arC_mono _ _ v (fun i a hi => off_mono (h i a (by rw [occC, hi, Bool.true_or]))) hc.1,
      arC_mono _ _ k (fun i a hi => on_mono (h i a (by rw [occC, hi, Bool.or_true]))) hc.2⟩
  | .cases (.mk _ _ _ alts), h, hc => by
    rw [arC] at hc ⊢
    exact arAs_mono _ _ alts (fun i a hi => h i a (by rw [occC, hi, Bool.or_true])) hc
  | .jmp j as, h, hc => by
    rw [arC, decide_eq_true_eq] at hc ⊢
    exact h j _ (by rw [occC, beq_self_eq_true, Bool.true_or]) hc
  | .inc _ _ _ _ k _, h, hc => by
    rw [arC] at hc ⊢; exact arC_mono _ _ k (fun i a hi => h i a (by rw [occC, hi, Bool.or_true])) hc
  | .dec _ _ _ _ _ k _, h, hc => by
    rw [arC] at hc ⊢; exact arC_mono _ _ k (fun i a hi => h i a (by rw [occC, hi, Bool.or_true])) hc
  | .return _, _, _ => by rw [arC] <;> simp
  | .unreach _, _, _ => by rw [arC] <;> simp
  | .uset .., _, _ => by rw [arC] <;> simp
  | .sset .., _, _ => by rw [arC] <;> simp
  | .oset .., _, _ => by rw [arC] <;> simp
  | .setTag .., _, _ => by rw [arC] <;> simp
  | .del .., _, _ => by rw [arC] <;> simp
  | .fun _ _ hh, _, _ => by cases hh

theorem arAs_mono (K K' : JAr) : ∀ as : Array (Alt .impure), (∀ i a, occAs i as = true → K i = some a → K' i = some a) →
    arAs K as = true → arAs K' as = true
  | ⟨l⟩, h, hc => by rw [arAs] at hc ⊢; exact arAl_mono _ _ l (fun i a hi => h i a (by rw [occAs, hi])) hc

theorem arAl_mono (K K' : JAr) : ∀ l : List (Alt .impure), (∀ i a, occAl i l = true → K i = some a → K' i = some a) →
    arAl K l = true → arAl K' l = true
  | [], _, _ => by rw [arAl]
  | b :: l, h, hc => by
    rw [arAl, Bool.and_eq_true] at hc ⊢
    exact ⟨arA_mono _ _ b (fun i a hi => h i a (by rw [occAl, hi, Bool.true_or])) hc.1,
      arAl_mono _ _ l (fun i a hi => h i a (by rw [occAl, hi, Bool.or_true])) hc.2⟩

theorem arA_mono (K K' : JAr) : ∀ b : Alt .impure, (∀ i a, occAt i b = true → K i = some a → K' i = some a) →
    arA K b = true → arA K' b = true
  | .ctorAlt _ c _, h, hc => by rw [arA] at hc ⊢; exact arC_mono _ _ c (fun i a hi => h i a (by rw [occAt, hi])) hc
  | .default c, h, hc => by rw [arA] at hc ⊢; exact arC_mono _ _ c (fun i a hi => h i a (by rw [occAt, hi])) hc
  | .alt _ _ _ hh, _, _ => by cases hh
end

/-! ## The passes on the source -/

/-- `K'` has the join points of `K` under their new names, which are below `n`. -/
def AOK (σ : Rn) (n : Nat) (K K' : JAr) : Prop :=
  ∀ j a, K j = some a → K' (σ.ap j) = some a ∧ ∃ m, m < n ∧ σ.ap j = uN m

theorem AOK.le {σ : Rn} {n m : Nat} (h : AOK σ n K K') (hn : n ≤ m) : AOK σ m K K' := fun j a hj => by
  obtain ⟨h1, i, h2, h3⟩ := h j a hj
  exact ⟨h1, i, by omega, h3⟩

theorem ap_rnB {j : FVarId} : ∀ (xs : List FVarId) (σ : Rn) (n : Nat), j ∉ xs → (rnB σ xs n).ap j = σ.ap j
  | [], _, _, _ => rfl
  | x :: xs, σ, n, h => by
    rw [rnB, ap_rnB xs _ _ fun h1 => h (List.mem_cons_of_mem _ h1), ap_cons,
      if_neg fun h1 => h (by rw [beq_iff_eq.1 h1]; exact List.mem_cons_self)]

theorem AOK.off {σ : Rn} {n : Nat} (h : AOK σ n K K') (xs : List FVarId) (m : Nat) (hm : n ≤ m) :
    AOK (rnB σ xs m) (m + xs.length) (K.off xs) (K'.off (uNs xs.length m)) := fun j a hj => by
  obtain ⟨h1, h2⟩ := off_some.1 hj
  obtain ⟨h3, i, h4, h5⟩ := h j a h2
  rw [ap_rnB xs σ m h1]
  refine ⟨off_some.2 ⟨fun h6 => ?_, h3⟩, i, by omega, h5⟩
  obtain ⟨i', h7, -, h8⟩ := mem_uNs.1 h6
  have := uN_inj (h5.symm.trans h8)
  omega

theorem AOK.on {σ : Rn} {n m : Nat} (h : AOK σ n K K') (hm : n < m) (j : FVarId) (s : Nat) :
    AOK ((j, uN n) :: σ) m (K.on j s) (K'.on (uN n) s) := fun i a hi => by
  rw [ap_cons]
  rcases on_some.1 hi with ⟨rfl, rfl⟩ | ⟨h1, h2⟩
  · rw [if_pos (beq_self_eq_true _)]
    exact ⟨on_some.2 (.inl ⟨rfl, rfl⟩), n, hm, rfl⟩
  · rw [if_neg fun h3 => h1 (beq_iff_eq.1 h3).symm]
    obtain ⟨h3, l, h4, h5⟩ := h i a h2
    refine ⟨on_some.2 (.inr ⟨fun h6 => ?_, h3⟩), l, by omega, h5⟩
    have := uN_inj (h5.symm.trans h6)
    omega

mutual
theorem arC_uqC (σ : Rn) (n : Nat) (K K' : JAr) (hK : AOK σ n K K') : ∀ c : Code .impure, arC K c = true →
    arC K' (uqC σ n c).1 = true
  | .let d k, h => by
    rw [arC] at h
    rw [uqC, arC]
    exact arC_uqC _ (n + 1) _ _ (hK.off [d.fvarId] n (Nat.le_refl n)) k h
  | .jp (.mk j b ps t v) k, h => by
    rw [arC, Bool.and_eq_true] at h
    have hs : (ps.toList.map (·.fvarId)).length = ps.size := by simp
    have h1 := hK.off (ps.toList.map (·.fvarId)) (n + 1) (Nat.le_succ n)
    rw [hs] at h1
    have h2 := arC_uqC _ _ _ _ h1 v h.1
    have hn : n < (uqC (rnB σ (ps.toList.map (·.fvarId)) (n + 1)) (n + 1 + ps.size) v).2 := by
      have := uqC_le (rnB σ (ps.toList.map (·.fvarId)) (n + 1)) (n + 1 + ps.size) v
      omega
    have h3 := arC_uqC _ _ _ _ (hK.on hn j ps.size) k h.2
    have hp := rnPl_ids ps.toList (n + 1)
    rw [Array.length_toList] at hp
    have hl : (rnPl ps.toList (n + 1)).length = ps.size := by
      have := congrArg List.length hp
      rwa [List.length_map, uNs_length] at this
    rw [uqC]
    dsimp only
    split
    · have hz : (rnPl ps.toList (n + 1)).toArray.size = ps.size := by rw [List.size_toArray]; exact hl
      rw [arC, Bool.and_eq_true, hz, hp]
      exact ⟨h2, h3⟩
    · rename_i ho
      refine arC_mono _ _ _ (fun i a hi h4 => ?_) h3
      rcases on_some.1 h4 with ⟨rfl, -⟩ | ⟨-, h5⟩
      · exact absurd hi ho
      · exact h5
  | .cases (.mk _ _ x alts), h => by
    rw [arC] at h
    rw [uqC, arC]
    exact arAs_uqAs σ n K K' hK alts h
  | .return x, _ => by rw [uqC, arC] <;> simp
  | .jmp j as, h => by
    rw [arC, decide_eq_true_eq] at h
    rw [uqC, arC, decide_eq_true_eq, Array.size_map]
    exact (hK j _ h).1
  | .unreach _, _ => by rw [uqC, arC, arC] <;> simp
  | .uset .., _ => by rw [uqC, arC] <;> simp
  | .sset .., _ => by rw [uqC, arC] <;> simp
  | .inc x m c p k h, hc => by rw [arC] at hc; rw [uqC, arC]; exact arC_uqC σ n K K' hK k hc
  | .dec x m c p o k h, hc => by rw [arC] at hc; rw [uqC, arC]; exact arC_uqC σ n K K' hK k hc
  | .oset .., _ => by rw [uqC, arC] <;> simp
  | .setTag .., _ => by rw [uqC, arC] <;> simp
  | .del .., _ => by rw [uqC, arC] <;> simp
  | .fun _ _ hh, _ => by cases hh

theorem arAs_uqAs (σ : Rn) (n : Nat) (K K' : JAr) (hK : AOK σ n K K') : ∀ as : Array (Alt .impure), arAs K as = true →
    arAs K' (uqAs σ n as).1 = true
  | ⟨l⟩, h => by rw [arAs] at h; rw [uqAs, arAs]; exact arAl_uqAl σ n K K' hK l h

theorem arAl_uqAl (σ : Rn) (n : Nat) (K K' : JAr) (hK : AOK σ n K K') : ∀ l : List (Alt .impure), arAl K l = true →
    arAl K' (uqAl σ n l).1 = true
  | [], _ => by rw [uqAl, arAl]
  | a :: l, h => by
    rw [arAl, Bool.and_eq_true] at h
    rw [uqAl, arAl, Bool.and_eq_true]
    exact ⟨arA_uqA σ n K K' hK a h.1, arAl_uqAl σ _ K K' (hK.le (uqA_le σ n a)) l h.2⟩

theorem arA_uqA (σ : Rn) (n : Nat) (K K' : JAr) (hK : AOK σ n K K') : ∀ a : Alt .impure, arA K a = true →
    arA K' (uqA σ n a).1 = true
  | .ctorAlt _ c _, h => by rw [arA] at h; rw [uqA, arA]; exact arC_uqC σ n K K' hK c h
  | .default c, h => by rw [arA] at h; rw [uqA, arA]; exact arC_uqC σ n K K' hK c h
  | .alt _ _ _ hh, _ => by cases hh
end

theorem arC_subK (e : FVarId) : ∀ (c : Code .impure) (K : JAr), arC K c = true → arC K (subK e c) = true := by
  refine code_ind' (fun d k ih => ?_) (fun d k ih1 ih2 => ?_) (fun cs ih => ?_) (fun x n cc pp k h _ => ?_)
    (fun x n cc pp o k h _ => ?_) (fun j as => ?_) (fun x => ?_) fun c ho => ?_
  · intro K h
    rw [arC] at h
    rw [subK, arC]; exact ih _ h
  · intro K h
    obtain ⟨h1, h2⟩ := arC_jp.1 h
    rw [subK]
    refine arC_jp.2 ⟨?_, ?_⟩
    · rw [RCPass.funWith_value]; cases d; exact ih1 _ h1
    · cases d; exact ih2 _ h2
  · intro K h
    rw [subK_cases]
    refine arC_cases.2 fun a' ha' => ?_
    obtain ⟨a, ha, rfl⟩ := mem_mapAlts.1 ha'
    rw [RCPass.altWith_getCode]; exact ih a ha K (arC_cases.1 h a ha)
  · intro K hc; rw [subK] <;> first | exact hc | simp
  · intro K hc; rw [subK] <;> first | exact hc | simp
  · intro K h; rw [arC, decide_eq_true_eq] at h; rw [subK, arC, decide_eq_true_eq, Array.size_map]; exact h
  · intro K hc; rw [subK_return]; exact hc
  · intro K hc; cases c <;> first | exact absurd ho id | (rw [subK] <;> first | exact hc | simp)

/-- No join point in scope. -/
def JAr.nil : JAr := fun _ => none

/-- **The two passes on the source keep the property.** -/
theorem arC_outD {e : FVarId} {d : Decl .impure} {b : Code .impure} (hv : d.value = .code b) (h : arC .nil b = true) :
    arC .nil (bodyD (outD e d)) = true := by
  rw [outD_body hv]
  have h1 : arC .nil (uqB d b) = true := arC_uqC _ _ _ _ (fun j a hj => by cases hj) b h
  unfold subB
  split
  · exact arC_subK e _ _ h1
  · rw [arC]
    refine arC_mono _ _ _ (fun i a _ hi => by cases hi) (arC_subK e _ _ h1)

/-! ## The code that the emitter gets -/

theorem arC_fw {rrd : Bool} {V : FVarId → Bool} {J : RcRlink.Crd} {Γ : Szs} {T : List FVarId} {cr : Nat}
    {c c' : Code .impure} (h : Fw rrd V J Γ T cr c c') :
    ∀ {K K' : JAr}, (∀ j a, isTok j = false → K j = some a → K' j = some a) → arC K c = true → arC K' c' = true := by
  induction h with
  | ret => intro K K' _ _; rw [arC] <;> simp
  | jmp Γ T cr j as h1 =>
    intro K K' hK hc
    rw [arC, decide_eq_true_eq] at hc ⊢
    exact hK j _ h1 hc
  | inc Γ T cr c k' x n cc pp h _ ih | dec Γ T cr c k' x n cc pp o h _ ih =>
    intro K K' hK hc
    rw [arC]; exact ih hK hc
  | tok Γ T cr c d' k' n M args x h1 _ _ _ _ _ ih =>
    intro K K' hK hc
    rw [arC]
    refine ih (fun j a hj h2 => off_some.2 ⟨fun h3 => ?_, hK j a hj h2⟩) hc
    rw [List.mem_singleton.1 h3, h1] at hj; cases hj
  | «let» Γ T cr d d' k k' _ h2 _ _ _ _ ih =>
    intro K K' hK hc
    rw [arC] at hc ⊢
    rw [h2]
    exact ih (fun j a hj => off_mono (hK j a hj)) hc
  | jp Γ T cr m d d' k k' h1 h2 _ _ _ ih1 ih2 =>
    intro K K' hK hc
    obtain ⟨h4, h5⟩ := arC_jp.1 hc
    have hs : d'.params.size = d.params.size := by
      have := congrArg List.length h2
      simpa [jpParams] using this
    refine arC_jp.2 ⟨?_, ?_⟩
    · rw [h2]; exact ih1 (fun j a hj => off_mono (hK j a hj)) h4
    · rw [h1, hs]; exact ih2 (fun j a hj => on_mono (hK j a hj)) h5
  | cases Γ T cr cs cs' _ _ _ h3 _ ih =>
    intro K K' hK hc
    refine arC_cases.2 fun a' ha' => ?_
    obtain ⟨i, hi⟩ := List.getElem?_of_mem ha'
    have h4 := congrArg (·[i]?) h3
    simp only [List.getElem?_map, hi, Option.map_some] at h4
    obtain ⟨a, ha, -⟩ := Option.map_eq_some_iff.1 h4.symm
    exact ih i a a' ha hi hK (arC_cases.1 hc a (List.mem_of_getElem? ha))

/-- **Each jump in the functions that `root` reaches goes to a join point in scope, with as many arguments as the join point
    has parameters.** -/
def jarS (root : Name) (ds : List (Decl .impure)) : Bool := (keep (reachD root ds) ds).all fun d => arC .nil (bodyD d)

end PureVeir.Proof.RcMain.Gate
