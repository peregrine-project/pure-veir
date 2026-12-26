module

public import PureVeir.Proof.RcNumAlloc.Defs
public import PureVeir.Proof.Arena.Start
public import PureVeir.Proof.Arena.Mono
public import PureVeir.Proof.Arena.Tag
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation

/-!
# The arena's knot with any good multiplication

The theorems of `Arena/Knot.lean`, `Arena/Start.lean`, `Arena/Mono.lean`, `Arena/Inline.lean`,
`Arena/CallAlloc.lean` and `Arena/Tag.lean` are about the knots `knotA`, `knotAN` with the checked
multiplication `arMul`. Here `mu` is any function with `MuOK mu`: it keeps the relation of the arena with the
model's multiplication (`fn`), and it keeps the depth and `NLA` (`nla`). The proofs are the ones of those files.
`knotM mu` (`Defs.lean`) is `knotAN` with `mu`; `knotMA mu` is `knotA` with `mu`.
-/

@[expose] public section

namespace PureVeir.Proof.NumAlloc

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof.Arena PureVeir.Proof.Ren
open PureVeir.Proof.RcMain PureVeir.Proof.RcTag

/-- What the simulation needs of a multiplication. -/
structure MuOK (mu : AllocFn) : Prop where
  fn : ∀ lo hi Comp, FunR lo hi Comp [.i 64, .i 64] .ptr (fun _ => ovfMulModel) mu
  nla : ∀ a m r, mu a m = .ok r → NLA m → NLA r.1 ∧ r.1.depth = m.depth

/-- `knotA` with the multiplication `mu`. -/
noncomputable def knotMA (mu : AllocFn) (T : MTy → TypeAttr) (fi : Nat) (fns : List (ByteArray × Nat × MFunc))
    (n : Nat) : CallOracle := knotG (raAlloc T slowFail) (raFree T) mu (fun _ g => g) T fi fns n

variable {T : MTy → TypeAttr} {mu : AllocFn} {fi : Nat} {lo hi : Nat} {t : List (ByteArray × MFunc)}
  {C : List ByteArray}

/-! ## The knots are related -/

theorem lim_orcM (hT : TyOK T) (hs : arTable C (rtTab t) = true) (hC : compsOK C t = true)
    {fns : List (ByteArray × Nat × MFunc)} {n : Nat}
    (hE : ExtR lo hi (fun s => decide (s ∈ C)) (sigOf (rtTab t)) (extW T fi fns n)
      (extG (raAlloc T slowFail) (raFree T) mu (fun _ g => g) T fi fns n)) :
    Orc lo hi (fun s => decide (s ∈ C)) (sigOf (rtTab t)) T (knotW T fi fns n) (knotMA mu T fi fns n) := by
  have h := chain_orc (T := T) (fi := fi) (lo := lo) (hi := hi) hT hs hC hE
  have hA : ∀ s a m, knotMA mu T fi fns n s a m = .fail none ∨
      ∃ k, knotMA mu T fi fns n s a m =
        chainA T fi (extG (raAlloc T slowFail) (raFree T) mu (fun _ g => g) T fi fns n) k s a m := by
    intro s a m
    unfold knotMA; rw [knotG_eq]
    exact limA_eq s a m
  have hf : ∀ s a m, knotMA mu T fi fns n s a m = rcG (raAlloc T slowFail) (raFree T) T fi
      (extG (raAlloc T slowFail) (raFree T) mu (fun _ g => g) T fi fns n) (knotMA mu T fi fns n) s a m :=
    fun s a m => knotG_fix n s a m
  refine ⟨(h 0).alloc0, (h 0).allocS, fun a m => ?_, (h 0).free0, (h 0).freeS, fun a m => ?_,
      fun f hf h1 h2 a m => ?_, fun f ps rt hf hc h1 h2 => ?_, fun f hf => ?_⟩
  · rw [hf, rcG_alloc]
  · rw [hf, rcG_free]
  · rcases hA f a m with h3 | ⟨k, h3⟩
    · exact ⟨_, h3⟩
    · rw [h3]; exact (h k).unk f hf h1 h2 a m
  · intro H L M m hm vs us hv
    rcases hA f us.toArray m with h3 | ⟨k, h3⟩
    · exact .inl ⟨_, h3⟩
    · rw [h3]; exact (h k).fn f ps rt hf hc h1 h2 H L M m hm vs us hv
  · intro H L M m hm vs us hv
    rcases hA f us.toArray m with h3 | ⟨k, h3⟩
    · exact .inl ⟨_, h3⟩
    · rw [h3]; exact (h k).comp f hf H L M m hm vs us hv

/-- `knot_sound` for `mu`. -/
theorem knot_soundM (hmu : MuOK mu) (hT : TyOK T) (hs : arTable C (rtTab t) = true)
    (hC : compsOK C t = true) (fuel : Nat) :
    ∀ n, Orc lo hi (fun s => decide (s ∈ C)) (sigOf (rtTab t)) T (knotW T fi (fueled fuel t) n)
      (knotMA mu T fi (fueled fuel t) n)
  | 0 => lim_orcM hT hs hC ⟨fun _ _ _ _ => ⟨none, rfl⟩, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => .inl ⟨none, rfl⟩,
      fun _ _ _ _ _ _ _ _ _ _ => .inl ⟨none, rfl⟩⟩
  | n + 1 => by
    have ih := knot_soundM hmu hT hs hC fuel n
    refine lim_orcM hT hs hC ⟨fun f hf a m => ⟨none, ?_⟩, fun f ps rt hd hi hf hc => ?_, fun f hf => ?_⟩
    · simp only [Arena.sigOf, rtTab, Option.map_eq_none_iff, List.find?_eq_none] at hf
      have h : t.find? (fun q => q.1 == f) = none :=
        List.find?_eq_none.2 fun q hq => hf q (by simp [hq])
      have ho : f ≠ ovfSym := fun h => hf (ovfSym, ovfDecl) (by simp) (by simp [h])
      simp only [extG]
      simp only [tabE, find_fueled, h, Option.map_none, ite_eq_right ho]
    · have hf' : ((t.find? fun q => q.1 == f).or ([(ovfSym, ovfDecl)].find? fun q => q.1 == f)).map
          (fun q => (q.2.params, q.2.ret)) = some (ps, rt) := by
        have h1 : (sym "pg_inc" == f) = false := by simpa using hi.symm
        have h2 : (sym "pg_dec" == f) = false := by simpa using hd.symm
        simpa only [Arena.sigOf, rtTab, List.find?_cons (a := (sym "pg_inc", incFnLit)),
          List.find?_cons (a := (sym "pg_dec", decFnLit)), h1, h2, List.find?_append] using hf
      cases hq : t.find? (fun q => q.1 == f) with
      | none =>
        -- the linked multiplication
        rw [hq, Option.none_or, List.find?_singleton] at hf'
        split at hf'
        case isFalse => cases hf'
        rename_i ho
        cases hf'
        have ho : f = ovfSym := (eq_of_beq ho).symm
        have hA : extG (raAlloc T slowFail) (raFree T) mu (fun _ g => g) T fi (fueled fuel t) (n + 1) f =
            mu := by
          funext a m; simp only [extG]
          simp only [tabE, find_fueled, hq, Option.map_none, ite_eq_left ho]
        have hW : ∀ i, extW T fi (fueled fuel t) (n + 1) i f = ovfMulModel := by
          intro i; funext a m
          cases i <;> simp only [extW, extG] <;>
            simp only [tabE, find_fueled, hq, Option.map_none, ite_eq_left ho, modelMul, ovfRt_model]
        simp only [hA, hW]
        exact hmu.fn _ _ _
      | some q =>
        rw [hq, Option.some_or] at hf'; cases hf'
        have hqf : q.1 = f := by simpa using List.find?_some hq
        have hmem : q ∈ rtTab t := by simp [rtTab, List.mem_of_find?_eq_some hq]
        have hck := List.all_eq_true.1 hs q hmem
        have hnc : f ∉ C := by simpa using hc
        rw [hqf, ite_eq_right hnc] at hck
        have hA : extG (raAlloc T slowFail) (raFree T) mu (fun _ g => g) T fi (fueled fuel t) (n + 1) f =
            runFuncCFG T (knotMA mu T fi (fueled fuel t) n) fuel q.2 := by
          funext a m; simp only [extG]
          simp only [tabE, find_fueled, hq, Option.map_some]; rfl
        have h0 : extW T fi (fueled fuel t) (n + 1) none f =
            runFuncCFG T (knotW T fi (fueled fuel t) n none) fuel q.2 := by
          funext a m; simp only [extW, extG]
          simp only [tabE, find_fueled, hq, Option.map_some]; rfl
        have hS : ∀ c, extW T fi (fueled fuel t) (n + 1) (some c) f =
            entGap c f (runFuncCFG T (knotW T fi (fueled fuel t) n (some c)) fuel q.2) := by
          intro c; funext a m; simp only [extW, extG]
          simp only [tabE, find_fueled, hq, Option.map_some]; rfl
        rw [hA]
        by_cases hap : f = sym "pg_apply_1"
        · rw [ite_eq_left hap] at hck
          refine app_sound hT ih hck fuel (fun a m => ?_) (fun c a m => ?_)
          · rw [h0]
          · rw [gapAppN_old rfl]; simp only [hS, entGap, ite_eq_left hap]
        · rw [ite_eq_right hap] at hck
          have h := fun_sound hT ih hck fuel
          intro H L M m hm vs us hv
          refine SimO.congr (h H L M m hm vs us hv) (fun i => ?_) rfl
          cases i with
          | none => dsimp only; rw [h0]
          | some c => simp only [hS, entGap, ite_eq_right hap]
    · have hfC : f ∈ C := by simpa using hf
      cases hq : t.find? (fun q => q.1 == f) with
      | none =>
        intro H L M m _ vs us _
        have ho : f ≠ ovfSym := by
          have h := List.all_eq_true.1 (Bool.and_eq_true_iff.1 hC).1 f hfC
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          exact h.1.2
        refine .inl ⟨none, ?_⟩
        simp only [extG]
        simp only [tabE, find_fueled, hq, Option.map_none, ite_eq_right ho]
      | some q =>
        have hqf : q.1 = f := by simpa using List.find?_some hq
        have hmem : q ∈ rtTab t := by simp [rtTab, List.mem_of_find?_eq_some hq]
        have hck := List.all_eq_true.1 hs q hmem
        rw [hqf, ite_eq_left hfC] at hck
        have hC2 := Bool.and_eq_true_iff.1 hC
        have hr : q.2.ret = .ptr := by
          have h := List.all_eq_true.1 hC2.2 q (List.mem_of_find?_eq_some hq)
          exact of_decide_eq_true h (hqf ▸ hfC)
        have hap : f ≠ sym "pg_apply_1" := by
          have h := List.all_eq_true.1 hC2.1 f hfC
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          exact h.2
        have h := comp_sound hT ih hck hr fuel
        intro H L M m hm vs us hv
        refine SimO.congr (h H L M m hm vs us hv) (fun i => ?_) ?_
        · cases i with
          | none =>
            simp only [extW, extG]
            simp only [tabE, find_fueled, hq, Option.map_some]; rfl
          | some c =>
            simp only [extW, extG]
            simp only [tabE, find_fueled, hq, Option.map_some, entGap, ite_eq_right hap]; rfl
        · simp only [extG]
          simp only [tabE, find_fueled, hq, Option.map_some]; rfl

/-- `run_arena` for `mu`. -/
theorem run_arenaM (hmu : MuOK mu) {fuel n : Nat} (hT : TyOK T)
    (hs : arTable C (rtTab t) = true) (hC : compsOK C t = true) {f : ByteArray}
    (hf : sigOf (rtTab t) f = some ([], .ptr)) (hfC : f ∉ C) (h1 : f ≠ sym "pg_alloc") (h2 : f ≠ sym "pg_free")
    {m : MemoryState} (h : ArStart lo hi m) {j : Nat} (hj : 2 * j + 1 < 2 ^ 64)
    (hnf : ∀ e, @knotRC OvfRt.model T fi (fueled fuel t) n f #[] (modelMem (2 ^ 62) m) ≠ .fail e)
    (hm : OkOrFail (@knotRC OvfRt.model T fi (fueled fuel t) n f #[] (modelMem (2 ^ 62) m)) fun r =>
      r.2 = #[.addr (.val ⟨UInt64.ofNat (2 * j + 1)⟩)] ∧
      ∀ o ∈ r.1.objects, o.frame = none → o.live = false)
    (hub : ∀ c e, knotW T fi (fueled fuel t) n (some c) f #[] (modelMem (2 ^ 64) m) ≠ .ub e) :
    OkOrFail (knotMA mu T fi (fueled fuel t) n f #[] m) fun r =>
      r.2 = #[.addr (.val ⟨UInt64.ofNat (2 * j + 1)⟩)] ∧ ArFreed lo hi r.1 := by
  have hO := knot_soundM (lo := lo) (hi := hi) (fi := fi) hmu hT hs hC fuel n
  have hc : decide (f ∈ C) = false := by simpa using hfC
  have hk : knotW T fi (fueled fuel t) n none = @knotRC OvfRt.model T fi (fueled fuel t) n :=
    @knotG_model T fi OvfRt.model _ n
  rcases hO.fn f [] .ptr hf hc h1 h2 [] [] _ m (mr_start h) (fun _ => []) [] .nil with
    ⟨e, he⟩ | ⟨e, he⟩ | ⟨w, e, he⟩ | ⟨a, b, ha, hb, hP⟩
  · exact .inl ⟨e, he⟩
  · exact absurd (by rw [← hk]; exact he) (hnf e)
  · cases w with
    | none =>
      have he' : @knotRC OvfRt.model T fi (fueled fuel t) n f #[] (modelMem (2 ^ 62) m) = .ub e := by
        rw [← hk]; exact he
      rw [he'] at hm
      rcases hm with ⟨_, h⟩ | ⟨_, h, -⟩ <;> cases h
    | some c => exact absurd he (hub c e)
  · obtain ⟨H', L', M', m', v, u, -, hMS, -, -, h3, h4, h5⟩ := hP
    have ha0 : @knotRC OvfRt.model T fi (fueled fuel t) n f #[] (modelMem (2 ^ 62) m) = .ok (a none) := by
      rw [← hk]; exact ha none
    rw [ha0] at hm
    rcases hm with ⟨_, h⟩ | ⟨r, hr, hr2, hd⟩
    · cases h
    cases hr
    rw [h3 none] at hr2 hd
    refine .inr ⟨b, hb, ?_, ?_⟩
    · rw [h4]
      have hv : v none = .addr (.val ⟨UInt64.ofNat (2 * j + 1)⟩) := by
        have := congrArg (fun a : Array RuntimeValue => a[0]?) hr2
        simpa using this
      rw [HV.odd hMS.mr.st h5 hj hv]
    · rw [h4]
      refine hMS.mr.ar.freed fun c hc hfr => ?_
      have hl := hMS.mr.st.live none
      have hmem : c.obj none ∈ (M' none).objects.toList.filter (·.live) := by
        rw [hl]; exact List.mem_map_of_mem hc
      obtain ⟨h6, h7⟩ := List.mem_filter.1 hmem
      have := hd (c.obj none) (Array.mem_toList_iff.1 h6) hfr
      rw [this] at h7; cases h7

/-- `okOrFail_of_model` for `mu`. -/
theorem okOrFail_of_modelM {s : ByteArray} {a : Array RuntimeValue}
    {m m₀ : MemoryState} {Q : MemoryState × Array RuntimeValue → Prop} (j : Nat)
    (h : ∀ fi f n, (∀ e, @knotRC OvfRt.model T fi (fueled (f + j) t) n s a m₀ ≠ .fail e) →
      OkOrFail (knotMA mu T fi (fueled (f + j) t) n s a m) Q)
    (hm : ∃ fi f n r, @knotRC OvfRt.model T fi (fueled (f + j) t) n s a m₀ = .ok r) (fi f n : Nat) :
    OkOrFail (knotMA mu T fi (fueled (f + j) t) n s a m) Q := by
  obtain ⟨fi₁, f₁, n₁, r, hr⟩ := hm
  have e : ∀ fi fns n, @knotRC OvfRt.model T fi fns n =
      knotG pgAlloc pgFreeModel modelMul (fun _ g => g) T fi fns n :=
    fun fi fns n => (@knotG_model T fi OvfRt.model fns n).symm
  have h1 : @knotRC OvfRt.model T (max fi fi₁) (fueled (max f f₁ + j) t) (max n n₁) s a m₀ = .ok r := by
    rw [e] at hr ⊢
    exact (knotG_mono (Nat.le_max_right _ _) (by omega) (Nat.le_max_right _ _) s a m₀).ok_of hr
  have h2 := h (max fi fi₁) (max f f₁) (max n n₁) fun e he => by rw [h1] at he; cases he
  rcases knotG_mono (al := raAlloc T slowFail) (fr := raFree T) (mu := mu) (T := T) (t := t)
    (Nat.le_max_left fi fi₁) (show f + j ≤ max f f₁ + j by omega) (Nat.le_max_left n n₁) s a m with h3 | h3
  · exact .inl ⟨none, h3⟩
  · have h4 : knotMA mu T fi (fueled (f + j) t) n s a m =
      knotMA mu T (max fi fi₁) (fueled (max f f₁ + j) t) (max n n₁) s a m := h3
    rw [h4]; exact h2

/-! ## The inline paths -/

theorem knotMA_nla (hmu : MuOK mu) (fns : List (ByteArray × Nat × MFunc)) :
    ∀ n, OracleNLA (knotMA mu T fi fns n)
  | 0 => limA_nla fun _ _ _ _ h => by cases h
  | n + 1 => limA_nla fun s a m r h hm => by
    unfold tabE at h
    split at h
    · exact runFuncCFG_nla (knotMA_nla hmu fns n) h hm
    · split at h
      · exact hmu.nla _ _ _ h hm
      · cases h

/-- The knot over the functions `inl` refines the knot over `fns` when each function of `inl` refines its
    function of `fns` on the memories with `NLA`. -/
theorem knotMA_inl (hmu : MuOK mu) (fns : List (ByteArray × Nat × MFunc)) (g : MFunc → MFunc)
    (hg : ∀ q ∈ fns, ∀ (n F : Nat) (a : Array RuntimeValue) {m : MemoryState}, NLA m →
      RefR Eq (runFuncCFG T (knotMA mu T fi fns n) F (g q.2.2) a m)
        (runFuncCFG T (knotMA mu T fi fns n) F q.2.2 a m)) :
    ∀ n, OracleRef (knotMA mu T fi (fns.map fun q => (q.1, q.2.1, g q.2.2)) n) (knotMA mu T fi fns n)
  | 0 => fun s a m _ => RefR.refl _
  | n + 1 => by
    intro s a m hm
    by_cases hs : RtSym s
    · show RefR Eq (limF (rcG _ _ T fi _) s a m) (limF (rcG _ _ T fi _) s a m)
      rw [limA_rt _ (tabE T mu (fun _ g => g) fns (knotMA mu T fi fns n)) hs]
      exact RefR.refl _
    · have hs1 : s ≠ sym "pg_inc" := fun h => hs (.inl h)
      have hs2 : s ≠ sym "pg_dec" := fun h => hs (.inr (.inl h))
      have hs3 : s ≠ sym "pg_free" := fun h => hs (.inr (.inr (.inl h)))
      have hs4 : s ≠ sym "pg_alloc" := fun h => hs (.inr (.inr (.inr h)))
      have e1 : ∀ fns, knotMA mu T fi fns (n + 1) s a m =
          tabE T mu (fun _ g => g) fns (knotMA mu T fi fns n) s a m :=
        fun _ => knotG_ext (n + 1) hs1 hs2 hs3 hs4 a m
      rw [e1, e1]
      have hf : (fns.map fun q => (q.1, q.2.1, g q.2.2)).find? (fun q => q.1 == s) =
          (fns.find? (fun q => q.1 == s)).map fun q => (q.1, q.2.1, g q.2.2) := by
        rw [List.find?_map]; rfl
      simp only [tabE, hf]
      cases hq : fns.find? (fun q => q.1 == s) with
      | none => exact RefR.refl _
      | some q =>
        simp only [Option.map_some]
        exact RefR.trans_eq (runFuncCFG_refR (knotMA_inl hmu fns g hg n) (knotMA_nla hmu fns n) q.2.1 _ a hm)
          (hg q (List.mem_of_find?_eq_some hq) n q.2.1 a hm)

theorem knotM_ref {fns : List (ByteArray × Nat × MFunc)} (hno : NoBig fns) {n : Nat} {s : ByteArray}
    {a : Array RuntimeValue} {m : MemoryState} {Q : MemoryState × Array RuntimeValue → Prop}
    (h : OkOrFail (knotMA mu T fi fns n s a m) Q) : OkOrFail (knotM mu T fi fns n s a m) Q :=
  (knotGN_ref (fun _ _ _ h a m => h a m) fi _ hno n s a m).okOrFail h

/-- `knotAN_okOrFail` for `mu`: with both inline paths. -/
theorem knotM_okOrFail (hmu : MuOK mu) {fns : List (ByteArray × Nat × MFunc)}
    (hD : ∀ q ∈ fns, inlOK q.2.2 = true)
    (hA : ∀ q ∈ fns, allocInlOK (inlineDec q.2.2) = true) (hno : NoBig fns) {n : Nat} {s : ByteArray}
    {a : Array RuntimeValue} {m : MemoryState} (hm : NLA m) {Q : MemoryState × Array RuntimeValue → Prop}
    (h : OkOrFail (knotMA mu T fi fns n s a m) Q) : OkOrFail (knotM mu T fi (inlFnsA fns) n s a m) Q := by
  refine knotM_ref (fun q hq => ?_) ((knotMA_inl hmu fns (fun f => inlineAlloc (inlineDec f))
    (fun q hq n F a m hm => ?_) n s a m hm).okOrFail h)
  · obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
    exact hno q' hq'
  · have hrt := knotG_rt (T := T) (al := raAlloc T slowFail) (fr := raFree T) (mu := mu) (fun _ g => g) fi fns n
    exact inlineAllocDec_refines (hD q hq) (hA q hq) fi hrt.2.1 (knotMA_nla hmu fns n) (slow := slowFail)
      hrt.2.2.2 F a hm

/-- `knotAN_okOrFailD` for `mu`: with the inline path of `pg_dec`. -/
theorem knotM_okOrFailD (hmu : MuOK mu) {fns : List (ByteArray × Nat × MFunc)}
    (hD : ∀ q ∈ fns, inlOK q.2.2 = true) (hno : NoBig fns) {n : Nat} {s : ByteArray}
    {a : Array RuntimeValue} {m : MemoryState} (hm : NLA m) {Q : MemoryState × Array RuntimeValue → Prop}
    (h : OkOrFail (knotMA mu T fi fns n s a m) Q) : OkOrFail (knotM mu T fi (inlFns fns) n s a m) Q := by
  refine knotM_ref (fun q hq => ?_) ((knotMA_inl hmu fns inlineDec
    (fun q hq n F a m hm => ?_) n s a m hm).okOrFail h)
  · obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
    exact hno q' hq'
  · have hrt := knotG_rt (T := T) (al := raAlloc T slowFail) (fr := raFree T) (mu := mu) (fun _ g => g) fi fns n
    exact inlineDec_refines (hD q hq) fi hrt.2.1 (knotMA_nla hmu fns n) F a hm

/-! ## The flag `natTag` -/

/-- `knotAN_tag` for `mu`. -/
theorem knotM_tag (fi : Nat) {on : Bool} {fns : List (ByteArray × Nat × MFunc)}
    (h : on = true → ∀ q ∈ fns, PureVeir.Proof.RcTag.tagOK q.2.2 = true) :
    ∀ n, ORef (knotM mu T fi (tagFns on fns) n) (knotM mu T fi fns n)
  | 0 => fun _ _ _ => RefR.refl _
  | n + 1 => by
    refine limGN_oref fun s a m => ?_
    have hf : (tagFns on fns).find? (fun q => q.1 == s) =
        (fns.find? fun q => q.1 == s).map fun q => (q.1, q.2.1, PureVeir.Proof.RcTag.tagFn on q.2.2) := by
      unfold tagFns; rw [List.find?_map]; rfl
    unfold tabE
    rw [hf]
    cases hq : fns.find? fun q => q.1 == s with
    | none => exact RefR.refl _
    | some q =>
      exact refR_trans (tagFn_ref T _ (fun ho => h ho q (List.mem_of_find?_eq_some hq)) _ a m)
        (runFuncCFG_oref (knotM_tag fi h n) _ _ a m)

/-- `knotAN_tag_okOrFail` for `mu`. -/
theorem knotM_tag_okOrFail {fuel n : Nat} {on : Bool}
    (h : tagOKT on t = true) {s : ByteArray} {a : Array RuntimeValue} {m : MemoryState}
    {Q : MemoryState × Array RuntimeValue → Prop} (hk : OkOrFail (knotM mu T fi (fueled fuel t) n s a m) Q) :
    OkOrFail (knotM mu T fi (fueled fuel (tagT on t)) n s a m) Q := by
  rw [← tagFns_fueled]
  exact (knotM_tag fi (tagOKT_sound h fuel) n s a m).okOrFail hk

end PureVeir.Proof.NumAlloc
