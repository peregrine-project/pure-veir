module

public import PureVeir.Proof.Arena.NumStart
public import PureVeir.Proof.Arena.Mono
public import PureVeir.Proof.Arena.Tag
public import PureVeir.Proof.InlineDec.SimN
public import PureVeir.Proof.RcNumRt.Runtime
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation

/-!
# The arena's knot over a runtime: fuel, inline paths, the flag `natTag`

The statements of `Arena/Mono.lean`, `Arena/Inline.lean`, `Arena/Tag.lean` and `RcNumAlloc/Chain.lean` for `knotAR rt`.
Here `pg_dec` is the function `decFnNLit` from the start, and it calls the runtime at `pg_free_big`.

* `knotR_mono`: with more depth and more fuel the outcome stays, or the shorter run ran out.
* `okOrFail_of_modelR`: a specification of the arena run that holds whenever the model's run does not fail holds at every
  depth and fuel, if one run of the model succeeds.
* `knotAR_okOrFail`, `knotAR_okOrFailD`: the functions with both inline paths, and with the one of `pg_dec`.
* `knotAR_tag_okOrFail`: the functions with the flag `natTag`.
-/

@[expose] public section

namespace PureVeir.Proof.Arena

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof.Ren PureVeir.Proof.RcMain
open PureVeir.Proof.RcTag
open PureVeir.Proof.NumAlloc (SameO)
open PureVeir.Proof.Mpn.Cnt (callsInB callsIn_of_check)

variable {T : MTy → TypeAttr} {al fr : AllocFn} {rt : CallOracle} {fi fi' : Nat}

/-! ## More depth and more fuel -/

theorem rcGR_le [DecC] {E E' : CallOracle} (hfi : fi ≤ fi') (hE : OFLe E E') (c : CallOracle) :
    OFLe (rcGR al fr T fi E c) (rcGR al fr T fi' E' c) := by
  intro s a m
  unfold rcGR
  split
  · exact run_mono (fun _ _ _ => .inr rfl) (by omega) _ _ _
  split
  · exact run_mono (fun _ _ _ => .inr rfl) (by omega) _ _ _
  split
  · exact .inr rfl
  split
  · exact .inr rfl
  · exact hE s a m

/-- **More depth and more fuel**: the outcome stays, or the shorter run ran out. -/
theorem knotR_mono [DecC] {t : List (ByteArray × MFunc)} (hfi : fi ≤ fi') {f f' : Nat} (hf : f ≤ f') :
    ∀ {n n' : Nat}, n ≤ n' → OFLe (knotR al fr rt (fun _ g => g) T fi (fueled f t) n)
      (knotR al fr rt (fun _ g => g) T fi' (fueled f' t) n')
  | 0, n', _ => by
    rw [knotR_eq, knotR_eq]
    exact limF_mono rcGR_mono rcGR_mono (rcGR_le hfi fun _ _ _ => .inl rfl)
  | n + 1, 0, h => absurd h (Nat.not_succ_le_zero n)
  | n + 1, n' + 1, h => by
    have ih := knotR_mono (t := t) hfi hf (Nat.le_of_succ_le_succ h)
    rw [knotR_eq, knotR_eq]
    refine limF_mono rcGR_mono rcGR_mono (rcGR_le hfi fun s a m => ?_)
    simp only [extR, tabR, fueled, List.find?_map]
    cases hq : t.find? ((fun q => q.1 == s) ∘ fun q => (q.1, f, q.2)) with
    | none =>
      have hq' : t.find? ((fun q => q.1 == s) ∘ fun q => (q.1, f', q.2)) = none := hq
      simp only [hq', Option.map_none]
      exact .inr rfl
    | some q =>
      have hq' : t.find? ((fun q => q.1 == s) ∘ fun q => (q.1, f', q.2)) = some q := hq
      simp only [hq', Option.map_some]
      exact run_mono ih hf _ _ _

/-- `okOrFail_of_modelM` for a runtime. The model run is the one of the world without a gap. -/
theorem okOrFail_of_modelR [NumB] {rtW : W → CallOracle} {t : List (ByteArray × MFunc)} {s : ByteArray}
    {a : Array RuntimeValue} {m m₀ : MemoryState} {Q : MemoryState × Array RuntimeValue → Prop}
    (h : ∀ fi f n, (∀ e, knotWR rtW T fi (fueled f t) n none s a m₀ ≠ .fail e) →
      OkOrFail (knotAR rt T fi (fueled f t) n s a m) Q)
    (hm : ∃ fi f n r, knotWR rtW T fi (fueled f t) n none s a m₀ = .ok r) (fi f n : Nat) :
    OkOrFail (knotAR rt T fi (fueled f t) n s a m) Q := by
  obtain ⟨fi₁, f₁, n₁, r, hr⟩ := hm
  have h1 : knotWR rtW T (max fi fi₁) (fueled (max f f₁) t) (max n n₁) none s a m₀ = .ok r :=
    (knotR_mono (al := wAl none) (fr := wFree) (rt := rtW none) (T := T) (t := t) (Nat.le_max_right fi fi₁)
      (Nat.le_max_right f f₁) (Nat.le_max_right n n₁) s a m₀).ok_of hr
  have h2 := h (max fi fi₁) (max f f₁) (max n n₁) fun e he => by rw [h1] at he; cases he
  rcases knotR_mono (al := raAlloc T slowFail) (fr := raFree T) (rt := rt) (T := T) (t := t)
    (Nat.le_max_left fi fi₁) (Nat.le_max_left f f₁) (Nat.le_max_left n n₁) s a m with h3 | h3
  · exact .inl ⟨none, h3⟩
  · have h4 : knotAR rt T fi (fueled f t) n s a m =
      knotAR rt T (max fi fi₁) (fueled (max f f₁) t) (max n n₁) s a m := h3
    rw [h4]; exact h2

/-! ## The depth and `NLA` -/

theorem nla_keeps : Keeps NLA := by
  refine ⟨fun m m' h hs => h.of_objects hs.1 hs.2.2, fun m h => h.depth_succ, fun m d h hd => popFrame_nla h hd,
    fun m m' n p h ha => alloc_nla h ha⟩

/-- Every level of the arena's knot keeps the depth and `NLA`, if the runtime does. -/
theorem knotAR_nla (hr : OracleNLA rt) (fns : List (ByteArray × Nat × MFunc)) (n : Nat) :
    OracleNLA (knotAR rt T fi fns n) := knotR_keep nla_keeps hr fns n

theorem rtN_nla (hr : OracleNLA rt) : OracleNLA (rtN rt) := by
  intro s a m r h hm
  unfold rtN at h
  split at h
  · exact hr _ _ _ _ h hm
  · cases h

/-! ## The runtime functions do not depend on the table -/

/-- The symbols of the counted runtime functions, with `pg_free_big`. -/
def rtBig : List String := ["pg_inc", "pg_dec", "pg_free", "pg_alloc", "pg_free_big"]

theorem callsIn_decN : CallsIn (fun s => ∃ n ∈ rtBig, s = sym n) Free.decFnNLit.blocks :=
  callsIn_of_check (by decide +kernel)

theorem callsIn_incN : CallsIn (fun s => ∃ n ∈ rtBig, s = sym n) incFnLit.blocks :=
  callsIn_of_check (by decide +kernel)

/-- **What the inline path needs of the `pg_dec` of a knot**: the blocks of the fast path, and calls of the runtime
    functions only. -/
class DecCF [DecC] : Prop where
  head : DecHead DecC.code
  calls : CallsIn (fun s => ∃ n ∈ rtBig, s = sym n) DecC.code.blocks

instance (priority := low) decCNumF : @DecCF decCNum := @DecCF.mk decCNum decHead_N callsIn_decN

theorem rcGR_big [DecC] (E c : CallOracle) : rcGR al fr T fi E c (sym "pg_free_big") = E (sym "pg_free_big") := by
  funext a m
  exact rcGR_ext c (sym_ne (by decide)) (sym_ne (by decide)) (sym_ne (by decide)) (sym_ne (by decide)) a m

theorem chainR_rt [DecC] [DecCF] {E E' : CallOracle} (hb : E (sym "pg_free_big") = E' (sym "pg_free_big")) :
    ∀ k s, (∃ n ∈ rtBig, s = sym n) → chainF (rcGR al fr T fi E) k s = chainF (rcGR al fr T fi E') k s
  | 0, _, _ => rfl
  | k + 1, s, hs => by
    have ih := chainR_rt hb k
    show rcGR al fr T fi E (chainF (rcGR al fr T fi E) k) s = rcGR al fr T fi E' (chainF (rcGR al fr T fi E') k) s
    obtain ⟨n, hn, rfl⟩ := hs
    simp only [rtBig, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl
    · funext a m; rw [rcGR_inc, rcGR_inc]; exact runFuncCFG_congr ih callsIn_incN _ _ _
    · funext a m; rw [rcGR_dec, rcGR_dec]; exact runFuncCFG_congr ih DecCF.calls _ _ _
    · funext a m; rw [rcGR_free, rcGR_free]
    · funext a m; rw [rcGR_alloc, rcGR_alloc]
    · rw [rcGR_big, rcGR_big, hb]

theorem limR_rt [DecC] [DecCF] {E E' : CallOracle} (hb : E (sym "pg_free_big") = E' (sym "pg_free_big")) {s : ByteArray}
    (hs : ∃ n ∈ rtBig, s = sym n) (a : Array RuntimeValue) (m : MemoryState) :
    limF (rcGR al fr T fi E) s a m = limF (rcGR al fr T fi E') s a m := by
  have hc := fun n => congrFun (congrFun (chainR_rt (al := al) (fr := fr) (T := T) (fi := fi) hb n s hs) a) m
  by_cases hex : ∃ n, chainF (rcGR al fr T fi E) n s a m ≠ .fail none
  · obtain ⟨n, hn⟩ := hex
    have hn' := hn
    rw [hc n] at hn'
    rw [limF_eq rcGR_mono hn, limF_eq rcGR_mono hn', hc n]
  · have hex' : ¬ ∃ n, chainF (rcGR al fr T fi E') n s a m ≠ .fail none :=
      fun ⟨n, hn⟩ => hex ⟨n, by rw [hc n]; exact hn⟩
    unfold limF
    rw [dite_eq_right hex, dite_eq_right hex']

/-! ## The inline paths -/

/-- The knot at the runtime functions. -/
theorem knotAR_dec (fns : List (ByteArray × Nat × MFunc)) (n : Nat) :
    knotAR rt T fi fns n (sym "pg_dec") = runFuncCFG T (knotAR rt T fi fns n) (fi + 6) Free.decFnNLit := by
  funext a m; exact (knotR_fix n _ a m).trans (rcGR_dec _ a m)

theorem knotAR_alloc (fns : List (ByteArray × Nat × MFunc)) (n : Nat) (a : Array RuntimeValue) (m : MemoryState) :
    knotAR rt T fi fns n (sym "pg_alloc") a m = raAlloc T slowFail a m :=
  (knotR_fix n _ a m).trans (rcGR_alloc _ a m)

theorem knotAR_ext (fns : List (ByteArray × Nat × MFunc)) (n : Nat) {s : ByteArray} (h1 : s ≠ sym "pg_inc")
    (h2 : s ≠ sym "pg_dec") (h3 : s ≠ sym "pg_free") (h4 : s ≠ sym "pg_alloc") (a : Array RuntimeValue)
    (m : MemoryState) : knotAR rt T fi fns n s a m = extAR rt T fi fns n s a m :=
  (knotR_fix n _ a m).trans (rcGR_ext _ h2 h1 h3 h4 a m)

theorem tabR_big {ent : ByteArray → AllocFn → AllocFn} {fns : List (ByteArray × Nat × MFunc)} (hno : NoBig fns)
    (c : CallOracle) : tabR T rt ent fns c (sym "pg_free_big") = rt (sym "pg_free_big") := by
  have h : fns.find? (fun q => q.1 == sym "pg_free_big") = none := by
    rw [List.find?_eq_none]; intro q hq; simpa using hno q hq
  funext a m
  simp only [tabR, h]

/-- The knot over the functions `g` of the table refines the knot over the table when each function of `g` refines its
    function on the memories with `NLA`; for any allocator `al`, `fr` whose knot keeps `NLA`. -/
theorem knotR_inl [DecC] [DecCF] (fns : List (ByteArray × Nat × MFunc))
    (hN : ∀ n, OracleNLA (knotR al fr rt (fun _ g => g) T fi fns n)) (hno : NoBig fns) (g : MFunc → MFunc)
    (hg : ∀ q ∈ fns, ∀ (n F : Nat) (a : Array RuntimeValue) {m : MemoryState}, NLA m →
      RefR Eq (runFuncCFG T (knotR al fr rt (fun _ g => g) T fi fns n) F (g q.2.2) a m)
        (runFuncCFG T (knotR al fr rt (fun _ g => g) T fi fns n) F q.2.2 a m)) :
    ∀ n, OracleRef (knotR al fr rt (fun _ g => g) T fi (fns.map fun q => (q.1, q.2.1, g q.2.2)) n)
      (knotR al fr rt (fun _ g => g) T fi fns n)
  | 0 => fun s a m _ => RefR.refl _
  | n + 1 => by
    intro s a m hm
    have hno' : NoBig (fns.map fun q => (q.1, q.2.1, g q.2.2)) := by
      intro q hq
      obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
      exact hno q' hq'
    by_cases hs : ∃ n ∈ rtBig, s = sym n
    · show RefR Eq (limF (rcGR _ _ T fi _) s a m) (limF (rcGR _ _ T fi _) s a m)
      rw [limR_rt (E' := tabR T rt (fun _ g => g) fns (knotR al fr rt (fun _ g => g) T fi fns n))
        (by rw [tabR_big hno', tabR_big hno]) hs]
      exact RefR.refl _
    · have hs1 : s ≠ sym "pg_inc" := fun h => hs ⟨_, by simp [rtBig], h⟩
      have hs2 : s ≠ sym "pg_dec" := fun h => hs ⟨_, by simp [rtBig], h⟩
      have hs3 : s ≠ sym "pg_free" := fun h => hs ⟨_, by simp [rtBig], h⟩
      have hs4 : s ≠ sym "pg_alloc" := fun h => hs ⟨_, by simp [rtBig], h⟩
      rw [knotR_fix, knotR_fix, rcGR_ext _ hs2 hs1 hs3 hs4, rcGR_ext _ hs2 hs1 hs3 hs4]
      show RefR Eq (tabR T rt (fun _ g => g) (fns.map fun q => (q.1, q.2.1, g q.2.2))
          (knotR al fr rt (fun _ g => g) T fi (fns.map fun q => (q.1, q.2.1, g q.2.2)) n) s a m)
        (tabR T rt (fun _ g => g) fns (knotR al fr rt (fun _ g => g) T fi fns n) s a m)
      have hf : (fns.map fun q => (q.1, q.2.1, g q.2.2)).find? (fun q => q.1 == s) =
          (fns.find? (fun q => q.1 == s)).map fun q => (q.1, q.2.1, g q.2.2) := by
        rw [List.find?_map]; rfl
      simp only [tabR, hf]
      cases hq : fns.find? (fun q => q.1 == s) with
      | none => exact RefR.refl _
      | some q =>
        simp only [Option.map_some]
        exact RefR.trans_eq (runFuncCFG_refR (knotR_inl fns hN hno g hg n) (hN n) q.2.1 _ a hm)
          (hg q (List.mem_of_find?_eq_some hq) n q.2.1 a hm)

/-- `knotR_inl` for the arena. -/
theorem knotAR_inl (hr : OracleNLA rt) (fns : List (ByteArray × Nat × MFunc)) (hno : NoBig fns) (g : MFunc → MFunc)
    (hg : ∀ q ∈ fns, ∀ (n F : Nat) (a : Array RuntimeValue) {m : MemoryState}, NLA m →
      RefR Eq (runFuncCFG T (knotAR rt T fi fns n) F (g q.2.2) a m)
        (runFuncCFG T (knotAR rt T fi fns n) F q.2.2 a m)) :
    ∀ n, OracleRef (knotAR rt T fi (fns.map fun q => (q.1, q.2.1, g q.2.2)) n) (knotAR rt T fi fns n) :=
  knotR_inl fns (knotAR_nla hr fns) hno g hg

/-- **With the inline path of `pg_dec`**, for any allocator whose knot keeps `NLA`. -/
theorem knotR_okOrFailD [DecC] [DecCF] {fns : List (ByteArray × Nat × MFunc)}
    (hN : ∀ n, OracleNLA (knotR al fr rt (fun _ g => g) T fi fns n))
    (hD : ∀ q ∈ fns, inlOK q.2.2 = true) (hno : NoBig fns)
    {n : Nat} {s : ByteArray} {a : Array RuntimeValue} {m : MemoryState} (hm : NLA m)
    {Q : MemoryState × Array RuntimeValue → Prop}
    (h : OkOrFail (knotR al fr rt (fun _ g => g) T fi fns n s a m) Q) :
    OkOrFail (knotR al fr rt (fun _ g => g) T fi (inlFns fns) n s a m) Q := by
  refine (knotR_inl fns hN hno inlineDec (fun q hq n F a m hm => ?_) n s a m hm).okOrFail h
  have hd : knotR al fr rt (fun _ g => g) T fi fns n (sym "pg_dec") =
      runFuncCFG T (knotR al fr rt (fun _ g => g) T fi fns n) (fi + 6) DecC.code := by
    funext a m; exact (knotR_fix n _ a m).trans (rcGR_dec _ a m)
  exact inlineDec_refinesN (hD q hq) (by rw [hd]; exact decFast_head DecCF.head fi) (hN n) F a hm

/-- **With both inline paths.** -/
theorem knotAR_okOrFail (hr : OracleNLA rt) {fns : List (ByteArray × Nat × MFunc)}
    (hD : ∀ q ∈ fns, inlOK q.2.2 = true) (hA : ∀ q ∈ fns, allocInlOK (inlineDec q.2.2) = true) (hno : NoBig fns)
    {n : Nat} {s : ByteArray} {a : Array RuntimeValue} {m : MemoryState} (hm : NLA m)
    {Q : MemoryState × Array RuntimeValue → Prop} (h : OkOrFail (knotAR rt T fi fns n s a m) Q) :
    OkOrFail (knotAR rt T fi (inlFnsA fns) n s a m) Q := by
  refine (knotAR_inl hr fns hno (fun f => inlineAlloc (inlineDec f)) (fun q hq n F a m hm => ?_) n s a m hm).okOrFail h
  exact inlineAllocDec_refinesN (hD q hq) (hA q hq) (by rw [knotAR_dec]; exact decFast_N fi) (knotAR_nla hr fns n)
    (slow := slowFail) (knotAR_alloc fns n) F a hm

/-- **With the inline path of `pg_dec`.** -/
theorem knotAR_okOrFailD (hr : OracleNLA rt) {fns : List (ByteArray × Nat × MFunc)}
    (hD : ∀ q ∈ fns, inlOK q.2.2 = true) (hno : NoBig fns)
    {n : Nat} {s : ByteArray} {a : Array RuntimeValue} {m : MemoryState} (hm : NLA m)
    {Q : MemoryState × Array RuntimeValue → Prop} (h : OkOrFail (knotAR rt T fi fns n s a m) Q) :
    OkOrFail (knotAR rt T fi (inlFns fns) n s a m) Q :=
  knotR_okOrFailD (knotAR_nla hr fns) hD hno hm h

/-! ## The flag `natTag` -/

theorem chainR_oref [DecC] {E' E : CallOracle} (hE : ORef E' E) :
    ∀ k, ORef (chainF (rcGR al fr T fi E') k) (chainF (rcGR al fr T fi E) k)
  | 0 => fun _ _ _ => RefR.refl _
  | k + 1 => fun s a m => by
    have ih := chainR_oref hE k
    show RefR Eq (rcGR al fr T fi E' (chainF (rcGR al fr T fi E') k) s a m)
      (rcGR al fr T fi E (chainF (rcGR al fr T fi E) k) s a m)
    unfold rcGR
    split
    · exact runFuncCFG_oref ih _ _ a m
    split
    · exact runFuncCFG_oref ih _ _ a m
    split
    · exact RefR.refl _
    split
    · exact RefR.refl _
    · exact hE s a m

/-- The limit refines the limit when its outer oracle does. -/
theorem limR_oref [DecC] {E' E : CallOracle} (hE : ORef E' E) :
    ORef (limF (rcGR al fr T fi E')) (limF (rcGR al fr T fi E)) := by
  intro s a m
  by_cases hex : ∃ n, chainF (rcGR al fr T fi E') n s a m ≠ .fail none
  · obtain ⟨n, hn⟩ := hex
    rw [limF_eq rcGR_mono hn]
    have h := chainR_oref (T := T) (fi := fi) (al := al) (fr := fr) hE n s a m
    by_cases hr : chainF (rcGR al fr T fi E) n s a m = .fail none
    · rw [hr] at h
      cases hx : chainF (rcGR al fr T fi E') n s a m with
      | fail e => exact trivial
      | ok r => rw [hx] at h; exact h.elim
      | ub e => rw [hx] at h; exact h.elim
    · rw [limF_eq rcGR_mono hr]; exact h
  · unfold limF; rw [dite_eq_right hex]; exact trivial

/-- **Every level of the knot with the flag refines the level without it**, for any allocator. -/
theorem knotR_tag [DecC] (fi : Nat) {on : Bool} {fns : List (ByteArray × Nat × MFunc)}
    (h : on = true → ∀ q ∈ fns, PureVeir.Proof.RcTag.tagOK q.2.2 = true) :
    ∀ n, ORef (knotR al fr rt (fun _ g => g) T fi (tagFns on fns) n) (knotR al fr rt (fun _ g => g) T fi fns n)
  | 0 => fun _ _ _ => RefR.refl _
  | n + 1 => by
    refine limR_oref fun s a m => ?_
    have hf : (tagFns on fns).find? (fun q => q.1 == s) =
        (fns.find? fun q => q.1 == s).map fun q => (q.1, q.2.1, PureVeir.Proof.RcTag.tagFn on q.2.2) := by
      unfold tagFns; rw [List.find?_map]; rfl
    unfold tabR
    rw [hf]
    cases hq : fns.find? fun q => q.1 == s with
    | none => exact RefR.refl _
    | some q =>
      exact refR_trans (tagFn_ref T _ (fun ho => h ho q (List.mem_of_find?_eq_some hq)) _ a m)
        (runFuncCFG_oref (knotR_tag fi h n) _ _ a m)

theorem knotR_tag_okOrFail [DecC] {fuel n : Nat} {on : Bool} {t : List (ByteArray × MFunc)}
    (h : tagOKT on t = true) {s : ByteArray} {a : Array RuntimeValue} {m : MemoryState}
    {Q : MemoryState × Array RuntimeValue → Prop}
    (hk : OkOrFail (knotR al fr rt (fun _ g => g) T fi (fueled fuel t) n s a m) Q) :
    OkOrFail (knotR al fr rt (fun _ g => g) T fi (fueled fuel (tagT on t)) n s a m) Q := by
  rw [← tagFns_fueled]
  exact (knotR_tag fi (tagOKT_sound h fuel) n s a m).okOrFail hk

theorem knotAR_tag_okOrFail {fuel n : Nat} {on : Bool} {t : List (ByteArray × MFunc)}
    (h : tagOKT on t = true) {s : ByteArray} {a : Array RuntimeValue} {m : MemoryState}
    {Q : MemoryState × Array RuntimeValue → Prop} (hk : OkOrFail (knotAR rt T fi (fueled fuel t) n s a m) Q) :
    OkOrFail (knotAR rt T fi (fueled fuel (tagT on t)) n s a m) Q :=
  knotR_tag_okOrFail h hk

end PureVeir.Proof.Arena
