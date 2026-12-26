module

public import PureVeir.Proof.Arena.SoundE
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation
import all Veir.Data.LLVM.Int.Basic
import all Veir.Data.LLVM.Ptr.Basic

/-!
# Soundness of the check: blocks and functions

`run_sound`: from a state that satisfies the annotation of a block, the runs in the worlds and in the arena
are related. `fun_sound`, `comp_sound`, `app_sound`: a function that `arOK` accepts keeps the relation.
-/

@[expose] public section

namespace PureVeir.Proof.Arena

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure

variable [NumB] {X : Ctx} {s s' : ASt} {T : MTy → TypeAttr} {cM : W → CallOracle} {cA : CallOracle} {sig : Sig}

/-! ## Weaker annotations -/

/-- `ptrtoint` of an address of the equal kind. -/
theorem pint_ci (h : Sim X s) {q : String} (hf : (s.get q).any AV.clA = true) {v : W → RuntimeValue}
    {u : RuntimeValue} (hv : AVC X (.pint q) v u) : CI 64 v u := by
  have h3 : s.isCl (.pint q) = true := by unfold ASt.isCl; rw [Bool.or_eq_true]; exact .inr hf
  obtain ⟨v', u', -, h7, h8, -⟩ := id hv
  obtain ⟨p, q', h9, -⟩ := h7.ad
  rcases h.isCl h3 hv with ⟨w, x, y, h4, h5, h6⟩ | ⟨x, y, h4, h5, h6⟩
  · have hp : v none = .int 64 (p none).toInt := by rw [h8, h9]; rfl
    rw [h4] at hp
    simp only [RuntimeValue.int.injEq] at hp
    obtain ⟨rfl, -⟩ := hp
    exact ⟨x, y, h4, h5, h6⟩
  · have := h8 none
    rw [h4, h9] at this; cases this

theorem avLe_sound (h : Sim X s) {a a' : AV} (hl : avLe s a a' = true) {v : W → RuntimeValue} {u : RuntimeValue}
    (hv : AVC X a v u) : AVC X a' v u := by
  unfold avLe at hl
  rw [Bool.or_eq_true] at hl
  rcases hl with hl | hl
  · rw [← beq_iff_eq.1 hl]; exact hv
  split at hl
  · rename_i lo hi al lo' hi' al'
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at hl
    obtain ⟨⟨h1, h2⟩, h3⟩ := hl
    obtain ⟨x, y, e1, e2, h4⟩ := hv
    refine ⟨x, y, e1, e2, h4.imp (fun h => ⟨h.1, by omega⟩) ?_⟩
    rintro ⟨h5, b, h6, h7, h8, h9⟩
    refine ⟨h5, b, h6, by omega, by omega, fun hal => h9 ?_⟩
    rcases h3 with h3 | h3
    · exact h3
    · rw [hal] at h3; cases h3
  · obtain rfl := beq_iff_eq.1 hl
    obtain ⟨x, y, e1, e2, h4⟩ := hv
    exact ⟨x, y, e1, e2, h4.imp (fun h => h.1) fun h => h.1⟩
  · obtain rfl := beq_iff_eq.1 hl; exact hv.1
  · obtain rfl := beq_iff_eq.1 hl; exact hv.1
  · obtain rfl := beq_iff_eq.1 hl; exact hv.1
  · obtain rfl := beq_iff_eq.1 hl; exact hv.1
  · rw [Bool.and_eq_true] at hl
    obtain ⟨h1, h2⟩ := hl
    obtain rfl := beq_iff_eq.1 h1
    exact pint_ci h h2 hv
  · exact .inl hv
  · exact .inl hv.1
  · exact hv.1
  · cases hl

/-- An abstract value depends only on the registers that it mentions. -/
theorem AVC.regs {R' : W → Regs} {ρ' : Regs} {a : AV} (hr : ∀ r ∈ a.refs, (∀ i, R' i r = X.R i r) ∧ ρ' r = X.ρ r)
    {v : W → RuntimeValue} {u : RuntimeValue} (h : AVC X a v u) : AVC { X with R := R', ρ := ρ' } a v u := by
  have hRV : ∀ r ∈ a.refs, ∀ v u, X.RV r v u → ({ X with R := R', ρ := ρ' } : Ctx).RV r v u := fun r hr' v u h =>
    ⟨fun i => by show R' i r = _; rw [(hr r hr').1]; exact h.1 i, by show ρ' r = _; rw [(hr r hr').2]; exact h.2⟩
  have hCA : ∀ r ∈ a.refs, X.CAr r → ({ X with R := R', ρ := ρ' } : Ctx).CAr r :=
    fun r hr' ⟨v, u, h1, h2⟩ => ⟨v, u, hRV r hr' v u h1, h2⟩
  have hTA : ∀ r ∈ a.refs, X.TagAt r → ({ X with R := R', ρ := ρ' } : Ctx).TagAt r := fun r hr' h c hc hf hB =>
    h c hc hf fun i => by rw [← (hr r hr').1]; exact hB i
  cases a with
  | gp r lo hi al =>
    refine h.imp id ?_
    rintro ⟨o, h1, h2, h3, v1, u1, h4, h5⟩
    exact ⟨o, h1, h2, h3, v1, u1, hRV r (by simp [AV.refs]) _ _ h4, h5⟩
  | pint r =>
    obtain ⟨v1, u1, h4, h5⟩ := h
    exact ⟨v1, u1, hRV r (by simp [AV.refs]) _ _ h4, h5⟩
  | andp Ls =>
    obtain ⟨x, y, b, h1, h2, h3, h4, h5⟩ := h
    exact ⟨x, y, b, h1, h2, h3, h4, fun hb q hq => hCA _ hq (h5 hb q hq)⟩
  | bit Ls => exact ⟨h.1, fun hb q hq => hCA _ hq (h.2 hb q hq)⟩
  | tst Ls => exact ⟨h.1, fun hb q hq => hCA _ hq (h.2 hb q hq)⟩
  | tag w r => exact ⟨h.1, fun b hb hb' => hTA r (by simp [AV.refs]) (h.2 b hb hb')⟩
  | istag r => exact ⟨h.1, fun hb => hTA r (by simp [AV.refs]) (h.2 hb)⟩
  | shz r => obtain ⟨h0, x, y, h1, h2⟩ := h; exact ⟨h0, x, y, hRV r (by simp [AV.refs]) _ _ h1, h2⟩
  | hdrd k r => obtain ⟨h0, x, y, h1, h2⟩ := h; exact ⟨h0, x, y, hRV r (by simp [AV.refs]) _ _ h1, h2⟩
  | _ => exact h

/-! ## Jumps -/

/-- The registers after the parameters of a block are bound. -/
theorem bindInto_regs (R : Regs) : ∀ (ps args : List MArg) (vs : List RuntimeValue), ps.length = args.length →
    args.mapM (fun a => R a.1) = some vs → (ps.map (·.1)).Nodup →
    ∃ R', bindInto R ps vs = some R' ∧ (∀ q ∈ ps.zip args, R' q.1.1 = R q.2.1) ∧
      ∀ r, r ∉ ps.map (·.1) → R' r = R r
  | [], [], vs, _, h, _ => by
    cases h; exact ⟨R, rfl, fun q hq => (by cases hq), fun _ _ => rfl⟩
  | [], _ :: _, _, h, _, _ => by cases h
  | _ :: _, [], _, h, _, _ => by cases h
  | p :: ps, a :: args, vs, hl, h, hnd => by
    simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨v, h1, vs', h2, h3⟩ := h
    cases h3
    obtain ⟨h4, h5⟩ := List.nodup_cons.1 hnd
    obtain ⟨R', h6, h7, h8⟩ := bindInto_regs R ps args vs' (Nat.succ.inj hl) h2 h5
    refine ⟨R'.set p.1 v, by simp only [bindInto, h6]; rfl, ?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.1 hq with rfl | hq
      · rw [Regs.set_same, h1]
      · have hq1 : q.1.1 ∈ ps.map (·.1) := List.mem_map_of_mem (List.of_mem_zip hq).1
        rw [Regs.set_other _ _ (fun he => h4 (by show p.1 ∈ _; rw [← he]; exact hq1))]
        exact h7 q hq
    · intro r hr
      simp only [List.map_cons, List.mem_cons, not_or] at hr
      rw [Regs.set_other _ _ hr.1]; exact h8 r hr.2

theorem known_args (h : Sim X s) : ∀ (args : List MArg), (args.all fun a => (s.get a.1).isSome) = true →
    ∃ (vs : W → List RuntimeValue) (us : List RuntimeValue),
      (∀ i, args.mapM (fun a => X.R i a.1) = some (vs i)) ∧ args.mapM (fun a => X.ρ a.1) = some us
  | [], _ => ⟨_, _, fun _ => rfl, rfl⟩
  | a :: args, hf => by
    simp only [List.all_cons, Bool.and_eq_true] at hf
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hf.1
    obtain ⟨v, u, h1, -⟩ := h.get hb
    obtain ⟨vs, us, h3, h4⟩ := known_args h args hf.2
    exact ⟨_, _, fun i => by simp only [List.mapM_cons, h1.1 i, h3 i]; rfl,
      by simp only [List.mapM_cons, h1.2, h4]; rfl⟩

/-- **A jump**: the annotation of the target holds after the parameters are bound. -/
theorem entails_sound (h : Sim X s) {ps args : List MArg} {t : ASt} (he : entails s ps args t = true) :
    ∃ (vs : W → List RuntimeValue) (us : List RuntimeValue) (R' : W → Regs) (ρ' : Regs), (∀ i, args.mapM (fun a => X.R i a.1) = some (vs i)) ∧ args.mapM (fun a => X.ρ a.1) = some us ∧
      (∀ i, bindInto (X.R i) ps (vs i) = some (R' i)) ∧ bindInto X.ρ ps us = some ρ' ∧
      Sim { X with R := R', ρ := ρ' } t := by
  unfold entails at he
  simp only [Bool.and_eq_true, decide_eq_true_eq] at he
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hp, hpt⟩, hlen⟩, hnd⟩, hkn⟩, harm⟩, henv⟩, hfac⟩, hhp⟩ := he
  obtain ⟨vs, us, h1, h2⟩ := known_args h args hkn
  have hR := fun i => bindInto_regs (X.R i) ps args (vs i) hlen (h1 i) hnd
  obtain ⟨ρ', h3, h4, h5⟩ := bindInto_regs X.ρ ps args us hlen h2 hnd
  have hc := fun i => Classical.choose_spec (hR i)
  generalize (fun i => Classical.choose (hR i)) = R', hRdef : (fun i => Classical.choose (hR i)) = R' at *
  have hc : ∀ i, bindInto (X.R i) ps (vs i) = some (R' i) ∧ (∀ q ∈ ps.zip args, R' i q.1.1 = X.R i q.2.1) ∧
      ∀ r, r ∉ ps.map (·.1) → R' i r = X.R i r := fun i => by rw [← hRdef]; exact hc i
  have hout : ∀ r, r ∉ ps.map (·.1) → (∀ i, R' i r = X.R i r) ∧ ρ' r = X.ρ r :=
    fun r hr => ⟨fun i => (hc i).2.2 r hr, h5 r hr⟩
  refine ⟨vs, us, R', ρ', h1, h2, fun i => (hc i).1, h3, ⟨h.mr, h.gp, fun e he => ?_, fun f hf => ?_, ?_, fun ha => ?_, fun q hq => ?hq⟩⟩
  case hq =>
    have := List.all_eq_true.1 hhp q hq
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
    obtain ⟨v, u, h8, h9⟩ := h.hp q (List.contains_iff_mem.1 this.1)
    have hne : q ∉ ps.map (·.1) := by simpa using this.2
    refine ⟨v, u, ⟨fun i => ?_, ?_⟩, h9⟩
    · show R' i q = _
      rw [(hout _ hne).1]; exact h8.1 i
    · show ρ' q = _
      rw [(hout _ hne).2]; exact h8.2
  · have := List.all_eq_true.1 henv e he
    split at this
    · rename_i q hq
      obtain ⟨a, h6, h7⟩ := (Option.any_eq_true _ _).1 this
      rw [Bool.and_eq_true] at h7
      obtain ⟨v, u, h8, h9⟩ := h.get h6
      have h10 := List.mem_of_find?_eq_some hq
      have h11 : q.1.1 = e.1 := by simpa using List.find?_some hq
      refine ⟨v, u, ⟨fun i => ?_, ?_⟩, (avLe_sound h h7.1 h9).regs fun r hr => ?_⟩
      · show R' i e.1 = _
        rw [← h11, (hc i).2.1 q h10]; exact h8.1 i
      · show ρ' e.1 = _
        rw [← h11, h4 q h10]; exact h8.2
      · rw [List.isEmpty_iff.1 h7.2] at hr; cases hr
    · rename_i hq
      rw [Bool.and_eq_true] at this
      obtain ⟨h12, h13⟩ := this
      obtain ⟨a, h6, h7⟩ := (Option.any_eq_true _ _).1 h12
      obtain ⟨v, u, h8, h9⟩ := h.get h6
      have hne : e.1 ∉ ps.map (·.1) := by
        intro hm
        obtain ⟨p, hp1, hp2⟩ := List.mem_map.1 hm
        obtain ⟨k, hk, hk'⟩ := List.mem_iff_getElem.1 hp1
        have hz : (p, args[k]'(hlen ▸ hk)) ∈ ps.zip args := by
          rw [← hk']
          exact List.mem_iff_getElem.2 ⟨k, by simp [← hlen, hk], by simp⟩
        have := List.find?_eq_none.1 hq _ hz
        exact this (beq_iff_eq.2 hp2)
      refine ⟨v, u, ⟨fun i => ?_, ?_⟩, (avLe_sound h h7 h9).regs fun r hr => hout r ?_⟩
      · show R' i e.1 = _
        rw [(hout _ hne).1]; exact h8.1 i
      · show ρ' e.1 = _
        rw [(hout _ hne).2]; exact h8.2
      · have := List.all_eq_true.1 h13 r hr
        simpa using this
  · have := List.all_eq_true.1 hfac f hf
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
    obtain ⟨h6, h7⟩ := this
    have hne : f.1 ∉ ps.map (·.1) := by simpa using h7
    have h8 := h.facts f (List.contains_iff_mem.1 h6)
    have hB : ∀ c, ({ X with R := R', ρ := ρ' } : Ctx).IsB f.1 c → X.IsB f.1 c := fun c hB i => by
      rw [← (hout _ hne).1]; exact hB i
    split <;> rename_i hf2 <;> simp only [hf2, ite_true, ite_false, Bool.false_eq_true] at h8
    · exact fun c hc hf hB' => h8 c hc hf (hB c hB')
    · exact fun c hc hf hB' => h8 c hc hf (hB c hB')
  · have := h.pend
    rw [hp] at this; rw [hpt]; exact this
  · exact h.armed (by simpa [ha] using harm)

/-! ## Branches -/

/-- The state on the true edge. -/
theorem onTrue_sound (h : Sim X s) (hp : s.pend = none) {c : String} {v : W → RuntimeValue} {u : RuntimeValue}
    (hv : X.RV c v u) (h1 : ∀ i, v i = .int 1 (.val 1)) {t e : String} {ta ea : List MArg}
    (hN : NOpt (termN X.ap s (.condBr c t ta e ea))) : Sim X (s.onTrue c) := by
  unfold ASt.onTrue
  split
  · rename_i Ls hc
    obtain ⟨v', u', h2, -, h3⟩ := h.get hc
    obtain ⟨rfl, rfl⟩ := hv.uniq h2
    refine ⟨h.mr, h.gp, fun e he => ?_, h.facts, h.pend, h.armed, h.hp⟩
    simp only [ASt.refine, List.mem_map] at he
    obtain ⟨e', he', rfl⟩ := he
    obtain ⟨v1, u1, h4, h5⟩ := h.env e' he'
    split
    · rename_i hr
      rw [Bool.and_eq_true] at hr
      obtain ⟨v2, u2, h6, h7⟩ := h3 h1 e'.1 (List.contains_iff_mem.1 hr.1)
      exact ⟨v2, u2, h6, h7⟩
    · exact ⟨v1, u1, h4, h5⟩
  · rename_i r hc
    obtain ⟨v', u', h2, -, h3⟩ := h.get hc
    obtain ⟨rfl, rfl⟩ := hv.uniq h2
    refine ⟨h.mr, h.gp, h.env, fun f hf => ?_, h.pend, h.armed, h.hp⟩
    rcases List.mem_cons.1 hf with rfl | hf
    · intro d hd hf hB
      have hpd : X.pd = none := by have := h.pend; rw [hp] at this; exact this
      refine ⟨fun hap => ?_, (h.mr.hd d hd hf (by rw [hpd]; intro h; cases h)).clo (h3 h1 d hd hf hB)⟩
      rcases hN with hN | hN
      · exact h.mr.st.geo.old hN d (h.mr.st.sub d hd)
      · simp [termN, hap, hc] at hN
    · exact h.facts f hf
  · exact h

/-! ## Runs -/

/-- The outcome of a run of blocks. -/
def RPost (X : Ctx) (rt : MTy) (a : W → RuntimeValue × MemoryState) (b : RuntimeValue × MemoryState) : Prop :=
  ∃ H' L' M' m' v u, (∀ c ∈ X.H, c ∈ H') ∧ MS X.lo X.hi X.Comp H' L' M' m' ∧ SameG X.m m' ∧
    m'.depth = X.m.depth ∧ (∀ i, a i = (v i, M' i)) ∧ b = (u, m') ∧ TyR H' rt v u

theorem RPost.step {X X' : Ctx} (h : Step X X') {rt : MTy} {a : W → RuntimeValue × MemoryState}
    {b : RuntimeValue × MemoryState} (hr : RPost X' rt a b) : RPost X rt a b := by
  obtain ⟨H', L', M', m', v, u, h1, h2, h3, h4, h5⟩ := hr
  rw [h.lo, h.hi, h.comp] at h2
  exact ⟨H', L', M', m', v, u, fun c hc => h1 c (h.sub c hc), h2, h.sg.trans h3, h4.trans h.dep, h5⟩

/-- The blocks are annotated. -/
def BlocksOK (sig : Sig) (Comp : ByteArray → Bool) (bs : List MBlock) (A : Ann) (rt : MTy) : Prop :=
  ∀ b ∈ bs, blockOK sig Comp bs A rt b = true

/-- **Runs of annotated blocks are related.** -/
theorem run_sound (hT : TyOK T) {bs : List MBlock} {A : Ann} {rt : MTy} : ∀ (fuel : Nat) {X : Ctx} {s s' : ASt}
    {ops : List MOp} {term : MTerm}, Orc X.lo X.hi X.Comp sig T cM cA → BlocksOK sig X.Comp bs A rt →
    Sim X s → stOps sig X.Comp s ops = some s' → termOK bs A rt s' term = true →
    (∀ b ∈ bs, NOpt (blockN X.ap sig X.Comp A b)) → NOpt (opsN X.ap sig X.Comp s ops term) →
    SimO (fun i => runFrom T (cM i) bs fuel ops term (X.R i) (X.M i)) (runFrom T cA bs fuel ops term X.ρ X.m)
      (RPost X rt)
  | 0, X, s, s', ops, term, _, _, _, _, _, _, _ => .inl ⟨none, rfl⟩
  | fuel + 1, X, s, s', ops, term, hO, hbs, h, hs, ht, hbN, hN => by
    simp only [runFrom]
    refine SimO.bind (f := fun i q => _) (ops_sound hT ops hO h hs hN) fun a b hab => ?_
    obtain ⟨X1, hst, h1, ha, rfl⟩ := hab
    obtain rfl : a = fun i => (X1.R i, X1.M i) := funext ha
    refine SimO.mono (R := RPost X1 rt) ?_ fun a b hr => hr.step hst
    have hO1 := hO.step hst
    have hbs1 : BlocksOK sig X1.Comp bs A rt := by rw [hst.comp]; exact hbs
    have hbN1 : ∀ b ∈ bs, NOpt (blockN X1.ap sig X1.Comp A b) := by rw [hst.comp, hst.ap]; exact hbN
    have hN1 : NOpt (termN X1.ap s' term) := by rw [hst.ap]; exact hN.term hs
    -- a jump from a state
    have jump : ∀ (t : ASt) (l : String) (args : List MArg), Sim X1 t → jumpOK bs A t l args = true →
        SimO (fun i => match blockOf bs l, args.mapM (fun a => X1.R i a.1) with
          | some b, some vs =>
            match bindInto (X1.R i) b.args vs with
            | some regs' => runFrom T (cM i) bs fuel b.ops.toList b.term regs' (X1.M i)
            | none => .fail none
          | _, _ => .fail none)
          (match blockOf bs l, args.mapM (fun a => X1.ρ a.1) with
          | some b, some vs =>
            match bindInto X1.ρ b.args vs with
            | some regs' => runFrom T cA bs fuel b.ops.toList b.term regs' X1.m
            | none => .fail none
          | _, _ => .fail none) (RPost X1 rt) := by
      intro t l args ht hj
      unfold jumpOK at hj
      split at hj
      case h_2 => cases hj
      rename_i b t' hb hA
      obtain ⟨vs, us, R', ρ', h2, h3, h4, h5, h6⟩ := entails_sound ht hj
      have hb' : blockOf bs l = some b := hb
      have hl : b.label = l := by simpa using List.find?_some hb
      have hok := hbs1 b (List.mem_of_find?_eq_some hb)
      unfold blockOK at hok
      rw [hl, hA] at hok
      simp only at hok
      split at hok
      case h_2 => cases hok
      rename_i t'' hops
      have := run_sound hT fuel (X := { X1 with R := R', ρ := ρ' }) hO1 hbs1 h6 hops hok hbN1 (by
        have := hbN1 b (List.mem_of_find?_eq_some hb)
        unfold blockN at this
        rw [hl, hA] at this
        exact this)
      refine SimO.congr this (fun i => ?_) ?_
      · simp only [hb', h2, h4]
      · simp only [hb', h3, h5]
    cases term with
    | ret q =>
      obtain ⟨r, tr⟩ := q
      simp only [termOK, Bool.and_eq_true, decide_eq_true_eq] at ht
      obtain ⟨v, u, h2, h3⟩ := fits_sound h1 ht.2
      simp only [h2.1, h2.2]
      exact .ok ⟨X1.H, X1.L, X1.M, X1.m, v, u, fun _ h => h, h1.ms ht.1, .refl _, rfl, fun _ => rfl, rfl, h3⟩
    | br l args => exact jump s' l args h1 ht
    | condBr c t ta e ea =>
      simp only [termOK, Bool.and_eq_true, decide_eq_true_eq] at ht
      obtain ⟨⟨⟨hp, hc⟩, hj1⟩, hj2⟩ := ht
      obtain ⟨a, h2, h3⟩ := (Option.any_eq_true _ _).1 hc
      obtain ⟨v, u, h4, h5⟩ := h1.get h2
      rcases h1.isCl h3 h5 with ⟨w, x, y, h6, h7, h8⟩ | ⟨x, y, h6, h7, h8⟩
      · by_cases hw : w = 1
        · subst hw
          cases x with
          | poison => exact .inr (.inr (.inl ⟨none, none, by simp only [h4.1, h6]⟩))
          | val x =>
            obtain rfl : y = .val x := h8.resolve_left (by intro h; cases h)
            simp only [h4.1, h6, h4.2, h7]
            by_cases hx : x = 1
            · subst hx
              simp only [ite_true]
              exact jump _ t ta (onTrue_sound h1 hp h4 h6 hN1) hj1
            · simp only [hx, ite_false]
              exact jump s' e ea h1 hj2
        · refine .inl ⟨none, ?_⟩
          simp only [h4.2, h7]
          split
          · rename_i h9; simp only [Option.some.injEq, RuntimeValue.int.injEq] at h9; exact absurd h9.1 hw
          · rename_i h9; simp only [Option.some.injEq, RuntimeValue.int.injEq] at h9; exact absurd h9.1 hw
          · rfl
      · refine .inl ⟨none, ?_⟩
        simp only [h4.2, h7]
    | «switch» v ty d cases =>
      cases ty with
      | ptr => cases ht
      | i w =>
        simp only [termOK, Bool.and_eq_true] at ht
        obtain ⟨⟨hc, hj1⟩, hj2⟩ := ht
        obtain ⟨a, h2, h3⟩ := (Option.any_eq_true _ _).1 hc
        obtain ⟨vv, u, h4, h5⟩ := h1.get h2
        rcases int_cl h4 (h1.isCl h3 h5) w with h6 | ⟨x, y, -, -, h6, h7, h8⟩
        · exact .inl ⟨none, by simp only [h6]⟩
        · cases x with
          | poison => exact .inr (.inr (.inl ⟨none, none, by simp only [h6]⟩))
          | val x =>
            obtain rfl : y = .val x := h8.resolve_left (by intro h; cases h)
            simp only [h6, h7]
            refine jump s' _ [] h1 ?_
            cases hf : cases.find? fun c => BitVec.ofNat w c.1 == x with
            | none => exact hj1
            | some c => exact List.all_eq_true.1 hj2 c (List.mem_of_find?_eq_some hf)
    | unreachable => exact .inr (.inr (.inl ⟨none, none, rfl⟩))

/-! ## Functions -/

theorem ArgsR.length {H : List Cell} : ∀ {ps : List MTy} {vs : W → List RuntimeValue} {us : List RuntimeValue},
    ArgsR H ps vs us → us.length = ps.length
  | _, _, _, .nil => rfl
  | _, _, _, .cons _ hs => congrArg (· + 1) hs.length

/-- A wrong number of arguments. -/
theorem bindArgs_len : ∀ (ps : List MArg) (vs : List RuntimeValue), ps.length ≠ vs.length → bindArgs ps vs = none
  | [], [], h => absurd rfl h
  | [], _ :: _, _ => rfl
  | _ :: _, [], _ => rfl
  | _ :: ps, _ :: vs, h => by
    simp only [bindArgs, bindArgs_len ps vs fun he => h (congrArg (· + 1) he)]; rfl

/-- The registers at the entry of a function. -/
theorem bindArgs_regs {H : List Cell} : ∀ (as : List MArg) {vs : W → List RuntimeValue} {us : List RuntimeValue},
    ArgsR H (as.map (·.2)) vs us → (as.map (·.1)).Nodup →
    ∃ (R : W → Regs) (ρ : Regs), (∀ i, bindArgs as (vs i) = some (R i)) ∧ bindArgs as us = some ρ ∧
      ∀ a ∈ as, ∃ v u, (∀ i, R i a.1 = some (v i)) ∧ ρ a.1 = some u ∧ TyR H a.2 v u
  | [], vs, us, h, _ => by
    cases h; exact ⟨_, _, fun _ => rfl, rfl, fun a ha => by cases ha⟩
  | a :: as, vs, us, h, hnd => by
    obtain ⟨h4, h5⟩ := List.nodup_cons.1 hnd
    cases h with
    | cons h hs =>
      rename_i v u vs us
      obtain ⟨R, ρ, h1, h2, h3⟩ := bindArgs_regs as hs h5
      refine ⟨fun i => (R i).set a.1 (v i), ρ.set a.1 u, fun i => by simp only [bindArgs, h1]; rfl,
        by simp only [bindArgs, h2]; rfl, fun b hb => ?_⟩
      rcases List.mem_cons.1 hb with rfl | hb
      · exact ⟨v, u, fun i => Regs.set_same _ _ _, Regs.set_same _ _ _, h⟩
      · obtain ⟨v', u', h6, h7, h8⟩ := h3 b hb
        have hne : b.1 ≠ a.1 := fun he => h4 (by
          show a.1 ∈ _; rw [← he]; exact List.mem_map_of_mem hb)
        exact ⟨v', u', fun i => by show (R i).set a.1 (v i) b.1 = _; rw [Regs.set_other _ _ hne]; exact h6 i, by rw [Regs.set_other _ _ hne]; exact h7, h8⟩

theorem popFrame_sg (m : MemoryState) (d : Nat) : SameG m (m.popFrame d) := by
  have hb : ∀ (i : Nat), (m.popFrame d).objects[i]?.map (·.base) = m.objects[i]?.map (·.base) := by
    intro i
    simp only [MemoryState.popFrame, Array.getElem?_map, Option.map_map]
    congr 1; funext o; simp only [Function.comp]; split <;> rfl
  exact ⟨pointerToGlobal_congr rfl fun s i _ => hb i, globalAt?_congr' rfl fun s i _ => hb i⟩

/-- The mode in which a function passes the second check. -/
theorem NOpt.mode {Comp : ByteArray → Bool} {k : Entry} {f : MFunc} (h : NOpt (arN sig Comp k f)) :
    ∃ ap, (k = .app → ap = true) ∧ NOpt (arNm ap sig Comp k f) := by
  rcases h with h | h
  · exact ⟨true, fun _ => rfl, .inl h⟩
  · simp only [arN, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne] at h
    rcases h with h | ⟨h1, h⟩
    · exact ⟨true, fun _ => rfl, .inr h⟩
    · exact ⟨false, fun h2 => absurd h2 h1, .inr h⟩

/-- **From the entry of a function to its return.** -/
theorem entry_sound (hT : TyOK T) {lo hi : Nat} {Comp : ByteArray → Bool} (hO : Orc lo hi Comp sig T cM cA)
    {f : MFunc} {k : Entry} (hf : arOK sig Comp k f = true) (hfN : NOpt (arN sig Comp k f)) (fuel : Nat) {H L : List Cell} {M : W → MemoryState}
    {m : MemoryState} (hm : MS lo hi Comp H L M m) {vs : W → List RuntimeValue} {us : List RuntimeValue}
    (hen : ∀ ap, (k = .app → ap = true) → ∀ b bs, f.blocks = b :: bs → f.params = b.args.map (·.2) → (b.args.map (·.1)).Nodup →
      (k = .comp → b.args.length = 1 ∨ ∀ a ∈ b.args, a.2 = .ptr) →
      ∃ R ρ, (∀ i, bindArgs b.args (vs i) = some (R i)) ∧ bindArgs b.args us = some ρ ∧
        Sim ⟨lo, hi, Comp, H, L, M, m, none, R, ρ, ap⟩ (entrySt k b.args)) :
    SimO (fun i => runFuncCFG T (cM i) fuel f (vs i).toArray (M i)) (runFuncCFG T cA fuel f us.toArray m)
      (Post lo hi Comp H m f.ret) := by
  unfold arOK at hf
  cases hbl : f.blocks with
  | nil => exact .inl ⟨none, by simp only [runFuncCFG, hbl]⟩
  | cons b bs =>
    rw [hbl] at hf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hf
    obtain ⟨ap, hap, hfN⟩ := hfN.mode
    have hbN : ∀ b' ∈ b :: bs, NOpt (blockN ap sig Comp
        (infer sig Comp (b :: bs) 12 [(b.label, entrySt k b.args)]) b') := fun b' hb' => by
      refine hfN.imp id fun h => ?_
      unfold arNm at h
      rw [hbl] at h
      exact List.all_eq_true.1 h b' hb'
    generalize infer sig Comp (b :: bs) 12 [(b.label, entrySt k b.args)] = A at h4 h5 hbN
    obtain ⟨R, ρ, h6, h7, h8⟩ := hen ap hap b bs hbl h1 h2 (fun hk => by
      subst hk
      simp only [bne_self_eq_false, Bool.false_or, Bool.or_eq_true, beq_iff_eq, List.all_eq_true] at h3
      exact h3.imp id fun h a ha => by
        have h' := h a ha
        revert h'
        cases a.2 with
        | ptr => exact fun _ => rfl
        | i w => exact fun h' => nomatch h')
    have hbs : BlocksOK sig Comp (b :: bs) A f.ret := fun b' hb' => by
      have := List.all_eq_true.1 h5 b' hb'
      rw [Bool.and_eq_true] at this; exact this.2
    have hok := hbs b List.mem_cons_self
    unfold blockOK at hok
    rw [h4] at hok
    simp only at hok
    split at hok
    case h_2 => cases hok
    rename_i t hops
    -- one frame deeper
    have hpush : Sim ⟨lo, hi, Comp, H, L, fun w => { M w with depth := (M w).depth + 1 },
        { m with depth := m.depth + 1 }, none, R, ρ, ap⟩ (entrySt k b.args) := by
      refine ⟨h8.mr.push, h8.gp, fun e he => ?_, fun g hg => ?_, ?_, h8.armed, h8.hp⟩
      · obtain ⟨v, u, h9, h10⟩ := h8.env e he
        exact ⟨v, u, h9, h10.ext ⟨lo, hi, Comp, H, L, fun w => { M w with depth := (M w).depth + 1 },
          { m with depth := m.depth + 1 }, none, R, ρ, ap⟩ (fun _ h => h) rfl (fun _ => rfl) rfl rfl
          fun r _ ht c hc hf hB => ht c hc hf hB⟩
      · have := h8.facts g hg
        split <;> rename_i hg2 <;> simp only [hg2, ite_true, ite_false, Bool.false_eq_true] at this
        · exact fun c hc hf hB => ⟨(this c hc hf hB).1, CloW.same (M := M) (m := m)
            (fun _ _ _ _ => ⟨fun _ => rfl, rfl⟩) (fun _ => rfl) (this c hc hf hB).2⟩
        · exact fun c hc hf hB => ⟨(this c hc hf hB).1, (this c hc hf hB).2⟩
      · have := h8.pend
        cases k <;> exact this
    have hrun := run_sound hT fuel (X := ⟨lo, hi, Comp, H, L, fun w => { M w with depth := (M w).depth + 1 },
        { m with depth := m.depth + 1 }, none, R, ρ, ap⟩) hO hbs hpush hops hok hbN (by
        have := hbN b List.mem_cons_self
        unfold blockN at this
        rw [h4] at this
        exact this)
    refine SimO.congr (x := fun i => runFrom T (cM i) (b :: bs) fuel b.ops.toList b.term (R i)
        { M i with depth := (M i).depth + 1 } >>= fun q => .ok (q.2.popFrame m.depth, #[q.1]))
      (y := runFrom T cA (b :: bs) fuel b.ops.toList b.term ρ { m with depth := m.depth + 1 } >>= fun q =>
        .ok (q.2.popFrame m.depth, #[q.1])) ?_ (fun i => ?_) ?_
    · refine SimO.bind (f := fun _ q => _) hrun fun a c hac => .ok ?_
      obtain ⟨H', L', M', m', v, u, h9, h10, h11, h12, h13, rfl, h14⟩ := hac
      refine ⟨H', _, _, _, v, u, h9, ⟨h10.mr.pop m.depth, (popFrame_sg _ _).gp h10.gp⟩,
        SameG.trans (b := { m with depth := m.depth + 1 }) ⟨fun _ => rfl, fun _ => rfl⟩ (h11.trans (popFrame_sg _ _)),
        rfl, fun i => by simp only [h13], rfl, h14⟩
    · simp only [runFuncCFG, hbl, h6, hm.mr.dep i]; rfl
    · simp only [runFuncCFG, hbl, h7]; rfl

/-- **A function of the table keeps the relation.** -/
theorem fun_sound (hT : TyOK T) {lo hi : Nat} {Comp : ByteArray → Bool} (hO : Orc lo hi Comp sig T cM cA)
    {f : MFunc} (hf : arOK sig Comp .plain f = true) (fuel : Nat)
    (hfN : NOpt (arN sig Comp .plain f) := by exact .inl rfl) :
    FunR lo hi Comp f.params f.ret (fun i => runFuncCFG T (cM i) fuel f) (runFuncCFG T cA fuel f) := by
  intro H L M m hm vs us hv
  refine entry_sound hT hO hf hfN fuel hm fun ap _ b bs _ h1 h2 _ => ?_
  rw [h1] at hv
  obtain ⟨R, ρ, h3, h4, h5⟩ := bindArgs_regs b.args hv h2
  refine ⟨R, ρ, h3, h4, hm.mr, hm.gp, fun e he => ?_, fun g hg => (by cases hg), rfl, fun h => (by cases h), fun _ h => (by cases h)⟩
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 he
  obtain ⟨v, u, h6, h7, h8⟩ := h5 a ha
  refine ⟨v, u, ⟨h6, h7⟩, ?_⟩
  obtain ⟨r, t⟩ := a
  cases t <;> exact h8

omit [NumB] in
/-- A companion function on registers is entered as a function of the table. -/
theorem entrySt_many {args : List MArg} (h : args.length ≠ 1) : entrySt .comp args = entrySt .plain args := by
  match args, h with
  | [], _ => rfl
  | [_], h => exact absurd rfl h
  | _ :: _ :: _, _ => rfl

/-- **A companion function keeps the relation.** -/
theorem comp_sound (hT : TyOK T) {lo hi : Nat} {Comp : ByteArray → Bool} (hO : Orc lo hi Comp sig T cM cA)
    {f : MFunc} (hf : arOK sig Comp .comp f = true) (hr : f.ret = .ptr) (fuel : Nat)
    (hfN : NOpt (arN sig Comp .comp f) := by exact .inl rfl) :
    CompR lo hi Comp (fun i => runFuncCFG T (cM i) fuel f) (runFuncCFG T cA fuel f) := by
  intro H L M m hm vs us hv
  rw [← hr]
  -- a call with a wrong number of arguments fails in the arena run
  by_cases hlen : ∀ b bs, f.blocks = b :: bs → b.args.length = us.length
  case neg =>
    simp only [Classical.not_forall] at hlen
    obtain ⟨b, bs, hbl, hne⟩ := hlen
    exact .inl ⟨none, by simp only [runFuncCFG, hbl, bindArgs_len _ _ hne]⟩
  rcases hv with ⟨c, hc, hfr, hvs, rfl⟩ | ⟨n, hn, hv⟩
  case inr =>
    have hl := hv.length
    rw [List.length_replicate] at hl
    refine entry_sound hT hO hf hfN fuel hm fun ap _ b bs hbl h1 h2 h3 => ?_
    have hlb := hlen b bs hbl
    have h3 := (h3 rfl).resolve_left (by omega)
    have he : List.replicate n MTy.ptr = b.args.map (·.2) := by
      refine (List.eq_replicate_iff.2 ⟨by rw [List.length_map]; omega, fun t ht => ?_⟩).symm
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ht
      exact h3 a ha
    rw [he] at hv
    obtain ⟨R, ρ, h3, h4, h5⟩ := bindArgs_regs b.args hv h2
    rw [entrySt_many (by omega)]
    refine ⟨R, ρ, h3, h4, hm.mr, hm.gp, fun e he => ?_, fun g hg => (by cases hg), rfl, fun h => (by cases h), fun _ h => (by cases h)⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 he
    obtain ⟨v, u, h6, h7, h8⟩ := h5 a ha
    refine ⟨v, u, ⟨h6, h7⟩, ?_⟩
    obtain ⟨r, t⟩ := a
    cases t <;> exact h8
  obtain rfl : vs = fun i => [.addr (.val (ptrAt (c.base i)))] := funext hvs
  refine entry_sound hT hO hf hfN fuel hm (vs := fun i => [.addr (.val (ptrAt (c.base i)))])
    (us := [.addr (.val (ptrAt c.y))]) fun ap _ b bs hbl _ _ _ => ?_
  have h1 := hlen b bs hbl
  cases hba : b.args with
  | nil => rw [hba] at h1; cases h1
  | cons a as =>
    cases as with
    | cons _ _ => rw [hba] at h1; simp at h1
    | nil =>
      refine ⟨_, _, fun i => rfl, rfl, hm.mr, hm.gp, fun e he => ?_, fun g hg => (by cases hg), rfl, fun h => (by cases h), fun _ h => (by cases h)⟩
      obtain rfl := List.mem_singleton.1 he
      exact ⟨fun i => .addr (.val (ptrAt (c.base i))), .addr (.val (ptrAt c.y)),
        ⟨fun i => Regs.set_same (fun _ => none) _ _, Regs.set_same (fun _ => none) _ _⟩, c, hc, hfr, fun _ => rfl, rfl⟩

/-! ## `pg_apply_1` -/

/-- The first argument points to an object with tag 245. -/
def tagOK (a : Array RuntimeValue) (m : MemoryState) : Bool :=
  match a.toList with
  | .addr (.val p) :: _ => (m.byte (UInt64.ofNat (p.address.toNat + 7))).value == 245 &&
      (m.byte (UInt64.ofNat (p.address.toNat + 7))).poison == 0
  | _ => false

/-- `pg_apply_1` in a world with a gap: undefined behaviour if the first argument is not a closure; the gap
    is made before its `alloca`. -/
def gapApp (c : Nat) (g : AllocFn) : AllocFn := fun a m => if tagOK a m then g a (padMem c gapQ m) else .ub none

/-- The first argument is not the address of a number cell. Without number objects this is not asked. -/
def alOK (a : Array RuntimeValue) : Bool := match NumB.k with
  | none => true
  | some _ => match a.toList with
    | .addr (.val p) :: _ => p.address.toNat % 16 == 0
    | _ => false

/-- `pg_apply_1` in a world with a gap: with number objects it is also undefined behaviour at a number cell. -/
def gapAppN (c : Nat) (g : AllocFn) : AllocFn := fun a m => if alOK a then gapApp c g a m else .ub none

theorem gapAppN_old (hk : NumB.k = none) (c : Nat) (g : AllocFn) (a : Array RuntimeValue) (m : MemoryState) :
    gapAppN c g a m = gapApp c g a m := by
  have : alOK a = true := by unfold alOK; rw [hk]
  simp only [gapAppN, this, if_true]

/-- **`pg_apply_1` keeps the relation.** -/
theorem app_sound (hT : TyOK T) {lo hi : Nat} {Comp : ByteArray → Bool} (hO : Orc lo hi Comp sig T cM cA)
    {f : MFunc} (hf : arOK sig Comp .app f = true) (fuel : Nat) {F : W → AllocFn}
    (h0 : ∀ a m, F none a m = runFuncCFG T (cM none) fuel f a m)
    (hS : ∀ c a m, F (some c) a m = gapAppN c (runFuncCFG T (cM (some c)) fuel f) a m)
    (hfN : NOpt (arN sig Comp .app f) := by exact .inl rfl) :
    FunR lo hi Comp f.params f.ret F (runFuncCFG T cA fuel f) := by
  intro H L M m hm vs us hv
  by_cases hal : ∀ c, alOK (vs (some c)).toArray = true
  case neg =>
    obtain ⟨c, hc⟩ := Classical.not_forall.1 hal
    refine .inr (.inr (.inl ⟨some c, none, ?_⟩))
    simp only [hS, gapAppN, hc, if_false, Bool.false_eq_true]
  by_cases htag : ∀ c, tagOK (vs (some c)).toArray (M (some c)) = true
  case neg =>
    obtain ⟨c, hc⟩ := Classical.not_forall.1 htag
    refine .inr (.inr (.inl ⟨some c, none, ?_⟩))
    simp only [hS, gapAppN, hal c, if_true, gapApp, hc, if_false, Bool.false_eq_true]
  have hpad := hm.mr.pad
  have hm' : MS lo hi Comp H L (padW M) m := ⟨hpad.1, hm.gp⟩
  refine SimO.congr (x := fun i => runFuncCFG T (cM i) fuel f (vs i).toArray (padW M i)) ?_ (fun i => ?_) rfl
  case refine_2 =>
    cases i with
    | none => exact h0 _ _
    | some c => simp only [hS, gapAppN, hal c, gapApp, htag c, if_true]; rfl
  refine entry_sound hT hO hf hfN fuel hm' fun ap _ b bs _ h1 h2 _ => ?_
  rw [h1] at hv
  obtain ⟨R, ρ, h3, h4, h5⟩ := bindArgs_regs b.args hv h2
  refine ⟨R, ρ, h3, h4, hm'.mr, hm'.gp, fun e he => ?_, fun g hg => ?_, rfl, fun _ => hpad.2, fun _ h => (by cases h)⟩
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 he
    obtain ⟨v, u, h6, h7, h8⟩ := h5 a ha
    refine ⟨v, u, ⟨h6, h7⟩, ?_⟩
    obtain ⟨r, t⟩ := a
    cases t <;> exact h8
  · -- the first parameter is a closure
    cases hba : b.args with
    | nil => rw [hba] at hg; cases hg
    | cons a as =>
      rw [hba] at hg hv h3
      obtain rfl : g = (a.1, true) := by simpa [entrySt] using hg
      intro c hc hfr hB
      have hc0 := h3 (some 0)
      cases hvv : vs (some 0) with
      | nil => rw [hvv] at hc0; cases hc0
      | cons v0 vr =>
        rw [hvv] at hc0
        simp only [bindArgs] at hc0
        obtain ⟨R0, -, h10⟩ := Option.map_eq_some_iff.1 hc0
        have h11 := hB (some 0)
        have h12 : R (some 0) a.1 = some v0 := by rw [← h10]; exact Regs.set_same _ _ _
        have h13 : v0 = .addr (.val (ptrAt (c.base (some 0)))) := by
          have : R (some 0) a.1 = _ := h11
          rw [h12] at this; exact Option.some.inj this
        have h14 := htag 0
        rw [hvv, h13] at h14
        have hlt := Cell.base_lt hm.mr.st.geo (hm.mr.st.sub c hc) (some 0)
        simp only [tagOK, Bool.and_eq_true, beq_iff_eq, ptrAt_toNat (show c.base (some 0) < 2 ^ 64 by omega)] at h14
        have h15 : (M (some 0)).byte (UInt64.ofNat (c.base (some 0) + 7)) = ⟨245, 0⟩ := by
          cases hb : (M (some 0)).byte (UInt64.ofNat (c.base (some 0) + 7)) with
          | mk a b => rw [hb] at h14; simp only at h14; rw [h14.1, h14.2]
        obtain ⟨x, hx, -⟩ := hm.mr.w0 c hc hfr 7 (by decide)
        have ht : Tag245 M c := fun i => by
          have h16 := hx i
          have h17 := hx (some 0)
          rw [show 8 * 0 + 7 = 7 from rfl] at h16 h17
          rw [h16, ← h17, h15]
        refine ⟨fun _ => ?_, ((hm.mr.hd c hc hfr (by intro h; cases h)).clo ht).same
          (fun k _ _ _ => ⟨fun w => padW_byte w _, rfl⟩) fun _ => rfl⟩
        have h18 := hal 0
        rw [hvv, h13] at h18
        unfold alOK at h18
        cases hk : NumB.k with
        | none => exact hm.mr.st.geo.old hk c (hm.mr.st.sub c hc)
        | some K =>
          simp only [hk, beq_iff_eq, ptrAt_toNat (show c.base (some 0) < 2 ^ 64 by omega)] at h18
          cases hn : c.num with
          | false => rfl
          | true => have := (Cell.base_num c (some 0)).2 hn; omega

end PureVeir.Proof.Arena
