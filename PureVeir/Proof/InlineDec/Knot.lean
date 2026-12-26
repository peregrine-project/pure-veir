module

public import PureVeir.Proof.InlineDec.Sim
public import PureVeir.Proof.RCKnot
public import PureVeir.Proof.RCBorrowCall
import all Veir.Interpreter.Memory

/-!
# The knot over the functions with the inline fast path of `pg_dec`

The owned-only and the borrowing knots (`callSpecC_knot`, `callSpecCB_knot`, `callSpecCBY_knot`, their
join-point versions) give specifications of the oracle `knotRC T fi fns n` over the compiled
functions `fns`: properties `OkOrFail (knotRC T fi fns n s args m) Q`. The measured emitter
(`compileProgRCB`) emits `inlineDec` of each function: the knot over `inlFns fns`.

**`knotRC_inl`**: when every function of `fns` passes `inlOK`, on every memory with `NLA`, each
level of the knot over `inlFns fns` refines the same level of the knot over `fns`; hence
(`knotRC_inl_okOrFail`) every `OkOrFail` specification of the knot over `fns`, in particular the
conclusion of `CallSpecCB` that the borrowing knot theorems give, holds of the knot over the
functions that the measured emitter emits, on memories with `NLA` (`callSpecCB_inl`).

Steps: the runtime part of `rcLim` does not depend on the outer oracle (`rcLim_rt_indep`: `pg_inc`
and `pg_dec` call only `pg_dec` and `pg_free`); every level of the knot keeps the depth and `NLA`
(`knotRC_nla`); a run refines the run under an oracle that it refines (`runFuncCFG_refR`).
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure

variable {T : MTy → TypeAttr}

/-! ## Oracles that agree on the symbols a function calls -/

/-- The calls of the operations of `bs` are direct calls of symbols in `S`. -/
def CallsIn (S : ByteArray → Prop) (bs : List MBlock) : Prop :=
  ∀ b ∈ bs, ∀ o ∈ b.ops.toList, (∀ r t f args, o = .call r t f args → S (sym f)) ∧
    ∀ r t fp args, o ≠ .callInd r t fp args

theorem execOp_congr {c c' : CallOracle} {S : ByteArray → Prop} (h : ∀ s, S s → c s = c' s) (o : MOp)
    (ho : (∀ r t f args, o = .call r t f args → S (sym f)) ∧ ∀ r t fp args, o ≠ .callInd r t fp args)
    (s : Regs × MemoryState) : execOp T c o s = execOp T c' o s := by
  obtain ⟨regs, m⟩ := s
  cases o with
  | call r t f args => simp only [execOp, h _ (ho.1 r t f args rfl)]
  | callInd r t fp args => exact absurd rfl (ho.2 r t fp args)
  | const _ ty _ => cases ty <;> rfl
  | binop _ _ ty _ _ => cases ty <;> rfl
  | icmp _ _ ty _ _ => cases ty <;> rfl
  | _ => rfl

theorem execOps_congr {c c' : CallOracle} {S : ByteArray → Prop} (h : ∀ s, S s → c s = c' s) :
    ∀ (os : List MOp), (∀ o ∈ os, (∀ r t f args, o = .call r t f args → S (sym f)) ∧
      ∀ r t fp args, o ≠ .callInd r t fp args) →
      ∀ s, execOps T c os s = execOps T c' os s
  | [], _, _ => rfl
  | o :: os, ho, s => by
    rw [execOps_cons, execOps_cons, execOp_congr h o (ho o (by simp)) s]
    congr 1; funext s'; exact execOps_congr h os (fun o' h' => ho o' (by simp [h'])) s'

theorem runFrom_congr {c c' : CallOracle} {S : ByteArray → Prop} (h : ∀ s, S s → c s = c' s)
    {bs : List MBlock} (hb : CallsIn S bs) :
    ∀ (fuel : Nat) (ops : List MOp) (term : MTerm) (regs : Regs) (m : MemoryState),
      (∀ o ∈ ops, (∀ r t f args, o = .call r t f args → S (sym f)) ∧
        ∀ r t fp args, o ≠ .callInd r t fp args) →
      runFrom T c bs fuel ops term regs m = runFrom T c' bs fuel ops term regs m
  | 0, _, _, _, _, _ => rfl
  | fuel + 1, ops, term, regs, m, ho => by
    rw [runFrom_succ, runFrom_succ, execOps_congr h ops ho]
    congr 1; funext s; congr 1; funext e
    cases e with
    | inl rv => rfl
    | inr la =>
      obtain ⟨l, as⟩ := la
      dsimp only
      cases hbl : blockOf bs l with
      | none => rfl
      | some b =>
        cases as.mapM (fun a => s.1 a.1) with
        | none => rfl
        | some vs =>
          try dsimp only
          cases bindInto s.1 b.args vs with
          | none => rfl
          | some regs' =>
            exact runFrom_congr h hb fuel _ _ _ _ (hb b (blockOf_mem hbl).1)

theorem runFuncCFG_congr {c c' : CallOracle} {S : ByteArray → Prop} (h : ∀ s, S s → c s = c' s)
    {fn : MFunc} (hb : CallsIn S fn.blocks) (fuel : Nat) (args : Array RuntimeValue)
    (m : MemoryState) : runFuncCFG T c fuel fn args m = runFuncCFG T c' fuel fn args m := by
  unfold runFuncCFG
  split
  · rename_i b rest hbs
    split
    · rw [runFrom_congr h hb fuel _ _ _ _ (hb b (by rw [hbs]; simp))]
    · rfl
  · rfl

/-- The runtime symbols. -/
def RtSym (s : ByteArray) : Prop :=
  s = sym "pg_inc" ∨ s = sym "pg_dec" ∨ s = sym "pg_free" ∨ s = sym "pg_alloc"

/-- The check of `CallsIn RtSym`. -/
def callsInRtB (bs : List MBlock) : Bool :=
  bs.all fun b => b.ops.toList.all fun o => match o with
    | .call _ _ f _ => f == "pg_inc" || f == "pg_dec" || f == "pg_free" || f == "pg_alloc"
    | .callInd .. => false
    | _ => true

theorem callsIn_of_B {bs : List MBlock} (h : callsInRtB bs = true) : CallsIn RtSym bs := by
  intro b hb o ho
  have := List.all_eq_true.mp (List.all_eq_true.mp h b hb) o ho
  refine ⟨fun r t f args he => ?_, fun r t fp args he => ?_⟩
  · subst he
    simp only [Bool.or_eq_true, beq_iff_eq] at this
    rcases this with ((rfl | rfl) | rfl) | rfl <;> simp [RtSym]
  · subst he; simp at this

theorem callsIn_decFnLit : CallsIn RtSym decFnLit.blocks := callsIn_of_B (by decide +kernel)

theorem callsIn_incFnLit : CallsIn RtSym incFnLit.blocks := callsIn_of_B (by decide +kernel)

theorem rt_inc : RtSym (sym "pg_inc") := .inl rfl
theorem rt_dec : RtSym (sym "pg_dec") := .inr (.inl rfl)
theorem rt_free : RtSym (sym "pg_free") := .inr (.inr (.inl rfl))
theorem rt_alloc : RtSym (sym "pg_alloc") := .inr (.inr (.inr rfl))

/-! ## The runtime part of the limit does not depend on the outer oracle -/

theorem rcChain_rt_indep (fi : Nat) (E E' : CallOracle) :
    ∀ k s, RtSym s → rcChain T fi [] E k s = rcChain T fi [] E' k s
  | 0, _, _ => rfl
  | k + 1, s, hs => by
    funext a m
    have ih := rcChain_rt_indep fi E E' k
    show rcF T fi [] E (rcChain T fi [] E k) s a m = rcF T fi [] E' (rcChain T fi [] E' k) s a m
    have h1 : sym "pg_dec" ≠ sym "pg_inc" := sym_ne (by decide)
    have h2 : sym "pg_free" ≠ sym "pg_inc" := sym_ne (by decide)
    have h3 : sym "pg_free" ≠ sym "pg_dec" := sym_ne (by decide)
    have h4 : sym "pg_alloc" ≠ sym "pg_inc" := sym_ne (by decide)
    have h5 : sym "pg_alloc" ≠ sym "pg_dec" := sym_ne (by decide)
    have h6 : sym "pg_alloc" ≠ sym "pg_free" := sym_ne (by decide)
    rcases hs with rfl | rfl | rfl | rfl
    · simp only [rcF, if_pos rfl]
      exact runFuncCFG_congr ih callsIn_incFnLit _ _ _
    · simp only [rcF, if_neg h1, if_pos rfl]
      exact runFuncCFG_congr ih callsIn_decFnLit _ _ _
    · simp [rcF, h2, h3]
    · simp [rcF, h4, h5, h6]

theorem rcLim_rt_indep (fi : Nat) (E E' : CallOracle) {s : ByteArray} (hs : RtSym s)
    (a : Array RuntimeValue) (m : MemoryState) : rcLim T fi [] E s a m = rcLim T fi [] E' s a m := by
  have hc : ∀ n, rcChain T fi [] E n s a m = rcChain T fi [] E' n s a m := fun n => by
    rw [rcChain_rt_indep fi E E' n s hs]
  by_cases hex : ∃ n, rcChain T fi [] E n s a m ≠ .fail none
  · obtain ⟨n, hn⟩ := hex
    have hn' : rcChain T fi [] E' n s a m ≠ .fail none := by rw [← hc n]; exact hn
    rw [rcLim_eq hn, rcLim_eq hn', hc n]
  · have hex' : ¬ ∃ n, rcChain T fi [] E' n s a m ≠ .fail none :=
      fun ⟨n, hn⟩ => hex ⟨n, by rw [hc n]; exact hn⟩
    unfold rcLim
    rw [dif_neg hex, dif_neg hex']

/-! ## Every level of the knot keeps the depth and `NLA` -/

theorem runFrom_nla {call : CallOracle} (hc : OracleNLA call) (bs : List MBlock) :
    ∀ (fuel : Nat) (ops : List MOp) (term : MTerm) (regs : Regs) (m : MemoryState)
      (r : RuntimeValue × MemoryState), runFrom T call bs fuel ops term regs m = .ok r → NLA m →
      NLA r.2 ∧ r.2.depth = m.depth
  | 0, _, _, _, _, _, h, _ => by cases h
  | fuel + 1, ops, term, regs, m, r, h, hm => by
    rw [runFrom_succ] at h
    obtain ⟨⟨regs', m'⟩, h1, h2⟩ := Interp.bind_eq_ok h
    obtain ⟨hn1, hd1⟩ := execOps_nla hc ops h1 hm
    obtain ⟨e, h3, h4⟩ := Interp.bind_eq_ok h2
    cases e with
    | inl rv => cases h4; exact ⟨hn1, hd1⟩
    | inr la =>
      obtain ⟨l, as⟩ := la
      simp only at h4
      split at h4
      · split at h4
        · obtain ⟨hn2, hd2⟩ := runFrom_nla hc bs fuel _ _ _ _ r h4 hn1
          exact ⟨hn2, hd2.trans hd1⟩
        · cases h4
      · cases h4

theorem runFuncCFG_nla {call : CallOracle} (hc : OracleNLA call) {fuel : Nat} {fn : MFunc}
    {a : Array RuntimeValue} {m : MemoryState} {r : MemoryState × Array RuntimeValue}
    (h : runFuncCFG T call fuel fn a m = .ok r) (hm : NLA m) : NLA r.1 ∧ r.1.depth = m.depth := by
  unfold runFuncCFG at h
  split at h
  · split at h
    · obtain ⟨⟨rv, m'⟩, h1, h2⟩ := Interp.bind_eq_ok h
      cases h2
      obtain ⟨hn, hd⟩ := runFrom_nla hc _ _ _ _ _ _ _ h1 hm.depth_succ
      exact ⟨popFrame_nla hn hd, rfl⟩
    · cases h
  · cases h

theorem pgFreeModel_nla {a : Array RuntimeValue} {m : MemoryState} {r : MemoryState × Array RuntimeValue}
    (h : pgFreeModel a m = .ok r) (hm : NLA m) : NLA r.1 ∧ r.1.depth = m.depth := by
  unfold pgFreeModel at h
  split at h
  · split at h
    · rename_i i _
      cases h
      refine ⟨fun o ho k hk hlt => ?_, rfl⟩
      simp only [Array.mem_iff_getElem, Array.size_modify, Array.getElem_modify] at ho
      obtain ⟨j, hj, rfl⟩ := ho
      split at hk <;> split
      · rfl
      · rename_i h1 h2; exact absurd h1 h2
      · rename_i h1 h2; exact absurd h2 h1
      · exact hm _ (Array.getElem_mem hj) k hk hlt
    · cases h
  · cases h

theorem pgAlloc_nla {a : Array RuntimeValue} {m : MemoryState} {r : MemoryState × Array RuntimeValue}
    (h : pgAlloc a m = .ok r) (hm : NLA m) : NLA r.1 ∧ r.1.depth = m.depth := by
  unfold pgAlloc at h
  split at h
  · obtain ⟨⟨m', p⟩, h1, h2⟩ := Interp.bind_eq_ok h
    cases h2
    unfold MemoryState.alloc at h1
    dsimp only at h1
    split at h1
    · cases h1
    · simp only [pure, Interp.ok.injEq, Prod.mk.injEq] at h1
      obtain ⟨rfl, -⟩ := h1
      refine ⟨fun o ho k hk hlt => ?_, rfl⟩
      simp only [Array.mem_push] at ho
      rcases ho with ho | rfl
      · exact hm o ho k hk hlt
      · simp at hk
  · cases h
  · cases h

theorem rcChain_nla (fi : Nat) {E : CallOracle} (hE : OracleNLA E) :
    ∀ k, OracleNLA (rcChain T fi [] E k)
  | 0 => fun _ _ _ _ h => by cases h
  | k + 1 => by
    intro s a m r h hm
    have ih := rcChain_nla fi hE k
    change rcF T fi [] E (rcChain T fi [] E k) s a m = .ok r at h
    simp only [rcF] at h
    split at h
    · exact runFuncCFG_nla ih h hm
    · split at h
      · exact runFuncCFG_nla ih h hm
      · split at h
        · exact pgFreeModel_nla h hm
        · split at h
          · exact pgAlloc_nla h hm
          · simp only [List.find?_nil] at h
            exact hE _ _ _ _ h hm

theorem rcLim_nla (fi : Nat) {E : CallOracle} (hE : OracleNLA E) : OracleNLA (rcLim T fi [] E) := by
  intro s a m r h hm
  unfold rcLim at h
  split at h
  · exact rcChain_nla fi hE _ s a m r h hm
  · cases h

/-- **Every level of the knot keeps the depth and `NLA`.** -/
theorem knotRC_nla [OvfRt] (fi : Nat) (fns : List (ByteArray × Nat × MFunc)) :
    ∀ n, OracleNLA (knotRC T fi fns n)
  | 0 => rcLim_nla fi fun _ _ _ _ h => by cases h
  | n + 1 => rcLim_nla fi fun s a m r h hm => by
    split at h
    · exact runFuncCFG_nla (knotRC_nla fi fns n) h hm
    · split at h
      · have hg := (ovfRt_iff.mp h).2
        exact ⟨hg.nla hm, hg.depth⟩
      · cases h

/-! ## Runs under an oracle that refines another -/

/-- `c'` refines `c` on memories with `NLA`. -/
def OracleRef (c' c : CallOracle) : Prop := ∀ s a m, NLA m → RefR Eq (c' s a m) (c s a m)

theorem RefR.trans_eq {α : Type} {x y z : Interp α} (h1 : RefR Eq x y) (h2 : RefR Eq y z) :
    RefR Eq x z := by
  cases x with
  | fail _ => trivial
  | ok a =>
    cases y with
    | ok b => cases h1; exact h2
    | _ => exact h1.elim
  | ub o =>
    cases y with
    | ub o' => cases h1; exact h2
    | _ => exact h1.elim

theorem execOp_refR {c' c : CallOracle} (h : OracleRef c' c) (o : MOp) (regs : Regs)
    {m : MemoryState} (hm : NLA m) :
    RefR Eq (execOp T c' o (regs, m)) (execOp T c o (regs, m)) := by
  cases o with
  | call r t f args =>
    simp only [execOp]
    split
    · exact RefR.bind (h _ _ _ hm) fun a b hab => by subst hab; exact RefR.refl _
    · trivial
  | callInd r t fp args =>
    simp only [execOp]
    split
    · split
      · exact RefR.bind (h _ _ _ hm) fun a b hab => by subst hab; exact RefR.refl _
      · trivial
    all_goals first | trivial | exact RefR.refl _
  | const _ ty _ => cases ty <;> exact RefR.refl _
  | binop _ _ ty _ _ => cases ty <;> exact RefR.refl _
  | icmp _ _ ty _ _ => cases ty <;> exact RefR.refl _
  | _ => exact RefR.refl _

theorem execOps_refR {c' c : CallOracle} (h : OracleRef c' c) (hc : OracleNLA c) :
    ∀ (os : List MOp) (regs : Regs) {m : MemoryState}, NLA m →
      RefR (fun a b => a = b ∧ NLA b.2) (execOps T c' os (regs, m)) (execOps T c os (regs, m))
  | [], regs, m, hm => ⟨rfl, hm⟩
  | o :: os, regs, m, hm => by
    rw [execOps_cons, execOps_cons]
    refine RefR.bind ((execOp_refR h o regs hm).and_ok (P := fun b => NLA b.2) fun b hb => ?_)
      fun a b ⟨hab, hnb⟩ => ?_
    · obtain ⟨b1, b2⟩ := b
      exact (execOp_nla hc o hb hm).1
    · subst hab
      obtain ⟨r1, m1⟩ := a
      exact execOps_refR h hc os r1 hnb

theorem runFrom_refR {c' c : CallOracle} (h : OracleRef c' c) (hc : OracleNLA c) (bs : List MBlock) :
    ∀ (fuel : Nat) (ops : List MOp) (term : MTerm) (regs : Regs) {m : MemoryState}, NLA m →
      RefR Eq (runFrom T c' bs fuel ops term regs m) (runFrom T c bs fuel ops term regs m)
  | 0, _, _, _, _, _ => trivial
  | fuel + 1, ops, term, regs, m, hm => by
    rw [runFrom_succ, runFrom_succ]
    refine RefR.bind (execOps_refR h hc ops regs hm) fun a b ⟨hab, hnb⟩ => ?_
    subst hab
    refine RefR.bind (RefR.refl _) fun e e' he => ?_
    subst he
    cases e with
    | inl rv => exact rfl
    | inr la =>
      obtain ⟨l, as⟩ := la
      dsimp only
      cases blockOf bs l with
      | none => trivial
      | some b =>
        cases as.mapM (fun x => a.1 x.1) with
        | none => trivial
        | some vs =>
          try dsimp only
          cases bindInto a.1 b.args vs with
          | none => trivial
          | some regs' => exact runFrom_refR h hc bs fuel _ _ _ hnb

theorem runFuncCFG_refR {c' c : CallOracle} (h : OracleRef c' c) (hc : OracleNLA c) (fuel : Nat)
    (fn : MFunc) (args : Array RuntimeValue) {m : MemoryState} (hm : NLA m) :
    RefR Eq (runFuncCFG T c' fuel fn args m) (runFuncCFG T c fuel fn args m) := by
  unfold runFuncCFG
  split
  · split
    · exact RefR.bind (runFrom_refR h hc _ fuel _ _ _ hm.depth_succ) fun a b hab => by
        subst hab; exact RefR.refl _
    · trivial
  · trivial

/-! ## The knot -/

/-- The functions of the measured emitter: `inlineDec` of each compiled function. -/
def inlFns (fns : List (ByteArray × Nat × MFunc)) : List (ByteArray × Nat × MFunc) :=
  fns.map fun q => (q.1, q.2.1, inlineDec q.2.2)

theorem find_inlFns (fns : List (ByteArray × Nat × MFunc)) (s : ByteArray) :
    (inlFns fns).find? (fun q => q.1 == s) =
      (fns.find? (fun q => q.1 == s)).map fun q => (q.1, q.2.1, inlineDec q.2.2) := by
  simp only [inlFns, List.find?_map]
  rfl

/-- **The knot over the functions with the inline fast path refines the knot over the compiled
    functions**, at every level, on memories with `NLA`, when every compiled function passes
    `inlOK`. -/
theorem knotRC_inl [OvfRt] (fi : Nat) (fns : List (ByteArray × Nat × MFunc))
    (hok : ∀ q ∈ fns, inlOK q.2.2 = true) :
    ∀ n, OracleRef (knotRC T fi (inlFns fns) n) (knotRC T fi fns n)
  | 0 => fun s a m _ => RefR.refl _
  | n + 1 => by
    intro s a m hm
    by_cases hs : RtSym s
    · show RefR Eq (rcLim T fi [] _ s a m) (rcLim T fi [] _ s a m)
      rw [rcLim_rt_indep fi _ (fun s a m => match fns.find? (fun q => q.1 == s) with
        | some q => runFuncCFG T (knotRC T fi fns n) q.2.1 q.2.2 a m
        | none => if s = sym "lean_nat_overflow_mul" then ovfRt a m else .fail none) hs]
      exact RefR.refl _
    · have hs1 : s ≠ sym "pg_inc" := fun h => hs (.inl h)
      have hs2 : s ≠ sym "pg_dec" := fun h => hs (.inr (.inl h))
      have hs3 : s ≠ sym "pg_free" := fun h => hs (.inr (.inr (.inl h)))
      have hs4 : s ≠ sym "pg_alloc" := fun h => hs (.inr (.inr (.inr h)))
      show RefR Eq (rcLim T fi [] _ s a m) (rcLim T fi [] _ s a m)
      rw [rcLim_other hs1 hs2 hs3 hs4, rcLim_other hs1 hs2 hs3 hs4]
      simp only [find_inlFns]
      cases hq : fns.find? (fun q => q.1 == s) with
      | none => exact RefR.refl _
      | some q =>
        simp only [Option.map_some]
        have hqm : q ∈ fns := List.mem_of_find?_eq_some hq
        refine RefR.trans_eq (runFuncCFG_refR (knotRC_inl fi fns hok n) (knotRC_nla fi fns n)
          q.2.1 (inlineDec q.2.2) a hm) ?_
        exact inlineDec_refines (hok q hqm) fi (knotRC_rt T fi fns n).2.1 (knotRC_nla fi fns n)
          q.2.1 a hm

/-- **Every `OkOrFail` specification of the knot holds of the knot over the measured emitter's
    functions**, on memories with `NLA`. -/
theorem knotRC_inl_okOrFail [OvfRt] (fi : Nat) (fns : List (ByteArray × Nat × MFunc))
    (hok : ∀ q ∈ fns, inlOK q.2.2 = true) (n : Nat) {s : ByteArray} {a : Array RuntimeValue}
    {m : MemoryState} (hm : NLA m) {Q : MemoryState × Array RuntimeValue → Prop}
    (h : OkOrFail (knotRC T fi fns n s a m) Q) : OkOrFail (knotRC T fi (inlFns fns) n s a m) Q :=
  (knotRC_inl fi fns hok n s a m hm).okOrFail h

/-- The borrowing callee specification `CallSpecCB` on memories with `NLA`. -/
structure CallSpecCBN (R : RtCtx) (Pg : IProg) (call : CallOracle) (f : Lean.Name) (fl : List Bool)
    (Bf : List IVal → Nat) (Pre : List IVal → Prop) : Prop where
  spec : ∀ (U G : List CEnt) (as Tx : List Nat) (vs : List IVal) (k : Nat) (m m₀ : MemoryState)
      (D : List Nat), NLA m →
    CountViewD (U.map CEnt.a) D m₀ m → HeapInv m₀ → GlobalsOK m₀ → vs.length = as.length →
    as.length = fl.length →
    (∀ j (h1 : j < vs.length) (h2 : j < as.length), RObj R m₀ vs[j] as[j]) →
    (∀ a ∈ as, a < 2 ^ 64) → (∀ a ∈ selF fl as, a % 2 = 1 ∨ a ∈ Tx) →
    CHeap U m G (selT fl as ++ Tx) → CClosed G (selT fl as ++ Tx) →
    total G (selT fl as ++ Tx) + (Bf vs + k) < 2 ^ 32 → Pre vs →
    OkOrFail (call (sym (mangle (nameStr f)))
        (as.map fun a => RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩)).toArray m)
      fun r => ∃ w, (∃ n, callDecl Pg n f vs = .ok w) ∧ IVal.FirstClass w ∧ ∃ p,
        r.2 = #[.addr (.val ⟨UInt64.ofNat p⟩)] ∧ p < 2 ^ 64 ∧
        ∃ (U' : List CEnt) (m₀' : MemoryState) (D' : List Nat) (G' : List CEnt),
          CountViewD (U'.map CEnt.a) D' m₀' r.1 ∧ HeapInv m₀' ∧ Extends m₀ m₀' ∧ RObj R m₀' w p ∧
          CHeap U' r.1 G' (p :: Tx) ∧ CClosed G' (p :: Tx) ∧ total G' (p :: Tx) + k < 2 ^ 32

/-- **The borrowing knot theorems cover the measured emitter**: a specification `CallSpecCB` of a
    level of the knot over the compiled functions (`callSpecCB_knot`, `callSpecCBY_knot`,
    `callSpecCBY_knotJ`, …) holds, on memories with `NLA`, of the same level of the knot over their
    `inlineDec` images, when every compiled function passes `inlOK`. -/
theorem callSpecCB_inl [OvfRt] {R : RtCtx} {Pg : IProg} (fi : Nat) (fns : List (ByteArray × Nat × MFunc))
    (hok : ∀ q ∈ fns, inlOK q.2.2 = true) (n : Nat) {f : Lean.Name} {fl : List Bool}
    {Bf : List IVal → Nat} {Pre : List IVal → Prop}
    (h : CallSpecCB R Pg (knotRC T fi fns n) f fl Bf Pre) :
    CallSpecCBN R Pg (knotRC T fi (inlFns fns) n) f fl Bf Pre :=
  ⟨fun U G as Tx vs k m m₀ D hm h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 =>
    knotRC_inl_okOrFail fi fns hok n hm (h.spec U G as Tx vs k m m₀ D h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12)⟩

end PureVeir.Proof
