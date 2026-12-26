module

public import PureVeir.Proof.InlineDec.Site
public import PureVeir.Proof.RCCount
import all Veir.Interpreter.Memory

/-!
# `inlineDec` refines the function it transforms

**`inlineDec_refines`**: for a function `f` that passes the check `inlOK f` (no fresh or
split-result name read, no fresh label, distinct labels after the split), under an oracle that runs
the owned-only `decFnLit` at `pg_dec` and keeps the depth and `NLA`, every run of `inlineDec f` at any fuel,
from a memory with `NLA`, fails or has the outcome of the run of `f` at the same fuel
(`RefR Eq`). Hence every `OkOrFail` property of `f` holds of `inlineDec f`
(`inlineDec_okOrFail`), in particular the specifications that the owned-only and the borrowing declaration
theorems give for the compiled functions.

The proof is by strong induction on the fuel over segments of the original blocks
(`seg`): a segment without a split call is run by the same operations and terminator, and a segment
with one is the operations before it, the inline path (`decSite`), and the segment after it, which
starts at the block `rcd<k>_done` (with less fuel on the inline side, `runFrom_fuel` on the
original side).
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure

variable {T : MTy → TypeAttr} {call : CallOracle}

/-! ## Runs of operation lists -/

theorem runFrom_append_ops (bs : List MBlock) (f : Nat) (A B : List MOp) (term : MTerm)
    (regs : Regs) (m : MemoryState) :
    runFrom T call bs (f + 1) (A ++ B) term regs m =
      (execOps T call A (regs, m) >>= fun s => runFrom T call bs (f + 1) B term s.1 s.2) := by
  rw [runFrom_succ, execOps_append]
  cases execOps T call A (regs, m) with
  | ok s => simp only [Interp.bind_ok]; rw [runFrom_succ]
  | ub _ => rfl
  | fail _ => rfl

theorem runFrom_cons_ops (bs : List MBlock) (f : Nat) (o : MOp) (B : List MOp) (term : MTerm)
    (regs : Regs) (m : MemoryState) :
    runFrom T call bs (f + 1) (o :: B) term regs m =
      (execOp T call o (regs, m) >>= fun s => runFrom T call bs (f + 1) B term s.1 s.2) := by
  rw [runFrom_succ, execOps_cons]
  cases execOp T call o (regs, m) with
  | ok s => simp only [Interp.bind_ok]; rw [runFrom_succ]
  | ub _ => rfl
  | fail _ => rfl

/-! ## Terminators on agreeing registers -/

theorem termExit_ag {X : String → Prop} {ri ro : Regs} (h : RegsAg X ri ro) (term : MTerm)
    (hr : ∀ s ∈ termReads term, ¬ X s) : termExit ri term = termExit ro term := by
  cases term with
  | ret v =>
    obtain ⟨v, t⟩ := v
    simp only [termReads, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hr
    simp only [termExit, h v hr]
  | br l args => rfl
  | condBr c t ta e ea =>
    simp only [termReads, List.mem_cons, forall_eq_or_imp] at hr
    simp only [termExit, h c hr.1]
  | switch v ty d cs =>
    cases ty with
    | i w =>
      simp only [termReads, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hr
      simp only [termExit, Regs.int_ag (h v hr)]
    | ptr => rfl
  | unreachable => rfl

theorem termExit_inr {regs : Regs} {term : MTerm} {l : String} {args : List MArg}
    (h : termExit regs term = .ok (.inr (l, args))) :
    l ∈ termTargets term ∧ ∀ a ∈ args, a.1 ∈ termReads term := by
  cases term with
  | ret v =>
    obtain ⟨v, t⟩ := v
    simp only [termExit] at h
    split at h <;> cases h
  | br l' args' =>
    simp only [termExit, Interp.ok.injEq, Sum.inr.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by simp [termTargets], fun a ha => List.mem_map_of_mem ha⟩
  | condBr c t ta e ea =>
    simp only [termExit] at h
    split at h
    · simp only [Interp.ok.injEq, Sum.inr.injEq] at h
      split at h
      · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        exact ⟨by simp [termTargets], fun a ha =>
          List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem ha))⟩
      · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        exact ⟨by simp [termTargets], fun a ha =>
          List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map_of_mem ha))⟩
    · cases h
    · cases h
  | switch v ty d cs =>
    cases ty with
    | i w =>
      simp only [termExit] at h
      split at h
      · simp only [Interp.ok.injEq, Sum.inr.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨?_, fun a ha => by simp at ha⟩
        simp only [termTargets, List.mem_cons, List.mem_map]
        cases hf : cs.find? (fun c => BitVec.ofNat w c.1 == _) with
        | none => exact .inl (by simp)
        | some c => exact .inr ⟨c, List.mem_of_find?_eq_some hf, by simp⟩
      · cases h
      · cases h
    | ptr => cases h
  | unreachable => cases h

/-! ## The segments of a function -/

/-- The conditions of a segment `ops`, `term` of a block: no read in `X`, no fresh target, and the
    result of every split call in `X`. -/
structure SegOK (X : String → Prop) (ops : List MOp) (term : MTerm) : Prop where
  reads : ∀ o ∈ ops, ∀ s ∈ opReads o, ¬ X s
  treads : ∀ s ∈ termReads term, ¬ X s
  targets : ∀ l ∈ termTargets term, ¬ FreshS l
  res : ∀ r p, MOp.call r .ptr "pg_dec" [(p, .ptr)] ∈ ops → X r

theorem SegOK.suffix {X : String → Prop} {A B : List MOp} {term : MTerm} (h : SegOK X (A ++ B) term) :
    SegOK X B term :=
  ⟨fun o ho => h.reads o (by simp [ho]), h.treads, h.targets, fun r p hm => h.res r p (by simp [hm])⟩

theorem SegOK.of_mid {X : String → Prop} {A B : List MOp} {o : MOp} {term : MTerm}
    (h : SegOK X (A ++ o :: B) term) : SegOK X B term :=
  ⟨fun o' ho => h.reads o' (by simp [ho]), h.treads, h.targets, fun r p hm => h.res r p (by simp [hm])⟩

/-- The facts that `inlOK f` gives. -/
structure InlFacts (f : MFunc) : Prop where
  name : f.name ≠ "pg_dec"
  seg : ∀ b ∈ f.blocks, SegOK (XN f) b.ops.toList b.term
  label : ∀ b ∈ f.blocks, ¬ FreshS b.label
  nodup : ((inlineDec f).blocks.map (·.label)).Nodup

theorem not_fresh_of {s : String} (h : freshB s = false) : ¬ FreshS s := fun hf => by
  rw [freshB_of hf] at h; cases h

theorem inlFacts_of {f : MFunc} (h : inlOK f = true) : InlFacts f := by
  simp only [inlOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq,
    Bool.not_eq_eq_eq_not, Bool.not_true, List.contains_eq_any_beq, List.any_eq_false,
    beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hn, hr⟩, ht⟩, hl⟩, hnd⟩ := h
  have hX : ∀ s ∈ fnReads f, ¬ XN f s := by
    intro s hs hx
    obtain ⟨h1, h2⟩ := hr s hs
    rcases hx with hx | hx
    · exact not_fresh_of h1 hx
    · exact h2 s hx rfl
  refine ⟨hn, fun b hb => ⟨fun o ho s hs => hX s ?_, fun s hs => hX s ?_, fun l hl' => ?_,
    fun r p hm => .inr ?_⟩, fun b hb => not_fresh_of (hl b hb), hnd⟩
  · simp only [fnReads, List.mem_flatMap, List.mem_append]
    exact ⟨b, hb, .inl ⟨o, ho, hs⟩⟩
  · simp only [fnReads, List.mem_flatMap, List.mem_append]
    exact ⟨b, hb, .inr hs⟩
  · exact not_fresh_of (ht l (by simp only [fnTargets, List.mem_flatMap]; exact ⟨b, hb, hl'⟩))
  · simp only [fnDecRes, List.mem_flatMap]
    exact ⟨b, hb, mem_decResOps_dec hm⟩

/-! ## Labels of the split function -/

theorem blockOf_ne_none {bs : List MBlock} {b : MBlock} (hb : b ∈ bs) :
    blockOf bs b.label ≠ none := by
  unfold blockOf
  intro h
  rw [List.find?_eq_none] at h
  exact h b hb (by simp)

/-- The lookup of a label that is not fresh in the split function. -/
theorem inl_lookup {f : MFunc} (hf : InlFacts f) {l : String} (hl : ¬ FreshS l) :
    (∀ b, blockOf f.blocks l = some b → ∃ k,
      (∀ q ∈ (splitDec b.term k b.label b.args [] b.ops.toList).2, q ∈ (inlineDec f).blocks) ∧
      ∃ q rest, (splitDec b.term k b.label b.args [] b.ops.toList).2 = q :: rest ∧
        blockOf (inlineDec f).blocks l = some q ∧ q.args = b.args) ∧
    (blockOf f.blocks l = none → blockOf (inlineDec f).blocks l = none) := by
  refine ⟨fun b hb => ?_, fun hn => ?_⟩
  · obtain ⟨hmem, hlab⟩ := blockOf_mem hb
    obtain ⟨k, hk⟩ := inlineDec_mem f hf.name b hmem
    obtain ⟨q, rest, hq, hql, hqa⟩ := splitDec_head b.term k b.label b.args [] b.ops.toList
    refine ⟨k, hk, q, rest, hq, ?_, hqa⟩
    have hqm : q ∈ (inlineDec f).blocks := hk q (by rw [hq]; simp)
    rw [← hlab, ← hql]
    exact blockOf_nodup hf.nodup hqm
  · cases hq : blockOf (inlineDec f).blocks l with
    | none => rfl
    | some q =>
      obtain ⟨hqm, hql⟩ := blockOf_mem hq
      rcases inlineDec_labels f hf.name q hqm with ⟨b, hb, he⟩ | hfr
      · exact absurd hn (by rw [← hql, he]; exact blockOf_ne_none hb)
      · exact absurd (hql ▸ hfr) hl

/-! ## The simulation -/

/-- **Segments.** For every fuel, a segment of a block of `f` and the head of its split agree. -/
theorem seg {f : MFunc} (hf : InlFacts f) (fd : Nat)
    (hdec : ∀ a m, call (sym "pg_dec") a m = runFuncCFG T call (fd + 6) decFnLit a m)
    (hc : OracleNLA call) :
    ∀ N F, F ≤ N → ∀ (k : Nat) (lbl : String) (args : List MArg) (ops : List MOp) (term : MTerm)
      (q : MBlock) (rest : List MBlock),
      (splitDec term k lbl args [] ops).2 = q :: rest →
      (∀ q' ∈ q :: rest, q' ∈ (inlineDec f).blocks) → SegOK (XN f) ops term →
      ∀ (ri ro : Regs) (m : MemoryState), RegsAg (XN f) ri ro → NLA m →
      RefR Eq (runFrom T call (inlineDec f).blocks F q.ops.toList q.term ri m)
        (runFrom T call f.blocks F ops term ro m) := by
  intro N
  induction N with
  | zero =>
    intro F hF k lbl args ops term q rest _ _ _ ri ro m _ _
    rw [Nat.le_zero.mp hF, runFrom_zero]; trivial
  | succ N ih =>
    intro F hF k lbl args ops term q rest hsplit hmem hseg ri ro m hag hm
    cases F with
    | zero => rw [runFrom_zero]; trivial
    | succ F =>
    -- the jump at the end of a segment, to an original label
    have jump : ∀ (ri1 ro1 : Regs) (m1 : MemoryState), RegsAg (XN f) ri1 ro1 → NLA m1 →
        ∀ G ≤ F, ∀ e, termExit ro1 term = .ok e →
        RefR Eq (match e with
          | .inl rv => Interp.ok (rv, m1)
          | .inr (l, args) =>
            match blockOf (inlineDec f).blocks l, args.mapM (fun a => ri1 a.1) with
            | some b, some vs =>
              match bindInto ri1 b.args vs with
              | some regs' => runFrom T call (inlineDec f).blocks G b.ops.toList b.term regs' m1
              | none => .fail none
            | _, _ => .fail none)
          (match e with
          | .inl rv => Interp.ok (rv, m1)
          | .inr (l, args) =>
            match blockOf f.blocks l, args.mapM (fun a => ro1 a.1) with
            | some b, some vs =>
              match bindInto ro1 b.args vs with
              | some regs' => runFrom T call f.blocks G b.ops.toList b.term regs' m1
              | none => .fail none
            | _, _ => .fail none) := by
      intro ri1 ro1 m1 hag1 hm1 G hG e he
      cases e with
      | inl rv => exact rfl
      | inr la =>
        obtain ⟨l, as⟩ := la
        obtain ⟨hlt, has⟩ := termExit_inr he
        have hl : ¬ FreshS l := hseg.targets l hlt
        have hvs : as.mapM (fun a => ri1 a.1) = as.mapM (fun a => ro1 a.1) :=
          mapM_regs_congr as fun a ha => hag1 a.1 (hseg.treads a.1 (has a ha))
        obtain ⟨hsome, hnone⟩ := inl_lookup hf hl
        simp only [hvs]
        cases hbo : blockOf f.blocks l with
        | none => rw [hnone hbo]; trivial
        | some b =>
          obtain ⟨kb, hkb, qb, restb, hqb, hbq, hqa⟩ := hsome b hbo
          cases hmo : as.mapM (fun a => ro1 a.1) with
          | none => simp only [hbq]; trivial
          | some vs =>
            simp only [hbq, hqa]
            have hbi := bindInto_ag hag1 b.args vs
            revert hbi
            cases bindInto ri1 b.args vs <;> cases bindInto ro1 b.args vs <;> intro hbi
            · trivial
            · exact hbi.elim
            · exact hbi.elim
            · rename_i ri2 ro2
              have hbm : b ∈ f.blocks := (blockOf_mem hbo).1
              exact ih G (by omega) kb b.label b.args b.ops.toList b.term qb restb hqb
                (fun q' hq' => hkb q' (by rw [hqb]; exact hq')) (hf.seg b hbm) ri2 ro2 m1 hbi hm1
    rcases ops_split ops with hnd | ⟨pre, r, p, post, rfl, hpre⟩
    · -- no split call: the same operations and terminator
      rw [splitDec_nodec term k lbl args ops [] hnd] at hsplit
      simp only [List.cons.injEq, List.reverse_nil, List.nil_append] at hsplit
      obtain ⟨rfl, -⟩ := hsplit
      simp only [mkBlock, List.toList_toArray]
      rw [runFrom_succ, runFrom_succ]
      refine RefR.bind ((execOps_ag ops m hag hseg.reads).and_ok (P := fun b => NLA b.2)
        fun b hb => ?_) fun a b ⟨⟨hab, hme⟩, hnb⟩ => ?_
      · obtain ⟨b1, b2⟩ := b
        exact (execOps_nla hc ops hb hm).1
      · rw [termExit_ag hab term hseg.treads, hme]
        cases hte : termExit b.1 term with
        | ok e =>
          simp only [Interp.bind_ok]
          exact jump a.1 b.1 b.2 hab hnb F (Nat.le_refl F) e hte
        | ub o => exact rfl
        | fail o => trivial
    · -- the first split call
      rw [splitDec_dec term k lbl args r p post pre [] hpre] at hsplit
      simp only [List.cons.injEq, List.reverse_nil, List.nil_append] at hsplit
      obtain ⟨rfl, rfl⟩ := hsplit
      obtain ⟨qd, restd, hqd, hqdl, hqda⟩ :=
        splitDec_head term (k + 1) (decPre k ++ "done") [] [] post
      have hin : ∀ q' ∈ (splitDec term (k + 1) (decPre k ++ "done") [] [] post).2,
          q' ∈ (inlineDec f).blocks := fun q' hq' => hmem q' (by simp [hq'])
      have hlook : ∀ q' ∈ (inlineDec f).blocks, blockOf (inlineDec f).blocks q'.label = some q' :=
        fun q' hq' => blockOf_nodup hf.nodup hq'
      have hdb : DecBlocks (inlineDec f).blocks (decPre k) r p qd :=
        ⟨hlook (decObjB (decPre k) p) (hmem _ (by simp)),
          hlook (decDecrB (decPre k) p) (hmem _ (by simp)),
          hlook (decLowB (decPre k)) (hmem _ (by simp)),
          hlook (decSlowB (decPre k) r p) (hmem _ (by simp)),
          by rw [← hqdl]; exact hlook qd (hin qd (by rw [hqd]; simp)), hqda⟩
      have hcall : MOp.call r .ptr "pg_dec" [(p, .ptr)] ∈ pre ++ MOp.call r .ptr "pg_dec" [(p, .ptr)] :: post := by
        simp
      have hx : FreshCtx (XN f) (decPre k) p :=
        ⟨fun t => .inl (freshS_pre k t), hseg.reads _ hcall p (by simp [opReads])⟩
      have hrX : XN f r := hseg.res r p hcall
      simp only [mkBlock, List.toList_toArray]
      rw [runFrom_append_ops, runFrom_append_ops]
      have hpre_ok : ∀ o ∈ pre, ∀ s ∈ opReads o, ¬ XN f s := fun o ho => hseg.reads o (by simp [ho])
      refine RefR.bind ((execOps_ag pre m hag hpre_ok).and_ok (P := fun b => NLA b.2)
        fun b hb => ?_) fun a b ⟨⟨hab, hme⟩, hnb⟩ => ?_
      · obtain ⟨b1, b2⟩ := b
        exact (execOps_nla hc pre hb hm).1
      · rw [runFrom_cons_ops, hme]
        refine decSite hdb hx hrX fd hdec hc hab hnb F _ ?_
        intro G hG ri' ro' m' hag' hm'
        have h1 := ih G (by omega) (k + 1) (decPre k ++ "done") [] post term qd restd hqd
          (fun q' hq' => hin q' (by rw [hqd]; exact hq')) hseg.of_mid ri' ro' m' hag' hm'
        exact RefR.of_fuel h1 (by
          have := runFrom_fuel T call f.blocks G (F + 1 - G) post term ro' m'
          rwa [show G + (F + 1 - G) = F + 1 by omega] at this)

/-! ## The function -/

theorem NLA.depth_succ {m : MemoryState} (h : NLA m) :
    NLA ({ m with depth := m.depth + 1 } : MemoryState) := by
  intro o ho k hk hlt
  exact h o ho k hk (by simp at hlt; omega)

/-- **`inlineDec` refines the function it transforms**: under the check `inlOK f`, an oracle that
    runs `decFnLit` at `pg_dec` and keeps the depth and `NLA`, and a memory with `NLA`, the run of
    `inlineDec f` fails or has the outcome of the run of `f`, at every fuel. -/
theorem inlineDec_refines {f : MFunc} (hok : inlOK f = true) (fd : Nat)
    (hdec : ∀ a m, call (sym "pg_dec") a m = runFuncCFG T call (fd + 6) decFnLit a m)
    (hc : OracleNLA call) (F : Nat) (args : Array RuntimeValue) {m : MemoryState} (hm : NLA m) :
    RefR Eq (runFuncCFG T call F (inlineDec f) args m) (runFuncCFG T call F f args m) := by
  have hf := inlFacts_of hok
  cases hb : f.blocks with
  | nil =>
    have : (inlineDec f).blocks = [] := by rw [inlineDec_blocks_eq f hf.name, hb]; rfl
    simp only [runFuncCFG, this]; trivial
  | cons b bs0 =>
    obtain ⟨rest, hrest⟩ := inlineDec_head f hf.name hb
    obtain ⟨q, restq, hq, hql, hqa⟩ := splitDec_head b.term 0 b.label b.args [] b.ops.toList
    rw [hq, List.cons_append] at hrest
    have hbm : b ∈ f.blocks := by rw [hb]; simp
    have hs := seg hf fd hdec hc F F (Nat.le_refl F) 0 b.label b.args b.ops.toList b.term q restq hq
      (fun q' hq' => by
        rw [hrest]
        rcases List.mem_cons.mp hq' with h | h
        · rw [h]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_append_left _ h)) (hf.seg b hbm)
    simp only [runFuncCFG, hrest, hqa, hb]
    rw [hrest, hb] at hs
    cases bindArgs b.args args.toList with
    | none => trivial
    | some regs =>
      simp only
      exact RefR.bind (hs regs regs _ (RegsAg.refl _ _) hm.depth_succ) fun a b hab => by
        subst hab; exact RefR.refl _

/-- **The specifications of the original function hold of the split function.** -/
theorem inlineDec_okOrFail {f : MFunc} (hok : inlOK f = true) (fd : Nat)
    (hdec : ∀ a m, call (sym "pg_dec") a m = runFuncCFG T call (fd + 6) decFnLit a m)
    (hc : OracleNLA call) (F : Nat) (args : Array RuntimeValue) {m : MemoryState} (hm : NLA m)
    {Q : MemoryState × Array RuntimeValue → Prop} (h : OkOrFail (runFuncCFG T call F f args m) Q) :
    OkOrFail (runFuncCFG T call F (inlineDec f) args m) Q :=
  (inlineDec_refines hok fd hdec hc F args hm).okOrFail h

end PureVeir.Proof
