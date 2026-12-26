module

public import PureVeir.Proof.RouteRR.AllocSite
public import PureVeir.Proof.InlineDec.Sim
public import PureVeir.Proof.InlineDec.Knot

/-!
# `inlineAlloc` refines the function it transforms

**`inlineAlloc_refines`**: for a function `f` that passes the check `allocInlOK f` (no name or
label of the inline paths, `rca<k>_…`, read, targeted or used as a label; distinct labels after
the split; every block writes each name at most once), under the allocator clause `AllocRA T call
slow`, every run of `inlineAlloc f` at any fuel fails or has the outcome of the run of `f` at the
same fuel (`RefR Eq`). Hence every `OkOrFail` property of `f` holds of `inlineAlloc f`
(`inlineAlloc_okOrFail`).

The proof follows the allocation fast-path `inlineDec_refines` (`PureVeir/Proof/InlineDec/Sim.lean`): strong
induction on the fuel over segments of the original blocks (`segA`); a segment without a split call
is run by the same operations and terminator, and a segment with one is the operations before it,
the inline path (`allocSite`), and the segment after it, which starts at the block `rca<k>_done`
whose argument is the result of the call. The size register of a split call holds the constant
that `splitAlloc` found (`constOf`), because the block writes each name once (`regs_const`).
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure

variable {T : MTy → TypeAttr} {call : CallOracle}

/-! ## Fresh names -/

/-- The prefix of the names of the `k`-th inline allocation path. -/
def allocPre (k : Nat) : String := s!"rca{k}_"

/-- A name of an inline allocation path. -/
def FreshA (s : String) : Prop := ∃ (k : Nat) (t : String), s = allocPre k ++ t

/-- The check of a fresh name: its first three characters are `rca`. -/
def freshAB (s : String) : Bool := s.toList.take 3 == ['r', 'c', 'a']

theorem freshAB_of {s : String} (h : FreshA s) : freshAB s = true := by
  obtain ⟨k, t, rfl⟩ := h
  simp only [freshAB, allocPre, String.toList_append, beq_iff_eq]
  have h : (toString "rca").toList = ['r', 'c', 'a'] := rfl
  simp only [h]
  rfl

theorem not_freshA_of {s : String} (h : freshAB s = false) : ¬ FreshA s := fun hf => by
  rw [freshAB_of hf] at h; cases h

/-! ## The split calls -/

/-- A call that `splitAlloc` splits after the operations `acc` (reversed): its result, size
    register and constant size. -/
def allocSplit (acc : List MOp) : MOp → Option (String × String × Int)
  | .call o .ptr "pg_alloc" [(c, .i 64)] =>
    match constOf c acc with
    | some v => if 0 < v.toNat ∧ (v.toNat + 7) / 8 < allocClasses then some (o, c, v) else none
    | none => none
  | _ => none

/-- No split call in `ops` after `acc`. -/
def NoSplit : List MOp → List MOp → Prop
  | _, [] => True
  | acc, o :: rest => allocSplit acc o = none ∧ NoSplit (o :: acc) rest

theorem splitAlloc_cons_other (term : MTerm) (k : Nat) (lbl : String) (args : List MArg)
    (acc : List MOp) {o : MOp} (ho : allocSplit acc o = none) (rest : List MOp) :
    splitAlloc term k lbl args acc (o :: rest) = splitAlloc term k lbl args (o :: acc) rest := by
  conv => lhs; unfold splitAlloc
  split
  · rename_i r c
    simp only [allocSplit] at ho
    split at ho
    · rename_i v hv
      rw [hv]
      split at ho
      · cases ho
      · rename_i hc
        simp only [hc, if_false]
    · rename_i hv
      rw [hv]
  · rfl

theorem splitAlloc_nosplit (term : MTerm) (k : Nat) (lbl : String) (args : List MArg) :
    ∀ (ops acc : List MOp), NoSplit acc ops →
      splitAlloc term k lbl args acc ops = (k, [mkBlock lbl args (acc.reverse ++ ops) term])
  | [], acc, _ => by simp [splitAlloc]
  | o :: rest, acc, h => by
    rw [splitAlloc_cons_other term k lbl args acc h.1 rest,
      splitAlloc_nosplit term k lbl args rest (o :: acc) h.2]
    simp

theorem allocSplit_some {acc : List MOp} {op : MOp} {o c : String} {v : Int}
    (h : allocSplit acc op = some (o, c, v)) :
    op = .call o .ptr "pg_alloc" [(c, .i 64)] ∧ constOf c acc = some v ∧
      0 < v.toNat ∧ (v.toNat + 7) / 8 < allocClasses := by
  unfold allocSplit at h
  split at h
  · rename_i o' c'
    split at h
    · rename_i v' hv
      split at h
      · rename_i hc
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨rfl, hv, hc⟩
      · cases h
    · cases h
  · cases h

/-- **At the first split call.** -/
theorem splitAlloc_split (term : MTerm) (k : Nat) (lbl : String) (args : List MArg)
    {op : MOp} {o c : String} {v : Int} (post : List MOp) :
    ∀ (pre acc : List MOp), NoSplit acc pre → allocSplit (pre.reverse ++ acc) op = some (o, c, v) →
      splitAlloc term k lbl args acc (pre ++ op :: post) =
      ((splitAlloc term (k + 1) (allocPre k ++ "done") [(o, .ptr)] [] post).1,
        mkBlock lbl args (acc.reverse ++ pre ++ allocTest (allocPre k) v.toNat)
            (allocTestTerm (allocPre k)) ::
          allocBlocks (allocPre k) c v.toNat ++
            (splitAlloc term (k + 1) (allocPre k ++ "done") [(o, .ptr)] [] post).2)
  | [], acc, _, hs => by
    obtain ⟨rfl, hv, hn⟩ := allocSplit_some hs
    simp only [List.reverse_nil, List.nil_append] at hv ⊢
    rw [splitAlloc_call term k lbl args acc post hv hn, List.append_nil]
    rfl
  | o' :: pre, acc, h, hs => by
    rw [List.cons_append, splitAlloc_cons_other term k lbl args acc h.1,
      splitAlloc_split term k lbl args post pre (o' :: acc) h.2 (by simpa using hs)]
    simp

/-- A list of operations has no split call, or a first one. -/
theorem ops_splitA : ∀ (ops acc : List MOp), NoSplit acc ops ∨
    ∃ pre op post o c v, ops = pre ++ op :: post ∧ NoSplit acc pre ∧
      allocSplit (pre.reverse ++ acc) op = some (o, c, v)
  | [], _ => .inl trivial
  | op :: rest, acc => by
    cases hs : allocSplit acc op with
    | some r =>
      obtain ⟨o, c, v⟩ := r
      exact .inr ⟨[], op, rest, o, c, v, rfl, trivial, by simpa using hs⟩
    | none =>
      rcases ops_splitA rest (op :: acc) with h | ⟨pre, op', post, o, c, v, rfl, hpre, hs'⟩
      · exact .inl ⟨hs, h⟩
      · exact .inr ⟨op :: pre, op', post, o, c, v, rfl, ⟨hs, hpre⟩, by simpa using hs'⟩

/-! ## The size register -/

/-- An operation changes no register but the one it writes. -/
theorem interp_bind_ok_inv {α β : Type} {x : Interp α} {f : α → Interp β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | ok a => exact ⟨a, rfl, h⟩
  | ub o => cases h
  | fail o => cases h

theorem interp_bind_eq_ok {α β : Type} {x : Interp α} {f : α → Interp β} {b : β} :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | ok a => exact ⟨fun h => ⟨a, rfl, h⟩, fun ⟨a', h1, h2⟩ => by cases h1; exact h2⟩
  | ub o => exact ⟨fun h => (by cases h), fun ⟨_, h1, _⟩ => (by cases h1)⟩
  | fail o => exact ⟨fun h => (by cases h), fun ⟨_, h1, _⟩ => (by cases h1)⟩

theorem execOp_other {o : MOp} {r r' : Regs} {m m' : MemoryState}
    (h : execOp T call o (r, m) = .ok (r', m')) {s : String} (hs : opWrites o ≠ some s) :
    r' s = r s := by
  cases o <;> simp only [opWrites, ne_eq, Option.some.injEq] at hs <;> simp only [execOp] at h <;>
    (repeat' split at h) <;>
    (try simp only [Interp.ok.injEq, Prod.mk.injEq, reduceCtorEq] at h)
  all_goals (try injections)
  all_goals (try subst_vars)
  all_goals (try (simp only [interp_bind_eq_ok] at h; obtain ⟨_, -, h⟩ := h))
  all_goals (try split at h)
  all_goals (try simp only [Interp.ok.injEq, Interp.pure_eq, Prod.mk.injEq, reduceCtorEq] at h)
  all_goals (try exact absurd h binopFail_ne_ok)
  all_goals (obtain ⟨rfl, -⟩ := h; first | exact Regs.set_other _ _ (Ne.symm hs) | rfl)

/-- After a list of operations that ends with `c := const v`, the register `c` holds `v`. -/
theorem execOps_last_const {pre : List MOp} {c : String} {v : Int} {r r' : Regs}
    {m m' : MemoryState}
    (h : execOps T call (pre ++ [.const c (.i 64) v]) (r, m) = .ok (r', m')) :
    r' c = some (.int 64 (.val (BitVec.ofInt 64 v))) := by
  rw [execOps_append] at h
  obtain ⟨⟨r1, m1⟩, -, h⟩ := interp_bind_eq_ok.mp h
  simp only [execOps_cons, execOps_nil, execOp, Interp.bind_ok, Interp.ok.injEq,
    Prod.mk.injEq] at h
  obtain ⟨rfl, -⟩ := h
  simp

theorem constOf_cons_const (c : String) (v : Int) (L : List MOp) :
    constOf c (.const c (.i 64) v :: L) = some v := by
  simp [constOf]

theorem constOf_append_some {c : String} {v : Int} : ∀ {A : List MOp} (B : List MOp),
    constOf c A = some v → constOf c (A ++ B) = some v
  | [], _, h => by simp [constOf] at h
  | o :: A, B, h => by
    have ih := @constOf_append_some c v A B
    cases o <;> simp only [constOf, List.cons_append] at h ⊢ <;> try exact ih h
    rename_i r ty w
    cases ty with
    | ptr => exact ih h
    | i n =>
      by_cases hn : n = 64
      · subst hn
        by_cases hrc : r = c
        · subst hrc; simpa [constOf] using h
        · have hrc' : (r == c) = false := by simpa using hrc
          simp only [constOf, hrc', Bool.false_eq_true, if_false] at h ⊢
          exact ih h
      · have : ∀ (rest : List MOp), constOf c (.const r (.i n) w :: rest) = constOf c rest := by
          intro rest
          conv => lhs; unfold constOf
          split
          · rename_i heq; simp at heq
          · rename_i heq; simp only [List.cons.injEq, MOp.const.injEq, MTy.i.injEq] at heq
            exact absurd heq.1.2.1 hn
          · rename_i heq; simp only [List.cons.injEq] at heq; rw [heq.2]
        rw [this] at h ⊢
        exact ih h

/-- The check that the size register of every call of `pg_alloc` is the operation just before
    it, or has no constant in the block before it (`accR`: the operations before, reversed). -/
def adjB : List MOp → List MOp → Bool
  | _, [] => true
  | accR, .call o .ptr "pg_alloc" [(c, .i 64)] :: rest =>
    ((constOf c accR).isNone ||
      (match accR with
       | .const c' (.i 64) _ :: _ => c' == c
       | _ => false)) &&
      adjB (.call o .ptr "pg_alloc" [(c, .i 64)] :: accR) rest
  | accR, op :: rest => adjB (op :: accR) rest

theorem adjB_cons {accR : List MOp} {op : MOp} {rest : List MOp} (h : adjB accR (op :: rest) = true) :
    adjB (op :: accR) rest = true := by
  unfold adjB at h
  split at h
  · simp_all
  · rename_i heq; simp only [List.cons.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
    simp only [Bool.and_eq_true] at h; exact h.2
  · rename_i heq; simp only [List.cons.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq; exact h

theorem adjB_suffix : ∀ {accR : List MOp} (pre : List MOp) {post : List MOp},
    adjB accR (pre ++ post) = true → adjB (pre.reverse ++ accR) post = true
  | _, [], _, h => h
  | accR, op :: pre, post, h => by
    have := adjB_suffix (accR := op :: accR) pre (adjB_cons h)
    simpa using this

/-- **At a call of `pg_alloc`**: no constant for its size register, or the operation just before
    is a constant of it. -/
theorem adjB_call : ∀ {accR : List MOp} (pre : List MOp) {o c : String} {post : List MOp},
    adjB accR (pre ++ .call o .ptr "pg_alloc" [(c, .i 64)] :: post) = true →
    constOf c (pre.reverse ++ accR) = none ∨
      ∃ v L, pre.reverse ++ accR = .const c (.i 64) v :: L
  | accR, [], o, c, post, h => by
    simp only [List.nil_append, List.reverse_nil] at h ⊢
    unfold adjB at h
    simp only [Bool.and_eq_true, Bool.or_eq_true, Option.isNone_iff_eq_none] at h
    rcases h.1 with h1 | h1
    · exact .inl h1
    · right
      split at h1
      · rename_i c' w L
        simp only [beq_iff_eq] at h1
        subst h1
        exact ⟨w, L, rfl⟩
      · cases h1
  | accR, op :: pre, o, c, post, h => by
    have := adjB_call (accR := op :: accR) pre (adjB_cons h)
    simpa using this

/-! ## The blocks of `inlineAlloc` -/

/-- The fold of `inlineAlloc`. -/
def allocStep (st : Nat × List MBlock) (b : MBlock) : Nat × List MBlock :=
  ((splitAlloc b.term st.1 b.label b.args [] b.ops.toList).1,
    st.2 ++ (splitAlloc b.term st.1 b.label b.args [] b.ops.toList).2)

theorem inlineAlloc_blocks_eq (f : MFunc) :
    (inlineAlloc f).blocks = (f.blocks.foldl allocStep (0, [])).2 := rfl

theorem allocBlocks_labels (pre c : String) (n : Nat) :
    ∀ q ∈ allocBlocks pre c n, ∃ t, q.label = pre ++ t := by
  intro q hq
  simp only [allocBlocks, mkBlock, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩

/-- Every block of a split is labelled with the block's label or a fresh name. -/
theorem splitAlloc_labels (term : MTerm) : ∀ (ops : List MOp) (k : Nat) (lbl : String)
    (args : List MArg) (acc : List MOp),
    ∀ q ∈ (splitAlloc term k lbl args acc ops).2, q.label = lbl ∨ FreshA q.label
  | [], k, lbl, args, acc, q, hq => by
    simp only [splitAlloc, List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq; exact .inl rfl
  | op :: ops, k, lbl, args, acc, q, hq => by
    cases hs : allocSplit acc op with
    | none =>
      rw [splitAlloc_cons_other term k lbl args acc hs] at hq
      exact splitAlloc_labels term ops k lbl args (op :: acc) q hq
    | some r =>
      obtain ⟨o, c, v⟩ := r
      have := splitAlloc_split term k lbl args (op := op) (o := o) (c := c) (v := v) ops [] acc trivial
        (by simpa using hs)
      simp only [List.nil_append, List.append_nil] at this
      rw [this] at hq
      simp only [List.mem_cons, List.mem_append] at hq
      rcases hq with (rfl | hq) | hq
      · exact .inl rfl
      · obtain ⟨t, ht⟩ := allocBlocks_labels _ _ _ q hq
        exact .inr ⟨k, t, ht⟩
      · rcases splitAlloc_labels term ops (k + 1) (allocPre k ++ "done") [(o, .ptr)] [] q hq with
          h | h
        · exact .inr ⟨k, "done", h⟩
        · exact .inr h

theorem foldl_allocStep_mono : ∀ (bs : List MBlock) (st : Nat × List MBlock),
    ∀ q ∈ st.2, q ∈ (bs.foldl allocStep st).2
  | [], _, q, hq => hq
  | b :: bs, st, q, hq => foldl_allocStep_mono bs (allocStep st b) q (by simp [allocStep, hq])

theorem foldl_allocStep_mem : ∀ (bs : List MBlock) (st : Nat × List MBlock),
    ∀ b ∈ bs, ∃ k, ∀ q ∈ (splitAlloc b.term k b.label b.args [] b.ops.toList).2,
      q ∈ (bs.foldl allocStep st).2
  | [], _, b, hb => by simp at hb
  | b' :: bs, st, b, hb => by
    simp only [List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact ⟨st.1, fun q hq => foldl_allocStep_mono bs (allocStep st b) q (by simp [allocStep, hq])⟩
    · exact foldl_allocStep_mem bs (allocStep st b') b hb

theorem foldl_allocStep_labels (all : List MBlock) : ∀ (bs : List MBlock) (st : Nat × List MBlock),
    (∀ b ∈ bs, b ∈ all) →
    (∀ q ∈ st.2, (∃ b ∈ all, q.label = b.label) ∨ FreshA q.label) →
    ∀ q ∈ (bs.foldl allocStep st).2, (∃ b ∈ all, q.label = b.label) ∨ FreshA q.label
  | [], _, _, h, q, hq => h q hq
  | b :: bs, st, hall, h, q, hq => by
    refine foldl_allocStep_labels all bs (allocStep st b) (fun b' hb' => hall b' (by simp [hb'])) ?_ q hq
    intro q' hq'
    simp only [allocStep, List.mem_append] at hq'
    rcases hq' with hq' | hq'
    · exact h q' hq'
    · rcases splitAlloc_labels b.term b.ops.toList st.1 b.label b.args [] q' hq' with he | hfr
      · exact .inl ⟨b, hall b (by simp), he⟩
      · exact .inr hfr

theorem inlineAlloc_mem (f : MFunc) :
    ∀ b ∈ f.blocks, ∃ k, ∀ q ∈ (splitAlloc b.term k b.label b.args [] b.ops.toList).2,
      q ∈ (inlineAlloc f).blocks := by
  rw [inlineAlloc_blocks_eq f]
  exact foldl_allocStep_mem f.blocks (0, [])

theorem inlineAlloc_labels (f : MFunc) :
    ∀ q ∈ (inlineAlloc f).blocks, (∃ b ∈ f.blocks, q.label = b.label) ∨ FreshA q.label := by
  rw [inlineAlloc_blocks_eq f]
  exact foldl_allocStep_labels f.blocks f.blocks (0, []) (fun b hb => hb) (by simp)

theorem inlineAlloc_head (f : MFunc) {b : MBlock} {bs : List MBlock} (hb : f.blocks = b :: bs) :
    ∃ rest, (inlineAlloc f).blocks = (splitAlloc b.term 0 b.label b.args [] b.ops.toList).2 ++ rest := by
  rw [inlineAlloc_blocks_eq f, hb, List.foldl_cons]
  have : ∀ (bs : List MBlock) (st : Nat × List MBlock), ∃ rest, (bs.foldl allocStep st).2 = st.2 ++ rest := by
    intro bs
    induction bs with
    | nil => intro st; exact ⟨[], by simp⟩
    | cons b' bs ih =>
      intro st
      obtain ⟨rest, h⟩ := ih (allocStep st b')
      exact ⟨(splitAlloc b'.term st.1 b'.label b'.args [] b'.ops.toList).2 ++ rest,
        by rw [List.foldl_cons, h]; simp [allocStep]⟩
  obtain ⟨rest, h⟩ := this bs (allocStep (0, []) b)
  exact ⟨rest, by rw [h]; simp [allocStep]⟩

/-! ## The condition of the simulation -/

/-- **The checkable condition**: no fresh name (`rca…`) read, targeted or used as a label, the
    size register of every call of `pg_alloc` set just before it (`adjB`), and distinct labels
    after the split. -/
def allocInlOK (f : MFunc) : Bool :=
  (fnReads f).all (fun s => !freshAB s) &&
  (fnTargets f).all (fun s => !freshAB s) &&
  f.blocks.all (fun b => !freshAB b.label) &&
  f.blocks.all (fun b => adjB [] b.ops.toList) &&
  ((inlineAlloc f).blocks.map (·.label)).Nodup

/-- The conditions of a segment: no fresh name read or targeted. -/
structure SegA (ops : List MOp) (term : MTerm) : Prop where
  reads : ∀ o ∈ ops, ∀ s ∈ opReads o, ¬ FreshA s
  treads : ∀ s ∈ termReads term, ¬ FreshA s
  targets : ∀ l ∈ termTargets term, ¬ FreshA l

theorem SegA.suffix {A B : List MOp} {term : MTerm} (h : SegA (A ++ B) term) : SegA B term :=
  ⟨fun o ho => h.reads o (by simp [ho]), h.treads, h.targets⟩

theorem SegA.of_mid {A B : List MOp} {o : MOp} {term : MTerm} (h : SegA (A ++ o :: B) term) :
    SegA B term :=
  ⟨fun o' ho => h.reads o' (by simp [ho]), h.treads, h.targets⟩

/-- The facts that `allocInlOK f` gives. -/
structure AllocFacts (f : MFunc) : Prop where
  seg : ∀ b ∈ f.blocks, SegA b.ops.toList b.term
  label : ∀ b ∈ f.blocks, ¬ FreshA b.label
  adj : ∀ b ∈ f.blocks, adjB [] b.ops.toList = true
  nodup : ((inlineAlloc f).blocks.map (·.label)).Nodup

theorem allocFacts_of {f : MFunc} (h : allocInlOK f = true) : AllocFacts f := by
  simp only [allocInlOK, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hr, ht⟩, hl⟩, ha⟩, hnd⟩ := h
  refine ⟨fun b hb => ⟨fun o ho s hs => not_freshA_of (hr s ?_), fun s hs => not_freshA_of (hr s ?_),
    fun l hl' => not_freshA_of (ht l ?_)⟩, fun b hb => not_freshA_of (hl b hb), ha, hnd⟩
  · simp only [fnReads, List.mem_flatMap, List.mem_append]
    exact ⟨b, hb, .inl ⟨o, ho, hs⟩⟩
  · simp only [fnReads, List.mem_flatMap, List.mem_append]
    exact ⟨b, hb, .inr hs⟩
  · simp only [fnTargets, List.mem_flatMap]; exact ⟨b, hb, hl'⟩

/-- The lookup of a label that is not fresh in the split function. -/
theorem inl_lookupA {f : MFunc} (hf : AllocFacts f) {l : String} (hl : ¬ FreshA l) :
    (∀ b, blockOf f.blocks l = some b → ∃ k,
      (∀ q ∈ (splitAlloc b.term k b.label b.args [] b.ops.toList).2, q ∈ (inlineAlloc f).blocks) ∧
      ∃ q rest, (splitAlloc b.term k b.label b.args [] b.ops.toList).2 = q :: rest ∧
        blockOf (inlineAlloc f).blocks l = some q ∧ q.args = b.args) ∧
    (blockOf f.blocks l = none → blockOf (inlineAlloc f).blocks l = none) := by
  refine ⟨fun b hb => ?_, fun hn => ?_⟩
  · obtain ⟨hmem, hlab⟩ := blockOf_mem hb
    obtain ⟨k, hk⟩ := inlineAlloc_mem f b hmem
    obtain ⟨q, rest, hq, hql, hqa⟩ := splitAlloc_head b.term b.ops.toList k b.label b.args []
    refine ⟨k, hk, q, rest, hq, ?_, hqa⟩
    have hqm : q ∈ (inlineAlloc f).blocks := hk q (by rw [hq]; simp)
    rw [← hlab, ← hql]
    exact blockOf_nodup hf.nodup hqm
  · cases hq : blockOf (inlineAlloc f).blocks l with
    | none => rfl
    | some q =>
      obtain ⟨hqm, hql⟩ := blockOf_mem hq
      rcases inlineAlloc_labels f q hqm with ⟨b, hb, he⟩ | hfr
      · exact absurd hn (by rw [← hql, he]; exact blockOf_ne_none hb)
      · exact absurd (hql ▸ hfr) hl

/-! ## The simulation -/

theorem allocFresh_seg {pre : List MOp} {o c : String} {post : List MOp} {term : MTerm}
    (hseg : SegA (pre ++ .call o .ptr "pg_alloc" [(c, .i 64)] :: post) term) (k : Nat) :
    AllocFresh FreshA (allocPre k) c :=
  ⟨fun t => ⟨k, t, rfl⟩, hseg.reads (.call o .ptr "pg_alloc" [(c, .i 64)]) (by simp) c
    (by simp [opReads])⟩

/-- The size register after the operations before a split call. -/
theorem size_reg {accR pre post : List MOp} {o c : String} {v : Int}
    (hadj : adjB accR (pre ++ .call o .ptr "pg_alloc" [(c, .i 64)] :: post) = true)
    (hv : constOf c pre.reverse = some v) {ro ro' : Regs} {m m' : MemoryState}
    (h : execOps T call pre (ro, m) = .ok (ro', m')) :
    ro' c = some (.int 64 (.val (BitVec.ofInt 64 v))) := by
  rcases adjB_call pre hadj with h1 | ⟨v', L, h1⟩
  · rw [constOf_append_some accR hv] at h1; cases h1
  · rcases List.eq_nil_or_concat pre with rfl | ⟨pre0, x, rfl⟩
    · simp [constOf] at hv
    · simp at h1
      obtain ⟨rfl, -⟩ := h1
      simp [constOf_cons_const] at hv
      subst hv; rw [List.concat_eq_append] at h
      exact execOps_last_const h

/-- **Segments.** For every fuel, a segment of a block of `f` and the head of its split agree. -/
theorem segA {f : MFunc} (hf : AllocFacts f) {slow : AllocFn} (halloc : AllocRA T call slow) :
    ∀ N F, F ≤ N → ∀ (k : Nat) (lbl : String) (args : List MArg) (ops : List MOp) (term : MTerm)
      (q : MBlock) (rest : List MBlock) (accR : List MOp),
      (splitAlloc term k lbl args [] ops).2 = q :: rest →
      (∀ q' ∈ q :: rest, q' ∈ (inlineAlloc f).blocks) → SegA ops term → adjB accR ops = true →
      ∀ (ri ro : Regs) (m : MemoryState), RegsAg FreshA ri ro →
      RefR Eq (runFrom T call (inlineAlloc f).blocks F q.ops.toList q.term ri m)
        (runFrom T call f.blocks F ops term ro m) := by
  intro N
  induction N with
  | zero =>
    intro F hF k lbl args ops term q rest accR _ _ _ _ ri ro m _
    rw [Nat.le_zero.mp hF, runFrom_zero]; trivial
  | succ N ih =>
    intro F hF k lbl args ops term q rest accR hsplit hmem hseg hadj ri ro m hag
    cases F with
    | zero => rw [runFrom_zero]; trivial
    | succ F =>
    have jump : ∀ (ri1 ro1 : Regs) (m1 : MemoryState), RegsAg FreshA ri1 ro1 →
        ∀ G ≤ F, ∀ e, termExit ro1 term = .ok e →
        RefR Eq (match e with
          | .inl rv => Interp.ok (rv, m1)
          | .inr (l, args) =>
            match blockOf (inlineAlloc f).blocks l, args.mapM (fun a => ri1 a.1) with
            | some b, some vs =>
              match bindInto ri1 b.args vs with
              | some regs' => runFrom T call (inlineAlloc f).blocks G b.ops.toList b.term regs' m1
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
      intro ri1 ro1 m1 hag1 G hG e he
      cases e with
      | inl rv => exact rfl
      | inr la =>
        obtain ⟨l, as⟩ := la
        obtain ⟨hlt, has⟩ := termExit_inr he
        have hl : ¬ FreshA l := hseg.targets l hlt
        have hvs : as.mapM (fun a => ri1 a.1) = as.mapM (fun a => ro1 a.1) :=
          mapM_regs_congr as fun a ha => hag1 a.1 (hseg.treads a.1 (has a ha))
        obtain ⟨hsome, hnone⟩ := inl_lookupA hf hl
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
              exact ih G (by omega) kb b.label b.args b.ops.toList b.term qb restb [] hqb
                (fun q' hq' => hkb q' (by rw [hqb]; exact hq')) (hf.seg b hbm) (hf.adj b hbm)
                ri2 ro2 m1 hbi
    rcases ops_splitA ops [] with hnd | ⟨pre, op, post, o, c, v, rfl, hpre, hs⟩
    · -- no split call: the same operations and terminator
      rw [splitAlloc_nosplit term k lbl args ops [] hnd] at hsplit
      simp only [List.cons.injEq, List.reverse_nil, List.nil_append] at hsplit
      obtain ⟨rfl, -⟩ := hsplit
      simp only [mkBlock, List.toList_toArray]
      rw [runFrom_succ, runFrom_succ]
      refine RefR.bind (execOps_ag ops m hag hseg.reads) fun a b ⟨hab, hme⟩ => ?_
      rw [termExit_ag hab term hseg.treads, hme]
      cases hte : termExit b.1 term with
      | ok e =>
        simp only [Interp.bind_ok]
        exact jump a.1 b.1 b.2 hab F (Nat.le_refl F) e hte
      | ub o => exact rfl
      | fail o => trivial
    · -- the first split call
      obtain ⟨rfl, hv, hn⟩ := allocSplit_some hs
      simp only [List.append_nil] at hv
      rw [splitAlloc_split term k lbl args post pre [] hpre hs] at hsplit
      simp only [List.reverse_nil, List.nil_append] at hsplit
      obtain ⟨rfl, rfl⟩ := hsplit
      obtain ⟨qd, restd, hqd, hqdl, hqda⟩ :=
        splitAlloc_head term post (k + 1) (allocPre k ++ "done") [(o, .ptr)] []
      have hin : ∀ q' ∈ (splitAlloc term (k + 1) (allocPre k ++ "done") [(o, .ptr)] [] post).2,
          q' ∈ (inlineAlloc f).blocks := fun q' hq' => hmem q' (by simp [hq'])
      have hlook : ∀ q' ∈ (inlineAlloc f).blocks, blockOf (inlineAlloc f).blocks q'.label = some q' :=
        fun q' hq' => blockOf_nodup hf.nodup hq'
      have hab0 : ∀ i (h : i < (allocBlocks (allocPre k) c v.toNat).length),
          (allocBlocks (allocPre k) c v.toNat)[i] ∈ (inlineAlloc f).blocks := fun i h =>
        hmem _ (by simp [List.getElem_mem])
      have hdb : AllocBlocks (inlineAlloc f).blocks (allocPre k) c v.toNat o qd :=
        ⟨hlook _ (hab0 0 (by simp [allocBlocks])), hlook _ (hab0 1 (by simp [allocBlocks])),
          hlook _ (hab0 2 (by simp [allocBlocks])), hlook _ (hab0 3 (by simp [allocBlocks])),
          by rw [← hqdl]; exact hlook qd (hin qd (by rw [hqd]; simp)), hqda⟩
      have hx := allocFresh_seg hseg k
      have hnat : ((v.toNat : Nat) : Int) = v := Int.toNat_of_nonneg (by omega)
      simp only [mkBlock, List.toList_toArray]
      rw [runFrom_append_ops, runFrom_append_ops]
      have hpre_ok : ∀ o ∈ pre, ∀ s ∈ opReads o, ¬ FreshA s := fun o ho => hseg.reads o (by simp [ho])
      refine RefR.bind ((execOps_ag pre m hag hpre_ok).and_ok
        (P := fun b => b.1 c = some (.int 64 (.val (BitVec.ofInt 64 (v.toNat : Int)))))
        fun b hb => ?_) fun a b ⟨⟨hab, hme⟩, hcb⟩ => ?_
      · obtain ⟨b1, b2⟩ := b
        rw [hnat]
        exact size_reg (accR := accR) hadj hv hb
      · rw [runFrom_cons_ops, hme]
        refine allocSite hdb hx halloc hn hab hcb F _ ?_
        intro G hG ri' ro' m' hag'
        have h1 := ih G (by omega) (k + 1) (allocPre k ++ "done") [(o, .ptr)] post term qd restd
          (MOp.call o .ptr "pg_alloc" [(c, .i 64)] :: (pre.reverse ++ accR)) hqd
          (fun q' hq' => hin q' (by rw [hqd]; exact hq')) hseg.of_mid
          (by have := adjB_suffix (accR := accR) (pre ++ [MOp.call o .ptr "pg_alloc" [(c, .i 64)]])
                (post := post) (by simpa using hadj)
              simpa using this) ri' ro' m' hag'
        exact RefR.of_fuel h1 (by
          have := runFrom_fuel T call f.blocks G (F + 1 - G) post term ro' m'
          rwa [show G + (F + 1 - G) = F + 1 by omega] at this)

/-- **`inlineAlloc` refines the function it transforms.** -/
theorem inlineAlloc_refines {f : MFunc} (hok : allocInlOK f = true) {slow : AllocFn}
    (halloc : AllocRA T call slow) (F : Nat) (args : Array RuntimeValue) (m : MemoryState) :
    RefR Eq (runFuncCFG T call F (inlineAlloc f) args m) (runFuncCFG T call F f args m) := by
  have hf := allocFacts_of hok
  cases hb : f.blocks with
  | nil =>
    have : (inlineAlloc f).blocks = [] := by rw [inlineAlloc_blocks_eq f, hb]; rfl
    simp only [runFuncCFG, this]; trivial
  | cons b bs0 =>
    obtain ⟨rest, hrest⟩ := inlineAlloc_head f hb
    obtain ⟨q, restq, hq, hql, hqa⟩ := splitAlloc_head b.term b.ops.toList 0 b.label b.args []
    rw [hq, List.cons_append] at hrest
    have hbm : b ∈ f.blocks := by rw [hb]; simp
    have hs := segA hf halloc F F (Nat.le_refl F) 0 b.label b.args b.ops.toList b.term q restq []
      hq (fun q' hq' => by
        rw [hrest]
        rcases List.mem_cons.mp hq' with h | h
        · rw [h]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_append_left _ h)) (hf.seg b hbm) (hf.adj b hbm)
    simp only [runFuncCFG, hrest, hqa, hb]
    rw [hrest, hb] at hs
    cases bindArgs b.args args.toList with
    | none => trivial
    | some regs =>
      simp only
      exact RefR.bind (hs regs regs _ (RegsAg.refl _ _)) fun a b hab => by
        subst hab; exact RefR.refl _

/-- **The specifications of the original function hold of the split function.** -/
theorem inlineAlloc_okOrFail {f : MFunc} (hok : allocInlOK f = true) {slow : AllocFn}
    (halloc : AllocRA T call slow) (F : Nat) (args : Array RuntimeValue) (m : MemoryState)
    {Q : MemoryState × Array RuntimeValue → Prop} (h : OkOrFail (runFuncCFG T call F f args m) Q) :
    OkOrFail (runFuncCFG T call F (inlineAlloc f) args m) Q :=
  (inlineAlloc_refines hok halloc F args m).okOrFail h

/-- **The functions of the route with the inline allocation path refine those without it and
    without the inline path of `pg_dec`**: `inlineAlloc (inlineDec f)`, the function that
    `compileProgRCBR … alloc` emits, refines `f` (`inlineAlloc_refines` after the allocation fast-path
    `inlineDec_refines`), under the allocator clause and the owned-only `pg_dec`. -/
theorem inlineAllocDec_refines {f : MFunc} (hokD : inlOK f = true)
    (hokA : allocInlOK (inlineDec f) = true) (fd : Nat)
    (hdec : ∀ a m, call (sym "pg_dec") a m = runFuncCFG T call (fd + 6) decFnLit a m)
    (hc : OracleNLA call) {slow : AllocFn} (halloc : AllocRA T call slow) (F : Nat)
    (args : Array RuntimeValue) {m : MemoryState} (hm : NLA m) :
    RefR Eq (runFuncCFG T call F (inlineAlloc (inlineDec f)) args m) (runFuncCFG T call F f args m) :=
  RefR.trans_eq (inlineAlloc_refines hokA halloc F args m) (inlineDec_refines hokD fd hdec hc F args hm)

end PureVeir.Proof
