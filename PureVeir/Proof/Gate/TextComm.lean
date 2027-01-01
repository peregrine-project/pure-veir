module

public import PureVeir.Proof.Gate.TextLoop
public import PureVeir.Proof.InlineDec.Sim
import all PureVeir.Compiler.RCBorrowEmit

/-!
# The loop pass commutes with the inline path of `pg_dec`

`FnG.loop_comm`: `loopFn (inlineDec f) = inlineDec (loopFn f)` for every function of the generator. A self tail call is the
last operation of a block, so it is in the last piece of the split; the join points after it have no operations, so the split
leaves them alone.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Gate

open PureVeir.Impure PureVeir.Compiler PureVeir.Proof
open PureVeir.Proof.RcLink (opDef gam)
open PureVeir.Proof.Loop

variable {S : String → Option (List MTy × MTy)} {f : MFunc} {M : LT}

/-! ## `retsB` in the two functions -/

theorem splitDec_first {term : MTerm} {k : Nat} {lbl : String} {args : List MArg} {ops : List MOp} {q : MBlock}
    {rest : List MBlock} (h : (splitDec term k lbl args [] ops).2 = q :: rest) (ho : ops ≠ []) : q.ops.toList ≠ [] := by
  rcases ops_split ops with h1 | ⟨pre, r, p, post, rfl, h1⟩
  · rw [splitDec_nodec term k lbl args ops [] h1] at h
    cases h; simpa [mkBlock] using ho
  · rw [splitDec_dec term k lbl args r p post pre [] h1] at h
    cases h; simp [mkBlock, decTest]

theorem retsB_inl (hI : InlF f) : ∀ (n : Nat) (t : MTerm) (r : String), (∀ l ∈ termTargets t, freshB l = false) →
    retsB (inlineDec f).blocks n t r = retsB f.blocks n t r
  | 0, .ret _, _, _ | _ + 1, .ret _, _, _ => rfl
  | 0, .br _ _, _, _ => by simp [retsB]
  | 0, .condBr .., _, _ | 0, .switch .., _, _ | 0, .unreachable, _, _ => rfl
  | _ + 1, .condBr .., _, _ | _ + 1, .switch .., _, _ | _ + 1, .unreachable, _, _ => rfl
  | _ + 1, .br _ [], _, _ | _ + 1, .br _ (_ :: _ :: _), _, _ => rfl
  | n + 1, .br l [(a, t)], r, h => by
    have hl : ¬ FreshS l := not_fresh_of (h l (by simp [termTargets]))
    obtain ⟨h1, h2⟩ := inl_lookup (inlFacts_of hI.ok) hl
    unfold blockOf at h1 h2
    simp only [retsB]
    congr 1
    cases hb : f.blocks.find? (·.label == l) with
    | none => rw [h2 hb]
    | some b =>
      obtain ⟨k, -, q, rest, h3, h4, h5⟩ := h1 b hb
      rw [h4]
      dsimp only
      rw [h5]
      split
      · rename_i p tp hp
        by_cases ho : b.ops.toList = []
        · rw [ho, splitDec_nil] at h3
          cases h3
          have h6 : b.ops = #[] := by rw [← Array.toList_inj, ho]
          have hbm := (blockOf_mem (l := l) (show blockOf f.blocks l = some b from hb)).1
          rw [h6]
          simp only [mkBlock, List.reverse_nil, List.isEmpty_toArray, List.isEmpty_nil, Array.isEmpty_empty, Bool.true_and]
          exact retsB_inl hI n b.term p fun l hl => hI.tgts l (List.mem_flatMap.2 ⟨b, hbm, hl⟩)
        · have h6 := splitDec_first h3 ho
          have h7 : ∀ x : Array MOp, x.toList ≠ [] → x.isEmpty = false := fun x hx => by
            rw [← Bool.not_eq_true, Array.isEmpty_iff]; rintro rfl; exact hx rfl
          rw [h7 _ h6, h7 _ ho]; rfl
      · rfl

theorem retsB_mono {bs : List MBlock} : ∀ {n m : Nat} {t : MTerm} {r : String}, n ≤ m → retsB bs n t r = true →
    retsB bs m t r = true
  | 0, m, t, r, _, h => by
    cases t <;> first | (cases m <;> exact h) | simp [retsB] at h
  | n + 1, 0, _, _, hm, _ => absurd hm (by omega)
  | n + 1, m + 1, t, r, hm, h => by
    cases t with
    | br l args =>
      rcases args with _ | ⟨⟨a, t⟩, _ | ⟨x, xs⟩⟩
      · exact h
      · simp only [retsB, Bool.and_eq_true] at h ⊢
        refine ⟨h.1, ?_⟩
        have h1 := h.2
        split at h1
        · split at h1
          · rw [Bool.and_eq_true] at h1 ⊢
            exact ⟨h1.1, retsB_mono (by omega) h1.2⟩
          · cases h1
        · cases h1
      · exact h
    | _ => exact h

/-- The chain of join points is shorter than the function. -/
theorem FnG.retsB_len (h : FnG S f M) : ∀ (k : Nat) (pre : List MBlock) (c : MBlock) (post : List MBlock),
    f.blocks = pre ++ c :: post → post.length = k → ∀ n r, retsB f.blocks n c.term r = true →
    retsB f.blocks post.length c.term r = true := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro pre c post hb hk n r hr
    cases ht : c.term with
    | ret v => rw [ht] at hr; cases n <;> cases post.length <;> exact hr
    | br l args =>
      have hr0 := hr
      rw [ht] at hr
      cases n with
      | zero => simp [retsB] at hr
      | succ n =>
        rcases args with _ | ⟨⟨a, t⟩, _ | ⟨x, xs⟩⟩
        · simp [retsB] at hr
        · simp only [retsB, Bool.and_eq_true] at hr
          obtain ⟨h1, h2⟩ := hr
          split at h2
          · rename_i d hd
            obtain ⟨hdm, hdl⟩ := blockOf_mem (l := l) hd
            split at h2
            · rename_i p tp hp
              rw [Bool.and_eq_true] at h2
              obtain ⟨pre', post', h3⟩ := List.append_of_mem hdm
              have hf := (h.blks pre c post hb).choose_spec.2.2.2
              have h4 := split_pos (h3.symm.trans hb) fun h10 => hf l (by rw [ht]; simp [termTargets]) (by
                rw [← hdl]; have := List.mem_map_of_mem (f := (·.label)) h10; simpa using this)
              have h5 : post'.length < post.length := by
                have := congrArg List.length (h3.symm.trans hb); simp at this; omega
              have h6 := ih post'.length (by omega) pre' d post' h3 rfl n p h2.2
              obtain ⟨m, hm⟩ : ∃ m, post.length = m + 1 := ⟨post.length - 1, by omega⟩
              rw [hm]
              simp only [retsB, hd, hp, Bool.and_eq_true]
              exact ⟨h1, h2.1, retsB_mono (by omega) h6⟩
            · cases h2
          · cases h2
        · simp [retsB] at hr
    | condBr _ _ _ _ _ => rw [ht] at hr; cases n <;> simp [retsB] at hr
    | «switch» _ _ _ _ => rw [ht] at hr; cases n <;> simp [retsB] at hr
    | unreachable => rw [ht] at hr; cases n <;> simp [retsB] at hr

theorem foldl_inl_length : ∀ (bs : List MBlock) (st : Nat × List MBlock),
    st.2.length + bs.length ≤ (bs.foldl inlStep st).2.length
  | [], _ => Nat.le_refl _
  | b :: bs, st => by
    have h1 := foldl_inl_length bs (inlStep st b)
    obtain ⟨q, rest, h2, -⟩ := splitDec_head b.term st.1 b.label b.args [] b.ops.toList
    have h3 : (inlStep st b).2.length = st.2.length + (rest.length + 1) := by simp [inlStep, h2]
    rw [h3] at h1
    rw [List.foldl_cons, List.length_cons]; omega

/-- **The tail calls of the two functions are the same.** -/
theorem FnG.retsB_eq (h : FnG S f M) (hI : InlF f) {c : MBlock} (hc : c ∈ f.blocks) (r : String) :
    retsB (inlineDec f).blocks (inlineDec f).blocks.length c.term r = retsB f.blocks f.blocks.length c.term r := by
  rw [retsB_inl hI _ _ _ fun l hl => hI.tgts l (List.mem_flatMap.2 ⟨c, hc, hl⟩)]
  have hlen : f.blocks.length ≤ (inlineDec f).blocks.length := by
    have := foldl_inl_length f.blocks (0, [])
    rw [← inlineDec_blocks_eq f hI.name] at this; simpa using this
  rw [Bool.eq_iff_iff]
  refine ⟨fun h1 => ?_, retsB_mono hlen⟩
  obtain ⟨pre, post, h2⟩ := List.append_of_mem hc
  exact retsB_mono (by rw [h2]; simp; omega) (h.retsB_len _ pre c post h2 rfl _ r h1)

/-! ## One block -/

section
variable {self hd : String} {bs : List MBlock} {term : MTerm}

theorem tailArgs_none {b : MBlock} (h : ∀ r ty as, b.ops.toList.getLast? = some (.call r ty self as) →
    retsB bs bs.length b.term r = false) : tailArgs self bs b = none := by
  unfold tailArgs
  split
  · rename_i r ty f args he
    rw [ite_eq_right]
    rintro ⟨rfl, h1⟩
    rw [h r ty args he] at h1; cases h1
  · rfl

theorem loopBlock_none {b : MBlock} (h : tailArgs self bs b = none) : loopBlock self hd bs b = b := by
  unfold loopBlock; rw [h]

/-- The five blocks of the inline path have no tail call. -/
theorem path_none (hs : self ≠ "pg_dec") {k : Nat} {lbl r p : String} {args : List MArg} {acc : List MOp} : ∀ b ∈
    [mkBlock lbl args (acc.reverse ++ decTest (decPre k) p)
      (.condBr (decPre k ++ "s") (decPre k ++ "done") [] (decPre k ++ "obj") []),
     decObjB (decPre k) p, decDecrB (decPre k) p, decLowB (decPre k), decSlowB (decPre k) r p], tailArgs self bs b = none := by
  intro b hb
  refine tailArgs_none fun r' ty as h => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl
  · simp [mkBlock, decTest, List.getLast?_append] at h
  · simp [decObjB, mkBlock] at h
  · simp [decDecrB, mkBlock] at h
  · simp [decLowB, mkBlock] at h
  · simp only [decSlowB, mkBlock, List.getLast?_singleton, Option.some.injEq, MOp.call.injEq] at h
    exact absurd h.2.2.1.symm hs

/-- A block without a tail call. -/
theorem split_none (hs : self ≠ "pg_dec") : ∀ (ops : List MOp) (k : Nat) (lbl : String) (args : List MArg) (acc : List MOp),
    (∀ r ty as, (acc.reverse ++ ops).getLast? = some (.call r ty self as) → retsB bs bs.length term r = false) →
    ∀ q ∈ (splitDec term k lbl args acc ops).2, tailArgs self bs q = none
  | [], k, lbl, args, acc, h, q, hq => by
    rw [splitDec_nil, List.mem_singleton] at hq
    subst hq
    exact tailArgs_none fun r ty as h1 => h r ty as (by simpa [mkBlock] using h1)
  | o :: rest, k, lbl, args, acc, h, q, hq => by
    cases ho : isDecCall o with
    | false =>
      rw [splitDec_cons_other term k lbl args acc ho] at hq
      exact split_none hs rest k lbl args (o :: acc) (fun r ty as h1 => h r ty as (by simpa using h1)) q hq
    | true =>
      obtain ⟨r, p, rfl⟩ := isDecCall_eq ho
      rw [splitDec_cons_dec] at hq
      have h2 := path_none (bs := bs) hs (k := k) (lbl := lbl) (r := r) (p := p) (args := args) (acc := acc)
      simp only [List.mem_cons] at hq h2
      rcases hq with hq | hq | hq | hq | hq | hq
      · exact h2 q (.inl hq)
      · exact h2 q (.inr (.inl hq))
      · exact h2 q (.inr (.inr (.inl hq)))
      · exact h2 q (.inr (.inr (.inr (.inl hq))))
      · exact h2 q (.inr (.inr (.inr (.inr (.inl hq)))))
      · refine split_none hs rest (k + 1) _ [] [] (fun r ty as h1 => h r ty as ?_) q hq
        rw [List.reverse_nil, List.nil_append] at h1
        rw [List.getLast?_append, List.getLast?_cons, h1]; rfl

/-- **A block with a tail call**: the split of the block with the jump. -/
theorem split_tail (hs : self ≠ "pg_dec") {r : String} {ty : MTy} {as : List MArg} (hr : retsB bs bs.length term r = true) :
    ∀ (ops : List MOp) (k : Nat) (lbl : String) (args : List MArg) (acc : List MOp),
    (splitDec (.br hd as) k lbl args acc ops).1 = (splitDec term k lbl args acc (ops ++ [.call r ty self as])).1 ∧
    (splitDec (.br hd as) k lbl args acc ops).2 =
      (splitDec term k lbl args acc (ops ++ [.call r ty self as])).2.map (loopBlock self hd bs) ∧
    ∃ q ∈ (splitDec term k lbl args acc (ops ++ [.call r ty self as])).2, (tailArgs self bs q).isSome = true
  | [], k, lbl, args, acc => by
    have ho : isDecCall (.call r ty self as) = false := by
      cases h : isDecCall (.call r ty self as) with
      | false => rfl
      | true => obtain ⟨_, _, h1⟩ := isDecCall_eq h; cases h1; exact absurd rfl hs
    rw [List.nil_append, splitDec_cons_other term k lbl args acc ho, splitDec_nil, splitDec_nil]
    have h1 : tailArgs self bs (mkBlock lbl args (MOp.call r ty self as :: acc).reverse term) = some as := by
      unfold tailArgs
      simp [mkBlock, hr]
    refine ⟨rfl, ?_, _, List.mem_singleton_self _, by rw [h1]; rfl⟩
    rw [List.map_cons, List.map_nil]
    unfold loopBlock
    rw [h1]
    simp [mkBlock]
  | o :: rest, k, lbl, args, acc => by
    cases ho : isDecCall o with
    | false =>
      rw [List.cons_append, splitDec_cons_other _ k lbl args acc ho, splitDec_cons_other _ k lbl args acc ho]
      exact split_tail hs hr rest k lbl args (o :: acc)
    | true =>
      obtain ⟨r', p, rfl⟩ := isDecCall_eq ho
      rw [List.cons_append, splitDec_cons_dec, splitDec_cons_dec]
      obtain ⟨h1, h2, q, h3, h4⟩ := split_tail hs hr rest (k + 1) (decPre k ++ "done") [] []
      have h5 := path_none (bs := bs) hs (k := k) (lbl := lbl) (r := r') (p := p) (args := args) (acc := acc)
      dsimp only
      refine ⟨h1, ?_, q, by simp [h3], h4⟩
      simp only [List.map_cons, h2]
      rw [loopBlock_none (h5 _ (by simp)), loopBlock_none (h5 _ (by simp)), loopBlock_none (h5 _ (by simp)),
        loopBlock_none (h5 _ (by simp)), loopBlock_none (h5 _ (by simp))]

end

/-! ## The function -/

/-- The split of one block, before and after the loop pass. -/
theorem FnG.split_block (h : FnG S f M) (hI : InlF f) {c : MBlock} (hc : c ∈ f.blocks) (hd : String) (k : Nat) :
    (splitDec (loopBlock f.name hd f.blocks c).term k c.label c.args [] (loopBlock f.name hd f.blocks c).ops.toList).1 =
      (splitDec c.term k c.label c.args [] c.ops.toList).1 ∧
    (splitDec (loopBlock f.name hd f.blocks c).term k c.label c.args [] (loopBlock f.name hd f.blocks c).ops.toList).2 =
      (splitDec c.term k c.label c.args [] c.ops.toList).2.map (loopBlock f.name hd (inlineDec f).blocks) ∧
    ((∃ q ∈ (splitDec c.term k c.label c.args [] c.ops.toList).2, (tailArgs f.name (inlineDec f).blocks q).isSome = true) ↔
      (tailArgs f.name f.blocks c).isSome = true) := by
  cases ha : tailArgs f.name f.blocks c with
  | some args =>
    obtain ⟨pre, r, ty, h1, h2, h3⟩ := tailArgs_some ha
    have h4 : loopBlock f.name hd f.blocks c = { c with ops := c.ops.pop, term := .br hd args } := by
      unfold loopBlock; rw [ha]
    rw [← h.retsB_eq hI hc] at h3
    obtain ⟨a1, a2, a3⟩ := split_tail (hd := hd) (ty := ty) (as := args) hI.name h3 pre k c.label c.args []
    rw [h4]
    dsimp only
    rw [h2, h1]
    exact ⟨a1, a2, by simpa using a3⟩
  | none =>
    have h1 : ∀ q ∈ (splitDec c.term k c.label c.args [] c.ops.toList).2, tailArgs f.name (inlineDec f).blocks q = none := by
      refine split_none hI.name _ k _ _ [] fun r ty as h2 => ?_
      rw [h.retsB_eq hI hc]
      rw [List.reverse_nil, List.nil_append] at h2
      unfold tailArgs at ha
      rw [h2] at ha
      simpa using ha
    rw [loopBlock_none ha]
    refine ⟨rfl, ?_, ?_⟩
    · conv => lhs; rw [← List.map_id (splitDec c.term k c.label c.args [] c.ops.toList).2]
      exact List.map_congr_left fun q hq => (loopBlock_none (h1 q hq)).symm
    · constructor
      · rintro ⟨q, hq, h2⟩; rw [h1 q hq] at h2; cases h2
      · intro h2; cases h2

theorem FnG.fold_comm (h : FnG S f M) (hI : InlF f) (hd : String) (s0 : MBlock) : ∀ (bs : List MBlock) (st : Nat × List MBlock),
    (∀ c ∈ bs, c ∈ f.blocks) →
    ((bs.map (loopBlock f.name hd f.blocks)).foldl inlStep (st.1, s0 :: st.2.map (loopBlock f.name hd (inlineDec f).blocks))).2 =
      s0 :: (bs.foldl inlStep st).2.map (loopBlock f.name hd (inlineDec f).blocks)
  | [], _, _ => rfl
  | c :: bs, st, hc => by
    obtain ⟨h1, h2, -⟩ := h.split_block hI (hc c List.mem_cons_self) hd st.1
    rw [List.map_cons, List.foldl_cons, List.foldl_cons]
    have h3 : inlStep (st.1, s0 :: st.2.map (loopBlock f.name hd (inlineDec f).blocks)) (loopBlock f.name hd f.blocks c) =
        ((inlStep st c).1, s0 :: (inlStep st c).2.map (loopBlock f.name hd (inlineDec f).blocks)) := by
      unfold inlStep
      dsimp only
      rw [loopBlock_label, loopBlock_args, h1, h2, List.map_append]; rfl
    rw [h3]
    exact h.fold_comm hI hd s0 bs (inlStep st c) fun d hd => hc d (List.mem_cons_of_mem _ hd)

theorem FnG.any_tail (h : FnG S f M) (hI : InlF f) :
    ((inlineDec f).blocks.any fun c => (tailArgs f.name (inlineDec f).blocks c).isSome) =
      f.blocks.any fun c => (tailArgs f.name f.blocks c).isSome := by
  rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨q, hq, h1⟩
    obtain ⟨b, hb, k, h2⟩ := inlineDec_from hq
    exact ⟨b, hb, (h.split_block hI hb "" k).2.2.1 ⟨q, h2, h1⟩⟩
  · rintro ⟨b, hb, h1⟩
    obtain ⟨k, h2⟩ := inlineDec_mem f hI.name b hb
    obtain ⟨q, h3, h4⟩ := (h.split_block hI hb "" k).2.2.2 h1
    exact ⟨q, h2 q h3, h4⟩

/-- **The loop pass commutes with the inline path.** -/
theorem FnG.loop_comm (h : FnG S f M) (hn : f.name ≠ "pg_dec") : loopFn (inlineDec f) = inlineDec (loopFn f) := by
  have hI := h.inlF hn
  obtain ⟨b, bs, hb, -⟩ := h.entry
  obtain ⟨rest, h1⟩ := inlineDec_head f hn hb
  obtain ⟨q, qs, h2, h3, h4⟩ := splitDec_head b.term 0 b.label b.args [] b.ops.toList
  rw [h2, List.cons_append] at h1
  have hname : (inlineDec f).name = f.name := rfl
  have hany := h.any_tail hI
  have hcomm := h.fold_comm hI b.label (mkBlock loopStart (loopArgs b.args) [] (.br b.label (loopArgs b.args))) f.blocks (0, [])
    fun _ h => h
  rw [← inlineDec_blocks_eq f hn] at hcomm
  unfold loopFn
  rw [h1, hb]
  dsimp only
  rw [hname]
  by_cases hs : f.name ∈ loopSkip
  · rw [ite_eq_left hs, ite_eq_left hs]
  · rw [ite_eq_right hs, ite_eq_right hs, ← h1, ← hb, hany]
    by_cases ha : (f.blocks.any fun c => (tailArgs f.name f.blocks c).isSome) = true
    · rw [ite_eq_left ha, ite_eq_left ha, h3, h4]
      have h5 : ∀ g : MFunc, g.name ≠ "pg_dec" → inlineDec g = { g with blocks := (g.blocks.foldl inlStep (0, [])).2 } :=
        fun g hg => by rw [← inlineDec_blocks_eq g hg]; rfl
      refine Eq.trans ?_ (h5 _ (by exact hn)).symm
      dsimp only
      rw [List.foldl_cons]
      have h6 : inlStep (0, []) { label := loopStart, args := loopArgs b.args, ops := #[], term := .br b.label (loopArgs b.args) } =
          (0, [mkBlock loopStart (loopArgs b.args) [] (.br b.label (loopArgs b.args))]) := by
        simp [inlStep, splitDec_nil]
      rw [h6]
      simp only [List.map_nil] at hcomm
      rw [hcomm]
      rfl
    · rw [ite_eq_right ha, ite_eq_right ha]

end PureVeir.Proof.RcMain.Gate
