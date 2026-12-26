module

public import PureVeir.Proof.InlineDec.Basic
public import PureVeir.Compiler.RCBorrowEmit

/-!
# The blocks that `inlineDec` makes

`splitDec` cuts a block at each call `r = pg_dec(p)` into the block up to the box test, the four
blocks of the fast path (`rcd<k>_obj`, `_decr`, `_low`, `_slow`) and the rest of the block,
labelled `rcd<k>_done`. Here:

* `splitDec_nodec`, `splitDec_dec`: the result on operations without such a call, and at the first
  such call;
* `splitDec_labels`: every block it makes is labelled with the block's label or a fresh name
  (`FreshS`: `rcd<k>_…`);
* `inlineDec_mem`, `inlineDec_labels`: every block of the function contributes the blocks of one
  `splitDec`; the other labels are fresh;
* `InlOK f`: the checkable condition of the simulation (`inlOK f = true`): the function reads no
  fresh name and no result of a split `pg_dec` call, jumps to no fresh label, and the blocks of
  `inlineDec f` have distinct labels.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure

/-! ## Fresh names -/

/-- The prefix of the names of the `k`-th inline path. -/
def decPre (k : Nat) : String := s!"rcd{k}_"

/-- A name of an inline path of `pg_dec`. -/
def FreshS (s : String) : Prop := ∃ (k : Nat) (t : String), s = decPre k ++ t

/-- The check of a fresh name: its first three characters are `rcd`. -/
def freshB (s : String) : Bool := s.toList.take 3 == ['r', 'c', 'd']

theorem freshB_of {s : String} (h : FreshS s) : freshB s = true := by
  obtain ⟨k, t, rfl⟩ := h
  simp only [freshB, decPre, String.toList_append, beq_iff_eq]
  have h : (toString "rcd").toList = ['r', 'c', 'd'] := rfl
  simp only [h]
  rfl

theorem freshS_pre (k : Nat) (t : String) : FreshS (decPre k ++ t) := ⟨k, t, rfl⟩

theorem decPre_append_ne {k : Nat} {t₁ t₂ : String} (h : t₁ ≠ t₂) :
    decPre k ++ t₁ ≠ decPre k ++ t₂ := fun he => h ((String.append_right_inj _).mp he)

/-! ## The split calls -/

/-- A call that `splitDec` splits. -/
def isDecCall : MOp → Bool
  | .call _ .ptr "pg_dec" [(_, .ptr)] => true
  | _ => false

/-- The result of a split call. -/
def decRes1 : MOp → Option String
  | .call r .ptr "pg_dec" [(_, .ptr)] => some r
  | _ => none

/-- The results of the split calls of a list of operations. -/
def decResOps (os : List MOp) : List String := os.filterMap decRes1

theorem isDecCall_eq {o : MOp} (h : isDecCall o = true) :
    ∃ r p, o = .call r .ptr "pg_dec" [(p, .ptr)] := by
  unfold isDecCall at h
  split at h
  · exact ⟨_, _, rfl⟩
  · cases h

/-- The box test of the `k`-th inline path on `p`. -/
def decTest (n p : String) : List MOp :=
  [.cast (n ++ "i") "ptrtoint" .ptr (.i 64) p, .const (n ++ "c1") (.i 64) 1,
   .binop (n ++ "lo") "and" (.i 64) (n ++ "i") (n ++ "c1"),
   .icmp (n ++ "s") 0 (.i 64) (n ++ "lo") (n ++ "c1")]

def decObjB (n p : String) : MBlock :=
  mkBlock (n ++ "obj") []
    [.load (n ++ "rc") (.i 32) p, .const (n ++ "o32") (.i 32) 1,
     .icmp (n ++ "gt") 6 (.i 32) (n ++ "o32") (n ++ "rc")]
    (.condBr (n ++ "gt") (n ++ "decr") [] (n ++ "low") [])

def decDecrB (n p : String) : MBlock :=
  mkBlock (n ++ "decr") []
    [.binop (n ++ "rc1") "sub" (.i 32) (n ++ "rc") (n ++ "o32"), .store (n ++ "rc1") (.i 32) p]
    (.br (n ++ "done") [])

def decLowB (n : String) : MBlock :=
  mkBlock (n ++ "low") [] [.icmp (n ++ "one") 0 (.i 32) (n ++ "rc") (n ++ "o32")]
    (.condBr (n ++ "one") (n ++ "slow") [] (n ++ "done") [])

def decSlowB (n r p : String) : MBlock :=
  mkBlock (n ++ "slow") [] [.call r .ptr "pg_dec" [(p, .ptr)]] (.br (n ++ "done") [])

theorem splitDec_nil (term : MTerm) (k : Nat) (lbl : String) (args : List MArg) (acc : List MOp) :
    splitDec term k lbl args acc [] = (k, [mkBlock lbl args acc.reverse term]) := by
  simp [splitDec]

theorem splitDec_cons_other (term : MTerm) (k : Nat) (lbl : String) (args : List MArg)
    (acc : List MOp) {o : MOp} (ho : isDecCall o = false) (rest : List MOp) :
    splitDec term k lbl args acc (o :: rest) = splitDec term k lbl args (o :: acc) rest := by
  conv => lhs; unfold splitDec
  split
  · simp [isDecCall] at ho
  · rfl

theorem splitDec_cons_dec (term : MTerm) (k : Nat) (lbl : String) (args : List MArg)
    (acc : List MOp) (r p : String) (rest : List MOp) :
    splitDec term k lbl args acc (.call r .ptr "pg_dec" [(p, .ptr)] :: rest) =
      ((splitDec term (k + 1) (decPre k ++ "done") [] [] rest).1,
        mkBlock lbl args (acc.reverse ++ decTest (decPre k) p)
            (.condBr (decPre k ++ "s") (decPre k ++ "done") [] (decPre k ++ "obj") []) ::
          decObjB (decPre k) p :: decDecrB (decPre k) p :: decLowB (decPre k) ::
          decSlowB (decPre k) r p :: (splitDec term (k + 1) (decPre k ++ "done") [] [] rest).2) := by
  conv => lhs; unfold splitDec
  rfl

/-- **Operations without a split call** give one block. -/
theorem splitDec_nodec (term : MTerm) (k : Nat) (lbl : String) (args : List MArg) :
    ∀ (ops acc : List MOp), (∀ o ∈ ops, isDecCall o = false) →
      splitDec term k lbl args acc ops = (k, [mkBlock lbl args (acc.reverse ++ ops) term])
  | [], acc, _ => by rw [splitDec_nil, List.append_nil]
  | o :: rest, acc, h => by
    rw [splitDec_cons_other term k lbl args acc (h o (by simp)) rest,
      splitDec_nodec term k lbl args rest (o :: acc) (fun o' ho' => h o' (by simp [ho']))]
    simp

/-- **At the first split call.** -/
theorem splitDec_dec (term : MTerm) (k : Nat) (lbl : String) (args : List MArg) (r p : String)
    (post : List MOp) :
    ∀ (pre acc : List MOp), (∀ o ∈ pre, isDecCall o = false) →
      splitDec term k lbl args acc (pre ++ .call r .ptr "pg_dec" [(p, .ptr)] :: post) =
      ((splitDec term (k + 1) (decPre k ++ "done") [] [] post).1,
        mkBlock lbl args (acc.reverse ++ pre ++ decTest (decPre k) p)
            (.condBr (decPre k ++ "s") (decPre k ++ "done") [] (decPre k ++ "obj") []) ::
          decObjB (decPre k) p :: decDecrB (decPre k) p :: decLowB (decPre k) ::
          decSlowB (decPre k) r p :: (splitDec term (k + 1) (decPre k ++ "done") [] [] post).2)
  | [], acc, _ => by rw [List.nil_append, splitDec_cons_dec, List.append_nil]
  | o :: pre, acc, h => by
    rw [List.cons_append, splitDec_cons_other term k lbl args acc (h o (by simp)),
      splitDec_dec term k lbl args r p post pre (o :: acc) (fun o' ho' => h o' (by simp [ho']))]
    simp

/-- A list of operations has no split call, or a first one. -/
theorem ops_split : ∀ (ops : List MOp), (∀ o ∈ ops, isDecCall o = false) ∨
    ∃ pre r p post, ops = pre ++ .call r .ptr "pg_dec" [(p, .ptr)] :: post ∧
      ∀ o ∈ pre, isDecCall o = false
  | [] => .inl (by simp)
  | o :: rest => by
    cases ho : isDecCall o with
    | true =>
      obtain ⟨r, p, rfl⟩ := isDecCall_eq ho
      exact .inr ⟨[], r, p, rest, rfl, by simp⟩
    | false =>
      rcases ops_split rest with h | ⟨pre, r, p, post, rfl, hpre⟩
      · exact .inl (fun o' ho' => by
          rcases List.mem_cons.mp ho' with rfl | ho'
          · exact ho
          · exact h o' ho')
      · exact .inr ⟨o :: pre, r, p, post, rfl, fun o' ho' => by
          rcases List.mem_cons.mp ho' with rfl | ho'
          · exact ho
          · exact hpre o' ho'⟩

theorem mem_decResOps_dec {ops : List MOp} {r p : String}
    (h : MOp.call r .ptr "pg_dec" [(p, .ptr)] ∈ ops) : r ∈ decResOps ops :=
  List.mem_filterMap.mpr ⟨_, h, rfl⟩

/-- **Labels**: every block of `splitDec` is labelled `lbl` or with a fresh name. -/
theorem splitDec_labels (term : MTerm) : ∀ (ops : List MOp) (k : Nat) (lbl : String)
    (args : List MArg) (acc : List MOp),
    ∀ q ∈ (splitDec term k lbl args acc ops).2, q.label = lbl ∨ FreshS q.label
  | [], k, lbl, args, acc, q, hq => by
    rw [splitDec_nil] at hq; simp at hq; subst hq; exact .inl rfl
  | o :: rest, k, lbl, args, acc, q, hq => by
    cases ho : isDecCall o with
    | false =>
      rw [splitDec_cons_other term k lbl args acc ho] at hq
      exact splitDec_labels term rest k lbl args (o :: acc) q hq
    | true =>
      obtain ⟨r, p, rfl⟩ := isDecCall_eq ho
      rw [splitDec_cons_dec] at hq
      simp only [List.mem_cons] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | hq
      · exact .inl rfl
      · exact .inr (freshS_pre k _)
      · exact .inr (freshS_pre k _)
      · exact .inr (freshS_pre k _)
      · exact .inr (freshS_pre k _)
      · rcases splitDec_labels term rest (k + 1) _ [] [] q hq with h | h
        · exact .inr (h ▸ freshS_pre k _)
        · exact .inr h

/-- The first block of `splitDec`: label and arguments of the block. -/
theorem splitDec_head (term : MTerm) (k : Nat) (lbl : String) (args : List MArg) (acc : List MOp)
    (ops : List MOp) : ∃ q rest, (splitDec term k lbl args acc ops).2 = q :: rest ∧
      q.label = lbl ∧ q.args = args := by
  rcases ops_split ops with h | ⟨pre, r, p, post, rfl, hpre⟩
  · rw [splitDec_nodec term k lbl args ops acc h]; exact ⟨_, _, rfl, rfl, rfl⟩
  · rw [splitDec_dec term k lbl args r p post pre acc hpre]; exact ⟨_, _, rfl, rfl, rfl⟩

/-! ## The blocks of `inlineDec` -/

/-- The fold of `inlineDec`. -/
def inlStep (st : Nat × List MBlock) (b : MBlock) : Nat × List MBlock :=
  ((splitDec b.term st.1 b.label b.args [] b.ops.toList).1,
    st.2 ++ (splitDec b.term st.1 b.label b.args [] b.ops.toList).2)

theorem inlineDec_blocks_eq (f : MFunc) (hf : f.name ≠ "pg_dec") :
    (inlineDec f).blocks = (f.blocks.foldl inlStep (0, [])).2 := by
  simp only [inlineDec, hf, beq_iff_eq, ite_false]
  rfl

theorem foldl_inlStep_mono : ∀ (bs : List MBlock) (st : Nat × List MBlock),
    ∀ q ∈ st.2, q ∈ (bs.foldl inlStep st).2
  | [], _, q, hq => hq
  | b :: bs, st, q, hq => foldl_inlStep_mono bs (inlStep st b) q (by simp [inlStep, hq])

theorem foldl_inlStep_mem : ∀ (bs : List MBlock) (st : Nat × List MBlock),
    ∀ b ∈ bs, ∃ k, ∀ q ∈ (splitDec b.term k b.label b.args [] b.ops.toList).2,
      q ∈ (bs.foldl inlStep st).2
  | [], _, b, hb => by simp at hb
  | b' :: bs, st, b, hb => by
    simp only [List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact ⟨st.1, fun q hq => foldl_inlStep_mono bs (inlStep st b) q (by simp [inlStep, hq])⟩
    · exact foldl_inlStep_mem bs (inlStep st b') b hb

theorem foldl_inlStep_labels (all : List MBlock) : ∀ (bs : List MBlock) (st : Nat × List MBlock),
    (∀ b ∈ bs, b ∈ all) →
    (∀ q ∈ st.2, (∃ b ∈ all, q.label = b.label) ∨ FreshS q.label) →
    ∀ q ∈ (bs.foldl inlStep st).2, (∃ b ∈ all, q.label = b.label) ∨ FreshS q.label
  | [], _, _, h, q, hq => h q hq
  | b :: bs, st, hall, h, q, hq => by
    refine foldl_inlStep_labels all bs (inlStep st b) (fun b' hb' => hall b' (by simp [hb'])) ?_ q hq
    intro q' hq'
    simp only [inlStep, List.mem_append] at hq'
    rcases hq' with hq' | hq'
    · exact h q' hq'
    · rcases splitDec_labels b.term b.ops.toList st.1 b.label b.args [] q' hq' with he | hfr
      · exact .inl ⟨b, hall b (by simp), he⟩
      · exact .inr hfr

theorem inlineDec_mem (f : MFunc) (hf : f.name ≠ "pg_dec") :
    ∀ b ∈ f.blocks, ∃ k, ∀ q ∈ (splitDec b.term k b.label b.args [] b.ops.toList).2,
      q ∈ (inlineDec f).blocks := by
  rw [inlineDec_blocks_eq f hf]
  exact foldl_inlStep_mem f.blocks (0, [])

theorem inlineDec_labels (f : MFunc) (hf : f.name ≠ "pg_dec") :
    ∀ q ∈ (inlineDec f).blocks, (∃ b ∈ f.blocks, q.label = b.label) ∨ FreshS q.label := by
  rw [inlineDec_blocks_eq f hf]
  exact foldl_inlStep_labels f.blocks f.blocks (0, []) (fun b hb => hb) (by simp)

/-- The first block of `inlineDec f`: the first block of the split of the first block of `f`. -/
theorem inlineDec_head (f : MFunc) (hf : f.name ≠ "pg_dec") {b : MBlock} {bs : List MBlock}
    (hb : f.blocks = b :: bs) :
    ∃ rest, (inlineDec f).blocks = (splitDec b.term 0 b.label b.args [] b.ops.toList).2 ++ rest := by
  rw [inlineDec_blocks_eq f hf, hb, List.foldl_cons]
  have : ∀ (bs : List MBlock) (st : Nat × List MBlock), ∃ rest, (bs.foldl inlStep st).2 = st.2 ++ rest := by
    intro bs
    induction bs with
    | nil => intro st; exact ⟨[], by simp⟩
    | cons b' bs ih =>
      intro st
      obtain ⟨rest, h⟩ := ih (inlStep st b')
      exact ⟨(splitDec b'.term st.1 b'.label b'.args [] b'.ops.toList).2 ++ rest,
        by rw [List.foldl_cons, h]; simp [inlStep]⟩
  obtain ⟨rest, h⟩ := this bs (inlStep (0, []) b)
  exact ⟨rest, by rw [h]; simp [inlStep]⟩

/-! ## The condition of the simulation -/

/-- The names read by the operations and terminators of a function, and its jump targets. -/
def fnReads (f : MFunc) : List String :=
  f.blocks.flatMap fun b => b.ops.toList.flatMap opReads ++ termReads b.term

def fnTargets (f : MFunc) : List String := f.blocks.flatMap fun b => termTargets b.term

def fnDecRes (f : MFunc) : List String := f.blocks.flatMap fun b => decResOps b.ops.toList

/-- **The checkable condition**: no fresh or split-result name read, no fresh target or label, and
    distinct labels after the split. -/
def inlOK (f : MFunc) : Bool :=
  f.name != "pg_dec" &&
  (fnReads f).all (fun s => !freshB s && !(fnDecRes f).contains s) &&
  (fnTargets f).all (fun s => !freshB s) &&
  f.blocks.all (fun b => !freshB b.label) &&
  ((inlineDec f).blocks.map (·.label)).Nodup

/-- The names that the inline paths may change: fresh names and the results of split calls. -/
def XN (f : MFunc) (s : String) : Prop := FreshS s ∨ s ∈ fnDecRes f

theorem blockOf_nodup : ∀ {bs : List MBlock} {q : MBlock}, (bs.map (·.label)).Nodup → q ∈ bs →
    blockOf bs q.label = some q
  | [], _, _, hq => by simp at hq
  | b :: bs, q, hn, hq => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hn
    simp only [List.mem_cons] at hq
    unfold blockOf
    rcases hq with rfl | hq
    · simp
    · have hne : (b.label == q.label) = false := by
        simpa using fun he => hn.1 ⟨q, hq, he.symm⟩
      simp only [List.find?_cons, hne]
      exact blockOf_nodup hn.2 hq

theorem blockOf_mem {bs : List MBlock} {l : String} {q : MBlock} (h : blockOf bs l = some q) :
    q ∈ bs ∧ q.label = l := by
  unfold blockOf at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

theorem blockOf_none_of {bs : List MBlock} {l : String} (h : ∀ q ∈ bs, q.label ≠ l) :
    blockOf bs l = none := by
  unfold blockOf
  rw [List.find?_eq_none]
  intro q hq; simpa using h q hq

end PureVeir.Proof
