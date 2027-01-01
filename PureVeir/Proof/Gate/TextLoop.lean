module

public import PureVeir.Proof.Gate.TextTy

/-!
# The finished functions pass the checks of the text, with and without loops

`FnG.tyF`, `FnG.inlF`: a function of the generator is typed and satisfies the conditions of the inline path.
`FnG.loop_tyF`, `FnG.loop_inlF`: so does its form with loops. The loop pass removes the definition of the result of a self
tail call; no block reads this name after that, because every block has a jump (`FnG.entry`), and the only blocks that
follow the call are the join points that pass the result on.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Gate

open PureVeir.Impure PureVeir.Compiler PureVeir.Proof
open PureVeir.Proof.RcLink (opDef gam)
open PureVeir.Proof.Loop

variable {S : String → Option (List MTy × MTy)} {f : MFunc} {M : LT}

/-! ## One name, one definition -/

theorem flat_uniq {α β : Type} {g : α → List β} {k : β → String} : ∀ {bs : List α}, ((bs.flatMap g).map k).Nodup →
    ∀ {x y : α}, x ∈ bs → y ∈ bs → ∀ {a b : β}, a ∈ g x → b ∈ g y → k a = k b → x = y
  | [], _, _, _, hx, _, _, _, _, _, _ => by cases hx
  | z :: bs, h, x, y, hx, hy, a, b, ha, hb, he => by
    rw [List.flatMap_cons, List.map_append, List.nodup_append] at h
    obtain ⟨-, h2, h3⟩ := h
    rcases List.mem_cons.1 hx with h4 | h4 <;> rcases List.mem_cons.1 hy with h5 | h5
    · rw [h4, h5]
    · subst h4
      exact absurd he (h3 _ (List.mem_map_of_mem ha) _ (List.mem_map_of_mem (List.mem_flatMap.2 ⟨y, h5, hb⟩)))
    · subst h5
      exact absurd he.symm (h3 _ (List.mem_map_of_mem hb) _ (List.mem_map_of_mem (List.mem_flatMap.2 ⟨x, h4, ha⟩)))
    · exact flat_uniq h2 h4 h5 ha hb he

theorem flat_nodup {α β : Type} {g : α → List β} {k : β → String} : ∀ {bs : List α}, ((bs.flatMap g).map k).Nodup →
    ∀ {x : α}, x ∈ bs → ((g x).map k).Nodup
  | [], _, _, hx => by cases hx
  | z :: bs, h, x, hx => by
    rw [List.flatMap_cons, List.map_append, List.nodup_append] at h
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h.1
    · exact flat_nodup h.2.1 hx

theorem ops_flat (os : List MOp) : os.filterMap opDef = os.flatMap fun o => (opDef o).toList := by
  induction os with
  | nil => rfl
  | cons o os ih => rw [List.filterMap_cons, List.flatMap_cons, ← ih]; cases opDef o <;> rfl

theorem FnG.block_nodup (h : FnG S f M) {b : MBlock} (hb : b ∈ f.blocks) :
    ((b.args ++ b.ops.toList.filterMap opDef).map (·.1)).Nodup := flat_nodup (g := bDef) h.nodup hb

theorem mem_opDefs {b : MBlock} {o : MOp} (ho : o ∈ b.ops.toList) {p : String × MTy} (hp : opDef o = some p) : p ∈ bDef b :=
  List.mem_append_right _ (List.mem_filterMap.2 ⟨o, ho, hp⟩)

theorem FnG.op_uniq (h : FnG S f M) {b e : MBlock} (hb : b ∈ f.blocks) (he : e ∈ f.blocks) {o o' : MOp}
    (ho : o ∈ b.ops.toList) (ho' : o' ∈ e.ops.toList) {p q : String × MTy} (hp : opDef o = some p) (hq : opDef o' = some q)
    (hpq : p.1 = q.1) : b = e ∧ o = o' := by
  have h1 : b = e := flat_uniq (g := bDef) h.nodup hb he (mem_opDefs ho hp) (mem_opDefs ho' hq) hpq
  subst h1
  refine ⟨rfl, ?_⟩
  have h2 := h.block_nodup hb
  rw [List.map_append, List.nodup_append, ops_flat] at h2
  exact flat_uniq h2.2.1 ho ho' (by rw [hp]; simp) (by rw [hq]; simp) hpq

theorem FnG.arg_op (h : FnG S f M) {b e : MBlock} (hb : b ∈ f.blocks) (he : e ∈ f.blocks) {a : MArg} (ha : a ∈ b.args)
    {o : MOp} (ho : o ∈ e.ops.toList) {q : String × MTy} (hq : opDef o = some q) : a.1 ≠ q.1 := by
  intro hpq
  have h1 : b = e := flat_uniq (g := bDef) h.nodup hb he (List.mem_append_left _ ha) (mem_opDefs ho hq) hpq
  subst h1
  have h2 := h.block_nodup hb
  rw [List.map_append, List.nodup_append] at h2
  exact h2.2.2 _ (List.mem_map_of_mem ha) _ (List.mem_map_of_mem (List.mem_filterMap.2 ⟨o, ho, hq⟩)) hpq

/-! ## The names that are set at a block come from the blocks before it -/

theorem split_pos {α : Type} {pre pre' post post' : List α} {c e : α} (h : pre ++ c :: post = pre' ++ e :: post')
    (h1 : c ∉ pre' ++ [e]) : pre'.length < pre.length := by
  rcases Nat.lt_or_ge pre'.length pre.length with h2 | h2
  · exact h2
  · refine absurd ?_ h1
    have h3 : (pre ++ c :: post)[pre.length]? = some c := by simp
    rw [h] at h3
    rcases Nat.eq_or_lt_of_le h2 with h4 | h4
    · rw [h4] at h3; simp at h3; simp [h3]
    · rw [List.getElem?_append_left h4] at h3
      exact List.mem_append_left _ (List.mem_of_getElem? h3)

/-- **Induction along the jumps**: a property of a name that is set at the start of a block holds if it passes each jump. -/
theorem FnG.ind (h : FnG S f M) (P : MBlock → String × MTy → Prop)
    (step : ∀ c ∈ f.blocks, ∀ e ∈ f.blocks, ∀ te De, (e.label, te, De) ∈ M → c.label ∈ termTargets e.term →
      ∀ p ∈ availG (e.args ++ De) e.ops.toList, (p ∈ De → P e p) → P c p) :
    ∀ c ∈ f.blocks, ∀ ts D, (c.label, ts, D) ∈ M → ∀ p ∈ D, P c p := by
  have key : ∀ (n : Nat) (pre : List MBlock) (c : MBlock) (post : List MBlock), f.blocks = pre ++ c :: post → pre.length = n →
      ∀ ts D, (c.label, ts, D) ∈ M → ∀ p ∈ D, P c p := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro pre c post hb hn ts D hM p hp
      obtain ⟨b, bs, h1, -, h2, h3⟩ := h.entry
      cases pre with
      | nil =>
        rw [h1] at hb; cases hb
        cases key_uniq h.keys hM h2; cases hp
      | cons a pre =>
        have hc : c ∈ bs := by rw [h1] at hb; cases hb; simp
        obtain ⟨e, he, h4⟩ := h3 c hc
        obtain ⟨pre', post', h5⟩ := List.append_of_mem he
        obtain ⟨De, h6, -, h7, h8⟩ := h.blks pre' e post' h5
        have h9 := split_pos (hb.symm.trans h5) fun h10 => h8 _ h4 (by
          have := List.mem_map_of_mem (f := (·.label)) h10; simpa using this)
        obtain ⟨args, ts', D', h11, -, h12⟩ := termG_targets h7 _ h4
        cases key_uniq h.keys hM h11
        exact step c (by rw [h1]; exact List.mem_cons_of_mem _ hc) e he _ De h6 h4 p (h12 hp)
          (ih pre'.length (by omega) pre' e post' h5 rfl _ De h6 p)
  intro c hc
  obtain ⟨pre, post, h1⟩ := List.append_of_mem hc
  exact key _ pre c post h1 rfl

theorem availG_new : ∀ (os : List MOp) (A : Av), availG A os ⊆ A ++ os.flatMap opNew
  | [], A => by simp [availG]
  | o :: os, A => by
    intro x hx
    have h1 := availG_new os (opNew o ++ A) hx
    simp only [List.mem_append, List.flatMap_cons] at h1 ⊢
    rcases h1 with (h1 | h1) | h1 <;> simp [h1]

theorem opNew_def {o : MOp} {p : String × MTy} (h : p ∈ opNew o) : opDef o = some p ∧ isDecCall o = false := by
  unfold opNew at h
  split at h
  · cases h
  · rename_i h1; exact ⟨by simpa using h, by simpa using h1⟩

/-- A name that later code may read has its definition in an argument or in an operation other than `pg_dec`. -/
theorem FnG.new (h : FnG S f M) : ∀ c ∈ f.blocks, ∀ ts D, (c.label, ts, D) ∈ M → ∀ p ∈ D,
    ∃ e ∈ f.blocks, p ∈ e.args ∨ ∃ o ∈ e.ops.toList, opDef o = some p ∧ isDecCall o = false := by
  refine h.ind (fun _ p => ∃ e ∈ f.blocks, p ∈ e.args ∨ ∃ o ∈ e.ops.toList, opDef o = some p ∧ isDecCall o = false) ?_
  intro c hc e he te De hM ht p hp ih
  have h1 := availG_new _ _ hp
  simp only [List.mem_append, List.mem_flatMap] at h1
  rcases h1 with (h1 | h1) | ⟨o, ho, h1⟩
  · exact ⟨e, he, .inl h1⟩
  · exact ih h1
  · exact ⟨e, he, .inr ⟨o, ho, opNew_def h1⟩⟩

theorem FnG.sub_gam (h : FnG S f M) {b : MBlock} (hb : b ∈ f.blocks) {ts : List MTy} {D : Av} (hM : (b.label, ts, D) ∈ M) :
    availG (b.args ++ D) b.ops.toList ⊆ gam f := by
  intro p hp
  have h1 := availG_defs _ _ hp
  simp only [List.mem_append] at h1
  rcases h1 with (h1 | h1) | h1
  · exact mem_gam hb (List.mem_append_left _ h1)
  · exact h.sub _ hM h1
  · exact mem_gam hb (List.mem_append_right _ h1)

/-! ## Typed -/

theorem opsG_op : ∀ (os : List MOp) (A : Av), OpsG S A os → ∀ o ∈ os, OpG S (availG A os) o
  | [], _, _, _, ho => by cases ho
  | o :: os, A, h, x, hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h.1.mono (availG_sub (x :: os) A)
    · exact opsG_op os _ h.2 x hx

theorem cons_of_nodup {A : Av} (h : (A.map (·.1)).Nodup) : Cons A := by
  intro s t t' h1 h2
  induction A with
  | nil => cases h1
  | cons a A ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.1 h1 with h3 | h3 <;> rcases List.mem_cons.1 h2 with h4 | h4
    · rw [← h3] at h4; cases h4; rfl
    · exact absurd (List.mem_map_of_mem (f := (·.1)) h4) (by rw [← h3] at h; exact h.1)
    · exact absurd (List.mem_map_of_mem (f := (·.1)) h3) (by rw [← h4] at h; exact h.1)
    · exact ih h.2 h3 h4

theorem lab_uniq {bs : List MBlock} (h : (bs.map (·.label)).Nodup) {b c : MBlock} (hb : b ∈ bs) (hc : c ∈ bs)
    (he : b.label = c.label) : b = c := by
  have h1 := blockOf_nodup h hb
  rw [he, blockOf_nodup h hc] at h1; exact (Option.some.inj h1).symm

theorem FnG.tyF (h : FnG S f M) : TyF S f where
  cons := cons_of_nodup h.nodup
  ops := fun b hb o ho => by
    obtain ⟨fin, D, h1, h2, -⟩ := h.blkG hb
    exact (opsG_op _ _ h2 o ho).opT.mono (h.sub_gam hb h1)
  term := fun b hb => by
    obtain ⟨fin, D, h1, -, h2, -⟩ := h.blkG hb
    refine h2.termT.imp (h.sub_gam hb h1) fun l hl args hj c hc hl' => ?_
    obtain ⟨ts, D', h3, h4, -⟩ := hj
    obtain ⟨fin', D'', h5, -⟩ := h.blkG hc
    rw [hl'] at h5
    cases key_uniq h.keys h3 h5
    exact h4.mono (h.sub_gam hb h1)
  entry := by obtain ⟨b, bs, h1, h2, -⟩ := h.entry; exact ⟨b, bs, h1, h2⟩

theorem freshB_ok {s : String} (h : okN s = true) : freshB s = false := by
  cases h1 : freshB s with
  | false => rfl
  | true =>
    unfold freshB at h1
    unfold okN at h
    rcases hs : s.toList with _ | ⟨c, cs⟩
    · rw [hs] at h1; cases h1
    · rw [hs] at h1 h
      simp only [List.take_succ_cons, beq_iff_eq, List.cons.injEq] at h1
      rw [h1.1] at h; cases h

/-! ## The names that a block reads -/

/-- The reads of a block. -/
def bReads (b : MBlock) : List String := b.ops.toList.flatMap opReads ++ termReads b.term

/-- A name read by a block is an argument, a name set at the start, or the result of an operation. -/
theorem FnG.reads (h : FnG S f M) {b : MBlock} (hb : b ∈ f.blocks) {ts : List MTy} {D : Av} (hM : (b.label, ts, D) ∈ M)
    {s : String} (hs : s ∈ bReads b) : ∃ p ∈ availG (b.args ++ D) b.ops.toList, p.1 = s := by
  obtain ⟨fin, D', h1, h2, h3, -⟩ := h.blkG hb
  cases key_uniq h.keys hM h1
  have : s ∈ (availG (b.args ++ D) b.ops.toList).map (·.1) := by
    rcases List.mem_append.1 hs with hs | hs
    · obtain ⟨o, ho, h4⟩ := List.mem_flatMap.1 hs
      exact (opsG_op _ _ h2 o ho).1 s h4
    · exact termG_reads h3 s hs
  obtain ⟨p, h4, h5⟩ := List.mem_map.1 this
  exact ⟨p, h4, h5⟩

theorem decRes1_def {o : MOp} {r : String} (h : decRes1 o = some r) : isDecCall o = true ∧ opDef o = some (r, .ptr) := by
  unfold decRes1 at h
  split at h
  · cases h; exact ⟨rfl, rfl⟩
  · cases h

theorem mem_fnReads {g : MFunc} {s : String} : s ∈ fnReads g ↔ ∃ b ∈ g.blocks, s ∈ bReads b := List.mem_flatMap

/-- **A function of the generator satisfies the conditions of the inline path.** -/
theorem FnG.inlF (h : FnG S f M) (hn : f.name ≠ "pg_dec") : InlF f where
  name := hn
  names := fun p hp => freshB_ok (h.defN p hp)
  reads := fun s hs => by
    obtain ⟨b, hb, hs⟩ := mem_fnReads.1 hs
    obtain ⟨fin, D, h1, -⟩ := h.blkG hb
    obtain ⟨p, h2, rfl⟩ := h.reads hb h1 hs
    refine ⟨freshB_ok (h.defN p (h.sub_gam hb h1 h2)), fun h3 => ?_⟩
    obtain ⟨c, hc, h3⟩ := List.mem_flatMap.1 h3
    obtain ⟨o, ho, h3⟩ := List.mem_filterMap.1 h3
    obtain ⟨h4, h5⟩ := decRes1_def h3
    have h6 : ∃ e ∈ f.blocks, p ∈ e.args ∨ ∃ o ∈ e.ops.toList, opDef o = some p ∧ isDecCall o = false := by
      have h7 := availG_new _ _ h2
      simp only [List.mem_append, List.mem_flatMap] at h7
      rcases h7 with (h7 | h7) | ⟨o, ho, h7⟩
      · exact ⟨b, hb, .inl h7⟩
      · exact h.new b hb _ D h1 p h7
      · exact ⟨b, hb, .inr ⟨o, ho, opNew_def h7⟩⟩
    obtain ⟨e, he, h7 | ⟨o', ho', h7, h8⟩⟩ := h6
    · exact h.arg_op he hc h7 ho h5 rfl
    · obtain ⟨-, rfl⟩ := h.op_uniq he hc ho' ho h7 h5 rfl
      rw [h4] at h8; cases h8
  tgts := fun l hl => by
    obtain ⟨b, hb, hl⟩ := List.mem_flatMap.1 hl
    obtain ⟨fin, D, -, -, h2, -⟩ := h.blkG hb
    obtain ⟨args, ts, D', h3, -⟩ := termG_targets h2 l hl
    exact freshB_ok (h.labN _ h3)
  labN := fun b hb => by
    obtain ⟨fin, D, h1, -⟩ := h.blkG hb
    exact freshB_ok (h.labN _ h1)
  labs := h.labs

/-! ## The result of a self tail call -/

/-- The block passes its only argument on. -/
def Chn (bs : List MBlock) (c : MBlock) : Prop :=
  c.ops.toList = [] ∧ ∃ q t n, c.args = [(q, t)] ∧ retsB bs n c.term q = true

theorem retsB_next {bs : List MBlock} (hn : (bs.map (·.label)).Nodup) {n : Nat} {t : MTerm} {r : String}
    (h : retsB bs n t r = true) {c : MBlock} (hc : c ∈ bs) (hl : c.label ∈ termTargets t) : Chn bs c := by
  cases t with
  | br l args =>
    rw [termTargets, List.mem_singleton] at hl
    cases n with
    | zero => simp [retsB] at h
    | succ n =>
      rcases args with _ | ⟨⟨a, t⟩, _ | ⟨x, xs⟩⟩
      · simp [retsB] at h
      · have h1 : bs.find? (·.label == l) = some c := by rw [← hl]; exact blockOf_nodup hn hc
        simp only [retsB, h1, Bool.and_eq_true] at h
        obtain ⟨-, h⟩ := h
        split at h
        · rename_i p tp hp
          simp only [Bool.and_eq_true, Array.isEmpty_iff] at h
          exact ⟨by rw [h.1], p, tp, n, hp, h.2⟩
        · cases h
      · simp [retsB] at h
  | ret v => cases hl
  | condBr _ _ _ _ _ => cases n <;> simp [retsB] at h
  | «switch» _ _ _ _ => cases n <;> simp [retsB] at h
  | unreachable => cases hl

theorem retsB_reads {bs : List MBlock} {n : Nat} {t : MTerm} {r : String} (h : retsB bs n t r = true) :
    ∀ s ∈ termReads t, s = r := by
  cases t with
  | ret v =>
    obtain ⟨v, ty⟩ := v
    have : v = r := by cases n <;> simpa [retsB] using h
    simp [termReads, this]
  | br l args =>
    cases n with
    | zero => simp [retsB] at h
    | succ n =>
      rcases args with _ | ⟨⟨a, t⟩, _ | ⟨x, xs⟩⟩
      · simp [retsB] at h
      · simp only [retsB, Bool.and_eq_true, beq_iff_eq] at h
        simp [termReads, h.1]
      · simp [retsB] at h
  | condBr _ _ _ _ _ => cases n <;> simp [retsB] at h
  | «switch» _ _ _ _ => cases n <;> simp [retsB] at h
  | unreachable => simp [termReads]

/-- The name is the result of a self tail call in the block `b`. -/
def RmT (f : MFunc) (b : MBlock) (r : String) : Prop :=
  b ∈ f.blocks ∧ ∃ args pre ty, tailArgs f.name f.blocks b = some args ∧ b.ops.toList = pre ++ [.call r ty f.name args] ∧
    retsB f.blocks f.blocks.length b.term r = true

/-- **Where the result of a self tail call is set**: only in the join points that pass it on. -/
theorem FnG.rm_ind (h : FnG S f M) {b : MBlock} {r : String} (hr : RmT f b r) :
    ∀ c ∈ f.blocks, ∀ ts D, (c.label, ts, D) ∈ M → ∀ p ∈ D, p.1 = r → Chn f.blocks c := by
  obtain ⟨hb, args, pre, ty, -, h1, h2⟩ := hr
  refine h.ind (fun c p => p.1 = r → Chn f.blocks c) ?_
  intro c hc e he te De hM ht p hp ih hpr
  have h3 := availG_defs _ _ hp
  simp only [List.mem_append] at h3
  have ho : MOp.call r ty f.name args ∈ b.ops.toList := by rw [h1]; simp
  rcases h3 with (h3 | h3) | h3
  · exact absurd hpr (h.arg_op he hb h3 ho rfl)
  · obtain ⟨-, q, t, n, -, h4⟩ := ih h3 hpr
    exact retsB_next h.labs h4 hc ht
  · obtain ⟨o, ho', h4⟩ := List.mem_filterMap.1 h3
    obtain ⟨rfl, -⟩ := h.op_uniq he hb ho' ho h4 rfl hpr
    exact retsB_next h.labs h2 hc ht

/-- **No block of the form with loops reads the result of a self tail call.** -/
theorem FnG.rm_reads (h : FnG S f M) {b : MBlock} {r : String} (hr : RmT f b r) {hd : String} {c : MBlock} (hc : c ∈ f.blocks) :
    r ∉ bReads (loopBlock f.name hd f.blocks c) := by
  intro hs
  obtain ⟨fin, D, hM, h2, h3, -⟩ := h.blkG hc
  have hch := h.rm_ind hr c hc _ D hM
  obtain ⟨hb, args, pre, ty, ht, h1, hrt⟩ := hr
  have ho : MOp.call r ty f.name args ∈ b.ops.toList := by rw [h1]; simp
  have harg : ∀ p ∈ c.args, p.1 ≠ r := fun p hp => h.arg_op hc hb hp ho rfl
  -- a name of the start of the block
  have hD : ∀ p ∈ D, p.1 = r → c.ops.toList = [] ∧ r ∉ bReads c := fun p hp hpr => by
    obtain ⟨h4, q, t, n, h5, h6⟩ := hch p hp hpr
    refine ⟨h4, fun h7 => ?_⟩
    unfold bReads at h7
    rw [h4, List.flatMap_nil, List.nil_append] at h7
    exact harg (q, t) (by rw [h5]; simp) (retsB_reads h6 r h7).symm
  unfold loopBlock at hs
  split at hs
  · rename_i args' ha
    obtain ⟨pre', r', ty', h4, h5, -⟩ := tailArgs_some ha
    have h6 : r ∈ (availG (c.args ++ D) pre').map (·.1) := by
      rw [h4, OpsG_append] at h2
      unfold bReads at hs
      rw [h5] at hs
      rcases List.mem_append.1 hs with hs | hs
      · obtain ⟨o, ho, h7⟩ := List.mem_flatMap.1 hs
        exact (opsG_op _ _ h2.1 o ho).1 r h7
      · exact h2.2.1.1 r hs
    obtain ⟨p, h7, h8⟩ := List.mem_map.1 h6
    have h9 := availG_defs _ _ h7
    simp only [List.mem_append] at h9
    rcases h9 with (h9 | h9) | h9
    · exact harg p h9 h8
    · have := (hD p h9 h8).1
      rw [h4] at this; simp at this
    · obtain ⟨o, ho', h10⟩ := List.mem_filterMap.1 h9
      obtain ⟨rfl, -⟩ := h.op_uniq hc hb (by rw [h4]; exact List.mem_append_left _ ho') ho h10 rfl h8
      rw [h1] at h4
      obtain ⟨rfl, h11⟩ := List.append_inj' h4 rfl
      have h12 := h.block_nodup hc
      rw [h1, List.filterMap_append, List.map_append, List.map_append, List.nodup_append] at h12
      have h13 := (List.nodup_append.1 h12.2.1).2.2 p.1 (List.mem_map_of_mem h9) r (by simp [opDef])
      exact h13 h8
  · rename_i ha
    obtain ⟨p, h7, h8⟩ := h.reads hc hM hs
    have h9 := availG_defs _ _ h7
    simp only [List.mem_append] at h9
    rcases h9 with (h9 | h9) | h9
    · exact harg p h9 h8
    · exact (hD p h9 h8).2 hs
    · obtain ⟨o, ho', h10⟩ := List.mem_filterMap.1 h9
      obtain ⟨rfl, -⟩ := h.op_uniq hc hb ho' ho h10 rfl h8
      rw [ht] at ha; cases ha

/-! ## The form with loops -/

theorem ArgsG.reads {A A' : Av} {args : List MArg} {ts : List MTy} (h : ArgsG A args ts)
    (hA : ∀ s ∈ args.map (·.1), ∀ t, (s, t) ∈ A → (s, t) ∈ A') : ArgsG A' args ts := by
  induction h with
  | nil => exact .nil
  | cons h1 _ ih =>
    exact .cons (hA _ (by simp) _ h1) (ih fun s hs => hA s (List.mem_cons_of_mem _ hs))

theorem OpT.reads {A A' : Av} {o : MOp} (h : OpT S A o) (hA : ∀ s ∈ opReads o, ∀ t, (s, t) ∈ A → (s, t) ∈ A') :
    OpT S A' o := by
  cases o <;> first | exact h | (obtain ⟨ps, h4, h5⟩ := h; exact ⟨ps, h4, ArgsG.reads h5 hA⟩)

theorem TermT.reads {J J' : String → List MArg → Prop} {A A' : Av} {rt : MTy} {t : MTerm} (h : TermT J A rt t)
    (hA : ∀ s ∈ termReads t, ∀ t, (s, t) ∈ A → (s, t) ∈ A')
    (hJ : ∀ l ∈ termTargets t, ∀ args, (∀ s ∈ args.map (·.1), s ∈ termReads t) → J l args → J' l args) :
    TermT J' A' rt t := by
  cases t with
  | ret v => exact hA _ (by simp [termReads]) _ h
  | br l args => exact hJ l (by simp [termTargets]) _ (fun _ h => h) h
  | condBr c t ta e ea =>
    exact ⟨hJ t (by simp [termTargets]) _ (fun s hs => List.mem_cons_of_mem _ (List.mem_append_left _ hs)) h.1,
      hJ e (by simp [termTargets]) _ (fun s hs => List.mem_cons_of_mem _ (List.mem_append_right _ hs)) h.2⟩
  | switch v ty d cs =>
    exact ⟨hJ d (by simp [termTargets]) _ (fun _ h => by cases h) h.1, fun c hc =>
      hJ c.2 (by simp only [termTargets, List.mem_cons, List.mem_map]; exact .inr ⟨c, hc, rfl⟩) _ (fun _ h => by cases h) (h.2 c hc)⟩
  | unreachable => trivial

/-- The function with loops is the function, or it has the new first block. -/
theorem loopFn_cases (f : MFunc) : loopFn f = f ∨ ∃ b bs, f.blocks = b :: bs ∧
    loopFn f = { f with blocks := ({ label := loopStart, args := loopArgs b.args, ops := #[],
                                     term := .br b.label (loopArgs b.args) } ::
                                   (f.blocks.map (loopBlock f.name b.label f.blocks))) } := by
  unfold loopFn
  split
  · exact .inl rfl
  · rename_i b bs h
    split
    · exact .inl rfl
    · split
      · exact .inr ⟨b, bs, h, by rw [h]⟩
      · exact .inl rfl

theorem loopArgs_ty (as : List MArg) : (loopArgs as).map (·.2) = as.map (·.2) := by
  unfold loopArgs
  rw [List.map_map]
  conv => rhs; rw [← List.zipIdx_map_fst 0 as, List.map_map]
  rfl

theorem okN_start : okN loopStart = false := by decide

/-- The operations of a block with a jump are operations of the block. -/
theorem loopBlock_ops {self hd : String} {bs : List MBlock} {c : MBlock} {o : MOp}
    (ho : o ∈ (loopBlock self hd bs c).ops.toList) : o ∈ c.ops.toList := by
  unfold loopBlock at ho
  split at ho
  · rename_i args ha
    obtain ⟨pre, r, ty, h4, h5, -⟩ := tailArgs_some ha
    rw [h4]; dsimp only at ho; rw [h5] at ho; exact List.mem_append_left _ ho
  · exact ho

/-- The reads of a block with a jump are reads of the block. -/
theorem loopBlock_reads {self hd : String} {bs : List MBlock} {c : MBlock} {s : String}
    (hs : s ∈ bReads (loopBlock self hd bs c)) : s ∈ bReads c := by
  unfold loopBlock at hs
  split at hs
  · rename_i args ha
    obtain ⟨pre, r, ty, h4, h5, -⟩ := tailArgs_some ha
    unfold bReads at hs ⊢
    dsimp only at hs
    rw [h5] at hs
    rw [h4, List.flatMap_append]
    rcases List.mem_append.1 hs with hs | hs
    · exact List.mem_append_left _ (List.mem_append_left _ hs)
    · refine List.mem_append_left _ (List.mem_append_right _ ?_)
      simpa [opReads, termReads] using hs
  · exact hs

theorem loopBlock_tgts {self hd : String} {bs : List MBlock} {c : MBlock} {l : String}
    (hl : l ∈ termTargets (loopBlock self hd bs c).term) : l = hd ∨ l ∈ termTargets c.term := by
  unfold loopBlock at hl
  split at hl
  · exact .inl (by simpa [termTargets] using hl)
  · exact .inr hl

/-- A name that is lost is the result of a self tail call. -/
theorem loopBlock_keep {hd : String} {c : MBlock} (hc : c ∈ f.blocks) {p : String × MTy} (hp : p ∈ bDef c) :
    p ∈ bDef (loopBlock f.name hd f.blocks c) ∨ RmT f c p.1 := by
  unfold loopBlock
  split
  · rename_i args ha
    obtain ⟨pre, r, ty, h4, h5, h6⟩ := tailArgs_some ha
    unfold bDef at hp ⊢
    dsimp only
    rw [h5]
    rw [h4, List.filterMap_append] at hp
    rcases List.mem_append.1 hp with hp | hp
    · exact .inl (List.mem_append_left _ hp)
    · rcases List.mem_append.1 hp with hp | hp
      · exact .inl (List.mem_append_right _ hp)
      · simp only [List.filterMap_cons, opDef, List.filterMap_nil, List.mem_singleton] at hp
        subst hp
        exact .inr ⟨hc, args, pre, ty, ha, h4, h6⟩
  · exact .inl hp

/-- **The form with loops is typed.** -/
theorem FnG.loop_tyF (h : FnG S f M) (hS : S f.name = some (f.params, f.ret)) : TyF S (loopFn f) := by
  rcases loopFn_cases f with he | ⟨b, bs, hb, he⟩
  · rw [he]; exact h.tyF
  have hT := h.tyF
  have hbm : b ∈ f.blocks := by rw [hb]; simp
  have hbt : b.args.map (·.2) = f.params := by
    obtain ⟨b', bs', h1, h2, -⟩ := h.entry
    rw [hb] at h1; cases h1; exact h2
  have hgam : gam (loopFn f) = loopArgs b.args ++ (f.blocks.map (loopBlock f.name b.label f.blocks)).flatMap bDef := by
    rw [he, gam_eq, List.flatMap_cons]; simp [bDef]
  have hls : loopArgs b.args ⊆ gam (loopFn f) := fun p hp => by rw [hgam]; exact List.mem_append_left _ hp
  have hsub : ∀ p ∈ gam (loopFn f), p ∈ loopArgs b.args ∨ p ∈ gam f := fun p hp => by
    rw [hgam] at hp
    refine (List.mem_append.1 hp).imp id fun hp => ?_
    obtain ⟨c', hc', h1⟩ := List.mem_flatMap.1 hp
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hc'
    refine mem_gam hc ?_
    rcases List.mem_append.1 h1 with h1 | h1
    · rw [loopBlock_args] at h1; exact List.mem_append_left _ h1
    · obtain ⟨o, ho, h2⟩ := List.mem_filterMap.1 h1
      exact mem_opDefs (loopBlock_ops ho) h2
  have hkeep : ∀ c ∈ f.blocks, ∀ s ∈ bReads (loopBlock f.name b.label f.blocks c), ∀ t, (s, t) ∈ gam f →
      (s, t) ∈ gam (loopFn f) := fun c hc s hs t hm => by
    obtain ⟨d, hd, h1⟩ := List.mem_flatMap.1 hm
    rcases loopBlock_keep (hd := b.label) hd h1 with h2 | h2
    · rw [hgam]
      exact List.mem_append_right _ (List.mem_flatMap.2 ⟨_, List.mem_map_of_mem hd, h2⟩)
    · exact absurd hs (h.rm_reads h2 hc)
  have hblk : (loopFn f).blocks = { label := loopStart, args := loopArgs b.args, ops := #[], term := .br b.label (loopArgs b.args) } ::
      f.blocks.map (loopBlock f.name b.label f.blocks) := by rw [he]
  have hret : (loopFn f).ret = f.ret := by rw [he]
  have hpar : (loopFn f).params = f.params := by rw [he]
  have hlab : ∀ c ∈ f.blocks, okN c.label = true := fun c hc => by
    obtain ⟨fin, D, h1, -⟩ := h.blkG hc; exact h.labN _ h1
  -- a jump to the old first block
  have hhd : ∀ args, ArgsG (gam (loopFn f)) args f.params → JmpT (loopFn f).blocks (gam (loopFn f)) b.label args := by
    intro args ha c' hc' hl
    rw [hblk] at hc'
    rcases List.mem_cons.1 hc' with rfl | hc'
    · have := hlab b hbm; rw [← hl] at this; dsimp only at this; rw [okN_start] at this; cases this
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hc'
      rw [loopBlock_label] at hl
      cases lab_uniq h.labs hc hbm hl
      rw [loopBlock_args, hbt]; exact ha
  refine ⟨fun s t t' h1 h2 => ?_, fun c' hc' o ho => ?_, fun c' hc' => ?_, ?_⟩
  · rcases hsub _ h1 with h3 | h3 <;> rcases hsub _ h2 with h4 | h4
    · exact cons_of_nodup (loopArgs_nodup b.args) s t t' h3 h4
    · have := h.defN _ h4; rw [loopArgs_ls (nm_of h3)] at this; cases this
    · have := h.defN _ h3; rw [loopArgs_ls (nm_of h4)] at this; cases this
    · exact hT.cons s t t' h3 h4
  · rw [hblk] at hc'
    rcases List.mem_cons.1 hc' with rfl | hc'
    · simp at ho
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hc'
      refine (hT.ops c hc o (loopBlock_ops ho)).reads fun s hs => hkeep c hc s ?_
      exact List.mem_append_left _ (List.mem_flatMap.2 ⟨o, ho, hs⟩)
  · rw [hblk] at hc'
    rcases List.mem_cons.1 hc' with rfl | hc'
    · refine hhd _ ?_
      rw [← hbt, ← loopArgs_ty]; exact args_self hls
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hc'
      have hk := hkeep c hc
      have hl0 := fun l => loopBlock_tgts (self := f.name) (hd := b.label) (bs := f.blocks) (c := c) (l := l)
      unfold loopBlock at hk ⊢
      split at hk
      · rename_i args ha
        obtain ⟨pre, r, ty, h4, h5, -⟩ := tailArgs_some ha
        refine hhd args ?_
        obtain ⟨ps, h6, h7⟩ := hT.ops c hc (.call r ty f.name args) (by rw [h4]; simp)
        rw [hS] at h6; cases h6
        exact h7.reads fun s hs => hk s (List.mem_append_right _ hs)
      · rename_i ha
        rw [hret]
        refine (hT.term c hc).reads (fun s hs => hk s (List.mem_append_right _ hs)) fun l hl args hr hj d' hd' hdl => ?_
        rw [hblk] at hd'
        rcases List.mem_cons.1 hd' with rfl | hd'
        · obtain ⟨fin, D, -, -, h2, -⟩ := h.blkG hc
          obtain ⟨_, _, _, h3, -⟩ := termG_targets h2 _ hl
          have := h.labN _ h3
          rw [← hdl] at this; dsimp only at this; rw [okN_start] at this; cases this
        · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hd'
          rw [loopBlock_label] at hdl
          rw [loopBlock_args]
          exact (hj d hd hdl).reads fun s hs => hk s (List.mem_append_right _ (hr s hs))
  · exact ⟨_, _, hblk, by rw [hpar, ← hbt]; exact loopArgs_ty _⟩

theorem freshB_ls {as : List MArg} {x : String} (h : x ∈ (loopArgs as).map (·.1)) : freshB x = false := by
  obtain ⟨p, h1, rfl⟩ := List.mem_map.1 h
  obtain ⟨⟨a, i⟩, -, rfl⟩ := List.mem_map.1 h1
  have : (s!"ls{i}") = "ls" ++ toString i := rfl
  show freshB (s!"ls{i}") = false
  rw [this]; simp [freshB, toList_name]

/-- **The form with loops satisfies the conditions of the inline path.** -/
theorem FnG.loop_inlF (h : FnG S f M) (hn : f.name ≠ "pg_dec") : InlF (loopFn f) := by
  rcases loopFn_cases f with he | ⟨b, bs, hb, he⟩
  · rw [he]; exact h.inlF hn
  have hI := h.inlF hn
  have hbm : b ∈ f.blocks := by rw [hb]; simp
  have hblk : (loopFn f).blocks = { label := loopStart, args := loopArgs b.args, ops := #[], term := .br b.label (loopArgs b.args) } ::
      f.blocks.map (loopBlock f.name b.label f.blocks) := by rw [he]
  have hdec : ∀ s ∈ fnDecRes (loopFn f), s ∈ fnDecRes f := fun s hs => by
    unfold fnDecRes at hs
    rw [hblk] at hs
    obtain ⟨c', hc', h1⟩ := List.mem_flatMap.1 hs
    rcases List.mem_cons.1 hc' with rfl | hc'
    · cases h1
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hc'
      obtain ⟨o, ho, h2⟩ := List.mem_filterMap.1 h1
      exact List.mem_flatMap.2 ⟨c, hc, List.mem_filterMap.2 ⟨o, loopBlock_ops ho, h2⟩⟩
  refine { name := by rw [he]; exact hn, names := fun p hp => ?_, reads := fun s hs => ?_, tgts := fun l hl => ?_,
           labN := fun c' hc' => ?_, labs := ?_ }
  · obtain ⟨c', hc', h1⟩ := List.mem_flatMap.1 hp
    rw [hblk] at hc'
    rcases List.mem_cons.1 hc' with rfl | hc'
    · have h2 : p ∈ loopArgs b.args := by simpa [bDef] using h1
      exact freshB_ls (nm_of (t := p.2) h2)
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hc'
      refine hI.names p (mem_gam hc ?_)
      rcases List.mem_append.1 h1 with h1 | h1
      · rw [loopBlock_args] at h1; exact List.mem_append_left _ h1
      · obtain ⟨o, ho, h2⟩ := List.mem_filterMap.1 h1
        exact mem_opDefs (loopBlock_ops ho) h2
  · obtain ⟨c', hc', h1⟩ := mem_fnReads.1 hs
    rw [hblk] at hc'
    rcases List.mem_cons.1 hc' with rfl | hc'
    · have h2 : s ∈ (loopArgs b.args).map (·.1) := by simpa [bReads, termReads] using h1
      refine ⟨freshB_ls h2, fun h3 => ?_⟩
      obtain ⟨c, hc, h3⟩ := List.mem_flatMap.1 (hdec s h3)
      obtain ⟨o, ho, h3⟩ := List.mem_filterMap.1 h3
      have := h.defN _ (mem_gam hc (mem_opDefs ho (decRes1_def h3).2))
      rw [loopArgs_ls h2] at this; cases this
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hc'
      obtain ⟨h2, h3⟩ := hI.reads s (mem_fnReads.2 ⟨c, hc, loopBlock_reads h1⟩)
      exact ⟨h2, fun h4 => h3 (hdec s h4)⟩
  · obtain ⟨c', hc', h1⟩ := List.mem_flatMap.1 hl
    rw [hblk] at hc'
    rcases List.mem_cons.1 hc' with rfl | hc'
    · rw [List.mem_singleton.1 h1]; exact hI.labN b hbm
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hc'
      rcases loopBlock_tgts h1 with rfl | h2
      · exact hI.labN b hbm
      · exact hI.tgts l (List.mem_flatMap.2 ⟨c, hc, h2⟩)
  · rw [hblk] at hc'
    rcases List.mem_cons.1 hc' with rfl | hc'
    · show freshB loopStart = false
      decide
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hc'
      rw [loopBlock_label]; exact hI.labN c hc
  · rw [hblk, List.map_cons, List.map_map]
    have : ((fun c : MBlock => c.label) ∘ loopBlock f.name b.label f.blocks) = fun c => c.label :=
      funext fun c => loopBlock_label _ _ _ _
    rw [show ((·.label) ∘ loopBlock f.name b.label f.blocks) = fun c : MBlock => c.label from this, List.nodup_cons]
    refine ⟨fun h1 => ?_, h.labs⟩
    obtain ⟨c, hc, h2⟩ := List.mem_map.1 h1
    obtain ⟨fin, D, h3, -⟩ := h.blkG hc
    have := h.labN _ h3
    dsimp only at this h2; rw [h2, okN_start] at this; cases this

end PureVeir.Proof.RcMain.Gate
