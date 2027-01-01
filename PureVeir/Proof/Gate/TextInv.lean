module

public import PureVeir.Proof.Gate.EmitOk
public import PureVeir.Proof.InlineDec.Split
public import PureVeir.Proof.Loop.Check
public import PureVeir.Proof.RcLink.Typed

/-!
# An invariant of the generator: types, distinct names, names that are set

`InvC`, `InvL`: the state of the generator between two steps. Every name has one definition and every label one block; each
operation reads names that are set in its block, with the types of the callee for a call; each jump goes to a block that is
not finished yet, with arguments of its types, and the names that this block expects are set at the jump. The only ghost
data is the table `M`: for each label the types of its arguments and the names that are set at its start.

`SG` is the rule form for code without labels, `CG` for code that ends its block, `CD` for code that starts with a label.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Gate

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof
open PureVeir.Proof.RcLink (opDef)
open PureVeir.Proof.Loop (isAlloca)

/-! ## Names -/

/-- The name is none that the later passes make: they start with `rcd`, `ls` and `start`. -/
def okN (s : String) : Bool :=
  match s.toList with
  | 'r' :: _ => false
  | 'l' :: _ => false
  | 's' :: 't' :: _ => false
  | _ => true

/-- A name made at a counter in `[n, n')`, with a prefix of the generator. -/
def GN (n n' : Nat) (s : String) : Prop := NewName n n' s ∧ okN s = true

/-- A prefix of the generator. -/
def PfxOK (p : String) : Prop := DigitFree p ∧ ∀ k : Nat, okN (p ++ toString k) = true

theorem GN.mono {n₁ n₂ n₁' n₂' : Nat} {s : String} (h : GN n₁ n₂ s) (h1 : n₁' ≤ n₁) (h2 : n₂ ≤ n₂') : GN n₁' n₂' s :=
  ⟨h.1.mono h1 h2, h.2⟩

theorem GN.fresh {p : String} (h : PfxOK p) (n : Nat) : GN n (n + 1) (p ++ toString n) := ⟨newName_fresh h.1 n, h.2 n⟩

/-! ## Typed text -/

/-- Names with their types. -/
abbrev Av := List (String × MTy)

/-- The table of the labels. -/
abbrev LT := List (String × List MTy × Av)

/-- Two lists of the same length, related element by element. -/
inductive All2 {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : All2 R [] []
  | cons {a : α} {b : β} {as : List α} {bs : List β} : R a b → All2 R as bs → All2 R (a :: as) (b :: bs)

theorem All2.imp {α β : Type} {R R' : α → β → Prop} (h : ∀ a b, R a b → R' a b) {as : List α} {bs : List β}
    (h1 : All2 R as bs) : All2 R' as bs := by
  induction h1 with
  | nil => exact .nil
  | cons h2 _ ih => exact .cons (h _ _ h2) ih

/-- The arguments have the types `ts`. -/
def ArgsG (A : Av) (args : List MArg) (ts : List MTy) : Prop := All2 (fun a t => (a.1, t) ∈ A) args ts

/-- The names that later operations may read: the result of `pg_dec` is none. -/
def opNew (o : MOp) : Av := if isDecCall o then [] else (opDef o).toList

/-- An operation that reads names of `A`; a call has the types of the signature. -/
def OpG (S : String → Option (List MTy × MTy)) (A : Av) (o : MOp) : Prop :=
  (∀ s ∈ opReads o, s ∈ A.map (·.1)) ∧ isAlloca o = false ∧
  match o with
  | .call _ t f args => ∃ ps, S f = some (ps, t) ∧ ArgsG A args ps
  | .callInd .. => False
  | _ => True

/-- The names after the operations. -/
def availG (A : Av) (os : List MOp) : Av := os.foldl (fun A o => opNew o ++ A) A

def OpsG (S : String → Option (List MTy × MTy)) : Av → List MOp → Prop
  | _, [] => True
  | A, o :: os => OpG S A o ∧ OpsG S (opNew o ++ A) os

/-- A jump by the table. -/
def JmpG (M : LT) (A : Av) (l : String) (args : List MArg) : Prop := ∃ ts D, (l, ts, D) ∈ M ∧ ArgsG A args ts ∧ D ⊆ A

/-- A terminator whose jumps satisfy `J`. -/
def TermG (J : String → List MArg → Prop) (A : Av) (rt : MTy) : MTerm → Prop
  | .ret (v, _) => (v, rt) ∈ A
  | .br l args => J l args
  | .condBr c t ta e ea => c ∈ A.map (·.1) ∧ J t ta ∧ J e ea
  | .switch v _ d cs => v ∈ A.map (·.1) ∧ J d [] ∧ ∀ c ∈ cs, J c.2 []
  | .unreachable => True

/-- The names that a block defines. -/
def bDef (b : MBlock) : Av := b.args ++ b.ops.toList.filterMap opDef

/-- A finished block; `fin` are the labels of the blocks up to it. -/
def BlkG (S : String → Option (List MTy × MTy)) (rt : MTy) (M : LT) (fin : List String) (b : MBlock) : Prop :=
  ∃ D, (b.label, b.args.map (·.2), D) ∈ M ∧ OpsG S (b.args ++ D) b.ops.toList ∧
    TermG (JmpG M (availG (b.args ++ D) b.ops.toList)) (availG (b.args ++ D) b.ops.toList) rt b.term ∧
    ∀ l ∈ termTargets b.term, l ∉ fin

/-- The blocks in their order. -/
def BlksG (S : String → Option (List MTy × MTy)) (rt : MTy) (M : LT) (bs : List MBlock) : Prop :=
  ∀ pre b post, bs = pre ++ b :: post → BlkG S rt M (pre.map (·.label) ++ [b.label]) b

theorem ArgsG.mono {A A' : Av} (h : A ⊆ A') {args : List MArg} {ts : List MTy} (ha : ArgsG A args ts) : ArgsG A' args ts :=
  All2.imp (fun _ _ h1 => h h1) ha

theorem names_mono {A A' : Av} (h : A ⊆ A') {s : String} (hs : s ∈ A.map (·.1)) : s ∈ A'.map (·.1) := by
  obtain ⟨p, h1, rfl⟩ := List.mem_map.1 hs; exact List.mem_map_of_mem (h h1)

variable {S : String → Option (List MTy × MTy)} {rt : MTy}

theorem OpG.mono {A A' : Av} (h : A ⊆ A') {o : MOp} (ho : OpG S A o) : OpG S A' o := by
  obtain ⟨h1, h2, h3⟩ := ho
  refine ⟨fun s hs => names_mono h (h1 s hs), h2, ?_⟩
  cases o <;> first | exact h3 | (obtain ⟨ps, h4, h5⟩ := h3; exact ⟨ps, h4, h5.mono h⟩)

theorem availG_append (A : Av) (os os' : List MOp) : availG A (os ++ os') = availG (availG A os) os' := by
  simp [availG]

theorem OpsG_append : ∀ {os : List MOp} {A : Av} {os' : List MOp},
    OpsG S A (os ++ os') ↔ OpsG S A os ∧ OpsG S (availG A os) os'
  | [], A, os' => by simp [OpsG, availG]
  | o :: os, A, os' => by
    simp only [List.cons_append, OpsG, OpsG_append (os := os), and_assoc]
    rfl

theorem availG_sub : ∀ (os : List MOp) (A : Av), A ⊆ availG A os
  | [], A => fun _ h => h
  | o :: os, A => fun _ h => availG_sub os _ (List.mem_append_right _ h)

theorem opNew_sub (o : MOp) : opNew o ⊆ (opDef o).toList := by
  unfold opNew; split
  · exact fun _ h => by cases h
  · exact fun _ h => h

theorem availG_defs : ∀ (os : List MOp) (A : Av), availG A os ⊆ A ++ os.filterMap opDef
  | [], A => by simp [availG]
  | o :: os, A => by
    intro x hx
    have h1 := availG_defs os (opNew o ++ A) hx
    simp only [List.mem_append, List.filterMap_cons] at h1 ⊢
    rcases h1 with (h1 | h1) | h1
    · right
      have := opNew_sub o h1
      cases h2 : opDef o with
      | none => rw [h2] at this; cases this
      | some p => rw [h2] at this; simp only [Option.toList, List.mem_singleton] at this; simp [this]
    · exact .inl h1
    · right; split
      · exact h1
      · exact List.mem_cons_of_mem _ h1

theorem TermG.imp {J J' : String → List MArg → Prop} {A A' : Av} (hA : A ⊆ A') {t : MTerm}
    (h : TermG J A rt t) (hJ : ∀ l ∈ termTargets t, ∀ args, J l args → J' l args) : TermG J' A' rt t := by
  cases t with
  | ret v => exact hA h
  | br l args => exact hJ l (by simp [termTargets]) _ h
  | condBr c t ta e ea =>
    exact ⟨names_mono hA h.1, hJ t (by simp [termTargets]) _ h.2.1, hJ e (by simp [termTargets]) _ h.2.2⟩
  | switch v ty d cs =>
    exact ⟨names_mono hA h.1, hJ d (by simp [termTargets]) _ h.2.1, fun c hc =>
      hJ c.2 (by simp only [termTargets, List.mem_cons, List.mem_map]; exact .inr ⟨c, hc, rfl⟩) _ (h.2.2 c hc)⟩
  | unreachable => trivial

theorem JmpG.mono {M M' : LT} (hM : M ⊆ M') {A : Av} {l : String} {args : List MArg} (h : JmpG M A l args) :
    JmpG M' A l args := by
  obtain ⟨ts, D, h1, h2⟩ := h; exact ⟨ts, D, hM h1, h2⟩

theorem BlkG.mono {M M' : LT} (hM : M ⊆ M') {fin : List String} {b : MBlock} (h : BlkG S rt M fin b) :
    BlkG S rt M' fin b := by
  obtain ⟨D, h1, h2, h3, h4⟩ := h
  exact ⟨D, hM h1, h2, h3.imp (fun _ h => h) fun _ _ _ h => h.mono hM, h4⟩

theorem BlksG.push {M : LT} {bs : List MBlock} {b : MBlock} (h : BlksG S rt M bs)
    (hb : BlkG S rt M (bs.map (·.label) ++ [b.label]) b) : BlksG S rt M (bs ++ [b]) := by
  intro pre c post he
  rcases List.eq_nil_or_concat post with rfl | ⟨post', d, rfl⟩
  · obtain ⟨rfl, h2⟩ := List.append_inj' he rfl
    cases h2; exact hb
  · rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at he
    exact h pre c post' (List.append_inj' he rfl).1

/-! ## The invariant -/

/-- The names that the state defines. -/
def defsS (fs : FnState) : Av := fs.blocks.toList.flatMap bDef ++ (fs.curArgs ++ fs.ops.toList.filterMap opDef)

/-- The labels of the finished blocks. -/
def finS (fs : FnState) : List String := fs.blocks.toList.map (·.label)

/-- **The invariant** of the finished blocks and of the table. -/
structure InvC (S : String → Option (List MTy × MTy)) (rt : MTy) (M : LT) (fs : FnState) : Prop where
  keys : (M.map (·.1)).Nodup
  keyN : ∀ e ∈ M, e.1 = "entry" ∨ GN 0 fs.next e.1
  sub : ∀ e ∈ M, e.2.2 ⊆ defsS fs
  nodup : ((defsS fs).map (·.1)).Nodup
  defN : ∀ p ∈ defsS fs, GN 0 fs.next p.1
  labs : (finS fs).Nodup
  blks : BlksG S rt M fs.blocks.toList

/-- The names that are set in the current block. -/
def avS (D : Av) (fs : FnState) : Av := availG (fs.curArgs ++ D) fs.ops.toList

/-- The invariant inside a block; `D` are the names that are set at its start. -/
structure InvL (S : String → Option (List MTy × MTy)) (rt : MTy) (M : LT) (D : Av) (fs : FnState) : Prop
    extends InvC S rt M fs where
  cur : (fs.cur, fs.curArgs.map (·.2), D) ∈ M
  curF : fs.cur ∉ finS fs
  ops : OpsG S (fs.curArgs ++ D) fs.ops.toList

/-- No block is open. -/
def Dead (fs : FnState) : Prop := fs.curArgs = [] ∧ fs.ops = #[]

theorem key_uniq {M : LT} (h : (M.map (·.1)).Nodup) {l : String} {e e' : List MTy × Av} (h1 : (l, e) ∈ M)
    (h2 : (l, e') ∈ M) : e = e' := by
  induction M with
  | nil => cases h1
  | cons a M ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.1 h1 with h3 | h3 <;> rcases List.mem_cons.1 h2 with h4 | h4
    · rw [← h3] at h4; exact (Prod.mk.inj h4).2.symm
    · exact absurd (List.mem_map_of_mem (f := (·.1)) h4) (by rw [← h3] at h; exact h.1)
    · exact absurd (List.mem_map_of_mem (f := (·.1)) h3) (by rw [← h4] at h; exact h.1)
    · exact ih h.2 h3 h4

theorem InvL.avS_defs {M : LT} {D : Av} {fs : FnState} (h : InvL S rt M D fs) : avS D fs ⊆ defsS fs := by
  intro x hx
  have h1 := availG_defs _ _ hx
  simp only [List.mem_append] at h1
  unfold defsS
  simp only [List.mem_append]
  rcases h1 with (h1 | h1) | h1
  · exact .inr (.inl h1)
  · have := h.sub _ h.cur h1
    unfold defsS at this; simpa only [List.mem_append] using this
  · exact .inr (.inr h1)

/-- One operation: it reads names that are set, and its result is new. -/
theorem InvL.emit {M : LT} {D : Av} {fs : FnState} (h : InvL S rt M D fs) {o : MOp} {n' : Nat} (hn : fs.next ≤ n')
    (ho : OpG S (avS D fs) o) (hd : ∀ p, opDef o = some p → GN fs.next n' p.1) :
    InvL S rt M D { fs with next := n', ops := fs.ops.push o } ∧
      avS D { fs with next := n', ops := fs.ops.push o } = opNew o ++ avS D fs := by
  have e1 : defsS { fs with next := n', ops := fs.ops.push o } = defsS fs ++ (opDef o).toList := by
    unfold defsS
    simp only [Array.toList_push, List.filterMap_append, List.append_assoc]
    congr 3
  refine ⟨{ keys := h.keys, keyN := ?_, sub := ?_, nodup := ?_, defN := ?_, labs := h.labs, blks := h.blks, cur := h.cur,
            curF := h.curF, ops := ?_ }, ?_⟩
  · exact fun e he => (h.keyN e he).imp id fun h1 => h1.mono (Nat.le_refl _) hn
  · intro e he; rw [e1]; exact fun x hx => List.mem_append_left _ (h.sub e he hx)
  · rw [e1, List.map_append, List.nodup_append]
    refine ⟨h.nodup, by cases opDef o <;> simp, fun a ha b hb => ?_⟩
    obtain ⟨p, h1, rfl⟩ := List.mem_map.1 ha
    obtain ⟨q, h2, rfl⟩ := List.mem_map.1 hb
    exact (h.defN p h1).1.ne (hd q (by simpa using h2)).1 (Nat.le_refl _)
  · intro p hp
    rw [e1] at hp
    rcases List.mem_append.1 hp with h1 | h1
    · exact (h.defN p h1).mono (Nat.le_refl _) hn
    · exact (hd p (by simpa using h1)).mono (Nat.zero_le _) (Nat.le_refl _)
  · simp only [Array.toList_push]
    exact OpsG_append.2 ⟨h.ops, ho, trivial⟩
  · unfold avS; simp only [Array.toList_push, availG_append]; rfl

/-- The counter alone. -/
theorem InvC.next {M : LT} {fs : FnState} (h : InvC S rt M fs) {n' : Nat} (hn : fs.next ≤ n') :
    InvC S rt M { fs with next := n' } where
  keys := h.keys
  keyN := fun e he => (h.keyN e he).imp id fun h1 => h1.mono (Nat.le_refl _) hn
  sub := h.sub
  nodup := h.nodup
  defN := fun p hp => (h.defN p hp).mono (Nat.le_refl _) hn
  labs := h.labs
  blks := h.blks

theorem InvL.next {M : LT} {D : Av} {fs : FnState} (h : InvL S rt M D fs) {n' : Nat} (hn : fs.next ≤ n') :
    InvL S rt M D { fs with next := n' } :=
  { h.toInvC.next hn with cur := h.cur, curF := h.curF, ops := h.ops }

theorem entry_ne {p : String} {k : Nat} (h : "entry" = p ++ toString k) : False := by
  obtain ⟨c, t, h2, h3⟩ := toDigits_head k
  have h4 : c ∈ "entry".toList := by
    rw [h, toList_name]; exact List.mem_append_right _ (by rw [h2]; simp)
  have : ∀ c ∈ "entry".toList, c.isDigit = false := by decide
  rw [this c h4] at h3; cases h3

/-- New labels in the table. -/
theorem InvC.labels {M : LT} {fs : FnState} (h : InvC S rt M fs) {n' : Nat} (hn : fs.next ≤ n') {N : LT}
    (h1 : (N.map (·.1)).Nodup) (h2 : ∀ e ∈ N, GN fs.next n' e.1) (h3 : ∀ e ∈ N, e.2.2 ⊆ defsS fs) :
    InvC S rt (N ++ M) { fs with next := n' } where
  keys := by
    rw [List.map_append, List.nodup_append]
    refine ⟨h1, h.keys, fun a ha b hb => ?_⟩
    obtain ⟨p, h4, rfl⟩ := List.mem_map.1 ha
    obtain ⟨q, h5, rfl⟩ := List.mem_map.1 hb
    rcases h.keyN q h5 with h6 | h6
    · rw [h6]; intro h7
      obtain ⟨p', k, -, -, -, h8⟩ := (h2 p h4).1
      rw [h7] at h8
      exact entry_ne h8
    · exact (h6.1.ne (h2 p h4).1 (Nat.le_refl _)).symm
  keyN := fun e he => by
    rcases List.mem_append.1 he with h4 | h4
    · exact .inr ((h2 e h4).mono (Nat.zero_le _) (Nat.le_refl _))
    · exact (h.keyN e h4).imp id fun h1 => h1.mono (Nat.le_refl _) hn
  sub := fun e he => by
    rcases List.mem_append.1 he with h4 | h4
    · exact h3 e h4
    · exact h.sub e h4
  nodup := h.nodup
  defN := fun p hp => (h.defN p hp).mono (Nat.le_refl _) hn
  labs := h.labs
  blks := fun pre b post he => (h.blks pre b post he).mono fun _ h => List.mem_append_right _ h

/-- The end of a block. -/
theorem InvL.term {M : LT} {D : Av} {fs : FnState} (h : InvL S rt M D fs) {t : MTerm}
    (ht : TermG (JmpG M (avS D fs)) (avS D fs) rt t) (hf : ∀ l ∈ termTargets t, l ∉ finS fs ∧ l ≠ fs.cur) :
    InvC S rt M { fs with
      blocks := fs.blocks.push ({ label := fs.cur, args := fs.curArgs, ops := fs.ops, term := t } : MBlock),
      ops := #[], cur := "dead", curArgs := [] } := by
  have e1 : defsS { fs with
      blocks := fs.blocks.push ({ label := fs.cur, args := fs.curArgs, ops := fs.ops, term := t } : MBlock),
      ops := #[], cur := "dead", curArgs := [] } = defsS fs := by
    simp [defsS, bDef]
  refine { keys := h.keys, keyN := h.keyN, sub := ?_, nodup := ?_, defN := ?_, labs := ?_, blks := ?_ }
  · rw [e1]; exact h.sub
  · rw [e1]; exact h.nodup
  · rw [e1]; exact h.defN
  · simp only [finS, Array.toList_push, List.map_append, List.map_cons, List.map_nil]
    rw [List.nodup_append]
    exact ⟨h.labs, by simp, fun a ha b hb => by
      rw [List.mem_singleton] at hb; subst hb; exact fun h1 => h.curF (h1 ▸ ha)⟩
  · simp only [Array.toList_push]
    refine h.blks.push ⟨D, h.cur, h.ops, ht, fun l hl => ?_⟩
    simp only [List.mem_append, List.mem_singleton, not_or]
    exact hf l hl

/-- The start of a block whose arguments are new names. -/
theorem InvC.start {M : LT} {fs : FnState} (h : InvC S rt M fs) (hd : Dead fs) {n n' : Nat} (hn : fs.next = n) (hn' : n ≤ n')
    {l : String} {args : List MArg} {D : Av} (hl : (l, args.map (·.2), D) ∈ M) (hf : l ∉ finS fs)
    (h1 : (args.map (·.1)).Nodup) (h2 : ∀ a ∈ args, GN n n' a.1) :
    InvL S rt M D { fs with next := n', cur := l, curArgs := args, ops := #[] } := by
  subst hn
  have e0 : defsS fs = fs.blocks.toList.flatMap bDef := by simp [defsS, hd.1, hd.2]
  have e1 : defsS { fs with next := n', cur := l, curArgs := args, ops := #[] } = defsS fs ++ args := by
    rw [e0]; simp [defsS]
  refine { keys := h.keys, keyN := ?_, sub := ?_, nodup := ?_, defN := ?_, labs := h.labs, blks := h.blks, cur := hl,
           curF := hf, ops := trivial }
  · exact fun e he => (h.keyN e he).imp id fun h1 => h1.mono (Nat.le_refl _) hn'
  · intro e he; rw [e1]; exact fun x hx => List.mem_append_left _ (h.sub e he hx)
  · rw [e1, List.map_append, List.nodup_append]
    refine ⟨h.nodup, h1, fun a ha b hb => ?_⟩
    obtain ⟨p, h3, rfl⟩ := List.mem_map.1 ha
    obtain ⟨q, h4, rfl⟩ := List.mem_map.1 hb
    exact (h.defN p h3).1.ne (h2 q h4).1 (Nat.le_refl _)
  · intro p hp
    rw [e1] at hp
    rcases List.mem_append.1 hp with h3 | h3
    · exact (h.defN p h3).mono (Nat.le_refl _) hn'
    · exact (h2 p h3).mono (Nat.zero_le _) (Nat.le_refl _)

/-! ## Code without labels -/

variable {ctx : FnCtx}

/-- **Code without labels**: started with the names `A` it keeps the invariant and the open block, and its result satisfies
    `Q` with the names after it. -/
def SG (S : String → Option (List MTy × MTy)) (ctx : FnCtx) {α : Type} (A : Av) (g : GenM α) (Q : α → Av → Prop) : Prop :=
  ∀ rt M D fs ms a fs' ms', g ctx fs ms = .ok ((a, fs'), ms') → InvL S rt M D fs → A ⊆ avS D fs →
    InvL S rt M D fs' ∧ (fs'.blocks = fs.blocks ∧ fs'.cur = fs.cur ∧ fs'.curArgs = fs.curArgs ∧ fs.next ≤ fs'.next) ∧
      avS D fs ⊆ avS D fs' ∧ Q a (avS D fs')

theorem SG.pure {α : Type} {A : Av} {a : α} {Q : α → Av → Prop} (h : ∀ A', A ⊆ A' → Q a A') :
    SG S ctx A (Pure.pure a : GenM α) Q := by
  intro rt M D fs ms b fs' ms' hr hi hA
  rw [pure_run] at hr; cases hr
  exact ⟨hi, ⟨rfl, rfl, rfl, Nat.le_refl _⟩, fun _ h => h, h _ hA⟩

theorem SG.bind {α β : Type} {A : Av} {g : GenM α} {k : α → GenM β} {Q : α → Av → Prop} {R : β → Av → Prop}
    (hg : SG S ctx A g Q) (hk : ∀ a A', A ⊆ A' → Q a A' → SG S ctx A' (k a) R) : SG S ctx A (g >>= k) R := by
  intro rt M D fs ms b fs' ms' hr hi hA
  obtain ⟨a, fs1, ms1, h1, h2⟩ := GenM.bind_ok hr
  obtain ⟨i1, ⟨a1, a2, a3, a4⟩, s1, q1⟩ := hg _ _ _ _ _ _ _ _ h1 hi hA
  obtain ⟨i2, ⟨b1, b2, b3, b4⟩, s2, q2⟩ := hk a _ (fun _ h => s1 (hA h)) q1 _ _ _ _ _ _ _ _ h2 i1 (fun _ h => h)
  exact ⟨i2, ⟨b1.trans a1, b2.trans a2, b3.trans a3, Nat.le_trans a4 b4⟩, fun _ h => s2 (s1 h), q2⟩

theorem SG.imp {α : Type} {A : Av} {g : GenM α} {Q R : α → Av → Prop} (hg : SG S ctx A g Q) (h : ∀ a A', Q a A' → R a A') :
    SG S ctx A g R := by
  intro rt M D fs ms b fs' ms' hr hi hA
  obtain ⟨i1, a1, s1, q1⟩ := hg _ _ _ _ _ _ _ _ hr hi hA
  exact ⟨i1, a1, s1, h _ _ q1⟩

theorem SG.wk {α : Type} {A A' : Av} {g : GenM α} {Q : α → Av → Prop} (hg : SG S ctx A g Q) (h : A ⊆ A') : SG S ctx A' g Q :=
  fun rt M D fs ms b fs' ms' hr hi hA => hg rt M D fs ms b fs' ms' hr hi fun _ h1 => hA (h h1)

/-- A generator that changes nothing. -/
theorem SG.det {α : Type} {A : Av} {g : GenM α} {a : α} {Q : α → Av → Prop} (hg : ∀ fs ms, g ctx fs ms = .ok ((a, fs), ms))
    (h : ∀ A', A ⊆ A' → Q a A') : SG S ctx A g Q := by
  intro rt M D fs ms b fs' ms' hr hi hA
  rw [hg] at hr; cases hr
  exact ⟨hi, ⟨rfl, rfl, rfl, Nat.le_refl _⟩, fun _ h => h, h _ hA⟩

theorem SG.of_run_eq {α : Type} {A : Av} {g g' : GenM α} {Q : α → Av → Prop} (he : g ctx = g' ctx) (h : SG S ctx A g' Q) :
    SG S ctx A g Q := by
  unfold SG; rw [he]; exact h

theorem SG.modifyMod {A : Av} (f : ModState → ModState) : SG S ctx A (modifyThe ModState f : GenM Unit) fun _ _ => True := by
  intro rt M D fs ms b fs' ms' hr hi hA
  cases hr
  exact ⟨hi, ⟨rfl, rfl, rfl, Nat.le_refl _⟩, fun _ h => h, trivial⟩

/-- An operation with a new result. -/
theorem SG.op {A : Av} {p : String} (hp : PfxOK p) {o : String → MOp} {t : MTy} (hd : ∀ r, opDef (o r) = some (r, t))
    (ho : ∀ r, OpG S A (o r)) :
    SG S ctx A (PureVeir.Compiler.fresh p >>= fun r => PureVeir.Compiler.emit (o r) >>= fun _ => Pure.pure r)
      fun r A' => isDecCall (o r) = false → (r, t) ∈ A' := by
  intro rt M D fs ms b fs' ms' hr hi hA
  cases hr
  obtain ⟨h1, h2⟩ := hi.emit (o := o (p ++ toString fs.next)) (Nat.le_succ _) ((ho _).mono hA) fun q hq => by
    rw [hd] at hq; cases hq; exact GN.fresh hp _
  refine ⟨h1, ⟨rfl, rfl, rfl, Nat.le_succ _⟩, ?_, fun h3 => ?_⟩
  · exact fun x hx => h2 ▸ List.mem_append_right _ hx
  · refine h2 ▸ List.mem_append_left _ ?_
    unfold opNew
    rw [hd]
    split
    · rename_i h4; exact absurd (h3.symm.trans h4) (by simp)
    · exact List.mem_singleton.2 rfl

/-- An operation without a result. -/
theorem SG.store {A : Av} {o : MOp} (hd : opDef o = none) (ho : OpG S A o) :
    SG S ctx A (PureVeir.Compiler.emit o) fun _ _ => True := by
  intro rt M D fs ms b fs' ms' hr hi hA
  cases hr
  obtain ⟨h1, h2⟩ := hi.emit (o := o) (Nat.le_refl _) (ho.mono hA) fun q hq => by rw [hd] at hq; cases hq
  exact ⟨h1, ⟨rfl, rfl, rfl, Nat.le_refl _⟩, fun x hx => h2 ▸ List.mem_append_right _ hx, trivial⟩

/-- Every element of a list. -/
theorem SG.mapM {α β : Type} {f : α → GenM β} {A : Av} {Q : α → β → Av → Prop} (hm : ∀ a b A' A'', A' ⊆ A'' → Q a b A' → Q a b A'') :
    ∀ l : List α, (∀ a ∈ l, ∀ A', A ⊆ A' → SG S ctx A' (f a) (Q a)) →
      SG S ctx A (l.mapM f) fun bs A' => All2 (fun a b => Q a b A') l bs
  | [], _ => by rw [List.mapM_nil]; exact SG.pure fun _ _ => .nil
  | a :: l, h => by
    rw [List.mapM_cons]
    refine SG.bind (h a (by simp) A fun _ h => h) fun b A1 h1 q1 => ?_
    refine SG.bind (SG.mapM hm l fun c hc A' hA' => h c (by simp [hc]) A' fun _ hx => hA' (h1 hx)) fun bs A2 h2 q2 => ?_
    exact SG.pure fun A3 h3 => .cons (hm _ _ _ _ (fun _ h => h3 (h2 h)) q1) (q2.imp fun _ _ h => hm _ _ _ _ h3 h)

theorem SG.forL{α : Type} {A : Av} {f : α → PUnit → GenM (ForInStep PUnit)} : ∀ l : List α,
    (∀ a ∈ l, ∀ A', A ⊆ A' → SG S ctx A' (f a PUnit.unit) fun _ _ => True) → SG S ctx A (forIn l PUnit.unit f) fun _ _ => True
  | [], _ => by rw [List.forIn_nil]; exact SG.pure fun _ _ => trivial
  | a :: l, h => by
    rw [List.forIn_cons]
    refine SG.bind (h a (by simp) A fun _ h => h) fun r A1 h1 _ => ?_
    cases r with
    | done b => exact SG.pure fun _ _ => trivial
    | yield b => exact SG.forL l fun c hc A' hA' => h c (by simp [hc]) A' fun _ hx => hA' (h1 hx)

theorem SG.forRange {n : Nat} {A : Av} {f : (k : Nat) → k ∈ [0:n] → PUnit → GenM (ForInStep PUnit)}
    (hf : ∀ k (hk : k ∈ [0:n]), ∀ A', A ⊆ A' → SG S ctx A' (f k hk PUnit.unit) fun _ _ => True) :
    SG S ctx A (forIn' [0:n] PUnit.unit f) fun _ _ => True := by
  rw [Std.Legacy.Range.forIn'_eq_forIn'_range']
  suffices h : ∀ (len s : Nat) (A : Av) (g : (k : Nat) → k ∈ List.range' s len → PUnit → GenM (ForInStep PUnit)),
      (∀ k (hk : k ∈ List.range' s len), ∀ A', A ⊆ A' → SG S ctx A' (g k hk PUnit.unit) fun _ _ => True) →
      SG S ctx A (forIn' (List.range' s len) PUnit.unit g) fun _ _ => True from
    h _ _ _ _ fun k hk => hf k _
  intro len
  induction len with
  | zero => intro s A g _; simp only [List.range'_zero, List.forIn'_nil]; exact SG.pure fun _ _ => trivial
  | succ len ih =>
    intro s A g hg
    simp only [List.range'_succ, List.forIn'_cons]
    refine SG.bind (hg s (by simp) A fun _ h => h) fun r A1 h1 _ => ?_
    cases r with
    | done b => exact SG.pure fun _ _ => trivial
    | yield b =>
      cases b
      exact ih (s + 1) _ _ fun k hk A' hA' =>
        hg k (by simp only [List.mem_range'_1] at hk ⊢; omega) A' fun _ hx => hA' (h1 hx)

end PureVeir.Proof.RcMain.Gate
