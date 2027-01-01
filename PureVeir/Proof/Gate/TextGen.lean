module

public import PureVeir.Proof.Gate.TextInv
import all PureVeir.Compiler.RC
import all PureVeir.Compiler.RCReuse
import all Lean.Compiler.LCNF.Basic

/-!
# The generator keeps the invariant

Rules for code that ends its block (`CG`) and for code that starts with a label (`CD`), and `genCode_text`: the generator
keeps the invariant `InvC` on code that passes the ownership check (`OSyn`).
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Gate

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof
open PureVeir.Proof.RcLink (opDef)
open PureVeir.Proof.Loop (isAlloca)
open PureVeir.Proof.RcMain.Live.Reu (Sp OSyn JCtx)
open PureVeir.Proof.RcMain.Live.Bor (initK pfT)

variable {S : String → Option (List MTy × MTy)} {rt : MTy} {ctx : FnCtx} {α β : Type}

/-! ## Rules for blocks -/

theorem key_not_new {M : LT} {fs : FnState} (h : InvC S rt M fs) {e : String × List MTy × Av} (he : e ∈ M) {n' : Nat}
    {s : String} (hs : NewName fs.next n' s) : e.1 ≠ s := by
  rcases h.keyN e he with h1 | h1
  · rw [h1]; obtain ⟨p, k, -, -, -, h2⟩ := hs; exact fun h3 => entry_ne (h3.trans h2)
  · exact h1.1.ne hs (Nat.le_refl _)

/-- What the code did: `W` are labels made before it that it gives a block. -/
def NewB (W : List String) (n n' : Nat) (new : List MBlock) : Prop := ∀ c ∈ new, c.label ∈ W ∨ NewName n n' c.label

/-- Some block of `all` jumps to `l`. -/
def Hit (all : List MBlock) (l : String) : Prop := ∃ q ∈ all, l ∈ termTargets q.term

/-- **Code that ends its block.** `L` are the labels that it may jump to, `W` the labels made before it that it defines, `U`
    labels that it jumps to. Every other label that it defines has a jump. -/
def CG (S : String → Option (List MTy × MTy)) (rt : MTy) (ctx : FnCtx) (W : List String) (U : String → Prop) (L : LT) (A : Av)
    (g : GenM α) : Prop :=
  ∀ M D fs ms a fs' ms', g ctx fs ms = .ok ((a, fs'), ms') → InvL S rt M D fs → A ⊆ avS D fs →
    (∀ e ∈ L, e ∈ M ∧ e.1 ∉ finS fs ∧ e.1 ≠ fs.cur ∧ e.2.2 ⊆ A) →
    ∃ M', InvC S rt M' fs' ∧ M ⊆ M' ∧ Dead fs' ∧ fs.next ≤ fs'.next ∧ ∃ b new, fs'.blocks.toList = fs.blocks.toList ++ b :: new ∧
      b.label = fs.cur ∧ b.args = fs.curArgs ∧ NewB W fs.next fs'.next new ∧
      (∀ c ∈ new, c.label ∈ W ∨ Hit (b :: new) c.label) ∧ ∀ l, U l → Hit (b :: new) l

/-- **Code that starts with a label.** -/
def CD (S : String → Option (List MTy × MTy)) (rt : MTy) (ctx : FnCtx) (W : List String) (U : String → Prop) (L : LT)
    (g : GenM α) : Prop :=
  ∀ M fs ms a fs' ms', g ctx fs ms = .ok ((a, fs'), ms') → InvC S rt M fs → Dead fs →
    (∀ e ∈ L, e ∈ M ∧ e.1 ∉ finS fs) →
    ∃ M', InvC S rt M' fs' ∧ M ⊆ M' ∧ Dead fs' ∧ fs.next ≤ fs'.next ∧ ∃ new, fs'.blocks.toList = fs.blocks.toList ++ new ∧
      NewB W fs.next fs'.next new ∧ (∀ c ∈ new, c.label ∈ W ∨ Hit new c.label) ∧ ∀ l, U l → Hit new l

variable {W W₁ W₂ : List String} {U U₁ U₂ : String → Prop} {L L' : LT} {A : Av}

theorem Hit.mono {a b : List MBlock} (h : a ⊆ b) {l : String} : Hit a l → Hit b l := fun ⟨q, h1, h2⟩ => ⟨q, h h1, h2⟩

theorem NewB.imp {n₁ n₂ n₁' n₂' : Nat} {new : List MBlock} (h : NewB W n₁ n₂ new) (h1 : n₁' ≤ n₁) (h2 : n₂ ≤ n₂')
    (hW : W ⊆ W₁) : NewB W₁ n₁' n₂' new := fun c hc => (h c hc).imp (fun h => hW h) fun h => h.mono h1 h2

theorem NewB.append {n n' : Nat} {a b : List MBlock} (ha : NewB W n n' a) (hb : NewB W n n' b) : NewB W n n' (a ++ b) :=
  fun c hc => (List.mem_append.1 hc).elim (ha c) (hb c)

theorem CG.imp {g : GenM α} (h : CG S rt ctx W U L A g) (hW : W ⊆ W₁) (hU : ∀ l, U₁ l → U l) : CG S rt ctx W₁ U₁ L A g := by
  intro M D fs ms a fs' ms' hr hi hA hL
  obtain ⟨M', i, m, d, n, b, new, e, h1, h2, h3, h4, h5⟩ := h M D fs ms a fs' ms' hr hi hA hL
  exact ⟨M', i, m, d, n, b, new, e, h1, h2, h3.imp (Nat.le_refl _) (Nat.le_refl _) hW,
    fun c hc => (h4 c hc).imp (fun h => hW h) id, fun l hl => h5 l (hU l hl)⟩

theorem CD.imp {g : GenM α} (h : CD S rt ctx W U L g) (hU : ∀ l, U₁ l → U l) : CD S rt ctx W U₁ L g := by
  intro M fs ms a fs' ms' hr hi hd hL
  obtain ⟨M', i, m, d, n, new, e, h3, h4, h5⟩ := h M fs ms a fs' ms' hr hi hd hL
  exact ⟨M', i, m, d, n, new, e, h3, h4, fun l hl => h5 l (hU l hl)⟩

theorem CG.withL {g : GenM α} (h : (∀ e ∈ L, e.2.2 ⊆ A) → CG S rt ctx W U L A g) : CG S rt ctx W U L A g :=
  fun M D fs ms a fs' ms' hr hi hA hL => h (fun e he => (hL e he).2.2.2) M D fs ms a fs' ms' hr hi hA hL

theorem CG.of_run_eq {g g' : GenM α} (he : g ctx = g' ctx) (h : CG S rt ctx W U L A g') : CG S rt ctx W U L A g := by
  unfold CG; rw [he]; exact h

theorem CG.bind {g : GenM α} {k : α → GenM β} {Q : α → Av → Prop} (hg : SG S ctx A g Q)
    (hk : ∀ a A', A ⊆ A' → Q a A' → CG S rt ctx W U L A' (k a)) : CG S rt ctx W U L A (g >>= k) := by
  intro M D fs ms b fs' ms' hr hi hA hL
  obtain ⟨a, fs1, ms1, h1, h2⟩ := GenM.bind_ok hr
  obtain ⟨i1, ⟨a1, a2, a3, a4⟩, s1, q1⟩ := hg _ _ _ _ _ _ _ _ h1 hi hA
  obtain ⟨M', i, m, d, n, c, new, e, h3, h4, h5⟩ := hk a _ (fun _ h => s1 (hA h)) q1 _ _ _ _ _ _ _ h2 i1 (fun _ h => h)
    fun e he => by
      obtain ⟨l1, l2, l3, l4⟩ := hL e he
      exact ⟨l1, by unfold finS; rw [a1]; exact l2, by rw [a2]; exact l3, fun _ h => s1 (hA (l4 h))⟩
  exact ⟨M', i, m, d, Nat.le_trans a4 n, c, new, by rw [e, a1], h3.trans a2, h4.trans a3,
    h5.1.imp a4 (Nat.le_refl _) fun _ h => h, h5.2⟩

theorem CD.pure {a : α} : CD S rt ctx W (fun _ => False) L (Pure.pure a : GenM α) := by
  intro M fs ms b fs' ms' hr hi hd _
  rw [pure_run] at hr; cases hr
  exact ⟨M, hi, fun _ h => h, hd, Nat.le_refl _, [], by simp, fun _ h => (by cases h), fun _ h => (by cases h),
    fun _ h => h.elim⟩

theorem pend_after {M : LT} {fs : FnState} (hi : InvC S rt M fs) {e : String × List MTy × Av} (he : e ∈ M) (h1 : e.1 ∉ finS fs)
    {fs' : FnState} {new : List MBlock} (hb : fs'.blocks.toList = fs.blocks.toList ++ new) {n' : Nat}
    (hn : NewB W fs.next n' new) (hW : e.1 ∉ W) : e.1 ∉ finS fs' := by
  unfold finS at *
  rw [hb, List.map_append, List.mem_append, not_or]
  refine ⟨h1, fun h2 => ?_⟩
  obtain ⟨c, h3, h4⟩ := List.mem_map.1 h2
  rcases hn c h3 with h5 | h5
  · exact hW (h4 ▸ h5)
  · exact key_not_new hi he h5 h4.symm

theorem CG.thenD {g : GenM α} {k : α → GenM β} (hg : CG S rt ctx W₁ U₁ L A g) (hk : ∀ a, CD S rt ctx W₂ U₂ L' (k a))
    (hL' : ∀ e ∈ L', e ∈ L ∧ e.1 ∉ W₁) : CG S rt ctx (W₁ ++ W₂) (fun l => U₁ l ∨ U₂ l) L A (g >>= k) := by
  intro M D fs ms b fs' ms' hr hi hA hL
  obtain ⟨a, fs1, ms1, h1, h2⟩ := GenM.bind_ok hr
  obtain ⟨M1, i1, m1, d1, n1, c, new1, e1, h3, h4, h5, p1, u1⟩ := hg _ _ _ _ _ _ _ h1 hi hA hL
  obtain ⟨M2, i2, m2, d2, n2, new2, e2, h6, p2, u2⟩ := hk a _ _ _ _ _ _ h2 i1 d1 fun e he => by
    obtain ⟨l1, l2⟩ := hL' e he
    obtain ⟨l3, l4, l5, -⟩ := hL e l1
    refine ⟨m1 l3, ?_⟩
    refine pend_after (W := fs.cur :: W₁) hi.toInvC l3 l4 (e1.trans rfl) (n' := fs1.next) ?_
      (by simp only [List.mem_cons, not_or]; exact ⟨l5, l2⟩)
    intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact .inl (by simp [h3])
    · exact (h5 q hq).imp (fun h => List.mem_cons_of_mem _ h) id
  have s1 : c :: new1 ⊆ c :: (new1 ++ new2) := fun x hx => by
    simp only [List.mem_cons, List.mem_append] at hx ⊢; exact hx.imp id .inl
  have s2 : new2 ⊆ c :: (new1 ++ new2) := fun x hx => List.mem_cons_of_mem _ (List.mem_append_right _ hx)
  refine ⟨M2, i2, fun _ h => m2 (m1 h), d2, Nat.le_trans n1 n2, c, new1 ++ new2, by rw [e2, e1]; simp, h3, h4, ?_,
    fun q hq => ?_, fun l hl => hl.elim (fun h => (u1 l h).mono s1) fun h => (u2 l h).mono s2⟩
  · exact (h5.imp (Nat.le_refl _) n2 (List.subset_append_left _ _)).append
      (h6.imp n1 (Nat.le_refl _) (List.subset_append_right _ _))
  · rcases List.mem_append.1 hq with hq | hq
    · exact (p1 q hq).imp (fun h => List.mem_append_left _ h) fun h => h.mono s1
    · exact (p2 q hq).imp (fun h => List.mem_append_right _ h) fun h => h.mono s2

theorem CD.thenD {g : GenM α} {k : α → GenM β} (hg : CD S rt ctx W₁ U₁ L g) (hk : ∀ a, CD S rt ctx W₂ U₂ L' (k a))
    (hL' : ∀ e ∈ L', e ∈ L ∧ e.1 ∉ W₁) : CD S rt ctx (W₁ ++ W₂) (fun l => U₁ l ∨ U₂ l) L (g >>= k) := by
  intro M fs ms b fs' ms' hr hi hd hL
  obtain ⟨a, fs1, ms1, h1, h2⟩ := GenM.bind_ok hr
  obtain ⟨M1, i1, m1, d1, n1, new1, e1, h5, p1, u1⟩ := hg _ _ _ _ _ _ h1 hi hd hL
  obtain ⟨M2, i2, m2, d2, n2, new2, e2, h6, p2, u2⟩ := hk a _ _ _ _ _ _ h2 i1 d1 fun e he => by
    obtain ⟨l1, l2⟩ := hL' e he
    obtain ⟨l3, l4⟩ := hL e l1
    exact ⟨m1 l3, pend_after hi l3 l4 e1 h5 l2⟩
  have s1 : new1 ⊆ new1 ++ new2 := List.subset_append_left _ _
  have s2 : new2 ⊆ new1 ++ new2 := List.subset_append_right _ _
  refine ⟨M2, i2, fun _ h => m2 (m1 h), d2, Nat.le_trans n1 n2, new1 ++ new2, by rw [e2, e1]; simp, ?_,
    fun q hq => ?_, fun l hl => hl.elim (fun h => (u1 l h).mono s1) fun h => (u2 l h).mono s2⟩
  · exact (h5.imp (Nat.le_refl _) n2 (List.subset_append_left _ _)).append
      (h6.imp n1 (Nat.le_refl _) (List.subset_append_right _ _))
  · rcases List.mem_append.1 hq with hq | hq
    · exact (p1 q hq).imp (fun h => List.mem_append_left _ h) fun h => h.mono s1
    · exact (p2 q hq).imp (fun h => List.mem_append_right _ h) fun h => h.mono s2

/-- A jump by the labels that the code may jump to. -/
def JmpL (L : LT) (A : Av) (l : String) (args : List MArg) : Prop := ∃ ts D, (l, ts, D) ∈ L ∧ ArgsG A args ts

theorem CG.term {t : MTerm} (h : TermG (JmpL L A) A rt t) (hU : ∀ l, U l → l ∈ termTargets t) :
    CG S rt ctx W U L A (PureVeir.Compiler.terminate t) := by
  intro M D fs ms b fs' ms' hr hi hA hL
  rw [terminate_run] at hr; cases hr
  have key : ∀ {t : MTerm}, TermG (JmpL L A) A rt t → ∀ l ∈ termTargets t, ∃ args, JmpL L A l args := by
    intro t h l hl
    cases t with
    | ret v => cases hl
    | br m args => simp only [termTargets, List.mem_singleton] at hl; subst hl; exact ⟨_, h⟩
    | condBr c t ta e ea =>
      simp only [termTargets, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · exact ⟨_, h.2.1⟩
      · exact ⟨_, h.2.2⟩
    | switch v ty d cs =>
      simp only [termTargets, List.mem_cons, List.mem_map] at hl
      rcases hl with rfl | ⟨c, hc, rfl⟩
      · exact ⟨_, h.2.1⟩
      · exact ⟨_, h.2.2 c hc⟩
    | unreachable => cases hl
  refine ⟨M, hi.term (h.imp hA ?_) ?_, fun _ h => h, ⟨rfl, rfl⟩, Nat.le_refl _,
    { label := fs.cur, args := fs.curArgs, ops := fs.ops, term := t }, [], by simp, rfl, rfl, fun _ h => (by cases h),
    fun _ h => (by cases h), fun l hl => ⟨_, List.mem_cons_self, hU l hl⟩⟩
  · rintro l - args ⟨ts, D', h1, h2⟩
    obtain ⟨l1, -, -, l4⟩ := hL _ h1
    exact ⟨ts, D', l1, h2.mono hA, fun _ h => hA (l4 h)⟩
  · intro l hl
    obtain ⟨args, ts, D', h1, -⟩ := key h l hl
    obtain ⟨-, l2, l3, -⟩ := hL _ h1
    exact ⟨l2, l3⟩

/-- A generator that only counts, with a condition on its result. -/
def CountG (ctx : FnCtx) (g : GenM α) (P : Nat → α → Nat → Prop) : Prop :=
  ∀ fs ms a fs' ms', g ctx fs ms = .ok ((a, fs'), ms') → fs.next ≤ fs'.next ∧ fs' = { fs with next := fs'.next } ∧ P fs.next a fs'.next

theorem CountG.fresh {p : String} (hp : PfxOK p) : CountG ctx (PureVeir.Compiler.fresh p) fun n s n' => GN n n' s := by
  intro fs ms a fs' ms' h
  rw [fresh_run] at h; cases h
  exact ⟨Nat.le_succ _, rfl, GN.fresh hp _⟩

theorem CountG.freshL {γ : Type} {p : String} (hp : PfxOK p) (l : List γ) :
    CountG ctx (l.mapM fun _ => PureVeir.Compiler.fresh p) fun n s n' => s.length = l.length ∧ s.Nodup ∧ ∀ x ∈ s, GN n n' x := by
  intro fs ms a fs' ms' h
  rw [mapM_fresh_run] at h; cases h
  refine ⟨Nat.le_add_right _ _, rfl, by simp, ?_, fun x hx => ?_⟩
  · exact List.pairwise_map.2 (List.Pairwise.imp (fun h e => h (fresh_ne hp.1 hp.1 e)) List.nodup_range')
  · obtain ⟨k, h1, rfl⟩ := List.mem_map.1 hx
    rw [List.mem_range'_1] at h1
    exact (GN.fresh hp k).mono h1.1 (by dsimp only; omega)

/-- New labels, each with the names `A` at its start. -/
theorem CG.labs {g : GenM α} {k : α → GenM β} {P : Nat → α → Nat → Prop} (hg : CountG ctx g P) {N : α → LT}
    (hN : ∀ n a n', P n a n' → ((N a).map (·.1)).Nodup ∧ (∀ e ∈ N a, GN n n' e.1 ∧ e.2.2 ⊆ A))
    (hk : ∀ n a n', P n a n' → (∀ e ∈ N a, ∀ e' ∈ L, e.1 ≠ e'.1) →
      CG S rt ctx ((N a).map (·.1) ++ W) (fun l => l ∈ (N a).map (·.1) ∨ U l) (N a ++ L) A (k a)) :
    CG S rt ctx W U L A (g >>= k) := by
  intro M D fs ms b fs' ms' hr hi hA hL
  obtain ⟨a, fs1, ms1, h1, h2⟩ := GenM.bind_ok hr
  obtain ⟨n1, e1, p1⟩ := hg _ _ _ _ _ h1
  obtain ⟨q1, q2⟩ := hN _ _ _ p1
  have hi1 : InvL S rt (N a ++ M) D fs1 := by
    rw [e1]
    exact { hi.toInvC.labels n1 q1 (fun e he => (q2 e he).1) (fun e he _ h => hi.avS_defs (hA ((q2 e he).2 h))) with
      cur := List.mem_append_right _ hi.cur, curF := hi.curF, ops := hi.ops }
  have eb : fs1.blocks = fs.blocks := by rw [e1]
  have ec : fs1.cur = fs.cur := by rw [e1]
  have ea : fs1.curArgs = fs.curArgs := by rw [e1]
  have ef : finS fs1 = finS fs := by unfold finS; rw [eb]
  have eA : avS D fs1 = avS D fs := by rw [e1]; rfl
  obtain ⟨M', i, m, d, n, c, new, e, h3, h4, h5, p5, u5⟩ := hk _ _ _ p1 (fun e he e' he' =>(key_not_new hi.toInvC (hL e' he').1
    (q2 e he).1.1).symm) _ _ _ _ _ _ _ h2 hi1 (by rw [eA]; exact hA) fun e he => by
      rw [ef, ec]
      rcases List.mem_append.1 he with h | h
      · refine ⟨List.mem_append_left _ h, fun h6 => ?_, fun h6 => ?_, (q2 e h).2⟩
        · obtain ⟨c, h7, h8⟩ := List.mem_map.1 h6
          obtain ⟨pre, post, h9⟩ := List.append_of_mem h7
          obtain ⟨D', h10, -⟩ := hi.blks pre c post h9
          exact key_not_new hi.toInvC h10 (q2 e h).1.1 h8
        · exact key_not_new hi.toInvC hi.cur (q2 e h).1.1 h6.symm
      · obtain ⟨l1, l2⟩ := hL e h
        exact ⟨List.mem_append_right _ l1, l2⟩
  refine ⟨M', i, fun _ h => m (List.mem_append_right _ h), d, Nat.le_trans n1 n, c, new, by rw [e, eb], h3.trans ec, h4.trans ea, ?_,
    fun q hq => ?_, fun l hl => u5 l (.inr hl)⟩
  · intro c hc
    rcases h5 c hc with h6 | h6
    · rcases List.mem_append.1 h6 with h7 | h7
      · obtain ⟨e, h8, h9⟩ := List.mem_map.1 h7
        exact .inr (h9 ▸ (q2 e h8).1.1.mono (Nat.le_refl _) n)
      · exact .inl h7
    · exact .inr (h6.mono n1 (Nat.le_refl _))
  · rcases p5 q hq with h6 | h6
    · exact (List.mem_append.1 h6).symm.imp id fun h => u5 _ (.inl h)
    · exact .inr h6

/-- One new label. -/
theorem CG.lab {p : String} (hp : PfxOK p) (ts : List MTy) {k : String → GenM β}
    (hk : ∀ l, (∀ e ∈ L, l ≠ e.1) → CG S rt ctx (l :: W) (fun x => x = l ∨ U x) ((l, ts, A) :: L) A (k l)) :
    CG S rt ctx W U L A (PureVeir.Compiler.fresh p >>= k) := by
  refine CG.labs (CountG.fresh hp) (N := fun l => [(l, ts, A)]) (fun n a n' h => ⟨by simp, fun e he => ?_⟩) fun n a n' h h1 => ?_
  · rw [List.mem_singleton] at he; subst he; exact ⟨h, fun _ h => h⟩
  · exact (hk a fun e he => h1 _ (List.mem_singleton.2 rfl) e he).imp (fun _ h => h) fun x hx => hx.imp (by simp) id

/-- The start of a block. -/
theorem CD.startG {g : GenM α} {P : Nat → α → Nat → Prop} (hg : CountG ctx g P) {l : String} {ts : List MTy} {D : Av}
    (hl : (l, ts, D) ∈ L) {args : α → List MArg} (hN : ∀ n a n', P n a n' → (args a).map (·.2) = ts ∧
      ((args a).map (·.1)).Nodup ∧ ∀ x ∈ args a, GN n n' x.1) {k : α → GenM β}
    (hk : ∀ n a n', P n a n' → CG S rt ctx W U L' (args a ++ D) (k a)) (hL' : ∀ e ∈ L', e ∈ L ∧ e.1 ≠ l ∧ e.2.2 ⊆ D) :
    CD S rt ctx (l :: W) U L (g >>= fun a => PureVeir.Compiler.startBlock l (args a) >>= fun _ => k a) := by
  intro M fs ms b fs' ms' hr hi hd hL
  obtain ⟨a, fs1, ms1, h1, h2⟩ := GenM.bind_ok hr
  obtain ⟨u, fs2, ms2, h3, h2⟩ := GenM.bind_ok h2
  rw [startBlock_run] at h3; cases h3
  obtain ⟨n1, e1, p1⟩ := hg _ _ _ _ _ h1
  obtain ⟨q1, q2, q3⟩ := hN _ _ _ p1
  have hi1 := hi.start hd rfl n1 (l := l) (args := args a) (D := D) (by rw [q1]; exact (hL _ hl).1) (hL _ hl).2 q2 q3
  have e2 : { fs1 with cur := l, curArgs := args a, ops := #[] } =
    { fs with next := fs1.next, cur := l, curArgs := args a, ops := #[] } := by rw [e1]
  rw [e2] at h2
  obtain ⟨M', i, m, d, n, c, new, e, h3, h4, h5, p5, u5⟩ := hk _ _ _ p1 _ _ _ _ _ _ _ h2 hi1 (fun _ h => h) fun e he => by
    obtain ⟨l1, l2, l3⟩ := hL' e he
    exact ⟨(hL e l1).1, (hL e l1).2, l2, fun _ h => List.mem_append_right _ (l3 h)⟩
  refine ⟨M', i, m, d, Nat.le_trans n1 n, c :: new, e, fun q hq => ?_, fun q hq => ?_, u5⟩
  · rcases List.mem_cons.1 hq with rfl | hq
    · exact .inl (by rw [h3]; simp)
    · exact (h5 q hq).imp (fun h => List.mem_cons_of_mem _ h) fun h => h.mono n1 (Nat.le_refl _)
  · rcases List.mem_cons.1 hq with rfl | hq
    · exact .inl (by rw [h3]; simp)
    · exact (p5 q hq).imp (fun h => List.mem_cons_of_mem _ h) id

theorem CD.start {l : String} {D : Av} (hl : (l, [], D) ∈ L) {k : GenM β} (hk : CG S rt ctx W U L' D k)
    (hL' : ∀ e ∈ L', e ∈ L ∧ e.1 ≠ l ∧ e.2.2 ⊆ D) :
    CD S rt ctx (l :: W) U L (PureVeir.Compiler.startBlock l [] >>= fun _ => k) := by
  have := CD.startG (S := S) (rt := rt) (ctx := ctx) (W := W) (L := L) (g := (Pure.pure () : GenM Unit)) (P := fun _ _ _ => True)
    (fun fs ms a fs' ms' h => by rw [pure_run] at h; cases h; exact ⟨Nat.le_refl _, rfl, trivial⟩) hl (args := fun _ => [])
    (fun _ _ _ _ => ⟨rfl, by simp, fun _ h => by cases h⟩) (k := fun _ => k) (fun _ _ _ _ => hk) hL'
  rwa [pure_bind] at this

theorem CD.start1 {p : String} (hp : PfxOK p) {l : String} {t : MTy} {D : Av} (hl : (l, [t], D) ∈ L) {k : String → GenM β}
    (hk : ∀ s, CG S rt ctx W U L' ((s, t) :: D) (k s)) (hL' : ∀ e ∈ L', e ∈ L ∧ e.1 ≠ l ∧ e.2.2 ⊆ D) :
    CD S rt ctx (l :: W) U L (PureVeir.Compiler.fresh p >>= fun s => PureVeir.Compiler.startBlock l [(s, t)] >>= fun _ => k s) :=
  CD.startG (CountG.fresh hp) hl (args := fun s => [(s, t)]) (fun _ _ _ h => ⟨rfl, by simp, fun x hx => by
    rw [List.mem_singleton] at hx; subst hx; exact h⟩) (fun _ s _ _ => hk s) hL'

/-! ## Straight code -/

theorem pfx_v : PfxOK "v" := ⟨by simp [DigitFree], fun k => by simp [okN, toList_name]⟩
theorem pfx_c : PfxOK "c" := ⟨by simp [DigitFree], fun k => by simp [okN, toList_name]⟩
theorem pfx_a : PfxOK "a" := ⟨by simp [DigitFree], fun k => by simp [okN, toList_name]⟩
theorem pfx_o : PfxOK "o" := ⟨by simp [DigitFree], fun k => by simp [okN, toList_name]⟩
theorem pfx_f : PfxOK "f" := ⟨by simp [DigitFree], fun k => by simp [okN, toList_name]⟩
theorem pfx_x : PfxOK "x" := ⟨by simp [DigitFree], fun k => by simp [okN, toList_name]⟩
theorem pfx_p : PfxOK "p" := ⟨by simp [DigitFree], fun k => by simp [okN, toList_name]⟩
theorem pfx_t : PfxOK "t" := ⟨by simp [DigitFree], fun k => by simp [okN, toList_name]⟩
theorem pfx_jp : PfxOK "jp" := ⟨by simp [DigitFree], fun k => by simp [okN, toList_name]⟩
theorem pfx_sc : PfxOK "sc" := ⟨by simp [DigitFree], fun k => by simp [okN, toList_name]⟩
theorem pfx_ob : PfxOK "ob" := ⟨by simp [DigitFree], fun k => by simp [okN, toList_name]⟩
theorem pfx_tag : PfxOK "tag" := ⟨by simp [DigitFree], fun k => by simp [okN, toList_name]⟩
theorem pfx_alt : PfxOK "alt" := ⟨by simp [DigitFree], fun k => by simp [okN, toList_name]⟩
theorem pfx_dflt : PfxOK "dflt" := ⟨by simp [DigitFree], fun k => by simp [okN, toList_name]⟩

theorem nm_of {A : Av} {s : String} {t : MTy} (h : (s, t) ∈ A) : s ∈ A.map (·.1) := List.mem_map_of_mem (f := (·.1)) h

theorem op_bind {p : String} {o : String → MOp} {k : String → GenM β} :
    (PureVeir.Compiler.fresh p >>= fun r => PureVeir.Compiler.emit (o r) >>= fun _ => k r) =
      ((PureVeir.Compiler.fresh p >>= fun r => PureVeir.Compiler.emit (o r) >>= fun _ => Pure.pure r) >>= k) := by
  simp only [bind_assoc, pure_bind]

/-- An operation with a new result, and the code after it. -/
theorem SG.opk {p : String} (hp : PfxOK p) {o : String → MOp} {t : MTy} (hd : ∀ r, opDef (o r) = some (r, t))
    (ho : ∀ r, OpG S A (o r)) (hn : ∀ r, isDecCall (o r) = false) {k : String → GenM β} {Q : β → Av → Prop}
    (hk : ∀ r A', A ⊆ A' → (r, t) ∈ A' → SG S ctx A' (k r) Q) :
    SG S ctx A (PureVeir.Compiler.fresh p >>= fun r => PureVeir.Compiler.emit (o r) >>= fun _ => k r) Q := by
  rw [op_bind]; exact SG.bind (SG.op hp hd ho) fun r A' h1 h2 => hk r A' h1 (h2 (hn r))

theorem CG.opk {p : String} (hp : PfxOK p) {o : String → MOp} {t : MTy} (hd : ∀ r, opDef (o r) = some (r, t))
    (ho : ∀ r, OpG S A (o r)) (hn : ∀ r, isDecCall (o r) = false) {k : String → GenM β}
    (hk : ∀ r A', A ⊆ A' → (r, t) ∈ A' → CG S rt ctx W U L A' (k r)) :
    CG S rt ctx W U L A (PureVeir.Compiler.fresh p >>= fun r => PureVeir.Compiler.emit (o r) >>= fun _ => k r) := by
  rw [op_bind]; exact CG.bind (SG.op hp hd ho) fun r A' h1 h2 => hk r A' h1 (h2 (hn r))

theorem SG.constI (w : Nat) (v : Int) : SG S ctx A (constI w v) fun r A' => (r, .i w) ∈ A' := by
  unfold PureVeir.Compiler.constI
  exact SG.opk pfx_c (o := fun r => .const r (.i w) v) (fun _ => rfl) (fun _ => ⟨fun _ h => (by cases h), rfl, trivial⟩)
    (fun _ => rfl) fun r A' _ h => SG.pure fun _ h1 => h1 h

theorem SG.boxConst (k : Nat) : SG S ctx A (boxConst k) fun r A' => (r, .ptr) ∈ A' := by
  unfold PureVeir.Compiler.boxConst
  refine SG.bind (SG.constI _ _) fun c A1 _ h1 => ?_
  exact SG.opk pfx_v (o := fun r => .cast r "inttoptr" (.i 64) .ptr c) (fun _ => rfl)
    (fun _ => ⟨fun s h => by simp only [opReads, List.mem_singleton] at h; subst h; exact nm_of h1, rfl, trivial⟩)
    (fun _ => rfl) fun r A' _ h => SG.pure fun _ h1 => h1 h

theorem SG.at_ {p : String} (hp : p ∈ A.map (·.1)) (off : Nat) : SG S ctx A (at_ p off) fun r A' => r ∈ A'.map (·.1) := by
  unfold PureVeir.Compiler.at_
  split
  · exact SG.pure fun _ h => names_mono h hp
  · exact SG.opk pfx_a (o := fun r => .gep r p off) (fun _ => rfl)
      (fun _ => ⟨fun s h => by simp only [opReads, List.mem_singleton] at h; subst h; exact hp, rfl, trivial⟩)
      (fun _ => rfl) fun r A' _ h => SG.pure fun _ h1 => nm_of (h1 h)

theorem SG.loadAt (ty : MTy) {p : String} (hp : p ∈ A.map (·.1)) (off : Nat) :
    SG S ctx A (loadAt ty p off) fun r A' => (r, ty) ∈ A' := by
  unfold PureVeir.Compiler.loadAt
  refine SG.bind (SG.at_ hp _) fun q A1 _ h1 => ?_
  exact SG.opk pfx_v (o := fun r => .load r ty q) (fun _ => rfl)
    (fun _ => ⟨fun s h => by simp only [opReads, List.mem_singleton] at h; subst h; exact h1, rfl, trivial⟩)
    (fun _ => rfl) fun r A' _ h => SG.pure fun _ h1 => h1 h

theorem SG.storeAt {v p : String} (hv : v ∈ A.map (·.1)) (ty : MTy) (hp : p ∈ A.map (·.1)) (off : Nat) :
    SG S ctx A (storeAt v ty p off) fun _ _ => True := by
  unfold PureVeir.Compiler.storeAt
  refine SG.bind (SG.at_ hp _) fun q A1 h h1 => SG.store rfl ⟨fun s hs => ?_, rfl, trivial⟩
  simp only [opReads, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact names_mono h hv
  · exact h1

/-- **The signatures that the counted code uses.** -/
structure SOK (S : String → Option (List MTy × MTy)) (Pg : IProg) (Bs : List Name) : Prop where
  alloc : S "pg_alloc" = some ([.i 64], .ptr)
  app : S "pg_apply_1" = some ([.ptr, .ptr], .ptr)
  inc : S "pg_inc" = some ([.ptr], .ptr)
  dec : S "pg_dec" = some ([.ptr], .ptr)
  sig : ∀ f fd ps rt, SigT Pg f fd ps rt → mangle (nameStr f) ≠ "pg_dec" ∧ S (mangle (nameStr f)) = some (ps.map RTy.mty, rt.mty)
  prim : ∀ f ∈ Bs, ∀ ps rt, PrimSig Pg f ps rt → mangle (nameStr f) ≠ "pg_dec" ∧ S (mangle (nameStr f)) = some (ps.map RTy.mty, rt.mty)

theorem isDec_other {r f : String} {t : MTy} {args : List MArg} (h : f ≠ "pg_dec") : isDecCall (.call r t f args) = false := by
  unfold isDecCall
  split
  · rename_i heq; cases heq; exact absurd rfl h
  · rfl

theorem OpG.call {r f : String} {t : MTy} {args : List MArg} {ps : List MTy} (h : S f = some (ps, t)) (ha : ArgsG A args ps) :
    OpG S A (.call r t f args) := by
  refine ⟨fun s hs => ?_, rfl, ps, h, ha⟩
  simp only [opReads] at hs
  clear h
  induction ha with
  | nil => cases hs
  | cons h1 _ ih =>
    rcases List.mem_cons.1 hs with rfl | h2
    · exact nm_of h1
    · exact ih h2

theorem SG.allocObj (hS : S "pg_alloc" = some ([.i 64], .ptr)) (bytes tag other : Nat) :
    SG S ctx A (allocObj bytes tag other) fun r A' => (r, .ptr) ∈ A' := by
  unfold PureVeir.Compiler.allocObj
  refine SG.bind (SG.constI _ _) fun n A1 _ h1 => ?_
  refine SG.opk pfx_o (o := fun p => .call p .ptr "pg_alloc" [(n, .i 64)]) (fun _ => rfl) (fun _ => OpG.call hS (.cons h1 .nil))
    (fun _ => isDec_other (by decide)) fun p A2 _ h2 => ?_
  refine SG.bind (SG.constI _ _) fun h A3 s3 h3 => ?_
  refine SG.bind (SG.store rfl ⟨fun s hs => ?_, rfl, trivial⟩) fun _ A4 s4 _ => SG.pure fun _ s5 => s5 (s4 (s3 h2))
  simp only [opReads, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact nm_of h3
  · exact nm_of (s3 h2)

/-! ## Values -/

variable {Pg : IProg} {F : Name → List Bool} {Cs Bs : List Name} {sp : Name → Option Sp} {Γ : TEnv} {env : Compiler.Env}

/-- Every typed variable has a register of its type that is set. -/
def EnvA (Γ : TEnv) (env : Compiler.Env) (A : Av) : Prop :=
  ∀ x t, Γ.find x = some t → ∃ s, env.vars[x]? = some (s, t) ∧ (s, t.mty) ∈ A

theorem EnvA.mono {A' : Av} (h : EnvA Γ env A) (hA : A ⊆ A') : EnvA Γ env A' := fun x t hx => by
  obtain ⟨s, h1, h2⟩ := h x t hx; exact ⟨s, h1, hA h2⟩

theorem EnvA.insert (h : EnvA Γ env A) {y : FVarId} {s : String} {t : RTy} {env' : Compiler.Env}
    (he : env'.vars = env.vars.insert y (s, t)) (hs : (s, t.mty) ∈ A) : EnvA ((y, t) :: Γ) env' A := by
  intro x u hx
  rw [TEnv.find_cons] at hx
  rw [he, Std.HashMap.getElem?_insert]
  split at hx
  · rename_i hy; cases hx; rw [ite_eq_left hy]; exact ⟨s, rfl, hs⟩
  · rename_i hy; rw [ite_eq_right hy]; exact h x u hx

theorem EnvA.var (h : EnvA Γ env A) {x : FVarId} {t : RTy} (hx : Γ.find x = some t) :
    ∃ s, (s, t.mty) ∈ A ∧ env.var x = (Pure.pure (s, t) : GenM (String × RTy)) := by
  obtain ⟨s, h1, h2⟩ := h x t hx
  refine ⟨s, h2, ?_⟩
  unfold Compiler.Env.var
  rw [h1]

theorem SG.argA (h : EnvA Γ env A) {x : FVarId} {t : RTy} (hx : Γ.find x = some t) :
    SG S ctx A (PureVeir.Compiler.argAs env (.fvar x) t) fun r A' => (r, t.mty) ∈ A' := by
  obtain ⟨s, h1, h2⟩ := h.var hx
  unfold PureVeir.Compiler.argAs argOf
  rw [h2, pure_bind]
  dsimp only
  rw [coerce_self]
  exact SG.pure fun _ h3 => h3 h1

/-- The registers of the arguments with the types of the parameters. -/
theorem zip_args : ∀ {xs : List FVarId} {ps : List RTy} {vs : List MArg}, xs.length = ps.length →
    All2 (fun (p : Arg .impure × RTy) (v : MArg) => (v.1, p.2.mty) ∈ A) ((xs.map Arg.fvar).zip ps) vs →
    ArgsG A vs (ps.map RTy.mty)
  | [], [], _, _, h => by cases h; exact .nil
  | [], _ :: _, _, h, _ => by cases h
  | _ :: _, [], _, h, _ => by cases h
  | x :: xs, t :: ps, _, h, h2 => by
    simp only [List.map_cons, List.zip_cons_cons] at h2
    cases h2 with
    | cons h3 h4 => exact .cons h3 (zip_args (by simpa using h) h4)

theorem genLet_fapT (hS : SOK S Pg Bs) (hQ : ∀ f, ctx.prog.decl? f = Pg.decl? f) (hE : EnvA Γ env A) {f : Name}
    {args : Array (Arg .impure)} {d : Decl .impure} {xs : List FVarId} {ps : List RTy} {rt : RTy}
    (hs : SigT Pg f d ps rt ∨ (f ∈ Bs ∧ PrimSig Pg f ps rt))
    (ha : args.toList = xs.map Arg.fvar) (hx : xs.map Γ.find = ps.map some) :
    SG S ctx A (genLet env (.fap f args) rt) fun r A' => (r, rt.mty) ∈ A' := by
  have hs' : FSig Pg f d ps rt := hs.imp id And.right
  obtain ⟨hm, hsg⟩ : mangle (nameStr f) ≠ "pg_dec" ∧ S (mangle (nameStr f)) = some (ps.map RTy.mty, rt.mty) := by
    rcases hs with h | h
    · exact hS.sig f d ps rt h
    · exact hS.prim f h.1 ps rt h.2
  have hl : ps.length = args.size := by
    have h1 := congrArg List.length ha
    have h2 := congrArg List.length hx
    simp only [Array.length_toList, List.length_map] at h1 h2
    omega
  simp only [genLet]
  refine SG.bind (SG.det (Q := fun a _ => a = (ps, rt)) (sigOf_ok hQ hs') fun _ _ => rfl) fun a A0 s0 h0 => ?_
  subst h0
  simp only [hl, bne_self_eq_false, Bool.false_eq_true, ite_false, coerce_self]
  refine SG.bind (SG.mapM (Q := fun (p : Arg .impure × RTy) (v : MArg) A' => (v.1, p.2.mty) ∈ A') (fun _ _ _ _ h h1 => h h1)
    _ fun p hp A' hA' => ?_) fun vs A1 s1 h1 => ?_
  · obtain ⟨i, hi, hp⟩ := List.getElem_of_mem hp
    rw [List.getElem_zip] at hp
    simp only [List.length_zip] at hi
    obtain ⟨a, t⟩ := p
    obtain ⟨h1, h2⟩ := Prod.mk.inj hp
    have h3 : i < xs.length := by have := congrArg List.length hx; simp only [List.length_map] at this; omega
    have h4 : a = .fvar xs[i] := by rw [← h1]; simp only [ha, List.getElem_map]
    have h5 : Γ.find xs[i] = some t := by
      have := congrArg (·[i]?) hx
      simp only [List.getElem?_map, List.getElem?_eq_getElem h3, List.getElem?_eq_getElem (show i < ps.length by omega),
        Option.map_some, Option.some.injEq] at this
      rw [this, h2]
    dsimp only
    rw [h4]
    exact SG.bind (SG.argA ((hE.mono s0).mono hA') h5) fun _ _ _ h => SG.pure fun _ h1 => h1 h
  · rw [ha] at h1
    refine SG.bind (SG.modifyMod _) fun _ A2 s2 _ => ?_
    exact SG.opk pfx_v (o := fun x => .call x rt.mty (mangle (nameStr f)) vs) (fun _ => rfl)
      (fun _ => OpG.call hsg ((zip_args (by simpa using congrArg List.length hx) h1).mono s2)) (fun _ => isDec_other hm) fun r A' _ h => SG.pure fun _ h1 => h1 h

theorem argsA {args : Array (Arg .impure)} {xs : List FVarId} (hE : EnvA Γ env A) (ha : args.toList = xs.map Arg.fvar)
    (hx : ∀ x ∈ xs, Γ.find x = some .obj) : ∀ a ∈ args.toList, ∀ A', A ⊆ A' →
      SG S ctx A' (PureVeir.Compiler.argAs env a .obj) fun r A'' => (r, .ptr) ∈ A'' := by
  intro a h A' hA'
  rw [ha] at h
  obtain ⟨x, h1, rfl⟩ := List.mem_map.1 h
  exact SG.argA (hE.mono hA') (hx x h1)

theorem genLet_text (hS : SOK S Pg Bs) (hQ : ∀ f, ctx.prog.decl? f = Pg.decl? f) (hN : ctx.applyN = false) (hE : EnvA Γ env A)
    {pf : Name → Option (List Bool)} {v : LetValue .impure} {t : RTy} (h : LetOK Pg pf Cs Bs Γ v t) :
    SG S ctx A (genLet env v t) fun r A' => (r, t.mty) ∈ A' := by
  cases h with
  | oproj i x hx =>
    obtain ⟨s, h1, h2⟩ := hE.var hx
    simp only [genLet, coerce_self]
    rw [h2, pure_bind]
    exact SG.bind (SG.loadAt _ (nm_of h1) _) fun _ _ _ h => SG.pure fun _ h1 => h1 h
  | ctor ci args xs ha hx hl _ _ hp hu hs =>
    have hsz : args.size = ci.size := by
      have := congrArg List.length ha; simp only [Array.length_toList, List.length_map] at this; omega
    have h0 : (ci.size == 0 && ci.usize == 0 && ci.ssize == 0) = false := by
      have : (ci.size == 0) = false := by simp; omega
      simp [this]
    simp only [genLet, hsz, bne_self_eq_false, Bool.false_eq_true, ite_false, h0, coerce_self]
    refine SG.bind (SG.allocObj hS.alloc _ _ _) fun p A1 s1 h1 => SG.bind (SG.forRange fun k hk A2 s2 => ?_) fun _ A3 s3 _ =>
      SG.pure fun _ s4 => s4 (s3 h1)
    exact SG.bind (argsA hE ha hx _ (by simp) _ fun _ h => s2 (s1 h)) fun _ _ s5 h5 =>
      SG.bind (SG.storeAt (nm_of h5) _ (nm_of (s5 (s2 h1))) _) fun _ _ _ _ => SG.pure fun _ _ => trivial
  | ctor0 ci args ha hz hu hs _ =>
    have hsz : args.size = 0 := by simpa using congrArg List.length ha
    simp only [genLet, hsz, hz, hu, hs, bne_self_eq_false, Bool.false_eq_true, ite_false, beq_self_eq_true, Bool.and_self,
      ite_true]
    exact SG.boxConst _
  | erased => exact SG.boxConst 0
  | lit n hn => simp only [genLet, litOf, hn, ite_true]; exact SG.boxConst n
  | slit l n w hl =>
    have hg : genLet env (.lit l) (.u w) = constI w n := by
      cases l <;> simp only [litUInt, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hl <;>
        obtain ⟨rfl, rfl⟩ := hl <;> simp [genLet, litOf, coerce]
    rw [hg]; exact SG.constI _ _
  | call f args xs fd ps fl ha hx hs hp hl =>
    refine genLet_fapT hS hQ hE (.inl hs) ha ?_
    refine List.ext_getElem (by simp [hl]) fun i h1 h2 => ?_
    rw [List.getElem_map, List.getElem_map, hx _ (List.getElem_mem _), hp _ (List.getElem_mem _)]
  | prim f args xs ps rt ha _ hx hb hs =>
    exact genLet_fapT (d := default) hS hQ hE (.inr ⟨hb, hs⟩) ha hx
  | pap g args xs fd ps ha hx _ hs hl =>
    have hsz : ¬ args.size ≥ ps.length := by
      have := congrArg List.length ha; simp only [Array.length_toList, List.length_map] at this; omega
    simp only [genLet]
    refine SG.bind (SG.det (Q := fun a _ => a = (ps, .obj)) (sigOf_ok hQ (.inl hs)) fun _ _ => rfl) fun a A0 s0 h0 => ?_
    subst h0
    dsimp only
    rw [ite_eq_right hsz]
    simp only [coerce_self]
    refine SG.bind (SG.modifyMod _) fun _ A1 s1 _ => SG.bind (SG.modifyMod _) fun _ A2 s2 _ =>
      SG.bind (SG.allocObj hS.alloc _ _ _) fun p A3 s3 h3 => ?_
    refine SG.opk pfx_f (o := fun fn => .addressof fn (mangle (nameStr g) ++ "._clo")) (fun _ => rfl)
      (fun _ => ⟨fun _ h => (by cases h), rfl, trivial⟩) (fun _ => rfl) fun fn A4 s4 h4 => ?_
    refine SG.bind (SG.storeAt (nm_of h4) _ (nm_of (s4 h3)) _) fun _ A5 s5 _ => SG.bind (SG.constI _ _) fun c A6 s6 h6 =>
      SG.bind (SG.storeAt (nm_of h6) _ (nm_of (s6 (s5 (s4 h3)))) _) fun _ A7 s7 _ => SG.bind (SG.constI _ _) fun c' A8 s8 h8 =>
      SG.bind (SG.storeAt (nm_of h8) _ (nm_of (s8 (s7 (s6 (s5 (s4 h3)))))) _) fun _ A9 s9 _ =>
      SG.bind (SG.forRange fun k hk A' s' => ?_) fun _ A'' s'' _ =>
        SG.pure fun _ s => s (s'' (s9 (s8 (s7 (s6 (s5 (s4 h3)))))))
    have hs9 : A3 ⊆ A9 := fun _ h => s9 (s8 (s7 (s6 (s5 (s4 h)))))
    exact SG.bind (argsA hE ha hx _ (by simp) _ fun _ h => s' (hs9 (s3 (s2 (s1 (s0 h)))))) fun _ _ sx hx =>
      SG.bind (SG.storeAt (nm_of hx) _ (nm_of (sx (s' (hs9 h3)))) _) fun _ _ _ _ => SG.pure fun _ _ => trivial
  | app h x hh hx =>
    refine SG.of_run_eq (genLet_fvar hN env h #[.fvar x]) ?_
    obtain ⟨s, h1, h2⟩ := hE.var hh
    rw [h2, pure_bind]
    dsimp only
    simp only [coerce_self, pure_bind]
    simp only [List.forIn_cons, List.forIn_nil, chainStep, bind_assoc, pure_bind]
    refine SG.bind (SG.argA hE hx) fun y A1 s1 h3 => ?_
    exact SG.opk pfx_v (o := fun r => .call r .ptr "pg_apply_1" [(s, .ptr), (y, .ptr)]) (fun _ => rfl)
      (fun _ => OpG.call hS.app (.cons (s1 h1) (.cons h3 .nil))) (fun _ => isDec_other (by decide))
      fun r A' _ h => SG.pure fun _ h1 => h1 h

/-! ## Code -/

theorem EnvA.varG {k : String × RTy → GenM β} (hE : EnvA Γ env A) {x : FVarId} {t : RTy} (hx : Γ.find x = some t)
    (hk : ∀ s, (s, t.mty) ∈ A → CG S rt ctx W U L A (k (s, t))) : CG S rt ctx W U L A (env.var x >>= k) := by
  obtain ⟨s, h1, h2⟩ := hE.var hx
  rw [h2, pure_bind]; exact hk s h1

/-- The same call `n` times, without a result that is read. -/
theorem SG.times {n : Nat} {f : String} {p : String} (hS : S f = some ([.ptr], .ptr)) (hp : (p, .ptr) ∈ A) :
    SG S ctx A (forIn [0:n] PUnit.unit fun _ _ => PureVeir.Compiler.fresh "v" >>= fun r =>
      PureVeir.Compiler.emit (.call r .ptr f [(p, .ptr)]) >>= fun _ => Pure.pure (ForInStep.yield PUnit.unit)) fun _ _ => True := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  refine SG.forL _ fun a _ A' hA' => ?_
  rw [op_bind (o := fun r => .call r .ptr f [(p, .ptr)])]
  exact SG.bind (SG.op pfx_v (o := fun r => .call r .ptr f [(p, .ptr)]) (fun _ => rfl) fun _ =>
    OpG.call hS (.cons (hA' hp) .nil)) fun _ _ _ _ => SG.pure fun _ _ => trivial

theorem genCode_inc_text (hS : SOK S Pg Bs) (hE : EnvA Γ env A) {x : FVarId} (hx : Γ.find x = some .obj) {n : Nat}
    {cc pp : Bool} {k : Code .impure} {h : Purity.impure = .impure} (hk : ∀ A', A ⊆ A' → CG S rt ctx W U L A' (genCode env k)) :
    CG S rt ctx W U L A (genCode env (.inc x n cc pp k h)) := by
  rw [genCode]
  refine hE.varG hx fun s hs => ?_
  dsimp only
  rw [ite_eq_left (show (RTy.obj == RTy.obj) = true from rfl)]
  split
  · refine CG.bind (SG.constI _ _) fun w A1 s1 h1 => CG.bind (SG.store rfl ⟨fun q hq => ?_, rfl, trivial⟩) fun _ A2 s2 _ =>
      hk _ fun _ h => s2 (s1 h)
    simp only [opReads, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact nm_of h1
    · exact nm_of (s1 hs)
  · exact CG.bind (SG.times hS.inc hs) fun _ A1 s1 _ => hk _ s1

theorem genCode_dec_text (hS : SOK S Pg Bs) (hE : EnvA Γ env A) {x : FVarId} (hx : Γ.find x = some .obj) {n : Nat}
    {cc pp : Bool} {o : Option Nat} {k : Code .impure} {h : Purity.impure = .impure}
    (hk : ∀ A', A ⊆ A' → CG S rt ctx W U L A' (genCode env k)) : CG S rt ctx W U L A (genCode env (.dec x n cc pp o k h)) := by
  rw [genCode]
  refine hE.varG hx fun s hs => ?_
  dsimp only
  rw [ite_eq_left (show (RTy.obj == RTy.obj) = true from rfl)]
  exact CG.bind (SG.times hS.dec hs) fun _ A1 s1 _ => hk _ s1

theorem genCode_let_text (hl : ctx.loop = none) {d : LetDecl .impure} {k : Code .impure} {t : RTy}
    (ht : rtyOf d.type = .ok t) (hv : SG S ctx A (genLet env d.value t) fun r A' => (r, t.mty) ∈ A')
    (hk : ∀ (r : String) (env' : Compiler.Env) (A' : Av), A ⊆ A' → (r, t.mty) ∈ A' →
      env'.vars = env.vars.insert d.fvarId (r, t) → env'.jps = env.jps → CG S rt ctx W U L A' (genCode env' k)) :
    CG S rt ctx W U L A (genCode env (.let d k)) := by
  rw [genCode]
  refine CG.bind (SG.det (Q := fun a _ => a = ctx) (fun _ _ => rfl) fun _ _ => rfl) fun a A0 s0 h0 => ?_
  subst h0
  simp only [hl]
  split
  · rename_i heq; simp at heq
  · simp only [rty, ht, pure_bind]
    refine CG.bind (hv.wk s0) fun r A1 s1 h1 => ?_
    split
    all_goals exact hk r _ _ (fun _ h => s1 (s0 h)) h1 rfl rfl

/-- The tag of an object. -/
theorem CG.objTag {p : String} (hp : (p, .ptr) ∈ A) {k : String → GenM β}
    (hk : ∀ t A', A ⊆ A' → (t, .i 64) ∈ A' → CG S rt ctx W U L A' (k t)) : CG S rt ctx W U L A (objTag p >>= k) := by
  refine CG.withL fun hLA => ?_
  unfold PureVeir.Compiler.objTag
  simp only [bind_assoc, pure_bind]
  refine CG.opk pfx_v (o := fun r => .cast r "ptrtoint" .ptr (.i 64) p) (fun _ => rfl)
    (fun _ => ⟨fun s h => by simp only [opReads, List.mem_singleton] at h; subst h; exact nm_of hp, rfl, trivial⟩)
    (fun _ => rfl) fun i A1 s1 h1 => CG.bind (SG.constI _ _) fun one A2 s2 h2 => ?_
  refine CG.opk pfx_v (o := fun r => .binop r "and" (.i 64) i one) (fun _ => rfl) (fun _ => ⟨fun s h => ?_, rfl, trivial⟩)
    (fun _ => rfl) fun lo A3 s3 h3 => ?_
  · simp only [opReads, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact nm_of (s2 h1)
    · exact nm_of h2
  refine CG.opk pfx_v (o := fun r => .icmp r 0 (.i 64) lo one) (fun _ => rfl) (fun _ => ⟨fun s h => ?_, rfl, trivial⟩)
    (fun _ => rfl) fun isS A4 s4 h4 => ?_
  · simp only [opReads, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact nm_of h3
    · exact nm_of (s3 h2)
  have hA4 : A ⊆ A4 := fun _ h => s4 (s3 (s2 (s1 h)))
  refine CG.lab pfx_sc [] fun lS hS => CG.lab pfx_ob [] fun lO hO => CG.lab pfx_tag [.i 64] fun lT hT => ?_
  have h12 : lO ≠ lS := hO _ List.mem_cons_self
  have h13 : lT ≠ lO := hT _ List.mem_cons_self
  have h23 : lT ≠ lS := hT _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hO' : ∀ e ∈ L, lO ≠ e.1 := fun e he => hO e (List.mem_cons_of_mem _ he)
  have hT' : ∀ e ∈ L, lT ≠ e.1 := fun e he => hT e (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he))
  refine CG.imp (W := [] ++ (lS :: ([] ++ (lO :: ([] ++ (lT :: W)))))) (CG.thenD (U₁ := fun l => l = lS ∨ l = lO)
    (U₂ := fun l => l = lT ∨ U l) (L' := (lT, [.i 64], A4) :: (lO, [], A4) :: (lS, [], A4) :: L)
    (CG.term (t := .condBr isS lS [] lO []) ⟨nm_of h4, ⟨[], A4, by simp, .nil⟩, ⟨[], A4, by simp, .nil⟩⟩
      fun l hl => by simpa [termTargets] using hl) (fun _ => ?_) fun e he => ⟨he, by simp⟩)
    (by intro x hx; simp only [List.nil_append, List.mem_cons] at hx ⊢; rcases hx with h | h | h | h <;> simp [h])
    fun l hl => by rcases hl with h | h | h | h <;> simp [h]
  refine CD.start (D := A4) (by simp) (L' := (lT, [.i 64], A4) :: (lO, [], A4) :: L) ?_ ?_
  rotate_left
  · intro e he
    simp only [List.mem_cons] at he ⊢
    rcases he with rfl | rfl | he
    · exact ⟨.inl rfl, h23, fun _ h => h⟩
    · exact ⟨.inr (.inl rfl), h12, fun _ h => h⟩
    · exact ⟨.inr (.inr (.inr he)), (hS e he).symm, fun _ h => hA4 (hLA e he h)⟩
  refine CG.opk pfx_v (o := fun r => .binop r "lshr" (.i 64) i one) (fun _ => rfl) (fun _ => ⟨fun s h => ?_, rfl, trivial⟩)
    (fun _ => rfl) fun t1 A5 s5 h5 => ?_
  · simp only [opReads, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact nm_of (s4 (s3 (s2 h1)))
    · exact nm_of (s4 (s3 h2))
  refine CG.thenD (U₁ := fun l => l = lT) (U₂ := U) (L' := (lT, [.i 64], A4) :: (lO, [], A4) :: L)
    (CG.term (t := .br lT [(t1, .i 64)]) ⟨[.i 64], A4, by simp, .cons h5 .nil⟩ fun l hl => by simpa [termTargets] using hl)
    (fun _ => ?_) fun e he => ⟨he, by simp⟩
  refine CD.start (D := A4) (by simp) (L' := (lT, [.i 64], A4) :: L) ?_ ?_
  rotate_left
  · intro e he
    simp only [List.mem_cons] at he ⊢
    rcases he with rfl | he
    · exact ⟨.inl rfl, h13, fun _ h => h⟩
    · exact ⟨.inr (.inr he), (hO' e he).symm, fun _ h => hA4 (hLA e he h)⟩
  refine CG.bind (SG.loadAt _ (nm_of (hA4 hp)) _) fun b A6 s6 h6 => ?_
  refine CG.opk pfx_v (o := fun r => .cast r "zext" (.i 8) (.i 64) b) (fun _ => rfl)
    (fun _ => ⟨fun s h => by simp only [opReads, List.mem_singleton] at h; subst h; exact nm_of h6, rfl, trivial⟩)
    (fun _ => rfl) fun t2 A7 s7 h7 => ?_
  refine CG.imp (CG.thenD (U₁ := fun l => l = lT) (U₂ := U) (L' := (lT, [.i 64], A4) :: L)
    (CG.term (t := .br lT [(t2, .i 64)]) ⟨[.i 64], A4, by simp, .cons h7 .nil⟩ fun l hl => by simpa [termTargets] using hl)
    (fun _ => ?_) fun e he => ⟨he, by simp⟩) (fun _ h => h) fun _ h => .inr h
  refine CD.start1 pfx_t (D := A4) (by simp) (L' := L) (fun t => hk t _ (fun _ h => List.mem_cons_of_mem _ (hA4 h)) (by simp)) ?_
  exact fun e he => ⟨List.mem_cons_of_mem _ he, (hT' e he).symm, fun _ h => hA4 (hLA e he h)⟩

/-! ## `cases` -/

/-- The loop that makes the labels of the alternatives. -/
theorem plan_count (cs : Cases .impure) :
    CountG ctx (forIn' [:cs.alts.size] ((#[] : Array Nat), (#[] : Array (Nat × String × Nat)), (none : Option Nat)) (planBody cs))
      fun n st n' => PlanInv cs n cs.alts.size st n' ∧ ∀ e ∈ st.2.1.toList, okN e.2.1 = true := by
  intro fs ms a fs' ms' h
  obtain ⟨h1, h2, h3, h4⟩ := plan_spec (ctx := ctx) cs fs.next fs ms a fs' ms' rfl h
  refine ⟨h3, h1, h4, ?_⟩
  refine (CounterOnly.forRange (ctx := ctx) (fun _ st _ => ∀ e ∈ st.2.1.toList, okN e.2.1 = true) cs.alts.size _ _
    (fun j hj st => ?_) fs ms a fs' ms' (by simp) h).2.2.2
  intro fs ms a fs' ms' hp h
  obtain ⟨seen, alts, dflt⟩ := st
  have hjs : j < cs.alts.size := hj.2.1
  unfold planBody at h
  revert h
  generalize cs.alts[j] = x
  intro h
  cases x with
  | alt n ps c hh => exact absurd hh (by decide)
  | ctorAlt i c hh =>
    simp only at h
    split at h
    · cases h
      refine ⟨rfl, rfl, Nat.le_succ _, _, rfl, fun e he => ?_⟩
      simp only [Array.toList_push, List.mem_append, List.mem_singleton] at he
      rcases he with he | rfl
      · exact hp e he
      · exact pfx_alt.2 _
    · cases h; exact ⟨rfl, rfl, Nat.le_refl _, _, rfl, hp⟩
  | default c =>
    simp only at h
    split at h
    · cases h; exact ⟨rfl, rfl, Nat.le_refl _, _, rfl, hp⟩
    · cases h; exact ⟨rfl, rfl, Nat.le_refl _, _, rfl, hp⟩

theorem nodup_idx {γ : Type} {l : List γ} (h : l.Nodup) {i j : Nat} {a : γ} (hi : l[i]? = some a) (hj : l[j]? = some a) : i = j := by
  obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 hi
  obtain ⟨h3, h4⟩ := List.getElem?_eq_some_iff.1 hj
  have hp := List.pairwise_iff_getElem.1 h
  rcases Nat.lt_trichotomy i j with h5 | h5 | h5
  · exact absurd (h2.trans h4.symm) (hp i j h1 h3 h5)
  · exact h5
  · exact absurd (h4.trans h2.symm) (hp j i h3 h1 h5)

/-- Alternatives with distinct tags all have a block. -/
theorem plan_all {cs : Cases .impure} {n n' : Nat} {s : PlanSt} (hdi : (cs.alts.toList.map ctorTag?).Nodup)
    (h : PlanInv cs n cs.alts.size s n') {j : Nat} (hj : j < cs.alts.size) :
    (∃ e ∈ s.2.1.toList, e.2.2 = j) ∨ ∃ jd, s.2.2 = some jd ∧ jd = j := by
  have hg : cs.alts[j]? = some cs.alts[j] := Array.getElem?_eq_getElem hj
  have key : ∀ {i : Nat} {a : Alt .impure} {o : Option Nat}, cs.alts[i]? = some a → ctorTag? a = o →
      (cs.alts.toList.map ctorTag?)[i]? = some o := by
    intro i a o h1 h2
    rw [List.getElem?_map, Array.getElem?_toList, h1, Option.map_some, h2]
  cases ht : ctorTag? cs.alts[j] with
  | some t =>
    obtain ⟨e, h1, h2⟩ := h.complete j hj t (by rw [hg, Option.bind_some, ht])
    obtain ⟨-, h3⟩ := h.idx e h1
    obtain ⟨a, h4, h5⟩ := Option.bind_eq_some_iff.1 h3
    exact .inl ⟨e, h1, nodup_idx hdi (key h4 (h5.trans (by rw [h2]))) (key hg ht)⟩
  | none =>
    have hd : isDflt cs.alts[j] = true := by
      revert ht
      cases cs.alts[j] with
      | alt n ps c hh => exact absurd hh (by decide)
      | ctorAlt i c hh => intro ht; cases ht
      | default c => intro _; rfl
    have h1 := h.dflt
    cases hs : s.2.2 with
    | none => rw [hs] at h1; exact absurd (by rw [hg, Option.map_some, hd]) (h1 j hj)
    | some jd =>
      rw [hs] at h1
      obtain ⟨a, h2, h3⟩ := Option.map_eq_some_iff.1 h1.2.1
      refine .inr ⟨jd, rfl, nodup_idx hdi (key h2 ?_) (key hg ht)⟩
      cases a <;> first | rfl | cases h3

variable {Uf : Nat → String → Prop}

/-- The blocks of the alternatives. -/
theorem altLoop_text {gen : Code .impure → GenM Unit} {cs : Cases .impure} (hLA : ∀ e ∈ L, e.2.2 ⊆ A)
    (hgen : ∀ (j : Nat) (h : j < cs.alts.size), CG S rt ctx [] (Uf j) L A (gen cs.alts[j].getCode)) :
    ∀ (E : List (Nat × String × Nat)) (L' : LT), (E.map (·.2.1)).Nodup → (∀ e ∈ E, e.2.2 < cs.alts.size) →
      (∀ e ∈ E, (e.2.1, ([] : List MTy), A) ∈ L') → (∀ e ∈ L, e ∈ L' ∧ ∀ f ∈ E, e.1 ≠ f.2.1) →
      CD S rt ctx (E.map (·.2.1)) (fun l => ∃ e ∈ E, Uf e.2.2 l) L' (forIn E PUnit.unit (altStep gen cs))
  | [], L', _, _, _, _ => by rw [List.forIn_nil]; exact CD.pure.imp fun _ ⟨_, h, _⟩ => by cases h
  | (k, l, j) :: E, L', hn, hj, hl, hL => by
    rw [List.map_cons, List.nodup_cons] at hn
    have hj' : j < cs.alts.size := hj (k, l, j) List.mem_cons_self
    have he : forIn ((k, l, j) :: E) PUnit.unit (altStep gen cs) = (PureVeir.Compiler.startBlock l [] >>= fun _ =>
        gen cs.alts[j].getCode) >>= fun _ => forIn E PUnit.unit (altStep gen cs) := by
      rw [List.forIn_cons]
      simp only [altStep, dif_pos hj', bind_assoc, pure_bind]
    rw [he]
    refine CD.imp (CD.thenD (W₁ := [l]) (U₁ := Uf j) (U₂ := fun l => ∃ e ∈ E, Uf e.2.2 l)
      (L' := L'.filter fun e => e.1 != l) ?_ (fun r => ?_) fun e he => ?_) fun x ⟨e, h1, h2⟩ => ?_
    · refine CD.start (hl _ List.mem_cons_self) (L' := L) (W := []) (hgen j hj') fun e he =>
        ⟨(hL e he).1, (hL e he).2 _ List.mem_cons_self, hLA e he⟩
    · refine altLoop_text hLA hgen E _ hn.2 (fun e he => hj e (List.mem_cons_of_mem _ he)) (fun e he => ?_) fun e he => ?_
      · refine List.mem_filter.2 ⟨hl e (List.mem_cons_of_mem _ he), ?_⟩
        simp only [bne_iff_ne, ne_eq]
        exact fun h => hn.1 (h ▸ List.mem_map_of_mem (f := (·.2.1)) he)
      · refine ⟨List.mem_filter.2 ⟨(hL e he).1, ?_⟩, fun f hf => (hL e he).2 f (List.mem_cons_of_mem _ hf)⟩
        simpa using (hL e he).2 _ List.mem_cons_self
    · obtain ⟨h1, h2⟩ := List.mem_filter.1 he
      exact ⟨h1, by simpa using h2⟩
    · rcases List.mem_cons.1 h1 with rfl | h1
      · exact .inl h2
      · exact .inr ⟨e, h1, h2⟩

theorem casesTail_text {gen : Code .impure → GenM Unit} {cs : Cases .impure} {tag : String} {w : Nat}
    (ht : tag ∈ A.map (·.1)) (hdi : (cs.alts.toList.map ctorTag?).Nodup)
    (hgen : ∀ (j : Nat) (h : j < cs.alts.size), CG S rt ctx [] (Uf j) L A (gen cs.alts[j].getCode))
    (hU : ∀ l, U l → ∃ j, j < cs.alts.size ∧ Uf j l) :
    CG S rt ctx W U L A (casesTail gen cs tag w) := by
  refine CG.withL fun hLA => ?_
  unfold casesTail
  refine CG.labs (plan_count cs) (N := fun s => s.2.1.toList.map fun e => (e.2.1, [], A)) (fun n s n' h => ⟨?_, fun e he => ?_⟩)
    fun n s n' h hd => ?_
  · rw [List.map_map]; exact h.1.nodup
  · obtain ⟨e, h1, rfl⟩ := List.mem_map.1 he
    exact ⟨⟨h.1.label e h1, h.2 e h1⟩, fun _ h => h⟩
  refine CG.lab pfx_dflt [] fun ld hld => ?_
  have h1 : ∀ e ∈ s.2.1.toList, ld ≠ e.2.1 := fun e he => hld _ (List.mem_append_left _ (List.mem_map_of_mem he))
  have h2 : ∀ e ∈ L, ld ≠ e.1 := fun e he => hld _ (List.mem_append_right _ he)
  have h3 : ∀ e ∈ L, ∀ f ∈ s.2.1.toList, e.1 ≠ f.2.1 := fun e he f hf => (hd _ (List.mem_map_of_mem hf) e he).symm
  have h4 : ∀ l, U l → (∃ e ∈ s.2.1.toList, Uf e.2.2 l) ∨ ∃ jd, s.2.2 = some jd ∧ Uf jd l := by
    intro l hl
    obtain ⟨j, hj, h5⟩ := hU l hl
    obtain ⟨e, h6, h7⟩ | ⟨jd, h6, h7⟩ := plan_all hdi h.1 hj
    · exact .inl ⟨e, h6, h7 ▸ h5⟩
    · exact .inr ⟨jd, h6, h7 ▸ h5⟩
  refine CG.imp (W := [] ++ (s.2.1.toList.map (·.2.1) ++ [ld])) (CG.thenD
    (U₁ := fun l => l = ld ∨ l ∈ s.2.1.toList.map (·.2.1))
    (U₂ := fun l => (∃ e ∈ s.2.1.toList, Uf e.2.2 l) ∨ ∃ jd, s.2.2 = some jd ∧ Uf jd l) (L' := (ld, [], A) ::
    (s.2.1.toList.map (fun e => (e.2.1, ([] : List MTy), A)) ++ L))
    (CG.term ⟨ht, ⟨[], A, by simp, .nil⟩, fun c hc => ?_⟩ fun l hl => ?_)
    (fun _ => ?_) fun e he => ⟨he, by simp⟩) ?_ ?_
  rotate_left
  · simp only [termTargets, List.mem_cons, List.map_map]; exact hl
  · rw [← Array.forIn_toList]
    refine CD.thenD (L' := (ld, [], A) :: L) (altLoop_text hLA hgen s.2.1.toList _ h.1.nodup
      (fun e he => (h.1.idx e he).1) (fun e he => List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.2 ⟨e, he, rfl⟩)))
      fun e he => ⟨List.mem_cons_of_mem _ (List.mem_append_right _ he), h3 e he⟩) (fun _ => ?_) fun e he => ?_
    · refine CD.start (D := A) (by simp) (L' := L) (W := []) ?_ fun e he =>
        ⟨List.mem_cons_of_mem _ he, (h2 e he).symm, hLA e he⟩
      split
      · rename_i jd hjd
        have : jd < cs.alts.size := by have := h.1.dflt; rw [hjd] at this; exact this.1
        rw [dif_pos this]
        exact (hgen jd this).imp (fun _ h => h) fun l ⟨j, h5, h6⟩ => by rw [hjd] at h5; cases h5; exact h6
      · rename_i hjd
        exact CG.term trivial fun l ⟨j, h5, _⟩ => by rw [hjd] at h5; cases h5
    · rcases List.mem_cons.1 he with rfl | he
      · exact ⟨List.mem_cons_self, fun h4 => by obtain ⟨e, h5, h6⟩ := List.mem_map.1 h4; exact h1 e h5 h6.symm⟩
      · exact ⟨List.mem_cons_of_mem _ (List.mem_append_right _ he), fun h4 => by
          obtain ⟨f, h5, h6⟩ := List.mem_map.1 h4; exact h3 e he f h5 h6.symm⟩
  · intro x hx
    simp only [List.nil_append, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.map_map] at hx ⊢
    rcases hx with hx | hx
    · exact .inr (.inl hx)
    · exact .inl hx
  · intro l hl
    rcases hl with hl | hl | hl
    · exact .inl (.inl hl)
    · rw [List.map_map] at hl; exact .inl (.inr hl)
    · exact .inr (h4 l hl)
  · obtain ⟨e, h4, rfl⟩ := List.mem_map.1 hc
    exact ⟨[], A, List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.2 ⟨e, h4, rfl⟩)), .nil⟩

/-! ## The generator -/

/-- The code jumps to `j`. -/
inductive HitJ (j : FVarId) : Code .impure → Prop
  | jmp (as : Array (Arg .impure)) : HitJ j (.jmp j as)
  | «let» (d : LetDecl .impure) (k : Code .impure) : HitJ j k → HitJ j (.let d k)
  | inc (x : FVarId) (n : Nat) (cc pp : Bool) (k : Code .impure) (h : Purity.impure = .impure) :
      HitJ j k → HitJ j (.inc x n cc pp k h)
  | dec (x : FVarId) (n : Nat) (cc pp : Bool) (o : Option Nat) (k : Code .impure) (h : Purity.impure = .impure) :
      HitJ j k → HitJ j (.dec x n cc pp o k h)
  | jpk (d : FunDecl .impure) (k : Code .impure) : d.fvarId ≠ j → HitJ j k → HitJ j (.jp d k)
  | jpv (d : FunDecl .impure) (k : Code .impure) : d.fvarId ≠ j → HitJ j d.value → HitJ j (.jp d k)
  | cases (cs : Cases .impure) (a : Alt .impure) : a ∈ cs.alts.toList → HitJ j a.getCode → HitJ j (.cases cs)

/-- Every join point has a jump, and the alternatives of a `cases` have distinct tags. -/
inductive JU : Code .impure → Prop
  | ret (x : FVarId) : JU (.return x)
  | jmp (j : FVarId) (as : Array (Arg .impure)) : JU (.jmp j as)
  | «let» (d : LetDecl .impure) (k : Code .impure) : JU k → JU (.let d k)
  | inc (x : FVarId) (n : Nat) (cc pp : Bool) (k : Code .impure) (h : Purity.impure = .impure) : JU k → JU (.inc x n cc pp k h)
  | dec (x : FVarId) (n : Nat) (cc pp : Bool) (o : Option Nat) (k : Code .impure) (h : Purity.impure = .impure) :
      JU k → JU (.dec x n cc pp o k h)
  | jp (d : FunDecl .impure) (k : Code .impure) : HitJ d.fvarId k → JU d.value → JU k → JU (.jp d k)
  | cases (cs : Cases .impure) : (cs.alts.toList.map ctorTag?).Nodup → (∀ a ∈ cs.alts.toList, JU a.getCode) → JU (.cases cs)

theorem HitJ.initK {j : FVarId} {v : LetValue .impure} {y : FVarId} {k : Code .impure} (h : HitJ j (initK v y k)) : HitJ j k := by
  unfold Live.Bor.initK at h
  split at h
  · cases h with | inc _ _ _ _ _ _ h => exact h
  · exact h

theorem JU.initK {v : LetValue .impure} {y : FVarId} {k : Code .impure} (h : JU (initK v y k)) : JU k := by
  unfold Live.Bor.initK at h
  split at h
  · cases h with | inc _ _ _ _ _ _ h => exact h
  · exact h

/-- Every join point in scope has a label that the code may jump to, with object parameters. -/
def JpsL (env : Compiler.Env) (L : LT) : Prop :=
  ∀ (j : FVarId) l ps, env.jps[j]? = some (l, ps) → (∀ t ∈ ps, t = RTy.obj) ∧ ∃ D, (l, ps.map RTy.mty, D) ∈ L

theorem foldVars_mem (y : FVarId) : ∀ (l : List (Param .impure × (String × RTy)))
    (M : Std.HashMap FVarId (String × RTy)),
    (y ∈ l.map (·.1.fvarId) → ∃ e ∈ l, (foldVars l M)[y]? = some e.2) ∧
      (y ∉ l.map (·.1.fvarId) → (foldVars l M)[y]? = M[y]?)
  | [], M => ⟨fun h => (by cases h), fun _ => rfl⟩
  | (p, v) :: l, M => by
    obtain ⟨h1, h2⟩ := foldVars_mem y l (M.insert p.fvarId v)
    have h4 : foldVars ((p, v) :: l) M = foldVars l (M.insert p.fvarId v) := rfl
    rw [h4]
    refine ⟨fun hy => ?_, fun hy => ?_⟩
    · by_cases h5 : y ∈ l.map (·.1.fvarId)
      · obtain ⟨e, h6, h7⟩ := h1 h5; exact ⟨e, List.mem_cons_of_mem _ h6, h7⟩
      · rw [h2 h5]
        have h6 : y = p.fvarId := (List.mem_cons.1 hy).resolve_right h5
        exact ⟨(p, v), List.mem_cons_self, by rw [h6]; simp⟩
    · rw [List.map_cons, List.mem_cons, not_or] at hy
      rw [h2 hy.2, Std.HashMap.getElem?_insert, ite_eq_right fun h5 => hy.1 (beq_iff_eq.1 h5).symm]

theorem EnvA.params (h : EnvA Γ env A) {ps : Array (Param .impure)} {names : List String} {ts : List RTy}
    (hn : names.length = ps.size) (ht : ts.length = ps.size) (ho : ∀ t ∈ ts, t = RTy.obj) {env' : Compiler.Env}
    (he : env'.vars = foldVars (ps.toList.zip (names.zip ts)) env.vars) :
    EnvA (tParams Γ (ps.toList.map (·.fvarId))) env' (names.zip (ts.map RTy.mty) ++ A) := by
  have hf := fun y => foldVars_mem y (ps.toList.zip (names.zip ts)) env.vars
  have hm : (ps.toList.zip (names.zip ts)).map (·.1.fvarId) = ps.toList.map (·.fvarId) := by
    have h1 : (ps.toList.zip (names.zip ts)).map Prod.fst = ps.toList :=
      List.map_fst_zip (by simp only [List.length_zip, Array.length_toList]; omega)
    conv => rhs; rw [← h1, List.map_map]
    rfl
  intro x t hx
  rw [tParams_find] at hx
  have := hf x
  rw [hm] at this
  rw [he]
  split at hx
  · rename_i h1; cases hx
    obtain ⟨⟨p, s, u⟩, h2, h3⟩ := this.1 h1
    have h4 := (List.of_mem_zip h2).2
    have h5 : u = .obj := ho u (List.of_mem_zip h4).2
    subst h5
    refine ⟨s, h3, List.mem_append_left _ ?_⟩
    rw [List.zip_map_right]
    exact List.mem_map.2 ⟨_, h4, rfl⟩
  · rename_i h1; rw [this.2 h1]
    obtain ⟨s, h2, h3⟩ := h x t hx
    exact ⟨s, h2, List.mem_append_right _ h3⟩

theorem genCode_initK_text (hS : SOK S Pg Bs) (hE : EnvA Γ env A) {v : LetValue .impure} {y : FVarId} {k : Code .impure}
    (t : RTy) (hy : Γ.find y = some t) (ht : ∀ w, RC.initHdr v = some w → t = .obj)
    (hk : ∀ A', A ⊆ A' → CG S rt ctx W U L A' (genCode env k)) : CG S rt ctx W U L A (genCode env (initK v y k)) := by
  unfold initK
  split
  · rename_i w hw; rw [ht w hw] at hy; exact genCode_inc_text hS hE hy hk
  · exact hk _ fun _ h => h

/-- `l` is the label of a join point in scope that the code jumps to. -/
def HitE (env : Compiler.Env) (c : Code .impure) (l : String) : Prop := ∃ j ps, env.jps[j]? = some (l, ps) ∧ HitJ j c

theorem hitE_cases {cs : Cases .impure} (l : String) (h : HitE env (.cases cs) l) :
    ∃ j, j < cs.alts.size ∧ ∃ h : j < cs.alts.size, HitE env cs.alts[j].getCode l := by
  obtain ⟨j, ps, h1, h2⟩ := h
  cases h2 with
  | cases _ a ha h3 =>
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    exact ⟨i, by simpa using hi, by simpa using hi, j, ps, h1, by simpa using h3⟩

/-- **The generator keeps the invariant** on code that passes the ownership check. -/
theorem genCode_text (hS : SOK S Pg Bs) (hQ : ∀ f, ctx.prog.decl? f = Pg.decl? f) (hN : ctx.applyN = false)
    (hl : ctx.loop = none) (hr : ctx.selfRet = .obj) {Y : List FVarId} {K : JCtx} {O V : List FVarId}
    {W : List (FVarId × Nat)} {Z : List (FVarId × FVarId × Nat)} {σ δ : Nat} {c : Code .impure}
    (h : OSyn Pg F Cs Bs sp Y K Γ O V W Z σ δ c) :
    ∀ {A : Av} {L : LT} {env : Compiler.Env}, JU c → EnvA Γ env A → JpsL env L →
      CG S .ptr ctx [] (HitE env c) L A (genCode env c) := by
  induction h with
  | ret K Γ V Z σ δ x hx =>
    intro A L env _ hE _
    rw [genCode]
    refine hE.varG hx fun s hs => ?_
    refine CG.bind (SG.det (Q := fun a _ => a = ctx) (fun _ _ => rfl) fun _ _ => rfl) fun a A0 s0 h0 => ?_
    subst h0
    simp only [hr, coerce_self, pure_bind]
    exact CG.term (s0 hs) fun l ⟨j, ps, _, h⟩ => by cases h
  | inc K Γ O V W Z σ δ x N cc pp k hh hx _ _ _ _ ih =>
    intro A L env hu hE hJ
    have hu' : JU k := by cases hu with | inc _ _ _ _ _ _ h => exact h
    exact genCode_inc_text hS hE hx fun A' h => (ih hu' (hE.mono h) hJ).imp (fun _ h => h) fun l ⟨j, ps, h1, h2⟩ =>
      ⟨j, ps, h1, by cases h2 with | inc _ _ _ _ _ _ h => exact h⟩
  | dec K Γ O O' V W Z σ δ x N cc pp o k hh hx _ _ ih =>
    intro A L env hu hE hJ
    have hu' : JU k := by cases hu with | dec _ _ _ _ _ _ _ h => exact h
    exact genCode_dec_text hS hE hx fun A' h => (ih hu' (hE.mono h) hJ).imp (fun _ h => h) fun l ⟨j, ps, h1, h2⟩ =>
      ⟨j, ps, h1, by cases h2 with | dec _ _ _ _ _ _ _ h => exact h⟩
  | decTok K Γ O V W W' Z σ δ x n cc pp o k hh hx _ _ ih =>
    intro A L env hu hE hJ
    have hu' : JU k := by cases hu with | dec _ _ _ _ _ _ _ h => exact h
    exact genCode_dec_text hS hE hx fun A' h => (ih hu' (hE.mono h) hJ).imp (fun _ h => h) fun l ⟨j, ps, h1, h2⟩ =>
      ⟨j, ps, h1, by cases h2 with | dec _ _ _ _ _ _ _ h => exact h⟩
  | «let» K Γ O V O' V' W Z σ δ a d k t _ hv ht _ _ _ _ _ _ _ _ ih =>
    intro A L env hu hE hJ
    have hu' : JU k := by cases hu with | «let» _ _ h => exact h.initK
    refine genCode_let_text hl ht (genLet_text hS hQ hN hE hv) fun r env' A' hA hr' h1 h2 => ?_
    have hE' : EnvA ((d.fvarId, t) :: Γ) env' A' := (hE.mono hA).insert h1 hr'
    exact genCode_initK_text hS hE' t (by rw [TEnv.find_cons]; simp) (initHdr_obj hv) fun A'' h => (ih hu' (hE'.mono h)
      (by unfold JpsL; rw [h2]; exact hJ)).imp (fun _ h => h) fun l ⟨j, ps, h3, h4⟩ =>
      ⟨j, ps, by rw [h2]; exact h3, by cases h4 with | «let» _ _ h => exact h.initK⟩
  | reset K Γ O V O' zs W Z σ δ n M d k f x fd hv _ hs ht hx _ _ _ _ _ _ _ _ _ _ ih =>
    intro A L env hu hE hJ
    have hu' : JU k := by cases hu with | «let» _ _ h => exact h
    refine genCode_let_text hl ht ?_ fun r env' A' hA hr' h1 h2 => (ih hu' ((hE.mono hA).insert h1 hr')
      (by unfold JpsL; rw [h2]; exact hJ)).imp (fun _ h => h) fun l ⟨j, ps, h3, h4⟩ =>
      ⟨j, ps, by rw [h2]; exact h3, by cases h4 with | «let» _ _ h => exact h⟩
    rw [hv]
    exact genLet_fapT (xs := [x]) hS hQ hE (.inl hs) rfl (by simp [hx])
  | reuse K Γ O V O' ys W W' Z σ δ tg n d k f args w fd ps hv _ hs hp hy ha ht hx _ _ _ _ _ _ _ _ _ _ ih =>
    intro A L env hu hE hJ
    have hu' : JU k := by cases hu with | «let» _ _ h => exact h
    refine genCode_let_text hl ht ?_ fun r env' A' hA hr' h1 h2 => (ih hu' ((hE.mono hA).insert h1 hr')
      (by unfold JpsL; rw [h2]; exact hJ)).imp (fun _ h => h) fun l ⟨j, ps, h3, h4⟩ =>
      ⟨j, ps, by rw [h2]; exact h3, by cases h4 with | «let» _ _ h => exact h⟩
    rw [hv]
    refine genLet_fapT hS hQ hE (.inl hs) ha (List.ext_getElem (by simp [hy]) fun i h1 h2 => ?_)
    rw [List.getElem_map, List.getElem_map, hx _ (List.getElem_mem _), hp _ (List.getElem_mem _)]
  | casesO K Γ O V W Z σ δ cs hx _ _ _ ih =>
    intro A L env hu hE hJ
    obtain ⟨hdi, hu'⟩ : (cs.alts.toList.map ctorTag?).Nodup ∧ ∀ a ∈ cs.alts.toList, JU a.getCode := by
      cases hu with | cases _ h1 h2 => exact ⟨h1, h2⟩
    rw [genCode_cases]
    refine hE.varG hx fun s hs => ?_
    dsimp only
    refine CG.objTag hs fun t A' hA ht => ?_
    exact casesTail_text (nm_of ht) hdi (Uf := fun j l => ∃ h : j < cs.alts.size, HitE env cs.alts[j].getCode l)
      (fun j h => (ih _ (by simp) (hu' _ (by simp)) (hE.mono hA) hJ).imp (fun _ h => h) fun _ ⟨_, h⟩ => h) hitE_cases
  | casesS K Γ O V W Z σ δ cs w hx _ _ ih =>
    intro A L env hu hE hJ
    obtain ⟨hdi, hu'⟩ : (cs.alts.toList.map ctorTag?).Nodup ∧ ∀ a ∈ cs.alts.toList, JU a.getCode := by
      cases hu with | cases _ h1 h2 => exact ⟨h1, h2⟩
    rw [genCode_cases]
    refine hE.varG hx fun s hs => ?_
    exact casesTail_text (nm_of hs) hdi (Uf := fun j l => ∃ h : j < cs.alts.size, HitE env cs.alts[j].getCode l)
      (fun j h => (ih _ (by simp) (hu' _ (by simp)) hE hJ).imp (fun _ h => h) fun _ ⟨_, h⟩ => h) hitE_cases
  | jp K Γ O V own W Wj Z σ δ c d k ps hps ho _ _ _ _ _ _ _ _ _ ihb ihk =>
    intro A L env hu hE hJ
    obtain ⟨hu1, hu2, hu3⟩ : HitJ d.fvarId k ∧ JU d.value ∧ JU k := by
      cases hu with | jp _ _ h1 h2 h3 => exact ⟨h1, h2, h3⟩
    have hlp : ps.length = d.params.size := by
      have := mapM_rtyOf_length _ _ hps
      simpa using this
    refine CG.withL fun hLA => ?_
    rw [genCode]
    refine CG.lab pfx_jp (ps.map RTy.mty) fun l hl' => ?_
    refine CG.bind (SG.det (Q := fun a _ => a = ps) (mapM_rty_runT _ _ hps) fun _ _ => rfl) fun ps' A1 s1 h1 => ?_
    subst h1
    have hJ' : JpsL env ((l, ps'.map RTy.mty, A) :: L) := fun j l' ps h => by
      obtain ⟨h1, D, h2⟩ := hJ j l' ps h; exact ⟨h1, D, List.mem_cons_of_mem _ h2⟩
    refine CG.imp (CG.thenD (W₁ := []) (W₂ := [l]) (U₂ := HitE env d.value) (L' := (l, ps'.map RTy.mty, A) :: L)
      (ihk (env := { env with jps := env.jps.insert d.fvarId (l, ps') }) hu3 (hE.mono s1) fun j l' ps h => ?_) (fun _ => ?_)
      fun e he => ⟨he, by simp⟩) (fun _ h => h) fun x hx => ?_
    · rw [Std.HashMap.getElem?_insert] at h
      split at h
      · cases h; exact ⟨ho, A, List.mem_cons_self⟩
      · exact hJ' j l' ps h
    · refine CD.startG (CountG.freshL pfx_p d.params.toList) (l := l) (D := A) List.mem_cons_self
        (args := fun names => names.zip (ps'.map RTy.mty)) (L' := L) (W := []) (fun n names n' h => ?_) (fun n names n' h => ?_)
        fun e he => ⟨List.mem_cons_of_mem _ he, (hl' e he).symm, hLA e he⟩
      · have h2 : names.length = (ps'.map RTy.mty).length := by simp [h.1, hlp]
        refine ⟨List.map_snd_zip (by omega), by rw [List.map_fst_zip (by omega)]; exact h.2.1, fun x hx => ?_⟩
        exact h.2.2 _ (List.of_mem_zip hx).1
      · exact ihb hu2 (hE.params (by simp [h.1]) hlp ho rfl) hJ
    · rcases hx with rfl | ⟨j, ps, h1, h2⟩
      · exact .inl ⟨d.fvarId, ps', by simp, hu1⟩
      · have key : d.fvarId ≠ j → (env.jps.insert d.fvarId (l, ps'))[j]? = some (x, ps) := fun h => by
          rw [Std.HashMap.getElem?_insert, ite_eq_right fun h5 => h (beq_iff_eq.1 h5)]; exact h1
        cases h2 with
        | jpk _ _ h3 h4 => exact .inl ⟨j, ps, key h3, h4⟩
        | jpv _ _ h3 h4 => exact .inr ⟨j, ps, h1, h4⟩
  | jmp K Γ O V W Z σ δ j args xs ha hx =>
    intro A L env _ hE hJ
    rw [genCode]
    cases hj : env.jps[j]? with
    | none => intro M D fs ms a fs' ms' h; cases h
    | some e =>
      obtain ⟨l, ps⟩ := e
      obtain ⟨h1, D, h2⟩ := hJ j l ps hj
      dsimp only
      by_cases h3 : ps.length = args.size
      rotate_left
      · intro M D fs ms a fs' ms' h
        rw [ite_eq_left (by simpa using h3)] at h; cases h
      · simp only [h3, bne_self_eq_false, Bool.false_eq_true, ite_false]
        refine CG.bind (SG.mapM (Q := fun (p : Arg .impure × RTy) (v : MArg) A' => (v.1, p.2.mty) ∈ A')
          (fun _ _ _ _ h h1 => h h1) _ fun p hp A' hA' => ?_) fun vs A1 s1 h4 =>
            CG.term (t := .br l vs) ⟨ps.map RTy.mty, D, h2, ?_⟩ fun x ⟨j', ps', h5, h6⟩ => ?_
        · obtain ⟨a, t⟩ := p
          have h4 := List.of_mem_zip hp
          dsimp only
          rw [h1 t h4.2]
          exact SG.bind (argsA hE ha hx a h4.1 _ hA') fun _ _ _ h => SG.pure fun _ h1 => h1 h
        · rw [ha] at h4
          refine zip_args ?_ h4
          have := congrArg List.length ha; simp only [Array.length_toList, List.length_map] at this; omega
        · cases h6
          rw [hj] at h5; cases h5
          exact List.mem_singleton.2 rfl

end PureVeir.Proof.RcMain.Gate
