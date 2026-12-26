module

public import PureVeir.Proof.RCAppN
import all Veir.Interpreter.Memory
import all Lean.Compiler.LCNF.Basic

/-!
# The structure of the generator's output

The counted simulation uses, for code that is not run (the alternatives of `cases` not taken, and
a continuation after an application that never returns), only the structural part of a
`CTripleJ`: the generator closes the current block once and adds blocks with fresh labels. This
file proves that part for the let values and the helpers of the generator.

* `GenStraight g`: on every successful run, `g` leaves the blocks, the current label and its
  arguments unchanged, the counter does not decrease, and operations are appended.
* `gs_triple`: a straight generator has every `Triple` with a false precondition.
* `genLet_straight`: every let value of the generator is straight.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {ctx : FnCtx} {T : MTy → TypeAttr} {call : CallOracle}

/-- **A generator that leaves the block structure alone.** -/
def GenStraight (ctx : FnCtx) {α : Type} (g : GenM α) : Prop :=
  ∀ fs ms a fs' ms', g ctx fs ms = .ok ((a, fs'), ms') →
    fs'.blocks = fs.blocks ∧ fs'.cur = fs.cur ∧ fs'.curArgs = fs.curArgs ∧ fs.next ≤ fs'.next ∧
    ∃ new : List MOp, fs'.ops = fs.ops ++ new.toArray

theorem gs_triple {α : Type} {g : GenM α} (h : GenStraight ctx g)
    (Q : α → Nat → Regs → MemoryState → Prop) :
    Triple ctx T call g (fun _ _ _ => False) Q := by
  intro fs ms a fs' ms' hr
  obtain ⟨h1, h2, h3, h4, new, h5⟩ := h fs ms a fs' ms' hr
  exact ⟨h1, h2, h3, h4, new, h5, fun _ _ hp => hp.elim⟩

theorem gs_pure {α : Type} (a : α) : GenStraight ctx (Pure.pure a : GenM α) := by
  intro fs ms a' fs' ms' h
  change Except.ok ((a, fs), ms) = _ at h
  cases h
  exact ⟨rfl, rfl, rfl, Nat.le_refl _, [], by simp⟩

theorem gs_bind {α β : Type} {g : GenM α} {f : α → GenM β} (hg : GenStraight ctx g)
    (hf : ∀ a, GenStraight ctx (f a)) : GenStraight ctx (g >>= f) := by
  intro fs ms b fs'' ms'' h
  obtain ⟨a, fs', ms', h1, h2⟩ := GenM.bind_ok h
  obtain ⟨b1, c1, a1, n1, new1, o1⟩ := hg fs ms a fs' ms' h1
  obtain ⟨b2, c2, a2, n2, new2, o2⟩ := hf a fs' ms' b fs'' ms'' h2
  exact ⟨b2.trans b1, c2.trans c1, a2.trans a1, Nat.le_trans n1 n2, new1 ++ new2,
    by rw [o2, o1]; simp⟩

theorem gs_fresh (p : String) : GenStraight ctx (PureVeir.Compiler.fresh p) := by
  intro fs ms a fs' ms' h
  rw [fresh_run] at h
  cases h
  exact ⟨rfl, rfl, rfl, Nat.le_succ _, [], by simp⟩

theorem gs_emit (o : MOp) : GenStraight ctx (PureVeir.Compiler.emit o) := by
  intro fs ms a fs' ms' h
  change Except.ok (((), { fs with ops := fs.ops.push o }), ms) = _ at h
  cases h
  exact ⟨rfl, rfl, rfl, Nat.le_refl _, [o], by simp⟩

theorem gs_read : GenStraight ctx (MonadReader.read : GenM FnCtx) := by
  intro fs ms a fs' ms' h
  change Except.ok ((ctx, fs), ms) = _ at h
  cases h
  exact ⟨rfl, rfl, rfl, Nat.le_refl _, [], by simp⟩

theorem gs_throw {α : Type} (e : CompileError) : GenStraight ctx (throw e : GenM α) := by
  intro fs ms a fs' ms' h
  cases h

theorem gs_modifyMod (f : ModState → ModState) :
    GenStraight ctx (modifyThe ModState f : GenM Unit) := by
  intro fs ms a fs' ms' h
  change Except.ok (((), fs), f ms) = _ at h
  cases h
  exact ⟨rfl, rfl, rfl, Nat.le_refl _, [], by simp⟩

theorem gs_ite {α : Type} {c : Prop} [Decidable c] {g₁ g₂ : GenM α} (h₁ : GenStraight ctx g₁)
    (h₂ : GenStraight ctx g₂) : GenStraight ctx (if c then g₁ else g₂) := by
  split <;> assumption

theorem gs_forIn {α σ : Type} :
    ∀ (l : List α) (s : σ) {f : α → σ → GenM (ForInStep σ)}, (∀ a s, GenStraight ctx (f a s)) →
      GenStraight ctx (forIn l s f)
  | [], s, f, _ => by simp only [List.forIn_nil]; exact gs_pure s
  | a :: l, s, f, h => by
    simp only [List.forIn_cons]
    refine gs_bind (h a s) fun r => ?_
    cases r with
    | done b => exact gs_pure b
    | yield b => exact gs_forIn l b h

theorem gs_forIn'_list {α σ : Type} :
    ∀ (l : List α) (s : σ) {f : (a : α) → a ∈ l → σ → GenM (ForInStep σ)},
      (∀ a h s, GenStraight ctx (f a h s)) → GenStraight ctx (forIn' l s f)
  | [], s, f, _ => by simp only [List.forIn'_nil]; exact gs_pure s
  | a :: l, s, f, h => by
    simp only [List.forIn'_cons]
    refine gs_bind (h a (by simp) s) fun r => ?_
    cases r with
    | done b => exact gs_pure b
    | yield b => exact gs_forIn'_list l b fun a' h' s' => h a' _ s'

theorem gs_forIn'_range {σ : Type} (n : Nat) (s : σ)
    {f : (k : Nat) → k ∈ [0:n] → σ → GenM (ForInStep σ)} (h : ∀ k hk s, GenStraight ctx (f k hk s)) :
    GenStraight ctx (forIn' [0:n] s f) := by
  rw [Std.Legacy.Range.forIn'_eq_forIn'_range']
  exact gs_forIn'_list _ s fun k hk s => h k _ s

theorem gs_forIn_range {σ : Type} (n : Nat) (s : σ) {f : Nat → σ → GenM (ForInStep σ)}
    (h : ∀ k s, GenStraight ctx (f k s)) : GenStraight ctx (forIn [0:n] s f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact gs_forIn _ s h

theorem gs_mapM {α β : Type} {f : α → GenM β} (h : ∀ a, GenStraight ctx (f a)) :
    ∀ l : List α, GenStraight ctx (l.mapM f)
  | [] => by simp only [List.mapM_nil]; exact gs_pure _
  | a :: l => by
    simp only [List.mapM_cons]
    exact gs_bind (h a) fun b => gs_bind (gs_mapM h l) fun bs => gs_pure _

/-! ## The helpers of the generator -/

theorem gs_var (env : Compiler.Env) (x : FVarId) : GenStraight ctx (env.var x) := by
  unfold Compiler.Env.var
  split
  · exact gs_pure _
  · exact gs_throw _

/-- One step of a proof of `GenStraight` with the primitives: `bind`, `if`, a `match`, a loop. -/
syntax "gs_step0" : tactic
macro_rules
  | `(tactic| gs_step0) => `(tactic| first
      | exact gs_pure _
      | exact gs_fresh _
      | exact gs_emit _
      | exact gs_read
      | exact gs_throw _
      | exact gs_modifyMod _
      | exact gs_var _ _
      | refine gs_mapM (fun _ => ?_) _
      | refine gs_forIn'_range _ _ (fun _ _ _ => ?_)
      | refine gs_forIn_range _ _ (fun _ _ => ?_)
      | refine gs_forIn _ _ (fun _ _ => ?_)
      | refine gs_bind ?_ fun _ => ?_
      | refine gs_ite ?_ ?_
      | dsimp only
      | split)

theorem gs_constI (w : Nat) (v : Int) : GenStraight ctx (PureVeir.Compiler.constI w v) := by
  unfold PureVeir.Compiler.constI; repeat gs_step0

theorem gs_boxConst (k : Nat) : GenStraight ctx (PureVeir.Compiler.boxConst k) := by
  unfold PureVeir.Compiler.boxConst; repeat (first | with_reducible exact gs_constI _ _ | gs_step0)

theorem gs_allocObj (bytes tag other : Nat) :
    GenStraight ctx (PureVeir.Compiler.allocObj bytes tag other) := by
  unfold PureVeir.Compiler.allocObj; repeat (first | with_reducible exact gs_constI _ _ | gs_step0)

theorem gs_at_ (p : String) (off : Nat) : GenStraight ctx (PureVeir.Compiler.at_ p off) := by
  unfold PureVeir.Compiler.at_; repeat gs_step0

theorem gs_storeAt (v : String) (ty : MTy) (p : String) (off : Nat) :
    GenStraight ctx (PureVeir.Compiler.storeAt v ty p off) := by
  unfold PureVeir.Compiler.storeAt; repeat (first | with_reducible exact gs_at_ _ _ | gs_step0)

theorem gs_loadAt (ty : MTy) (p : String) (off : Nat) :
    GenStraight ctx (PureVeir.Compiler.loadAt ty p off) := by
  unfold PureVeir.Compiler.loadAt; repeat (first | with_reducible exact gs_at_ _ _ | gs_step0)

theorem gs_coerce (v : String) (src dst : RTy) :
    GenStraight ctx (PureVeir.Compiler.coerce v src dst) := by
  unfold PureVeir.Compiler.coerce
  repeat (first | with_reducible exact gs_constI _ _ | with_reducible exact gs_allocObj _ _ _ | with_reducible exact gs_storeAt _ _ _ _ | with_reducible exact gs_loadAt _ _ _ | gs_step0)

theorem gs_argOf (env : Compiler.Env) (a : Arg .impure) :
    GenStraight ctx (PureVeir.Compiler.argOf env a) := by
  unfold PureVeir.Compiler.argOf; repeat (first | with_reducible exact gs_boxConst _ | gs_step0)

theorem gs_argAs (env : Compiler.Env) (a : Arg .impure) (t : RTy) :
    GenStraight ctx (PureVeir.Compiler.argAs env a t) := by
  unfold PureVeir.Compiler.argAs
  exact gs_bind (gs_argOf env a) fun x => by rcases x with ⟨v, s⟩; exact gs_coerce v s t

theorem gs_liftExcept {α : Type} (e : Except CompileError α) :
    GenStraight ctx (PureVeir.Compiler.sigOf.liftExcept e) := by
  unfold PureVeir.Compiler.sigOf.liftExcept; repeat gs_step0

theorem gs_sigOf (f : Name) : GenStraight ctx (PureVeir.Compiler.sigOf f) := by
  unfold PureVeir.Compiler.sigOf
  refine gs_bind gs_read fun c => ?_
  dsimp only
  split
  · split
    · exact gs_bind (gs_mapM (fun _ => gs_liftExcept _) _) fun _ =>
        gs_bind (gs_liftExcept _) fun _ => gs_pure _
    · exact gs_throw _
  · split
    · exact gs_pure _
    · split
      · exact gs_pure _
      · exact gs_ite (gs_throw _) (gs_throw _)

theorem gs_rty (ty : Expr) : GenStraight ctx (PureVeir.Compiler.rty ty) := by
  unfold PureVeir.Compiler.rty; repeat gs_step0

theorem gs_litOf (l : LitValue) (bt : RTy) : GenStraight ctx (PureVeir.Compiler.litOf l bt) := by
  cases l <;> cases bt <;> simp only [PureVeir.Compiler.litOf] <;> repeat (first | with_reducible exact gs_constI _ _ | with_reducible exact gs_boxConst _ | with_reducible exact gs_coerce _ _ _ | gs_step0)

theorem gs_addRef (f : Name) : GenStraight ctx (PureVeir.Compiler.addRef f) := by
  unfold PureVeir.Compiler.addRef; exact gs_modifyMod _

theorem gs_addClo (f : Name) : GenStraight ctx (PureVeir.Compiler.addClo f) := by
  unfold PureVeir.Compiler.addClo; exact gs_modifyMod _

theorem gs_addWidth (c : Name) (key w : Nat) : GenStraight ctx (PureVeir.Compiler.addWidth c key w) := by
  unfold PureVeir.Compiler.addWidth; exact gs_modifyMod _

/-- One step of a proof of `GenStraight`: a primitive or a helper of the generator. -/
syntax "gs_step" : tactic
macro_rules
  | `(tactic| gs_step) => `(tactic| first
      | with_reducible exact gs_constI _ _
      | with_reducible exact gs_boxConst _
      | with_reducible exact gs_allocObj _ _ _
      | with_reducible exact gs_at_ _ _
      | with_reducible exact gs_storeAt _ _ _ _
      | with_reducible exact gs_loadAt _ _ _
      | with_reducible exact gs_coerce _ _ _
      | with_reducible exact gs_argOf _ _
      | with_reducible exact gs_argAs _ _ _
      | with_reducible exact gs_liftExcept _
      | with_reducible exact gs_sigOf _
      | with_reducible exact gs_rty _
      | with_reducible exact gs_litOf _ _
      | with_reducible exact gs_addRef _
      | with_reducible exact gs_addClo _
      | with_reducible exact gs_addWidth _ _ _
      | gs_step0)

/-- A proof of `GenStraight` by `gs_step`. -/
macro "gs_tac" : tactic => `(tactic| repeat gs_step)

theorem gs_forIn_array {α σ : Type} (l : Array α) (s : σ) {f : α → σ → GenM (ForInStep σ)}
    (h : ∀ a s, GenStraight ctx (f a s)) : GenStraight ctx (forIn l s f) := by
  rw [← Array.forIn_toList]
  exact gs_forIn _ s h

theorem gs_genFvarChain (env : Compiler.Env) (f : FVarId) (args : Array (Arg .impure)) (bt : RTy) :
    GenStraight ctx (genFvarChain env f args bt) := by
  unfold genFvarChain
  refine gs_bind (gs_var env f) fun ct => ?_
  rcases ct with ⟨c, t⟩
  refine gs_bind (gs_coerce _ _ _) fun c => ?_
  refine gs_bind (gs_forIn_array _ _ fun a c => ?_) fun _ => gs_coerce _ _ _
  exact gs_bind (gs_argAs _ _ _) fun _ => gs_bind (gs_fresh _) fun _ => gs_bind (gs_emit _) fun _ =>
    gs_pure _

theorem gs_genFvarN (env : Compiler.Env) (f : FVarId) (args : Array (Arg .impure)) (bt : RTy) :
    GenStraight ctx (genFvarN env f args bt) := by
  unfold genFvarN
  refine gs_bind (gs_var env f) fun ct => ?_
  rcases ct with ⟨c, t⟩
  refine gs_bind (gs_coerce _ _ _) fun c => ?_
  refine gs_ite (gs_coerce _ _ _) ?_
  refine gs_bind (gs_forIn _ _ fun a xs => ?_) fun _ => ?_
  · unfold applyArgStep
    exact gs_bind (gs_argAs _ _ _) fun _ => gs_pure _
  · exact gs_bind (gs_fresh _) fun _ => gs_bind (gs_emit _) fun _ => gs_coerce _ _ _

theorem gs_genFvar (env : Compiler.Env) (f : FVarId) (args : Array (Arg .impure)) (bt : RTy) :
    GenStraight ctx (genFvar env f args bt) := by
  intro fs ms a fs' ms' h
  unfold genFvar at h
  split at h
  · exact gs_genFvarN env f args bt fs ms a fs' ms' h
  · exact gs_genFvarChain env f args bt fs ms a fs' ms' h

/-- **Every let value of the generator is straight.** -/
theorem genLet_straight (env : Compiler.Env) (v : LetValue .impure) (bt : RTy) :
    GenStraight ctx (genLet env v bt) := by
  cases v with
  | fvar f args => simp only [genLet]; exact gs_genFvar env f args bt
  | _ => simp only [genLet] <;> gs_tac

/-! ## `cases`: the generator's structure without the semantics -/

/-- **The structure of the tail of `cases`**: as `casesTail_spec` with false preconditions, for
    any width (the tags' bound is used only by the semantic part). -/
theorem casesTail_struct (gen : Code .impure → GenM Unit) (cs : Cases .impure) (tag : String)
    (w : Nat) (Q : RuntimeValue → MemoryState → Prop)
    (hgen : ∀ (j : Nat) (h : j < cs.alts.size),
      CTriple ctx T call (gen cs.alts[j].getCode) (fun _ _ _ _ => False) Q) :
    CTriple ctx T call (casesTail gen cs tag w) (fun _ _ _ _ => False) Q := by
  intro fs ms fs' ms' h
  unfold casesTail at h
  obtain ⟨s, fs1, ms1, hl1, h⟩ := GenM.bind_ok h
  obtain ⟨hfs1, -, hn1, hplan⟩ := plan_spec (ctx := ctx) cs fs.next fs ms s fs1 ms1 rfl hl1
  obtain ⟨ld, fs2, ms2, hfr, h⟩ := GenM.bind_ok h
  rw [fresh_run] at hfr; cases hfr
  obtain ⟨_, fs3, ms3, ht, h⟩ := GenM.bind_ok h
  rw [terminate_run] at ht; cases ht
  obtain ⟨_, fs4, ms4, hloop, h⟩ := GenM.bind_ok h
  rw [← Array.forIn_toList] at hloop
  obtain ⟨hn4, chunks, hb4, hlab4, hl4, -⟩ := chunks_spec gen cs (fun _ _ _ _ _ => False) Q hgen
    s.2.1.toList
    (fun e he => by have := (hplan.idx e he).2; revert this; cases cs.alts[e.2.2]? with
      | none => intro h; cases h
      | some a => intro _; exact (hplan.idx e he).1) _ _ _ _ hloop
  obtain ⟨_, fs5, ms5, hsb, h⟩ := GenM.bind_ok h
  rw [startBlock_run] at hsb; cases hsb
  have hdef : ∃ dB moreD, fs'.blocks = fs4.blocks.push dB ++ moreD.toArray ∧
      dB.label = "dflt" ++ toString fs1.next ∧ fs4.next ≤ fs'.next ∧
      LabelsIn fs4.next fs'.next moreD := by
    rcases hd : s.2.2 with _ | jd
    · rw [hd] at h
      simp only at h
      rw [terminate_run] at h; cases h
      exact ⟨{ label := "dflt" ++ toString fs1.next, args := [], ops := #[], term := .unreachable }, [],
        by simp, rfl, Nat.le_refl _, LabelsIn.nil _ _⟩
    · rw [hd] at h
      have hjd : jd < cs.alts.size := by
        have := hplan.dflt; rw [hd] at this; have h3 := this.1; omega
      simp only [dif_pos hjd] at h
      obtain ⟨hn, new, term, more, hb, hl, -⟩ := hgen jd hjd _ _ _ _ h
      exact ⟨_, more, hb, rfl, hn, hl⟩
  obtain ⟨dB, moreD, hbD, hlD, hnD, hlabD⟩ := hdef
  have hn3 : fs1.next + 1 ≤ fs4.next := hn4
  refine ⟨Nat.le_trans hn1 (Nat.le_trans (Nat.le_succ _) (Nat.le_trans hn3 hnD)),
    [], .switch tag (.i w) ("dflt" ++ toString fs1.next) (s.2.1.toList.map fun (k, l, _) => (k, l)),
    (chunks.flatMap fun c => c.1 :: c.2) ++ dB :: moreD, ?_, ?_, fun _ _ _ _ hp _ => hp.elim⟩
  · rw [hbD, hb4, hfs1]; simp [closeBlock]
  · have hheads : LabelsIn fs.next fs1.next (chunks.map (·.1)) :=
      LabelsIn.of_labels (by rw [List.map_map]; exact hlab4) hplan.nodup
        fun l hl => by obtain ⟨e, he, rfl⟩ := List.mem_map.mp hl; exact hplan.label e he
    have hd1 : LabelsIn fs1.next (fs1.next + 1) [dB] :=
      ⟨by simp, fun b hb => by
        simp only [List.mem_singleton] at hb; subst hb; rw [hlD]
        exact newName_fresh (by simp [DigitFree]) _⟩
    have := ((hheads.append hd1 (Nat.le_refl _) hn1 (Nat.le_succ _)).append
      (hl4.append hlabD (Nat.le_refl _) hn3 hnD) (Nat.le_refl _) (by omega) (by omega))
    refine this.perm ?_
    rw [List.append_assoc, List.singleton_append]
    refine (List.Perm.append_left _ (List.perm_middle.symm)).trans ?_
    rw [← List.append_assoc]
    exact (flat_perm chunks).symm.append_right _

/-- **The structure of `cases` on an object**: the tag computation, then the tail. -/
theorem objCases_struct (gen : Code .impure → GenM Unit) (cs : Cases .impure) (p : String)
    (Q : RuntimeValue → MemoryState → Prop)
    (hgen : ∀ (j : Nat) (h : j < cs.alts.size),
      CTriple ctx T call (gen cs.alts[j].getCode) (fun _ _ _ _ => False) Q) :
    CTriple ctx T call (objTag p >>= fun tg => casesTail gen cs tg 64) (fun _ _ _ _ => False) Q := by
  intro fs ms fs' ms' h
  obtain ⟨tg, fsT, msT, hT, h⟩ := GenM.bind_ok h
  rw [objTag_run] at hT; cases hT
  obtain ⟨hn, new, term, more, hb, hl, -⟩ :=
    casesTail_struct gen cs (nm "t" (fs.next + 11)) 64 Q hgen _ _ _ _ h
  let tagB := closeBlock (objTagState p fs) new term
  refine ⟨by simp only [objTagState] at hn; omega, tagOps p fs.next,
    .condBr (nm "v" (fs.next + 3)) (nm "sc" (fs.next + 4)) [] (nm "ob" (fs.next + 5)) [],
    [scBlock fs.next, obBlock p fs.next, tagB] ++ more, ?_, ?_, fun _ _ _ _ hp _ => hp.elim⟩
  · rw [hb]; simp [objTagState, closeBlock, tagB, scBlock, obBlock]
  · have hn' : fs.next + 12 ≤ fs'.next := hn
    have h3 : LabelsIn fs.next (fs.next + 12) [scBlock fs.next, obBlock p fs.next, tagB] := by
      refine ⟨?_, ?_⟩
      · simp only [List.map_cons, List.map_nil, scBlock, obBlock, tagB, closeBlock, objTagState]
        have e1 := nm_ne (i := fs.next + 4) (j := fs.next + 5) digitFree_sc digitFree_ob (by omega)
        have e2 := nm_ne (i := fs.next + 4) (j := fs.next + 6) digitFree_sc digitFree_tag (by omega)
        have e3 := nm_ne (i := fs.next + 5) (j := fs.next + 6) digitFree_ob digitFree_tag (by omega)
        simp [e1, e2, e3]
      · intro b hb'
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb'
        rcases hb' with rfl | rfl | rfl
        · exact ⟨"sc", fs.next + 4, digitFree_sc, by omega, by omega, rfl⟩
        · exact ⟨"ob", fs.next + 5, digitFree_ob, by omega, by omega, rfl⟩
        · exact ⟨"tag", fs.next + 6, digitFree_tag, by omega, by omega, rfl⟩
    exact h3.append hl (Nat.le_refl _) (by omega) hn'

/-! ## The structure of `genCode` -/

theorem ct_throw {e : CompileError} {P : List MBlock → Nat → Regs → MemoryState → Prop}
    {Q : RuntimeValue → MemoryState → Prop} : CTriple ctx T call (throw e : GenM Unit) P Q := by
  intro fs ms fs' ms' h; cases h

theorem ct_false {g : GenM Unit} {Q Q' : RuntimeValue → MemoryState → Prop}
    (h : CTriple ctx T call g (fun _ _ _ _ => False) Q) :
    CTriple ctx T call g (fun _ _ _ _ => False) Q' := CTriple.falsePre h Q'

theorem ct_bindS {α : Type} {g : GenM α} {k : α → GenM Unit} {Q : RuntimeValue → MemoryState → Prop}
    (hg : GenStraight ctx g) (hk : ∀ a, CTriple ctx T call (k a) (fun _ _ _ _ => False) Q) :
    CTriple ctx T call (g >>= k) (fun _ _ _ _ => False) Q :=
  CTriple.bind (Q' := fun _ _ _ _ _ => False) (fun _ => gs_triple hg _) hk

/-- The run of the parameter types of a join point leaves the state alone. -/
theorem mapM_rty_run_inv :
    ∀ {l : List (Param .impure)} {fs : FnState} {ms : ModState} {ps : List RTy} {fs' : FnState}
      {ms' : ModState}, (l.mapM fun p => rty p.type) ctx fs ms = .ok ((ps, fs'), ms') →
      fs' = fs ∧ ms' = ms ∧ l.mapM (fun p => rtyOf p.type) = .ok ps
  | [], fs, ms, ps, fs', ms', h => by
    simp only [List.mapM_nil] at h
    change Except.ok (([], fs), ms) = _ at h
    cases h; exact ⟨rfl, rfl, rfl⟩
  | p :: l, fs, ms, ps, fs', ms', h => by
    rw [List.mapM_cons] at h
    obtain ⟨t, fs1, ms1, h1, h2⟩ := GenM.bind_ok h
    unfold rty at h1
    cases ht : rtyOf p.type with
    | error e => rw [ht] at h1; cases h1
    | ok t' =>
      rw [ht] at h1
      have e1 : t = t' ∧ fs1 = fs ∧ ms1 = ms := by
        change Except.ok ((t', fs), ms) = _ at h1
        cases h1; exact ⟨rfl, rfl, rfl⟩
      obtain ⟨ts, fs2, ms2, h3, h4⟩ := GenM.bind_ok h2
      obtain ⟨e2, e3, hl⟩ := mapM_rty_run_inv h3
      have e4 : t :: ts = ps ∧ fs2 = fs' ∧ ms2 = ms' := by
        change Except.ok ((t :: ts, fs2), ms2) = _ at h4
        cases h4; exact ⟨rfl, rfl, rfl⟩
      refine ⟨by rw [← e4.2.1, e2, e1.2.1], by rw [← e4.2.2, e3, e1.2.2], ?_⟩
      rw [List.mapM_cons, ht, hl, ← e4.1, e1.1]; rfl

set_option maxHeartbeats 1000000 in
/-- **The structure of the generator's output for every code**: `genCode env c` has the
    structural part of a `CTriple` (it closes the current block once and adds blocks with fresh
    labels), i.e. every `CTriple` with a false precondition. The counted simulation uses exactly
    this for code that is not run (`CTripleJ.falsePre`). -/
theorem genCode_struct (Q : RuntimeValue → MemoryState → Prop) :
    ∀ (env : Compiler.Env) (c : Code .impure),
      CTriple ctx T call (genCode env c) (fun _ _ _ _ => False) Q
  | env, .let d k => by
    rw [genCode]
    refine CTriple.bind_read ?_
    dsimp only
    split
    · split
      · refine ct_bindS (gs_mapM (fun _ => by repeat gs_step) _) fun vs => ?_
        rw [bind_pure_unit]
        exact CTriple.br _ _ fun _ _ _ _ hp => hp.elim
      · exact ct_bindS (gs_rty _) fun bt => ct_bindS (genLet_straight _ _ _) fun v =>
          genCode_struct Q _ k
    · exact ct_bindS (gs_rty _) fun bt => ct_bindS (genLet_straight _ _ _) fun v =>
        genCode_struct Q _ k
  | env, .jp d k => by
    intro fs ms fs' ms' h0
    rw [genCode] at h0
    obtain ⟨l, fs1, ms1, hl, h1⟩ := GenM.bind_ok h0
    rw [fresh_run] at hl; cases hl
    obtain ⟨ps, fs1', ms1', hpsr, h2⟩ := GenM.bind_ok h1
    obtain ⟨e1, e2, hps⟩ := mapM_rty_run_inv hpsr
    subst e1; subst e2
    obtain ⟨u, fs2, ms2, hk, h3⟩ := GenM.bind_ok h2
    obtain ⟨names, fs3, ms3, hn, h4⟩ := GenM.bind_ok h3
    rw [mapM_fresh_run] at hn; cases hn
    obtain ⟨u', fs4, ms4, hsb, h⟩ := GenM.bind_ok h4
    rw [startBlock_run] at hsb; cases hsb
    let len := d.params.toList.length
    let l := "jp" ++ toString fs.next
    let pnames := (List.range' fs2.next len).map (nm "p")
    obtain ⟨hnK, newK, termK, moreK, hbK, hlK, -⟩ := genCode_struct Q _ k _ _ _ _ hk
    obtain ⟨hnB, newB, termB, moreB, hbB, hlB, -⟩ := genCode_struct Q _ d.value _ _ _ _ h
    let jpB : MBlock := MBlock.mk l (pnames.zip (ps.map RTy.mty)) (#[] ++ newB.toArray) termB
    refine ⟨?_, newK, termK, moreK ++ jpB :: moreB, ?_, ?_, fun _ _ _ _ hp _ => hp.elim⟩
    · simp only at hnK hnB ⊢; omega
    · rw [hbB]; simp only at hbK ⊢; rw [hbK]; simp [closeBlock, jpB, l, pnames, len]
    · simp only at hnK hlK hnB hlB ⊢
      have h1 : LabelsIn fs.next (fs.next + 1) [jpB] :=
        ⟨by simp, fun b hb => by simp only [List.mem_singleton] at hb; subst hb; exact newName_fresh digitFree_jp _⟩
      have := (h1.append hlK (Nat.le_refl _) (Nat.le_succ _) hnK).append hlB (by omega) (by omega) hnB
      refine this.perm ?_
      have := (List.perm_middle (a := jpB) (l₁ := moreK) (l₂ := moreB)).symm
      simpa using this
  | env, .jmp j args => by
    rw [genCode]
    split
    · dsimp only
      split
      · intro fs ms fs' ms' h
        obtain ⟨_, _, _, h1, _⟩ := GenM.bind_ok h
        cases h1
      · refine ct_bindS (gs_mapM (fun _ => by repeat gs_step) _) fun vs => ?_
        exact CTriple.br _ _ fun _ _ _ _ hp => hp.elim
    · exact ct_throw
  | env, .cases cs => by
    rw [genCode_cases]
    refine CTriple.bind_var fun st _ => ?_
    obtain ⟨x, t⟩ := st
    cases t with
    | u w => exact casesTail_struct _ cs x w Q fun j hj => genCode_struct Q env _
    | obj => exact objCases_struct _ cs x Q fun j hj => genCode_struct Q env _
  | env, .return x => by
    rw [genCode]
    refine ct_bindS (gs_var env x) fun st => ?_
    obtain ⟨v, t⟩ := st
    dsimp only
    refine CTriple.bind_read ?_
    refine ct_bindS (gs_coerce _ _ _) fun r => ?_
    exact CTriple.conseq (CTriple.ret r _ Q) (fun _ _ _ _ hp => hp.elim) (fun _ _ h => h)
  | env, .unreach _ => by
    rw [genCode]; exact CTriple.unreachable fun _ _ _ _ hp => hp
  | env, .uset x i y k _ => by
    rw [genCode]
    refine ct_bindS (gs_var env x) fun st => ?_
    obtain ⟨p, _⟩ := st
    dsimp only
    refine ct_bindS (gs_var env y) fun st' => ?_
    obtain ⟨v, t⟩ := st'
    dsimp only
    refine ct_bindS (gs_coerce _ _ _) fun c => ?_
    exact ct_bindS (gs_storeAt _ _ _ _) fun _ => genCode_struct Q env k
  | env, .sset x n off y ty k _ => by
    rw [genCode]
    refine ct_bindS (gs_var env x) fun st => ?_
    obtain ⟨p, _⟩ := st
    dsimp only
    refine ct_bindS (gs_var env y) fun st' => ?_
    obtain ⟨v, t⟩ := st'
    dsimp only
    refine ct_bindS (gs_rty _) fun rt => ?_
    split
    · split
      · exact ct_bindS (gs_addWidth _ _ _) fun _ => ct_bindS (gs_coerce _ _ _) fun _ =>
          ct_bindS (gs_storeAt _ _ _ _) fun _ => genCode_struct Q env k
      · exact ct_bindS (gs_coerce _ _ _) fun _ => ct_bindS (gs_storeAt _ _ _ _) fun _ =>
          genCode_struct Q env k
    · exact ct_throw
  | env, .inc x n cc pp k _ => by
    rw [genCode]
    refine ct_bindS (gs_var env x) fun st => ?_
    obtain ⟨p, t⟩ := st
    dsimp only
    split
    · split
      · exact ct_bindS (gs_constI _ _) fun _ => ct_bindS (gs_emit _) fun _ => genCode_struct Q env k
      · refine ct_bindS ?_ fun _ => genCode_struct Q env k
        repeat gs_step
    · exact genCode_struct Q env k
  | env, .dec x n cc pp o k _ => by
    rw [genCode]
    refine ct_bindS (gs_var env x) fun st => ?_
    obtain ⟨p, t⟩ := st
    dsimp only
    split
    · refine ct_bindS ?_ fun _ => genCode_struct Q env k
      repeat gs_step
    · exact genCode_struct Q env k
  | _, .fun _ _ p => nomatch p
  | env, .oset .. => by rw [genCode]; exact ct_throw
  | env, .setTag .. => by rw [genCode]; exact ct_throw
  | env, .del .. => by rw [genCode]; exact ct_throw
termination_by env c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (cases d; simp [FunDecl.value]; omega)
    | (have h1 := Array.sizeOf_getElem cs.alts _ ‹_›
       have h2 := Alt.sizeOf_getCode_lt cs.alts[‹Nat›]
       have h3 := Cases.sizeOf_alts_lt cs
       omega)

end PureVeir.Proof
