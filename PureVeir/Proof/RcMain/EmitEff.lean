module

public import PureVeir.Proof.GenStruct
public import PureVeir.Proof.RCPass
import all PureVeir.Compiler.RC
import all Lean.Compiler.LCNF.Basic

/-!
# What the generator does to the module state

The emitter threads one `ModState` (the names to compile, the companions, the widths) through the
declarations of a program. The generator never reads it.

* `MEff`, `applE`: the additions to the module state, as data.
* `Eff ctx g s`: every successful run of `g` makes a list of additions that does not depend on the
  module state, and gives the same output from every module state; its references and companions
  are exactly those of `s`.
* `effC c`: the references and companions in the code `c` (syntactic); `distC c`: in every `cases`
  the alternatives have distinct tags (the emitter skips a repeated one).
* `genCode_eff`: **`genCode` adds exactly `effC c`**. `compileDecl_eff`: the same for a declaration
  without self tail call.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler

/-! ## The additions -/

/-- An addition to the module state. -/
inductive MEff where
  | ref (f : Name)
  | clo (f : Name)
  | width (c : Name) (key w : Nat)

/-- The addition is a reference or a companion. -/
def MEff.isRef : MEff → Prop
  | .ref _ => True
  | .clo _ => True
  | .width .. => False

/-- The effect of an addition, as `addRef`, `addClo` and `addWidth`. -/
def MEff.app (s : ModState) : MEff → ModState
  | .ref f => if s.refs.contains f then s else { s with refs := s.refs.push f }
  | .clo f => if s.clos.contains f then s else { s with clos := s.clos.push f }
  | .width c key w =>
    if s.widths.any (·.1 == (c, key)) then s else { s with widths := s.widths.push ((c, key), w) }

def applE (l : List MEff) (s : ModState) : ModState := l.foldl MEff.app s

theorem applE_append (l l' : List MEff) (s : ModState) : applE (l ++ l') s = applE l' (applE l s) := by
  simp [applE]

theorem mem_applE_refs {f : Name} : ∀ {l : List MEff} {s : ModState},
    f ∈ (applE l s).refs ↔ f ∈ s.refs ∨ .ref f ∈ l
  | [], s => by simp [applE]
  | o :: l, s => by
    show f ∈ (applE l (o.app s)).refs ↔ _
    rw [mem_applE_refs]
    cases o with
    | ref g =>
      simp only [MEff.app]
      split
      · rename_i h
        have h : g ∈ s.refs := by simpa using h
        simp only [List.mem_cons, MEff.ref.injEq]
        constructor
        · rintro (h1 | h1)
          · exact .inl h1
          · exact .inr (.inr h1)
        · rintro (h1 | rfl | h1)
          · exact .inl h1
          · exact .inl h
          · exact .inr h1
      · simp [or_assoc]
    | clo g => simp only [MEff.app]; split <;> simp
    | width c k w => simp only [MEff.app]; split <;> simp

theorem mem_applE_clos {f : Name} : ∀ {l : List MEff} {s : ModState},
    f ∈ (applE l s).clos ↔ f ∈ s.clos ∨ .clo f ∈ l
  | [], s => by simp [applE]
  | o :: l, s => by
    show f ∈ (applE l (o.app s)).clos ↔ _
    rw [mem_applE_clos]
    cases o with
    | clo g =>
      simp only [MEff.app]
      split
      · rename_i h
        have h : g ∈ s.clos := by simpa using h
        simp only [List.mem_cons, MEff.clo.injEq]
        constructor
        · rintro (h1 | h1)
          · exact .inl h1
          · exact .inr (.inr h1)
        · rintro (h1 | rfl | h1)
          · exact .inl h1
          · exact .inl h
          · exact .inr h1
      · simp [or_assoc]
    | ref g => simp only [MEff.app]; split <;> simp
    | width c k w => simp only [MEff.app]; split <;> simp

/-- The names to compile only grow at the end. -/
theorem applE_refs_prefix : ∀ (l : List MEff) (s : ModState),
    s.refs.toList <+: (applE l s).refs.toList
  | [], s => List.prefix_refl _
  | o :: l, s => by
    refine List.IsPrefix.trans ?_ (applE_refs_prefix l (o.app s))
    cases o <;> simp only [MEff.app] <;> split <;> simp

theorem nodup_push {α : Type} {a : Array α} {x : α} (h : a.toList.Nodup) (hx : x ∉ a) :
    (a.push x).toList.Nodup := by
  rw [Array.toList_push, List.nodup_append]
  refine ⟨h, by simp, fun y hy z hz => ?_⟩
  simp only [List.mem_singleton] at hz
  subst hz
  rintro rfl
  exact hx (by simpa using hy)

theorem applE_refs_nodup : ∀ {l : List MEff} {s : ModState}, s.refs.toList.Nodup →
    (applE l s).refs.toList.Nodup
  | [], _, h => h
  | o :: l, s, h => by
    refine applE_refs_nodup (l := l) (s := o.app s) ?_
    cases o with
    | ref g =>
      simp only [MEff.app]
      split
      · exact h
      · rename_i hg
        exact nodup_push h fun hm => hg (by simpa using hm)
    | clo g => simp only [MEff.app]; split <;> exact h
    | width c k w => simp only [MEff.app]; split <;> exact h

/-! ## The effect of a generator -/

/-- **Every successful run of `g` makes additions that do not depend on the module state**, with
    the references and companions of `s`, and the run is the same from every module state. -/
def Eff (ctx : FnCtx) {α : Type} (g : GenM α) (s : List MEff) : Prop :=
  ∀ fs ms a fs' ms', g ctx fs ms = .ok ((a, fs'), ms') →
    ∃ l : List MEff, (∀ ms₂, g ctx fs ms₂ = .ok ((a, fs'), applE l ms₂)) ∧
      ∀ o : MEff, o.isRef → (o ∈ l ↔ o ∈ s)

variable {ctx : FnCtx}

/-- The final state is the one of the additions. -/
theorem Eff.final {α : Type} {g : GenM α} {ms ms' : ModState} {fs fs' : FnState} {a : α}
    {l : List MEff} (h : g ctx fs ms = .ok ((a, fs'), ms'))
    (hl : ∀ ms₂, g ctx fs ms₂ = .ok ((a, fs'), applE l ms₂)) : ms' = applE l ms := by
  have := hl ms
  rw [h] at this
  simp only [Except.ok.injEq, Prod.mk.injEq] at this
  exact this.2

theorem Eff.congr {α : Type} {g : GenM α} {s s' : List MEff} (h : Eff ctx g s)
    (hs : ∀ o : MEff, o.isRef → (o ∈ s ↔ o ∈ s')) : Eff ctx g s' := by
  intro fs ms a fs' ms' hr
  obtain ⟨l, h1, h2⟩ := h fs ms a fs' ms' hr
  exact ⟨l, h1, fun o ho => (h2 o ho).trans (hs o ho)⟩

theorem ef_pure {α : Type} (a : α) : Eff ctx (Pure.pure a : GenM α) [] := by
  intro fs ms a' fs' ms' h
  change Except.ok ((a, fs), ms) = _ at h
  cases h
  exact ⟨[], fun _ => rfl, fun _ _ => Iff.rfl⟩

/-- Bind, with a fact `R` on the result of the first run. -/
theorem ef_bindP {α β : Type} {g : GenM α} {f : α → GenM β} {s s' : List MEff} {R : α → Prop}
    (hg : Eff ctx g s) (hR : ∀ fs ms a fs' ms', g ctx fs ms = .ok ((a, fs'), ms') → R a)
    (hf : ∀ a, R a → Eff ctx (f a) s') : Eff ctx (g >>= f) (s ++ s') := by
  intro fs ms b fs'' ms'' h
  obtain ⟨a, fs', ms', h1, h2⟩ := GenM.bind_ok h
  obtain ⟨l, e1, m1⟩ := hg fs ms a fs' ms' h1
  obtain ⟨l', e2, m2⟩ := hf a (hR _ _ _ _ _ h1) fs' ms' b fs'' ms'' h2
  refine ⟨l ++ l', fun ms₂ => ?_, fun o ho => by simp [m1 o ho, m2 o ho]⟩
  change (do let ((a, fs'), ms') ← g ctx fs ms₂; f a ctx fs' ms') = _
  rw [e1 ms₂, applE_append]
  exact e2 _

theorem ef_bind {α β : Type} {g : GenM α} {f : α → GenM β} {s s' : List MEff}
    (hg : Eff ctx g s) (hf : ∀ a, Eff ctx (f a) s') : Eff ctx (g >>= f) (s ++ s') :=
  ef_bindP (R := fun _ => True) hg (fun _ _ _ _ _ _ => trivial) fun a _ => hf a

/-- Bind after a generator without references. -/
theorem ef_bind0 {α β : Type} {g : GenM α} {f : α → GenM β} {s : List MEff}
    (hg : Eff ctx g []) (hf : ∀ a, Eff ctx (f a) s) : Eff ctx (g >>= f) s :=
  ef_bind hg hf

/-- Bind before a generator without references. -/
theorem ef_bindR {α β : Type} {g : GenM α} {f : α → GenM β} {s : List MEff}
    (hg : Eff ctx g s) (hf : ∀ a, Eff ctx (f a) []) : Eff ctx (g >>= f) s :=
  (ef_bind hg hf).congr fun o _ => by simp

theorem ef_fresh (p : String) : Eff ctx (PureVeir.Compiler.fresh p) [] := by
  intro fs ms a fs' ms' h
  rw [fresh_run] at h
  cases h
  exact ⟨[], fun _ => rfl, fun _ _ => Iff.rfl⟩

theorem ef_emit (o : MOp) : Eff ctx (PureVeir.Compiler.emit o) [] := by
  intro fs ms a fs' ms' h
  change Except.ok (((), { fs with ops := fs.ops.push o }), ms) = _ at h
  cases h
  exact ⟨[], fun _ => rfl, fun _ _ => Iff.rfl⟩

theorem ef_terminate (t : MTerm) : Eff ctx (terminate t) [] := by
  intro fs ms a fs' ms' h
  rw [terminate_run] at h
  cases h
  exact ⟨[], fun _ => rfl, fun _ _ => Iff.rfl⟩

theorem ef_startBlock (l : String) (args : List MArg) : Eff ctx (startBlock l args) [] := by
  intro fs ms a fs' ms' h
  rw [startBlock_run] at h
  cases h
  exact ⟨[], fun _ => rfl, fun _ _ => Iff.rfl⟩

theorem ef_read : Eff ctx (MonadReader.read : GenM FnCtx) [] := by
  intro fs ms a fs' ms' h
  change Except.ok ((ctx, fs), ms) = _ at h
  cases h
  exact ⟨[], fun _ => rfl, fun _ _ => Iff.rfl⟩

theorem ef_bind_read {α : Type} {f : FnCtx → GenM α} {s : List MEff} (h : Eff ctx (f ctx) s) :
    Eff ctx ((MonadReader.read : GenM FnCtx) >>= f) s :=
  fun fs ms a fs' ms' hr => h fs ms a fs' ms' hr

theorem ef_throw {α : Type} (e : CompileError) (s : List MEff) : Eff ctx (throw e : GenM α) s := by
  intro fs ms a fs' ms' h
  cases h

theorem ef_throw_bind {α β : Type} (e : CompileError) (f : α → GenM β) (s : List MEff) :
    Eff ctx ((throw e : GenM α) >>= f) s := by
  intro fs ms a fs' ms' h
  cases h

theorem ef_addRef (f : Name) : Eff ctx (addRef f) [.ref f] := by
  intro fs ms a fs' ms' h
  change Except.ok (((), fs), MEff.app ms (.ref f)) = _ at h
  cases h
  exact ⟨[.ref f], fun _ => rfl, fun _ _ => Iff.rfl⟩

theorem ef_addClo (f : Name) : Eff ctx (addClo f) [.clo f] := by
  intro fs ms a fs' ms' h
  change Except.ok (((), fs), MEff.app ms (.clo f)) = _ at h
  cases h
  exact ⟨[.clo f], fun _ => rfl, fun _ _ => Iff.rfl⟩

theorem ef_addWidth (c : Name) (key w : Nat) : Eff ctx (addWidth c key w) [] := by
  intro fs ms a fs' ms' h
  change Except.ok (((), fs), MEff.app ms (.width c key w)) = _ at h
  cases h
  refine ⟨[.width c key w], fun _ => rfl, fun o ho => ?_⟩
  cases o with
  | ref _ => simp
  | clo _ => simp
  | width _ _ _ => exact ho.elim

theorem ef_ite {α : Type} {c : Prop} [Decidable c] {g₁ g₂ : GenM α} {s : List MEff}
    (h₁ : Eff ctx g₁ s) (h₂ : Eff ctx g₂ s) : Eff ctx (if c then g₁ else g₂) s := by
  split <;> assumption

/-- A loop whose body has the references `S a` for the element `a`. -/
theorem ef_forIn {α : Type} (S : α → List MEff) :
    ∀ (l : List α) {f : α → PUnit → GenM (ForInStep PUnit)},
      (∀ a, a ∈ l → Eff ctx (f a PUnit.unit) (S a)) →
      (∀ a fs ms r fs' ms', f a PUnit.unit ctx fs ms = .ok ((r, fs'), ms') → r = .yield PUnit.unit) →
      Eff ctx (forIn l PUnit.unit f) (l.flatMap S)
  | [], f, _, _ => by simp only [List.forIn_nil]; exact ef_pure _
  | a :: l, f, h, hy => by
    simp only [List.forIn_cons, List.flatMap_cons]
    refine ef_bindP (R := fun r => r = .yield PUnit.unit) (h a List.mem_cons_self) (hy a) fun r hr => ?_
    subst hr
    exact ef_forIn S l (fun a ha => h a (List.mem_cons_of_mem _ ha)) hy

theorem ef_forIn0 {α σ : Type} :
    ∀ (l : List α) (s : σ) {f : α → σ → GenM (ForInStep σ)}, (∀ a s, Eff ctx (f a s) []) →
      Eff ctx (forIn l s f) []
  | [], s, f, _ => by simp only [List.forIn_nil]; exact ef_pure s
  | a :: l, s, f, h => by
    simp only [List.forIn_cons]
    refine ef_bind0 (h a s) fun r => ?_
    cases r with
    | done b => exact ef_pure b
    | yield b => exact ef_forIn0 l b h

theorem ef_forIn'_list {α σ : Type} :
    ∀ (l : List α) (s : σ) {f : (a : α) → a ∈ l → σ → GenM (ForInStep σ)},
      (∀ a h s, Eff ctx (f a h s) []) → Eff ctx (forIn' l s f) []
  | [], s, f, _ => by simp only [List.forIn'_nil]; exact ef_pure s
  | a :: l, s, f, h => by
    simp only [List.forIn'_cons]
    refine ef_bind0 (h a (by simp) s) fun r => ?_
    cases r with
    | done b => exact ef_pure b
    | yield b => exact ef_forIn'_list l b fun a' h' s' => h a' _ s'

theorem ef_forIn'_range {σ : Type} (n : Nat) (s : σ)
    {f : (k : Nat) → k ∈ [0:n] → σ → GenM (ForInStep σ)} (h : ∀ k hk s, Eff ctx (f k hk s) []) :
    Eff ctx (forIn' [0:n] s f) [] := by
  rw [Std.Legacy.Range.forIn'_eq_forIn'_range']
  exact ef_forIn'_list _ s fun k hk s => h k _ s

theorem ef_forIn_range {σ : Type} (n : Nat) (s : σ) {f : Nat → σ → GenM (ForInStep σ)}
    (h : ∀ k s, Eff ctx (f k s) []) : Eff ctx (forIn [0:n] s f) [] := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact ef_forIn0 _ s h

theorem ef_forIn_array {α σ : Type} (l : Array α) (s : σ) {f : α → σ → GenM (ForInStep σ)}
    (h : ∀ a s, Eff ctx (f a s) []) : Eff ctx (forIn l s f) [] := by
  rw [← Array.forIn_toList]
  exact ef_forIn0 _ s h

theorem ef_mapM {α β : Type} {f : α → GenM β} (h : ∀ a, Eff ctx (f a) []) :
    ∀ l : List α, Eff ctx (l.mapM f) []
  | [] => by simp only [List.mapM_nil]; exact ef_pure _
  | a :: l => by
    simp only [List.mapM_cons]
    exact ef_bind0 (h a) fun b => ef_bind0 (ef_mapM h l) fun bs => ef_pure _

/-! ## The helpers of the generator -/

theorem ef_var (env : Compiler.Env) (x : FVarId) : Eff ctx (env.var x) [] := by
  unfold Compiler.Env.var
  split
  · exact ef_pure _
  · exact ef_throw _ _

/-- One step of a proof of `Eff … []` with the primitives. -/
syntax "ef_step0" : tactic
macro_rules
  | `(tactic| ef_step0) => `(tactic| first
      | exact ef_pure _
      | exact ef_fresh _
      | exact ef_emit _
      | exact ef_read
      | exact ef_throw _ _
      | exact ef_terminate _
      | exact ef_startBlock _ _
      | exact ef_addWidth _ _ _
      | exact ef_var _ _
      | refine ef_mapM (fun _ => ?_) _
      | refine ef_forIn'_range _ _ (fun _ _ _ => ?_)
      | refine ef_forIn_range _ _ (fun _ _ => ?_)
      | refine ef_forIn0 _ _ (fun _ _ => ?_)
      | refine ef_bind0 ?_ fun _ => ?_
      | refine ef_ite ?_ ?_
      | dsimp only
      | split)

theorem ef_constI (w : Nat) (v : Int) : Eff ctx (constI w v) [] := by
  unfold constI; repeat ef_step0

theorem ef_boxConst (k : Nat) : Eff ctx (boxConst k) [] := by
  unfold boxConst; repeat (first | with_reducible exact ef_constI _ _ | ef_step0)

theorem ef_allocObj (bytes tag other : Nat) : Eff ctx (allocObj bytes tag other) [] := by
  unfold allocObj; repeat (first | with_reducible exact ef_constI _ _ | ef_step0)

theorem ef_at_ (p : String) (off : Nat) : Eff ctx (at_ p off) [] := by
  unfold at_; repeat ef_step0

theorem ef_storeAt (v : String) (ty : MTy) (p : String) (off : Nat) :
    Eff ctx (storeAt v ty p off) [] := by
  unfold storeAt; repeat (first | with_reducible exact ef_at_ _ _ | ef_step0)

theorem ef_loadAt (ty : MTy) (p : String) (off : Nat) : Eff ctx (loadAt ty p off) [] := by
  unfold loadAt; repeat (first | with_reducible exact ef_at_ _ _ | ef_step0)

theorem ef_coerce (v : String) (src dst : RTy) : Eff ctx (coerce v src dst) [] := by
  unfold coerce
  repeat (first
    | with_reducible exact ef_constI _ _ | with_reducible exact ef_allocObj _ _ _
    | with_reducible exact ef_storeAt _ _ _ _ | with_reducible exact ef_loadAt _ _ _ | ef_step0)

theorem ef_argOf (env : Compiler.Env) (a : Arg .impure) : Eff ctx (argOf env a) [] := by
  unfold argOf; repeat (first | with_reducible exact ef_boxConst _ | ef_step0)

theorem ef_argAs (env : Compiler.Env) (a : Arg .impure) (t : RTy) : Eff ctx (argAs env a t) [] := by
  unfold argAs
  exact ef_bind0 (ef_argOf env a) fun x => by rcases x with ⟨v, s⟩; exact ef_coerce v s t

theorem ef_liftExcept {α : Type} (e : Except CompileError α) :
    Eff ctx (sigOf.liftExcept e) [] := by
  unfold sigOf.liftExcept; repeat ef_step0

theorem ef_sigOf (f : Name) : Eff ctx (sigOf f) [] := by
  unfold sigOf
  refine ef_bind0 ef_read fun c => ?_
  dsimp only
  split
  · split
    · exact ef_bind0 (ef_mapM (fun _ => ef_liftExcept _) _) fun _ =>
        ef_bind0 (ef_liftExcept _) fun _ => ef_pure _
    · exact ef_throw _ _
  · split
    · exact ef_pure _
    · split
      · exact ef_pure _
      · exact ef_ite (ef_throw _ _) (ef_throw _ _)

theorem ef_rty (ty : Expr) : Eff ctx (rty ty) [] := by
  unfold rty; repeat ef_step0

theorem ef_litOf (l : LitValue) (bt : RTy) : Eff ctx (litOf l bt) [] := by
  cases l <;> cases bt <;> simp only [litOf] <;>
    repeat (first
      | with_reducible exact ef_constI _ _ | with_reducible exact ef_boxConst _
      | with_reducible exact ef_coerce _ _ _ | ef_step0)

/-- One step of a proof of `Eff … []`: a primitive or a helper of the generator. -/
syntax "ef_step" : tactic
macro_rules
  | `(tactic| ef_step) => `(tactic| first
      | with_reducible exact ef_constI _ _
      | with_reducible exact ef_boxConst _
      | with_reducible exact ef_allocObj _ _ _
      | with_reducible exact ef_at_ _ _
      | with_reducible exact ef_storeAt _ _ _ _
      | with_reducible exact ef_loadAt _ _ _
      | with_reducible exact ef_coerce _ _ _
      | with_reducible exact ef_argOf _ _
      | with_reducible exact ef_argAs _ _ _
      | with_reducible exact ef_liftExcept _
      | with_reducible exact ef_sigOf _
      | with_reducible exact ef_rty _
      | with_reducible exact ef_litOf _ _
      | ef_step0)

theorem ef_genFvar (env : Compiler.Env) (f : FVarId) (args : Array (Arg .impure)) (bt : RTy) :
    Eff ctx (genFvar env f args bt) [] := by
  have h1 : Eff ctx (genFvarN env f args bt) [] := by
    unfold genFvarN
    refine ef_bind0 (ef_var env f) fun ct => ?_
    rcases ct with ⟨c, t⟩
    refine ef_bind0 (ef_coerce _ _ _) fun c => ?_
    refine ef_ite (ef_coerce _ _ _) ?_
    refine ef_bind0 (ef_forIn0 _ _ fun a xs => ?_) fun _ => ?_
    · unfold applyArgStep
      exact ef_bind0 (ef_argAs _ _ _) fun _ => ef_pure _
    · exact ef_bind0 (ef_fresh _) fun _ => ef_bind0 (ef_emit _) fun _ => ef_coerce _ _ _
  have h2 : Eff ctx (genFvarChain env f args bt) [] := by
    unfold genFvarChain
    refine ef_bind0 (ef_var env f) fun ct => ?_
    rcases ct with ⟨c, t⟩
    refine ef_bind0 (ef_coerce _ _ _) fun c => ?_
    refine ef_bind0 (ef_forIn_array _ _ fun a c => ?_) fun _ => ef_coerce _ _ _
    exact ef_bind0 (ef_argAs _ _ _) fun _ => ef_bind0 (ef_fresh _) fun _ =>
      ef_bind0 (ef_emit _) fun _ => ef_pure _
  intro fs ms a fs' ms' h
  unfold genFvar at h ⊢
  by_cases hN : ctx.applyN = true
  · simp only [hN, ite_true] at h ⊢; exact h1 fs ms a fs' ms' h
  · simp only [hN] at h ⊢; exact h2 fs ms a fs' ms' h

/-! ## The references of code -/

/-- The references and companions of a `let` value. -/
def effL : LetValue .impure → List MEff
  | .fap f _ _ => [.ref f]
  | .pap f _ _ => [.ref f, .clo f]
  | _ => []

/-- The references and companions of code. -/
def effC : Code .impure → List MEff
  | .let d k => effL d.value ++ effC k
  | .jp d k => effC k ++ effC d.value
  | .cases cs => cs.alts.attach.toList.flatMap fun ⟨a, _⟩ => effC a.getCode
  | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _ => effC k
  | _ => []
termination_by c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (cases d; simp [FunDecl.value]; omega)
    | (rename_i h; have := Array.sizeOf_lt_of_mem h; have := Alt.sizeOf_getCode_lt a
       have := Cases.sizeOf_alts_lt cs; omega)

/-- In every `cases` the alternatives have distinct tags, with at most one default. -/
def distC : Code .impure → Bool
  | .let _ k => distC k
  | .jp d k => distC k && distC d.value
  | .cases cs => decide (cs.alts.toList.map ctorTag?).Nodup &&
      cs.alts.attach.toList.all fun ⟨a, _⟩ => distC a.getCode
  | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _ => distC k
  | _ => true
termination_by c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (cases d; simp [FunDecl.value]; omega)
    | (rename_i h; have := Array.sizeOf_lt_of_mem h; have := Alt.sizeOf_getCode_lt a
       have := Cases.sizeOf_alts_lt cs; omega)

theorem mem_effC_cases {cs : Cases .impure} {o : MEff} :
    o ∈ effC (.cases cs) ↔ ∃ (j : Nat) (h : j < cs.alts.size), o ∈ effC cs.alts[j].getCode := by
  rw [effC]
  simp only [List.mem_flatMap]
  constructor
  · rintro ⟨⟨a, ha⟩, -, ho⟩
    obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.1 ha
    exact ⟨j, hj, ho⟩
  · rintro ⟨j, hj, ho⟩
    exact ⟨⟨cs.alts[j], by simp⟩, by simp, ho⟩

theorem distC_cases {cs : Cases .impure} (h : distC (.cases cs) = true) :
    (cs.alts.toList.map ctorTag?).Nodup ∧
      ∀ (j : Nat) (hj : j < cs.alts.size), distC cs.alts[j].getCode = true := by
  rw [distC] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨h.1, fun j hj => h.2 ⟨cs.alts[j], by simp⟩ (by simp)⟩

theorem genLet_eff (env : Compiler.Env) (v : LetValue .impure) (bt : RTy) :
    Eff ctx (genLet env v bt) (effL v) := by
  cases v with
  | fvar f args => simp only [genLet]; exact ef_genFvar env f args bt
  | fap f args =>
    simp only [genLet, effL]
    refine ef_bind0 (ef_sigOf f) fun s => ?_
    rcases s with ⟨ps, r⟩
    dsimp only
    split
    · exact ef_throw_bind _ _ _
    · refine ef_bind0 (ef_mapM (fun _ => by repeat ef_step) _) fun vs => ?_
      refine ef_bindR (ef_addRef f) fun _ => ?_
      repeat ef_step
  | pap f args =>
    simp only [genLet, effL]
    refine ef_bind0 (ef_sigOf f) fun s => ?_
    rcases s with ⟨ps, r⟩
    dsimp only
    split
    · exact ef_throw_bind _ _ _
    · refine ef_bind (s := [.ref f]) (s' := [.clo f]) (ef_addRef f) fun _ => ?_
      refine ef_bindR (ef_addClo f) fun _ => ?_
      repeat ef_step
  | _ => simp only [genLet, effL] <;> repeat ef_step

/-! ## `cases` -/

/-- The references of alternative `j`. -/
def effAlt (cs : Cases .impure) (j : Nat) : List MEff :=
  if h : j < cs.alts.size then effC cs.alts[j].getCode else []

theorem planBody_eff (cs : Cases .impure) (j : Nat) (hj : j ∈ [:cs.alts.size]) (s : PlanSt) :
    Eff ctx (planBody cs j hj s) [] := by
  unfold planBody
  dsimp only
  split
  · exact ef_ite (ef_bind0 (ef_fresh _) fun _ => ef_pure _) (ef_pure _)
  · exact ef_ite (ef_pure _) (ef_pure _)
  · exact ef_bind0 (ef_throw _ _) fun _ => ef_pure _

theorem casesTail_eff (gen : Code .impure → GenM Unit) (cs : Cases .impure) (tag : String) (w : Nat)
    (hd : (cs.alts.toList.map ctorTag?).Nodup)
    (hgen : ∀ (j : Nat) (h : j < cs.alts.size),
      Eff ctx (gen cs.alts[j].getCode) (effC cs.alts[j].getCode)) :
    Eff ctx (casesTail gen cs tag w) (effC (.cases cs)) := by
  unfold casesTail
  refine ef_bindP (s := []) (R := fun st => ∃ n₀ n, PlanInv cs n₀ cs.alts.size st n)
    (ef_forIn'_range _ _ fun j hj s => planBody_eff cs j hj s) ?_ fun st hst => ?_
  · intro fs ms a fs' ms' h
    exact ⟨_, _, (plan_spec (ctx := ctx) cs fs.next fs ms a fs' ms' rfl h).2.2.2⟩
  obtain ⟨n₀, n, hp⟩ := hst
  refine ef_bind0 (ef_fresh _) fun ld => ef_bind0 (ef_terminate _) fun _ => ?_
  have hloop : Eff ctx (forIn st.2.1 PUnit.unit (altStep gen cs))
      (st.2.1.toList.flatMap fun e => effAlt cs e.2.2) := by
    rw [← Array.forIn_toList]
    refine ef_forIn _ _ (fun e _ => ?_) fun e fs ms r fs' ms' h => ?_
    · unfold altStep effAlt
      refine ef_bind0 (ef_startBlock _ _) fun _ => ?_
      split
      · exact ef_bindR (hgen _ _) fun _ => ef_pure _
      · exact ef_pure _
    · unfold altStep at h
      obtain ⟨_, _, _, -, h⟩ := GenM.bind_ok h
      split at h
      · obtain ⟨_, _, _, -, h⟩ := GenM.bind_ok h
        rw [pure_run] at h; cases h; rfl
      · rw [pure_run] at h; cases h; rfl
  have hdef : Eff ctx (match st.2.2 with
      | some j => if h : j < cs.alts.size then gen cs.alts[j].getCode else pure ()
      | none => terminate .unreachable) ((st.2.2.map (effAlt cs)).getD []) := by
    cases st.2.2 with
    | none => exact ef_terminate _
    | some jd =>
      simp only [Option.map_some, Option.getD_some, effAlt]
      split
      · exact hgen _ _
      · exact ef_pure _
  refine (ef_bind hloop fun _ => ef_bind0 (ef_startBlock _ _) fun _ => hdef).congr fun o _ => ?_
  rw [mem_effC_cases, List.mem_append]
  have hinj : ∀ (i j : Nat) (hi : i < cs.alts.size) (hj : j < cs.alts.size),
      ctorTag? cs.alts[i] = ctorTag? cs.alts[j] → i = j := by
    intro i j hi hj he
    exact (List.getElem_inj (h₀ := by simpa using hi) (h₁ := by simpa using hj) hd).1 (by simpa using he)
  constructor
  · rintro (h | h)
    · obtain ⟨e, -, ho⟩ := List.mem_flatMap.1 h
      unfold effAlt at ho
      split at ho
      · exact ⟨_, ‹_›, ho⟩
      · cases ho
    · cases hs : st.2.2 with
      | none => rw [hs] at h; cases h
      | some jd =>
        rw [hs] at h
        simp only [Option.map_some, Option.getD_some, effAlt] at h
        split at h
        · exact ⟨_, ‹_›, h⟩
        · cases h
  · rintro ⟨j, hj, ho⟩
    have hg : cs.alts[j]? = some cs.alts[j] := by simp [hj]
    cases ht : ctorTag? cs.alts[j] with
    | some t =>
      left
      obtain ⟨e, he, het⟩ := hp.complete j hj t (by rw [hg, Option.bind_some, ht])
      obtain ⟨hlt, htag⟩ := hp.idx e he
      have hge : cs.alts[e.2.2]? = some cs.alts[e.2.2] := by simp [hlt]
      rw [hge, Option.bind_some, het] at htag
      have := hinj _ _ hlt hj (htag.trans ht.symm)
      refine List.mem_flatMap.2 ⟨e, he, ?_⟩
      unfold effAlt
      rw [this, dif_pos hj]; exact ho
    | none =>
      right
      have hdj : isDflt cs.alts[j] = true := by
        revert ht
        cases cs.alts[j] with
        | alt _ _ _ h => cases h
        | ctorAlt _ _ _ => intro ht; simp [ctorTag?] at ht
        | default _ => intro _; rfl
      have hdf := hp.dflt
      cases hs : st.2.2 with
      | none =>
        rw [hs] at hdf
        exact absurd (by rw [hg, Option.map_some, hdj]) (hdf j hj)
      | some jd =>
        rw [hs] at hdf
        obtain ⟨hlt, hdd, -⟩ := hdf
        have hge : cs.alts[jd]? = some cs.alts[jd] := by simp [hlt]
        rw [hge, Option.map_some, Option.some.injEq] at hdd
        have htd : ctorTag? cs.alts[jd] = none := by
          revert hdd
          cases cs.alts[jd] with
          | alt _ _ _ h => cases h
          | ctorAlt _ _ _ => intro h; simp [isDflt] at h
          | default _ => intro _; rfl
        have := hinj _ _ hlt hj (htd.trans ht.symm)
        simp only [Option.map_some, Option.getD_some, effAlt]
        rw [this, dif_pos hj]; exact ho

/-! ## `genCode` -/

theorem ef_objTag (p : String) : Eff ctx (objTag p) [] := by
  unfold objTag; repeat ef_step

/-- **`genCode` adds exactly the references and companions of the code**, and its output does not
    depend on the module state. -/
theorem genCode_eff (hloop : ctx.loop = none) :
    ∀ (env : Compiler.Env) (c : Code .impure), distC c = true → Eff ctx (genCode env c) (effC c)
  | env, .let d k, hd => by
    rw [distC] at hd
    rw [genCode, effC]
    refine ef_bind_read ?_
    dsimp only
    have key : Eff ctx (rty d.type >>= fun bt => genLet env d.value bt >>= fun v =>
        genCode (match d.value with
          | .ctor i _ _ => { ({ env with vars := env.vars.insert d.fvarId (v, bt) } : Compiler.Env) with
              ctors := ({ env with vars := env.vars.insert d.fvarId (v, bt) } : Compiler.Env).ctors.insert
                d.fvarId i.name }
          | _ => { env with vars := env.vars.insert d.fvarId (v, bt) }) k) (effL d.value ++ effC k) :=
      ef_bind0 (ef_rty _) fun bt => ef_bind (genLet_eff _ _ _) fun v => genCode_eff hloop _ k hd
    split
    · rename_i heq
      exact absurd (congrArg (·.2.2) heq) (by simp [hloop])
    · exact key
  | env, .jp d k, hd => by
    rw [distC, Bool.and_eq_true] at hd
    rw [genCode, effC]
    refine ef_bind0 (ef_fresh _) fun l => ef_bind0 (ef_mapM (fun _ => ef_rty _) _) fun ps => ?_
    refine ef_bind (genCode_eff hloop _ k hd.1) fun _ => ?_
    exact ef_bind0 (ef_mapM (fun _ => ef_fresh _) _) fun names => ef_bind0 (ef_startBlock _ _) fun _ =>
      genCode_eff hloop _ d.value hd.2
  | env, .jmp j args, _ => by
    rw [genCode, effC]
    · repeat ef_step
    all_goals simp
  | env, .cases cs, hd => by
    obtain ⟨h1, h2⟩ := distC_cases hd
    rw [genCode_cases]
    refine ef_bind0 (ef_var _ _) fun st => ?_
    obtain ⟨x, t⟩ := st
    cases t with
    | u w => exact casesTail_eff _ cs x w h1 fun j hj => genCode_eff hloop env _ (h2 j hj)
    | obj => exact ef_bind0 (ef_objTag _) fun tg =>
        casesTail_eff _ cs tg 64 h1 fun j hj => genCode_eff hloop env _ (h2 j hj)
  | env, .return x, _ => by
    rw [genCode, effC]
    · repeat ef_step
    all_goals simp
  | env, .unreach _, _ => by
    rw [genCode, effC]
    · exact ef_terminate _
    all_goals simp
  | env, .uset x i y k _, hd => by
    rw [distC] at hd
    rw [genCode, effC]
    refine ef_bind0 (ef_var _ _) fun st => ?_
    refine ef_bind0 (ef_var _ _) fun st' => ?_
    exact ef_bind0 (ef_coerce _ _ _) fun _ => ef_bind0 (ef_storeAt _ _ _ _) fun _ =>
      genCode_eff hloop env k hd
  | env, .sset x n off y ty k _, hd => by
    rw [distC] at hd
    rw [genCode, effC]
    refine ef_bind0 (ef_var _ _) fun st => ?_
    refine ef_bind0 (ef_var _ _) fun st' => ?_
    refine ef_bind0 (ef_rty _) fun rt => ?_
    have key : ∀ w : Nat, Eff ctx (coerce st'.1 st'.2 (.u w) >>= fun v =>
        storeAt v (.i w) st.1 (ctorScalarOff n off) >>= fun _ => genCode env k) (effC k) := fun w =>
      ef_bind0 (ef_coerce _ _ _) fun _ => ef_bind0 (ef_storeAt _ _ _ _) fun _ =>
        genCode_eff hloop env k hd
    dsimp only
    split
    · split
      · exact ef_bind0 (ef_addWidth _ _ _) fun _ => key _
      · exact key _
    · exact ef_throw _ _
  | env, .inc x n cc pp k _, hd => by
    rw [distC] at hd
    rw [genCode, effC]
    refine ef_bind0 (ef_var _ _) fun st => ?_
    dsimp only
    split
    · split
      · exact ef_bind0 (ef_constI _ _) fun _ => ef_bind0 (ef_emit _) fun _ => genCode_eff hloop env k hd
      · refine ef_bind0 ?_ fun _ => genCode_eff hloop env k hd
        repeat ef_step
    · exact genCode_eff hloop env k hd
  | env, .dec x n cc pp o k _, hd => by
    rw [distC] at hd
    rw [genCode, effC]
    refine ef_bind0 (ef_var _ _) fun st => ?_
    dsimp only
    split
    · refine ef_bind0 ?_ fun _ => genCode_eff hloop env k hd
      repeat ef_step
    · exact genCode_eff hloop env k hd
  | _, .fun _ _ p, _ => nomatch p
  | env, .oset .., _ => by rw [genCode]; exact ef_throw _ _
  | env, .setTag .., _ => by rw [genCode]; exact ef_throw _ _
  | env, .del .., _ => by rw [genCode]; exact ef_throw _ _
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

/-! ## Declarations and companions -/

theorem runFn_eff {ms ms' : ModState} {params : List MArg} {g : GenM Unit} {s : List MEff}
    {blocks : List MBlock} (hg : Eff ctx g s) (h : runFn ctx ms params g = .ok (blocks, ms')) :
    ∃ l : List MEff, ms' = applE l ms ∧ (∀ o : MEff, o.isRef → (o ∈ l ↔ o ∈ s)) ∧
      ∀ ms₂, runFn ctx ms₂ params g = .ok (blocks, applE l ms₂) := by
  change (do let ((_, fs), ms) ← g ctx { curArgs := params } ms; pure (fs.blocks.toList, ms)) = _ at h
  cases hr : g ctx { curArgs := params } ms with
  | error e => rw [hr] at h; cases h
  | ok r =>
    obtain ⟨⟨a, fs⟩, ms1⟩ := r
    rw [hr] at h
    obtain ⟨l, h1, h2⟩ := hg _ _ _ _ _ hr
    have hf := Eff.final hr h1
    change Except.ok (fs.blocks.toList, ms1) = _ at h
    cases h
    refine ⟨l, hf, h2, fun ms₂ => ?_⟩
    change (do let ((_, fs), ms) ← g ctx { curArgs := params } ms₂; pure (fs.blocks.toList, ms)) = _
    rw [h1 ms₂]; rfl

/-- **The compilation of a declaration does not depend on the module state**, and adds exactly
    the references and companions of its body. -/
theorem compileDecl_eff {P : IProg} {ms ms' : ModState} {d : Decl .impure} {N : Bool} {fn : MFunc}
    {b : Code .impure} (hv : d.value = .code b) (hself : hasSelfTail d.name b = false)
    (hd : distC b = true) (h : Compiler.compileDecl P ms d N = .ok (fn, ms')) :
    ∃ l : List MEff, ms' = applE l ms ∧ (∀ o : MEff, o.isRef → (o ∈ l ↔ o ∈ effC b)) ∧
      ∀ ms₂, Compiler.compileDecl P ms₂ d N = .ok (fn, applE l ms₂) := by
  unfold Compiler.compileDecl at h ⊢
  simp only [hv, hself, bind, Except.bind, pure, Except.pure] at h ⊢
  split at h
  · cases h
  rename_i ps hps
  split at h
  · cases h
  rename_i r hr
  split at h
  · cases h
  rename_i v hrun
  obtain ⟨blocks, ms1⟩ := v
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨l, h1, h2, h3⟩ := runFn_eff (s := effC b)
    (ef_bind0 (ef_mapM (fun _ => ef_fresh _) _) fun names => genCode_eff rfl _ b hd) hrun
  refine ⟨l, h1, h2, fun ms₂ => ?_⟩
  split
  · rename_i e he
    exact absurd (he.symm.trans (h3 ms₂)) (by simp)
  · rename_i v hv'
    have := hv'.symm.trans (h3 ms₂)
    cases this
    rfl

/-- The compilation of a companion adds no reference and no companion. -/
theorem compileClo_eff {P : IProg} {ms ms' : ModState} {f : Name} {fn : MFunc}
    (h : Compiler.compileClo P ms f = .ok (fn, ms')) :
    ∃ l : List MEff, ms' = applE l ms ∧ (∀ o : MEff, o.isRef → o ∉ l) ∧
      ∀ ms₂, Compiler.compileClo P ms₂ f = .ok (fn, applE l ms₂) := by
  unfold Compiler.compileClo at h ⊢
  simp only [bind, Except.bind, pure, Except.pure] at h ⊢
  split at h
  · cases h
  rename_i v hrun
  obtain ⟨blocks, ms1⟩ := v
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨l, h1, h2, h3⟩ := runFn_eff (s := []) (by repeat ef_step) hrun
  exact ⟨l, h1, fun o ho hm => by simpa using (h2 o ho).1 hm, fun ms₂ => by rw [h3 ms₂]⟩

end PureVeir.Proof.RcMain
