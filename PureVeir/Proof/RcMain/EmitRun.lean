module

public import PureVeir.Proof.RcMain.EmitEff
public import PureVeir.Proof.RcMain.EmitLit
import all PureVeir.Compiler.RC
import all Lean.Compiler.LCNF.Basic

/-!
# The worklist of `compileProg`

`compileProg P roots` compiles the names of `ms.refs`, which compilation extends, in at most
`maxNames` steps. With names left after that it reports an error, so a successful run did all
names; `RunE` still has the bound as a second case, which no longer occurs.

* `WInv`: after `i` steps the first `i` names are done, each with its function (`Comp`); the
  references of the compiled bodies are among the names, and every name is a root or a reference
  of a compiled body; the names are distinct.
* `compileProg_run`: a successful run ends the first loop with all names done, or after `maxNames`
  steps; the functions of the module are those of the names, of the companions, and functions of
  fixed names (`auxNames`). The same for the counted emitter is `compileProgRC_run` (`GateP.lean`).
-/

@[expose] public section

namespace PureVeir.Proof.RcMain

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler

/-! ## Loops in `Except` -/

theorem ex_bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

/-- The invariant `I k` of a loop that can stop with `Q`. -/
theorem ex_forIn_inv {ε α σ : Type} (I : Nat → σ → Prop) (Q : σ → Prop) {f : α → σ → Except ε (ForInStep σ)}
    (hstep : ∀ k a s r, I k s → f a s = .ok r →
      match r with
      | .yield s' => I (k + 1) s'
      | .done s' => Q s') :
    ∀ (l : List α) (k : Nat) (s s' : σ), I k s → forIn l s f = .ok s' → Q s' ∨ I (k + l.length) s'
  | [], k, s, s', hi, h => by
    simp only [List.forIn_nil] at h
    cases h; exact .inr hi
  | a :: l, k, s, s', hi, h => by
    simp only [List.forIn_cons] at h
    obtain ⟨r, h1, h2⟩ := ex_bind_ok h
    have := hstep k a s r hi h1
    cases r with
    | done b => cases h2; exact .inl this
    | yield b =>
      have := ex_forIn_inv I Q hstep l (k + 1) b s' this h2
      rw [List.length_cons, show k + (l.length + 1) = k + 1 + l.length by omega]
      exact this

/-- A loop over a list that always continues, with a relation to the elements passed. -/
theorem ex_forIn_list {ε α σ : Type} (I : List α → σ → Prop) {f : α → σ → Except ε (ForInStep σ)}
    (hstep : ∀ pre a s r, I pre s → f a s = .ok r → ∃ s', r = .yield s' ∧ I (pre ++ [a]) s') :
    ∀ (l pre : List α) (s s' : σ), I pre s → forIn l s f = .ok s' → I (pre ++ l) s'
  | [], pre, s, s', hi, h => by
    simp only [List.forIn_nil] at h
    cases h; simpa using hi
  | a :: l, pre, s, s', hi, h => by
    simp only [List.forIn_cons] at h
    obtain ⟨r, h1, h2⟩ := ex_bind_ok h
    obtain ⟨b, rfl, hb⟩ := hstep pre a s r hi h1
    have := ex_forIn_list I hstep l (pre ++ [a]) b s' hb h2
    simpa using this

/-! ## The invariant -/

/-- `fn` is the function the first loop emits for the name `f`. -/
def Comp (P : IProg) (f : Name) (fn : MFunc) : Prop :=
  (∃ d ms ms', P.decl? f = some d ∧ Compiler.compileDecl P ms d false = .ok (fn, ms')) ∨
  (P.decl? f = none ∧ (builtinSig f).isSome = true ∧ compileBuiltin P f = .ok fn) ∨
  (P.decl? f = none ∧ (builtinSig f).isSome = false ∧ (realCall? f).isSome = true)

/-- The declarations at the names of `S` have code without self tail call, with distinct
    alternatives in every `cases`, and their references are in `S`. -/
structure ProgE (S : Name → Prop) (P : IProg) : Prop where
  code : ∀ f d, S f → P.decl? f = some d → ∃ b, d.value = .code b ∧ hasSelfTail d.name b = false ∧
    distC b = true ∧ ∀ g, .ref g ∈ effC b → S g

/-- The state of the first loop after `i` names. -/
structure WInv (P : IProg) (roots : List Name) (S : Name → Prop) (ms : ModState) (don : Array Name)
    (funcs : Array MFunc) (i : Nat) : Prop where
  le : i ≤ ms.refs.size
  nodup : ms.refs.toList.Nodup
  roots : ∀ r ∈ roots, r ∈ ms.refs
  inS : ∀ f ∈ ms.refs, S f
  done : ∀ (j : Nat) (h : j < ms.refs.size), j < i → ms.refs[j] ∈ don
  sub : ∀ f ∈ don, f ∈ ms.refs
  comp : ∀ f ∈ don, ∃ fn ∈ funcs, Comp P f fn
  funcs : ∀ fn ∈ funcs, ∃ f ∈ don, Comp P f fn
  refs : ∀ f d b, f ∈ don → P.decl? f = some d → d.value = .code b →
    (∀ g, .ref g ∈ effC b → g ∈ ms.refs) ∧ ∀ g, .clo g ∈ effC b → g ∈ ms.clos
  clos : ∀ g ∈ ms.clos, ∃ f d b, f ∈ don ∧ P.decl? f = some d ∧ d.value = .code b ∧ .clo g ∈ effC b

variable {P : IProg} {roots : List Name} {S : Name → Prop}

theorem WInv.init (hS : ∀ r ∈ roots, S r) (hn : roots.Nodup) :
    WInv P roots S { refs := roots.toArray } #[] #[] 0 where
  le := Nat.zero_le _
  nodup := by simpa using hn
  roots r hr := by simpa using hr
  inS f hf := hS f (by simpa using hf)
  done j h hj := absurd hj (Nat.not_lt_zero _)
  sub f hf := by simp at hf
  comp f hf := by simp at hf
  funcs fn hf := by simp at hf
  refs f d b hf := by simp at hf
  clos g hg := by simp at hg

/-- One name whose module state does not change. -/
theorem WInv.stepB {ms : ModState} {don : Array Name} {funcs : Array MFunc} {i : Nat}
    (h : WInv P roots S ms don funcs i) (hi : i < ms.refs.size) {fn : MFunc}
    (hd : P.decl? ms.refs[i] = none) (hc : Comp P ms.refs[i] fn) :
    WInv P roots S ms (don.push ms.refs[i]) (funcs.push fn) (i + 1) where
  le := hi
  nodup := h.nodup
  roots := h.roots
  inS := h.inS
  done j hj hji := by
    rcases Nat.lt_succ_iff_lt_or_eq.1 hji with hlt | rfl
    · exact Array.mem_push.2 (.inl (h.done j hj hlt))
    · exact Array.mem_push.2 (.inr rfl)
  sub f hf := by
    rcases Array.mem_push.1 hf with hf | rfl
    · exact h.sub f hf
    · simp
  comp f hf := by
    rcases Array.mem_push.1 hf with hf | rfl
    · obtain ⟨fn', h1, h2⟩ := h.comp f hf
      exact ⟨fn', Array.mem_push.2 (.inl h1), h2⟩
    · exact ⟨fn, Array.mem_push.2 (.inr rfl), hc⟩
  funcs fn' hf := by
    rcases Array.mem_push.1 hf with hf | rfl
    · obtain ⟨f, h1, h2⟩ := h.funcs fn' hf
      exact ⟨f, Array.mem_push.2 (.inl h1), h2⟩
    · exact ⟨_, Array.mem_push.2 (.inr rfl), hc⟩
  refs f d b hf hdf hv := by
    rcases Array.mem_push.1 hf with hf | rfl
    · exact h.refs f d b hf hdf hv
    · rw [hd] at hdf; cases hdf
  clos g hg := by
    obtain ⟨f, d, b, h1, h2⟩ := h.clos g hg
    exact ⟨f, d, b, Array.mem_push.2 (.inl h1), h2⟩

/-- One declaration. -/
theorem WInv.stepD {ms ms' : ModState} {don : Array Name} {funcs : Array MFunc} {i : Nat}
    (hP : ProgE S P) (h : WInv P roots S ms don funcs i) (hi : i < ms.refs.size) {d : Decl .impure}
    {fn : MFunc} (hd : P.decl? ms.refs[i] = some d)
    (hc : Compiler.compileDecl P ms d false = .ok (fn, ms')) :
    WInv P roots S ms' (don.push ms.refs[i]) (funcs.push fn) (i + 1) := by
  obtain ⟨b, hv, hself, hdist, hsub⟩ := hP.code _ d (h.inS _ (by simp)) hd
  obtain ⟨l, rfl, hl, -⟩ := compileDecl_eff hv hself hdist hc
  have hpre := applE_refs_prefix l ms
  have hsz : ms.refs.size ≤ (applE l ms).refs.size := by simpa using hpre.length_le
  have hget : ∀ (j : Nat) (hj : j < ms.refs.size) (hj' : j < (applE l ms).refs.size),
      (applE l ms).refs[j] = ms.refs[j] := by
    intro j hj hj'
    have := hpre.getElem (i := j) (by simpa using hj)
    simpa using this.symm
  have hcomp : Comp P ms.refs[i] fn := .inl ⟨d, ms, _, hd, hc⟩
  have hold : ∀ f ∈ ms.refs, f ∈ (applE l ms).refs := fun f hf => mem_applE_refs.2 (.inl hf)
  refine
    { le := Nat.lt_of_lt_of_le hi hsz
      nodup := applE_refs_nodup h.nodup
      roots := fun r hr => hold _ (h.roots r hr)
      inS := fun f hf => ?_
      done := fun j hj hji => ?_
      sub := fun f hf => ?_
      comp := fun f hf => ?_
      funcs := fun fn' hf => ?_
      refs := fun f d' b' hf hdf hv' => ?_
      clos := fun g hg => ?_ }
  · rcases mem_applE_refs.1 hf with hf | hf
    · exact h.inS f hf
    · exact hsub f ((hl (.ref f) trivial).1 hf)
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hji with hlt | rfl
    · rw [hget j (by omega) hj]
      exact Array.mem_push.2 (.inl (h.done j (by omega) hlt))
    · rw [hget j hi hj]; exact Array.mem_push.2 (.inr rfl)
  · rcases Array.mem_push.1 hf with hf | rfl
    · exact hold _ (h.sub f hf)
    · exact hold _ (by simp)
  · rcases Array.mem_push.1 hf with hf | rfl
    · obtain ⟨fn', h1, h2⟩ := h.comp f hf
      exact ⟨fn', Array.mem_push.2 (.inl h1), h2⟩
    · exact ⟨fn, Array.mem_push.2 (.inr rfl), hcomp⟩
  · rcases Array.mem_push.1 hf with hf | rfl
    · obtain ⟨f, h1, h2⟩ := h.funcs fn' hf
      exact ⟨f, Array.mem_push.2 (.inl h1), h2⟩
    · exact ⟨_, Array.mem_push.2 (.inr rfl), hcomp⟩
  · rcases Array.mem_push.1 hf with hf | rfl
    · obtain ⟨h1, h2⟩ := h.refs f d' b' hf hdf hv'
      exact ⟨fun g hg => hold _ (h1 g hg), fun g hg => mem_applE_clos.2 (.inl (h2 g hg))⟩
    · rw [hd] at hdf; cases hdf
      rw [hv] at hv'; cases hv'
      exact ⟨fun g hg => mem_applE_refs.2 (.inr ((hl (.ref g) trivial).2 hg)),
        fun g hg => mem_applE_clos.2 (.inr ((hl (.clo g) trivial).2 hg))⟩
  · rcases mem_applE_clos.1 hg with hg | hg
    · obtain ⟨f, d', b', h1, h2⟩ := h.clos g hg
      exact ⟨f, d', b', Array.mem_push.2 (.inl h1), h2⟩
    · exact ⟨_, d, b, Array.mem_push.2 (.inr rfl), hd, hv, (hl (.clo g) trivial).1 hg⟩

/-- A name that is already done: impossible, the names are distinct; the step changes nothing. -/
theorem WInv.skip {ms : ModState} {don : Array Name} {funcs : Array MFunc} {i : Nat}
    (h : WInv P roots S ms don funcs i) (hi : i < ms.refs.size) (hm : ms.refs[i] ∈ don) :
    WInv P roots S ms don funcs (i + 1) :=
  { h with
    le := hi
    done := fun j hj hji => by
      rcases Nat.lt_succ_iff_lt_or_eq.1 hji with hlt | rfl
      · exact h.done j hj hlt
      · exact hm }

/-! ## The functions of the module -/

/-- The names of the functions that `compileProg` and `compileProgRC` add. -/
def auxNames : List String :=
  ["pg_alloc", "pg_unsupported", "pg_arr_inc", "pg_inc", "pg_dec", "pg_free"] ++
    rtExterns.map (·.name) ++ realExterns.map (·.name)

/-- What a successful run of `compileProg` gives: the final state `ms`, `don` of the first loop,
    and the functions by kind. -/
structure RunE (P : IProg) (roots : List Name) (S : Name → Prop) (ap : MFunc) (funcs : List MFunc) :
    Prop where
  ex : ∃ (ms : ModState) (don : Array Name) (fs : Array MFunc) (i : Nat),
    WInv P roots S ms don fs i ∧ (ms.refs.size ≤ i ∨ i = maxNames) ∧
    (∀ fn ∈ fs, fn ∈ funcs) ∧
    (∀ g ∈ ms.clos, ∃ fn ∈ funcs, ∃ ms₁ ms₂, compileClo P ms₁ g = .ok (fn, ms₂)) ∧
    ap ∈ funcs ∧
    ∀ fn ∈ funcs, fn ∈ fs ∨ (∃ g ∈ ms.clos, ∃ ms₁ ms₂, compileClo P ms₁ g = .ok (fn, ms₂)) ∨
      fn = ap ∨ fn.name ∈ auxNames

/-- A companion needs no further companion. -/
theorem compileClo_clos {ms ms' : ModState} {f : Name} {fn : MFunc} (h : compileClo P ms f = .ok (fn, ms')) :
    ms'.clos = ms.clos := by
  obtain ⟨l, rfl, hl, -⟩ := compileClo_eff h
  clear h
  induction l generalizing ms with
  | nil => rfl
  | cons o l ih =>
    have ho := fun hr => hl o hr List.mem_cons_self
    refine (ih (ms := o.app ms) fun o' h' hm => hl o' h' (List.mem_cons_of_mem _ hm)).trans ?_
    cases o with
    | ref f => exact absurd trivial ho
    | clo f => exact absurd trivial ho
    | width c key w => simp only [MEff.app]; split <;> rfl

/-- `RunE`, with the list `cs` of the names whose companions the module has. -/
structure RunC (P : IProg) (roots : List Name) (S : Name → Prop) (ap : MFunc) (funcs : List MFunc) (cs : List Name) :
    Prop where
  ex : ∃ (ms : ModState) (don : Array Name) (fs : Array MFunc) (i : Nat),
    WInv P roots S ms don fs i ∧ (ms.refs.size ≤ i ∨ i = maxNames) ∧
    (∀ fn ∈ fs, fn ∈ funcs) ∧
    (∀ g ∈ ms.clos, ∃ fn ∈ funcs, ∃ ms₁ ms₂, compileClo P ms₁ g = .ok (fn, ms₂)) ∧
    ap ∈ funcs ∧
    (∀ fn ∈ funcs, fn ∈ fs ∨ (∃ g ∈ ms.clos, ∃ ms₁ ms₂, compileClo P ms₁ g = .ok (fn, ms₂)) ∨
      fn = ap ∨ fn.name ∈ auxNames) ∧ cs = ms.clos.toList

theorem RunC.toE {ap : MFunc} {funcs : List MFunc} {cs : List Name} (h : RunC P roots S ap funcs cs) :
    RunE P roots S ap funcs := by
  obtain ⟨ms, don, fs, i, h1, h2, h3, h4, h5, h6, -⟩ := h
  exact ⟨ms, don, fs, i, h1, h2, h3, h4, h5, h6⟩

/-- The body of the loops that add the externals the functions call. -/
theorem externs_run {E : List MFunc} {c : MFunc → Bool} {s s' : Array MFunc}
    (h : forIn E s (fun e s => if c e = true then (pure (.yield (s.push e)) : Except CompileError _)
      else pure (.yield s)) = .ok s') :
    (∀ fn ∈ s, fn ∈ s') ∧ ∀ fn ∈ s', fn ∈ s ∨ fn ∈ E := by
  have := ex_forIn_list (fun (pre : List MFunc) (t : Array MFunc) =>
    (∀ fn ∈ s, fn ∈ t) ∧ ∀ fn ∈ t, fn ∈ s ∨ fn ∈ pre) (fun pre a t r hi hr => by
      split at hr
      · cases hr
        refine ⟨_, rfl, fun fn hf => Array.mem_push.2 (.inl (hi.1 fn hf)), fun fn hf => ?_⟩
        rcases Array.mem_push.1 hf with hf | rfl
        · exact (hi.2 fn hf).imp id (List.mem_append_left _)
        · exact .inr (by simp)
      · cases hr
        exact ⟨_, rfl, hi.1, fun fn hf => (hi.2 fn hf).imp id (List.mem_append_left _)⟩)
    E [] s s' ⟨fun _ h => h, fun _ h => .inl h⟩ h
  simpa using this

/-- `compileProg_run`, with the companions that the result lists. -/
theorem compileProg_runC (hP : ProgE S P) (hS : ∀ r ∈ roots, S r) (hn : roots.Nodup) {C : Compiled}
    (h : compileProg P roots false false = .ok C) :
    ∃ ap cs, applyFn P = .ok ap ∧ RunC P roots S ap C.module.funcs cs ∧
      C.clos.map (·.1) = cs.map fun g => mangle (nameStr g) ++ "._clo" := by
  unfold compileProg at h
  simp only [Bool.false_eq_true, ite_false] at h
  obtain ⟨⟨ms, don, fs, i⟩, hw, h⟩ := ex_bind_ok h
  dsimp only at h
  split at h
  · cases h
  obtain ⟨⟨ms2, fs2, ars⟩, hclo, h⟩ := ex_bind_ok h
  obtain ⟨ap, hap, h⟩ := ex_bind_ok h
  obtain ⟨fs3, he1, h⟩ := ex_bind_ok h
  obtain ⟨fs4, he2, h⟩ := ex_bind_ok h
  refine ⟨ap, ms.clos.toList, hap, ?_⟩
  -- the first loop
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hw
  have hI := ex_forIn_inv
    (fun k (s : ModState × Array Name × Array MFunc × Nat) =>
      s.2.2.2 = k ∧ WInv P roots S s.1 s.2.1 s.2.2.1 s.2.2.2)
    (fun s => WInv P roots S s.1 s.2.1 s.2.2.1 s.2.2.2 ∧ s.1.refs.size ≤ s.2.2.2)
    (by
      rintro k _ ⟨ms, don, fs, i⟩ r ⟨rfl, hi⟩ hr
      dsimp only at hi hr ⊢
      split at hr
      · rename_i hlt
        split at hr
        · rename_i hm
          cases hr
          exact ⟨rfl, hi.skip hlt (by simpa using hm)⟩
        · split at hr
          · rename_i d hd
            obtain ⟨⟨fn, ms'⟩, hc, hr⟩ := ex_bind_ok hr
            cases hr
            exact ⟨rfl, hi.stepD hP hlt hd hc⟩
          · rename_i hd
            split at hr
            · rename_i hb
              obtain ⟨fn, hc, hr⟩ := ex_bind_ok hr
              cases hr
              exact ⟨rfl, hi.stepB hlt hd (.inr (.inl ⟨hd, hb, hc⟩))⟩
            · rename_i hb
              split at hr
              · rename_i ar sel g hrc
                cases hr
                exact ⟨rfl, hi.stepB hlt hd
                  (.inr (.inr ⟨hd, by simpa using hb, by rw [hrc]; rfl⟩))⟩
              · split at hr <;> cases hr
      · rename_i hge
        cases hr
        exact ⟨hi, Nat.le_of_not_lt hge⟩)
    _ 0 _ _ ⟨rfl, WInv.init hS hn⟩ hw
  have hW : WInv P roots S ms don fs i ∧ (ms.refs.size ≤ i ∨ i = maxNames) := by
    rcases hI with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1, .inl h2⟩
    · refine ⟨h2, .inr ?_⟩
      rw [List.length_range'] at h1
      simpa [Std.Legacy.Range.size] using h1
  -- the companions
  rw [← Array.forIn_toList] at hclo
  have hC := ex_forIn_list
    (fun (pre : List Name) (s : ModState × Array MFunc × List (Name × Nat)) =>
      (∀ fn ∈ fs, fn ∈ s.2.1) ∧
      (∀ g ∈ pre, ∃ fn ∈ s.2.1, ∃ ms₁ ms₂, compileClo P ms₁ g = .ok (fn, ms₂)) ∧
      (∀ fn ∈ s.2.1, fn ∈ fs ∨ ∃ g ∈ pre, ∃ ms₁ ms₂, compileClo P ms₁ g = .ok (fn, ms₂)) ∧ s.1.clos = ms.clos)
    (by
      rintro pre g ⟨m, t, ar⟩ r ⟨h1, h2, h3, h6⟩ hr
      obtain ⟨⟨fn, m'⟩, hc, hr⟩ := ex_bind_ok hr
      cases hr
      refine ⟨_, rfl, fun f hf => Array.mem_push.2 (.inl (h1 f hf)), fun g' hg' => ?_, fun f hf => ?_,
        (compileClo_clos hc).trans h6⟩
      · rcases List.mem_append.1 hg' with hg' | hg'
        · obtain ⟨f, h4, h5⟩ := h2 g' hg'
          exact ⟨f, Array.mem_push.2 (.inl h4), h5⟩
        · simp only [List.mem_singleton] at hg'
          subst hg'
          exact ⟨fn, Array.mem_push.2 (.inr rfl), _, _, hc⟩
      · rcases Array.mem_push.1 hf with hf | rfl
        · refine (h3 f hf).imp id ?_
          rintro ⟨g', h4, h5⟩
          exact ⟨g', List.mem_append_left _ h4, h5⟩
        · exact .inr ⟨g, by simp, _, _, hc⟩)
    _ [] _ _ (by exact ⟨fun _ h => h, fun _ h => (nomatch h), fun _ h => .inl h, rfl⟩) hclo
  obtain ⟨c1, c2, c3, c4⟩ := hC
  dsimp only at c1 c2 c3 c4 he1 he2 h
  obtain ⟨e1, e2⟩ := externs_run he1
  obtain ⟨e3, e4⟩ := externs_run he2
  have hsub : (∀ fn ∈ fs4, fn ∈ C.module.funcs) ∧
      ∀ fn ∈ C.module.funcs, fn ∈ fs4 ∨ fn.name ∈ auxNames := by
    split at h
    · cases h
      refine ⟨fun fn hf => by simp [hf], fun fn hf => ?_⟩
      simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hf
      rcases hf with hf | rfl
      · exact .inl (by simpa using hf)
      · exact .inr (by simp [auxNames, arrIncFn])
    · cases h
      exact ⟨fun fn hf => by simpa using hf, fun fn hf => .inl (by simpa using hf)⟩
  have hto : ∀ fn ∈ fs2, fn ∈ C.module.funcs := fun fn hf =>
    hsub.1 fn (e3 fn (e1 fn (by simp [hf])))
  have hcl : C.clos.map (·.1) = ms.clos.toList.map fun g => mangle (nameStr g) ++ "._clo" := by
    split at h <;> cases h <;> simp [c4]
  refine ⟨⟨ms, don, fs, i, hW.1, hW.2, fun fn hf => hto fn (c1 fn hf), fun g hg => ?_,
    hsub.1 _ (e3 _ (e1 _ (by simp))), fun fn hf => ?_, rfl⟩, hcl⟩
  · obtain ⟨fn, h1, h2⟩ := c2 g (by simpa using hg)
    exact ⟨fn, hto fn h1, h2⟩
  · rcases hsub.2 fn hf with hf | hf
    · rcases e4 fn hf with hf | hf
      · rcases e2 fn hf with hf | hf
        · simp only [Array.mem_push] at hf
          rcases hf with ((hf | rfl) | rfl) | rfl
          · rcases c3 fn hf with hf | ⟨g, hg, hc⟩
            · exact .inl hf
            · exact .inr (.inl ⟨g, by simpa using hg, hc⟩)
          · exact .inr (.inr (.inl rfl))
          · exact .inr (.inr (.inr (by simp [auxNames])))
          · exact .inr (.inr (.inr (by simp [auxNames])))
        · exact .inr (.inr (.inr (List.mem_append_left _
            (List.mem_append_right _ (List.mem_map.2 ⟨fn, hf, rfl⟩)))))
      · exact .inr (.inr (.inr (List.mem_append_right _ (List.mem_map.2 ⟨fn, hf, rfl⟩))))
    · exact .inr (.inr (.inr hf))

/-- **A successful run of `compileProg`**: all names are done, or the first loop made `maxNames` steps
    (`RunE`); the module's functions by kind. -/
theorem compileProg_run (hP : ProgE S P) (hS : ∀ r ∈ roots, S r) (hn : roots.Nodup) {C : Compiled}
    (h : compileProg P roots false false = .ok C) :
    ∃ ap, applyFn P = .ok ap ∧ RunE P roots S ap C.module.funcs := by
  obtain ⟨ap, cs, h1, h2, -⟩ := compileProg_runC hP hS hn h
  exact ⟨ap, h1, h2.toE⟩

end PureVeir.Proof.RcMain
