module

public import PureVeir.Proof.RcMain.EmitPass
import all PureVeir.Compiler.RC
import all Lean.Compiler.LCNF.Basic

/-!
# From one run of the counted emitter to the program theorem

`rcCheckB e root ds` is a kernel computation on the declarations `ds` of a λpure program with the
main function `root`. `emitRC0 e root ds` runs the counted emitter `compileProgRC` on the
declarations `root` reaches, after the pass `subD e` that binds the erased argument.

* `emit_link`: if the check holds and the emitter succeeds, then `compB` holds, and the function
  the module has at each symbol of the knot's table is the table's function (`rcLinkB` as a
  theorem).
* `rcEmit_num`: **the end theorem**: with a run of `root` in the program with the full builtin table
  that gives the number `k`, every successful run of the emitted `root` returns the box of `k`.

**Why the reached declarations**: `compileProgRC P [root]` compiles the names `root` reaches only.
A declaration that `root` does not reach can be one the emitter rejects, so `compB ds` does not
follow from the success of the emitter for all of `ds`; it does for the reached declarations.
**Why the bound**: `compileProg` ends after 100000 steps without an error, so the check bounds the
number of the reached names.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler

/-! ## The reached names -/

/-- The references of a declaration. -/
def refsD (d : Decl .impure) : List Name :=
  match d.value with
  | .code b => (effC b).filterMap fun | .ref f => some f | _ => none
  | .extern _ => []

/-- The companions of a declaration. -/
def closD (d : Decl .impure) : List Name :=
  match d.value with
  | .code b => (effC b).filterMap fun | .clo f => some f | _ => none
  | .extern _ => []

/-- The references of the declaration of a name. -/
def refsN (ds : List (Decl .impure)) (f : Name) : List Name :=
  match (progC ds).decl? f with
  | some d => refsD d
  | none => []

/-- The names reached from the first list, added to the second one. -/
def reachL (ds : List (Decl .impure)) : Nat → List Name → List Name → List Name
  | 0, _, don => don
  | _ + 1, [], don => don
  | n + 1, f :: fs, don =>
    if don.contains f then reachL ds n fs don else reachL ds n (refsN ds f ++ fs) (f :: don)

/-- **The names `root` reaches** (closed: checked by `gateR`). -/
def reachD (root : Name) (ds : List (Decl .impure)) : List Name :=
  reachL ds ((ds.map fun d => (refsD d).length).sum + 2) [root] []

/-- The declarations at the names `R`. -/
def keep (R : List Name) (ds : List (Decl .impure)) : List (Decl .impure) :=
  ds.filter fun d => R.contains d.name

/-- The names of `R` that are not declared: the builtins the program calls. -/
def bsOf (R : List Name) (ds : List (Decl .impure)) : List Name :=
  R.filter fun f => ((progC ds).decl? f).isNone

/-- The companions of the program. -/
def csOf (R : List Name) (ds : List (Decl .impure)) : List Name :=
  ((keep R ds).flatMap closD).eraseDups

/-- The declarations the emitter compiles: at the names `R`, after the pass `subD e`. -/
def dsOf (e : FVarId) (R : List Name) (ds : List (Decl .impure)) : List (Decl .impure) :=
  (keep R ds).map (subD e)

/-- In every `cases` of the declaration the alternatives have distinct tags. -/
def distD (d : Decl .impure) : Bool :=
  match d.value with
  | .code b => distC b
  | .extern _ => false

/-- `R` has `root` and the references of its declarations. -/
def closedB (root : Name) (R : List Name) (ds : List (Decl .impure)) : Bool :=
  R.contains root && R.all fun f => (refsN ds f).all fun g => R.contains g

/-- The check for a set of names `R`. -/
def gateR (e : FVarId) (root : Name) (ds : List (Decl .impure)) (R : List Name) : Bool :=
  closedB root R ds &&
  decide (R.length ≤ 100000) &&
  (keep R ds).all (fun d => okD e d && distD d) &&
  rcFragB (dsOf e R ds) (csOf R ds) (bsOf R ds) &&
  (namesC (dsOf e R ds) (csOf R ds) (bsOf R ds)).all (fun s => decide (s ∉ auxNames)) &&
  decide (root ∈ (dsOf e R ds).map (·.name)) &&
  decide (arC (dsOf e R ds) root = 0)

/-- **The computed check of a program** `ds` with the main function `root`; `e` is a variable that
    `ds` does not use. -/
def rcCheckB (e : FVarId) (root : Name) (ds : List (Decl .impure)) : Bool :=
  gateR e root ds (reachD root ds)

/-- **The emitter of the gate**: `compileProgRC` on the reached declarations after `subD e`. -/
def emitRC0 (e : FVarId) (root : Name) (ds : List (Decl .impure)) : Except CompileError Compiled :=
  compileProgRC (progC (dsOf e (reachD root ds) ds)) [root]

/-! ## Soundness of the reached names -/

theorem mem_refsD {d : Decl .impure} {b : Code .impure} (hv : d.value = .code b) {g : Name} :
    g ∈ refsD d ↔ .ref g ∈ effC b := by
  unfold refsD
  rw [hv]
  simp only [List.mem_filterMap]
  constructor
  · rintro ⟨o, ho, h⟩
    cases o <;> simp at h
    subst h; exact ho
  · intro h; exact ⟨_, h, rfl⟩

theorem mem_closD {d : Decl .impure} {b : Code .impure} (hv : d.value = .code b) {g : Name} :
    g ∈ closD d ↔ .clo g ∈ effC b := by
  unfold closD
  rw [hv]
  simp only [List.mem_filterMap]
  constructor
  · rintro ⟨o, ho, h⟩
    cases o <;> simp at h
    subst h; exact ho
  · intro h; exact ⟨_, h, rfl⟩

/-- Every closed set that has the first list and the second one has the result. -/
theorem reachL_sound {ds : List (Decl .impure)} {M : Name → Prop}
    (hM : ∀ f, M f → ∀ g ∈ refsN ds f, M g) :
    ∀ (n : Nat) (todo don : List Name), (∀ f ∈ todo, M f) → (∀ f ∈ don, M f) →
      ∀ f ∈ reachL ds n todo don, M f
  | 0, _, _, _, hd => by simpa only [reachL] using hd
  | _ + 1, [], _, _, hd => by simpa only [reachL] using hd
  | n + 1, f :: fs, don, ht, hd => by
    have hf := ht f List.mem_cons_self
    have hfs := fun g hg => ht g (List.mem_cons_of_mem _ hg)
    simp only [reachL]
    split
    · exact reachL_sound hM n fs don hfs hd
    · refine reachL_sound hM n _ _ (fun g hg => ?_) fun g hg => ?_
      · rcases List.mem_append.1 hg with hg | hg
        · exact hM f hf g hg
        · exact hfs g hg
      · rcases List.mem_cons.1 hg with rfl | hg
        · exact hf
        · exact hd g hg

theorem reachD_sound {root : Name} {ds : List (Decl .impure)} {M : Name → Prop} (hr : M root)
    (hM : ∀ f, M f → ∀ g ∈ refsN ds f, M g) : ∀ f ∈ reachD root ds, M f :=
  reachL_sound hM _ _ _ (fun f hf => by
    simp only [List.mem_singleton] at hf; subst hf; exact hr) fun f hf => by cases hf

/-- A list without repetitions in another one is not longer. -/
theorem nodup_length_le : ∀ {l R : List Name}, l.Nodup → (∀ x ∈ l, x ∈ R) → l.length ≤ R.length
  | [], _, _, _ => Nat.zero_le _
  | x :: l, R, hn, h => by
    rw [List.nodup_cons] at hn
    have hx := h x List.mem_cons_self
    have := nodup_length_le (l := l) (R := R.erase x) hn.2 fun y hy =>
      (List.mem_erase_of_ne (fun e => hn.1 (by rw [← e]; exact hy))).2 (h y (List.mem_cons_of_mem _ hy))
    rw [List.length_erase_of_mem hx] at this
    have : 0 < R.length := List.length_pos_of_mem hx
    simp only [List.length_cons]
    omega

/-! ## The declarations of the emitted program -/

variable {e : FVarId} {root : Name} {ds : List (Decl .impure)} {R : List Name}

theorem keep_decl {f : Name} (hf : f ∈ R) : (progC (keep R ds)).decl? f = (progC ds).decl? f := by
  show (ds.filter _).find? _ = ds.find? _
  rw [List.find?_filter]
  congr 1
  funext d
  by_cases h : d.name = f
  · subst h; simp [hf]
  · simp [h]

theorem dsOf_decl (f : Name) :
    (progC (dsOf e R ds)).decl? f = ((progC (keep R ds)).decl? f).map (subD e) := by
  show ((keep R ds).map (subD e)).find? _ = ((keep R ds).find? _).map _
  rw [List.find?_map]
  congr 2
  funext d
  simp [subD_name]

/-- The names of the emitted program. -/
theorem mem_dsOf_name {f : Name} (hf : f ∈ (dsOf e R ds).map (·.name)) : f ∈ R := by
  simp only [dsOf, keep, List.map_map, List.mem_map, List.mem_filter, Function.comp] at hf
  obtain ⟨d, ⟨-, h⟩, rfl⟩ := hf
  rw [subD_name]; simpa using h

/-- The facts of the check. -/
structure Gate (e : FVarId) (root : Name) (ds : List (Decl .impure)) (R : List Name) : Prop where
  root_in : root ∈ R
  closed : ∀ f ∈ R, ∀ g ∈ refsN ds f, g ∈ R
  size : R.length ≤ 100000
  ok : (keep R ds).all (okD e) = true
  dist : ∀ d ∈ keep R ds, distD d = true
  frag : rcFragB (dsOf e R ds) (csOf R ds) (bsOf R ds) = true
  aux : ∀ s ∈ namesC (dsOf e R ds) (csOf R ds) (bsOf R ds), s ∉ auxNames
  root_decl : root ∈ (dsOf e R ds).map (·.name)
  root_ar : arC (dsOf e R ds) root = 0

theorem gateR_sound (h : gateR e root ds R = true) : Gate e root ds R := by
  simp only [gateR, closedB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  exact ⟨by simpa using h1, fun f hf g hg => by simpa using h2 f hf g hg, h3,
    List.all_eq_true.2 fun d hd => (h4 d hd).1, fun d hd => (h4 d hd).2, h5, h6, h7, h8⟩

/-- What the check gives at a declared name of `R`. -/
structure At (e : FVarId) (ds : List (Decl .impure)) (R : List Name) (f : Name) (d₀ : Decl .impure)
    (b₀ b' : Code .impure) : Prop where
  mem₀ : d₀ ∈ keep R ds
  value₀ : d₀.value = .code b₀
  mem : subD e d₀ ∈ dsOf e R ds
  name : (subD e d₀).name = f
  decl : (progC (dsOf e R ds)).decl? f = some (subD e d₀)
  frag : declC (progC (dsOf e R ds)) (csOf R ds) (bsOf R ds) (subD e d₀) = true
  value : (RC.rcDecl (progC (dsOf e R ds)) (subD e d₀) true).value = .code b'
  self : hasSelfTail (RC.rcDecl (progC (dsOf e R ds)) (subD e d₀) true).name b' = false
  eff : effC b' = effC b₀
  dist : distC b' = true

theorem Gate.at (G : Gate e root ds R) {f : Name} {d₀ : Decl .impure}
    (hd : (progC (keep R ds)).decl? f = some d₀) : ∃ b₀ b', At e ds R f d₀ b₀ b' := by
  obtain ⟨hm, hn⟩ := IProg.ofDecls_decl hd
  have hd' : (progC (dsOf e R ds)).decl? f = some (subD e d₀) := by rw [dsOf_decl, hd]; rfl
  have hm' : subD e d₀ ∈ dsOf e R ds := List.mem_map.2 ⟨d₀, hm, rfl⟩
  have hn' : (subD e d₀).name = f := by rw [subD_name, hn]
  have hfr := G.frag
  simp only [rcFragB, Bool.and_eq_true, List.all_eq_true] at hfr
  have h1 := hfr.1.1.1.1 _ hm'
  rw [hn', hd'] at h1
  obtain ⟨b, b', hv, hv', hs, he, hdi⟩ := rcDecl_code h1
  have hD := G.dist _ hm
  cases hv₀ : d₀.value with
  | extern x => simp only [distD, hv₀] at hD; cases hD
  | code b₀ =>
    have hb : b = subB e b₀ := by
      unfold subD at hv; rw [hv₀] at hv; cases hv; rfl
    subst hb
    simp only [distD, hv₀] at hD
    exact ⟨b₀, b', hm, hv₀, hm', hn', hd', h1, hv', hs, by rw [he, effC_subB],
      by rw [hdi, distC_subB, hD]⟩

/-- The program the emitter sees. -/
abbrev progE (e : FVarId) (R : List Name) (ds : List (Decl .impure)) : IProg :=
  RC.rcProg (progC (dsOf e R ds)) true

theorem progE_decl (f : Name) : (progE e R ds).decl? f =
    ((progC (dsOf e R ds)).decl? f).map (RC.rcDecl (progC (dsOf e R ds)) · true) := rfl

/-- The declaration before the passes of a declaration the emitter sees. -/
theorem progE_some {f : Name} {d : Decl .impure} (h : (progE e R ds).decl? f = some d) :
    ∃ d₀, (progC (keep R ds)).decl? f = some d₀ ∧
      d = RC.rcDecl (progC (dsOf e R ds)) (subD e d₀) true := by
  rw [progE_decl, dsOf_decl] at h
  cases hd : (progC (keep R ds)).decl? f with
  | none => rw [hd] at h; cases h
  | some d₀ => rw [hd] at h; cases h; exact ⟨d₀, rfl, rfl⟩

theorem progE_none {f : Name} (h : (progE e R ds).decl? f = none) :
    (progC (keep R ds)).decl? f = none := by
  rw [progE_decl, dsOf_decl] at h
  cases hd : (progC (keep R ds)).decl? f with
  | none => rfl
  | some d₀ => rw [hd] at h; cases h

theorem refsN_keep {f : Name} {d₀ : Decl .impure} (hf : f ∈ R)
    (hd : (progC (keep R ds)).decl? f = some d₀) : refsN ds f = refsD d₀ := by
  unfold refsN
  rw [← keep_decl hf, hd]

/-- **The emitted program meets the hypothesis of the worklist.** -/
theorem Gate.progE (G : Gate e root ds R) : ProgE (· ∈ R) (progE e R ds) where
  code f d hf hd := by
    obtain ⟨d₀, hd₀, rfl⟩ := progE_some hd
    obtain ⟨b₀, b', A⟩ := G.at hd₀
    refine ⟨b', A.value, A.self, A.dist, fun g hg => ?_⟩
    rw [A.eff] at hg
    exact G.closed f hf g (by rw [refsN_keep hf hd₀]; exact (mem_refsD A.value₀).2 hg)

/-! ## The run of `compileProgRC` -/

theorem auxNames_apply : "pg_apply_1" ∉ auxNames := by decide +kernel

/-- What a successful run of `compileProgRC` gives. -/
theorem compileProgRC_run {P : IProg} {roots : List Name} {S : Name → Prop} {C : Compiled}
    (hP : ProgE S (RC.rcProg P true)) (hS : ∀ r ∈ roots, S r) (hn : roots.Nodup)
    (h : compileProgRC P roots = .ok C) :
    ∃ (ap : MFunc) (fs aux : List MFunc), ap.name = "pg_apply_1" ∧
      RunE (RC.rcProg P true) roots S ap fs ∧ (∀ fn ∈ aux, fn.name ∈ auxNames) ∧
      C.module.funcs = (fs.map fun f => if f.name == "pg_apply_1" then applyRCLit else f) ++ aux := by
  unfold compileProgRC at h
  obtain ⟨C0, h0, h⟩ := ex_bind_ok h
  dsimp only at h
  obtain ⟨ar, ha, h⟩ := ex_bind_ok h
  obtain ⟨fi, hi, h⟩ := ex_bind_ok h
  obtain ⟨fd, hd, h⟩ := ex_bind_ok h
  cases h
  rw [applyFnRC_eq] at ha
  cases ha
  obtain ⟨ap, hap, hr⟩ := compileProg_run hP hS hn h0
  obtain ⟨ap', h1, h2⟩ := okName_sound (applyFn_name (RC.rcProg P true))
  obtain ⟨fi', h3, h4⟩ := okName_sound (incFn_name P)
  obtain ⟨fd', h5, h6⟩ := okName_sound (decFn_name P)
  rw [hap] at h1; cases h1
  rw [hi] at h3; cases h3
  rw [hd] at h5; cases h5
  refine ⟨ap, C0.module.funcs, [fi, fd, freeExtern], h2, hr, fun fn hf => ?_, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · rw [h4]; decide +kernel
  · rw [h6]; decide +kernel
  · decide +kernel

/-! ## The link -/

theorem primLit_natPrimsC {f : Name} (hf : f ∈ natPrimsC) : (primLit f).isSome = true := by
  revert f
  simp only [natPrimsC, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  and_intros <;> rfl

theorem compC_of_run {P : IProg} {d : Decl .impure} {ms ms' : ModState} {fn : MFunc}
    {b : Code .impure} (hv : (RC.rcDecl P d true).value = .code b)
    (hs : hasSelfTail (RC.rcDecl P d true).name b = false) (hd : distC b = true)
    (h : Compiler.compileDecl (RC.rcProg P true) ms (RC.rcDecl P d true) false = .ok (fn, ms')) :
    compC P d = some fn := by
  obtain ⟨l, -, -, h3⟩ := compileDecl_eff hv hs hd h
  unfold compC
  rw [h3 {}]

/-- The functions of the module and the table. -/
structure Link (e : FVarId) (root : Name) (ds : List (Decl .impure)) (R : List Name) (C : Compiled) :
    Prop where
  comp : compB (dsOf e R ds) = true
  /-- `rcLinkB` as a fact: at each symbol of the table the module has the table's function. -/
  link : ∀ q ∈ tableC (dsOf e R ds) (csOf R ds) (bsOf R ds),
    C.module.funcs.find? (fun fn => sym fn.name == q.1) = some q.2

theorem emit_linkR (G : Gate e root ds R)
    (hR : ∀ M : Name → Prop, M root → (∀ f, M f → ∀ g ∈ refsN ds f, M g) → ∀ f ∈ R, M f)
    {C : Compiled} (h : compileProgRC (progC (dsOf e R ds)) [root] = .ok C) :
    Link e root ds R C := by
  obtain ⟨ap, fs, aux, hapn, ⟨ms, don, fs1, i, W, hend, r1, r2, r3, r4⟩, haux, hC⟩ :=
    compileProgRC_run (S := (· ∈ R)) G.progE (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact G.root_in) (by simp) h
  have hfr := G.frag
  simp only [rcFragB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hfr
  obtain ⟨⟨⟨⟨-, hCs⟩, hBs⟩, hnd⟩, -⟩ := hfr
  have hnd := nodupS_sound hnd
  -- all names are done
  have hsz : ms.refs.size ≤ i := by
    rcases hend with h | rfl
    · exact h
    · have := nodup_length_le (l := ms.refs.toList) (R := R) W.nodup fun f hf => W.inS f (by simpa using hf)
      have h2 := G.size
      simp only [Array.length_toList] at this
      omega
  have hdon : ∀ f ∈ ms.refs, f ∈ don := fun f hf => by
    obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.1 hf
    exact W.done j hj (by omega)
  have hRr : ∀ f ∈ R, f ∈ ms.refs := by
    refine hR (· ∈ ms.refs) (W.roots _ (by simp)) fun f hf g hg => ?_
    have hfR := W.inS f hf
    cases hd : (progC (keep R ds)).decl? f with
    | none =>
      unfold refsN at hg
      rw [← keep_decl hfR, hd] at hg; cases hg
    | some d₀ =>
      obtain ⟨b₀, b', A⟩ := G.at hd
      rw [refsN_keep hfR hd] at hg
      refine (W.refs f _ b' (hdon f hf) (by rw [progE_decl, A.decl]; rfl) A.value).1 g ?_
      rw [A.eff]; exact (mem_refsD A.value₀).1 hg
  have hcomp : ∀ f ∈ R, ∃ fn ∈ fs1, Comp (progE e R ds) f fn := fun f hf =>
    W.comp f (hdon f (hRr f hf))
  -- a declaration and its function
  have hdecl : ∀ f d₀ fn, (progC (keep R ds)).decl? f = some d₀ → Comp (progE e R ds) f fn →
      compC (progC (dsOf e R ds)) (subD e d₀) = some fn ∧ fn.name = mangle (nameStr f) := by
    intro f d₀ fn hd hc
    obtain ⟨b₀, b', A⟩ := G.at hd
    have hE : (progE e R ds).decl? f = some (RC.rcDecl (progC (dsOf e R ds)) (subD e d₀) true) := by
      rw [progE_decl, A.decl]; rfl
    rcases hc with ⟨d, ms1, ms2, h1, h2⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
    · rw [hE] at h1; cases h1
      refine ⟨compC_of_run A.value A.self A.dist h2, ?_⟩
      rw [compileDecl_name h2, rcDecl_name, A.name]
    · rw [hE] at h1; cases h1
    · rw [hE] at h1; cases h1
  -- a builtin and its function
  have hbs : ∀ f ∈ R, (progC (keep R ds)).decl? f = none → f ∈ bsOf R ds := fun f hf hn =>
    List.mem_filter.2 ⟨hf, by rw [← keep_decl hf, hn]; rfl⟩
  have hbs' : ∀ f ∈ bsOf R ds, f ∈ R ∧ (progE e R ds).decl? f = none := fun f hf => by
    obtain ⟨h1, h2⟩ := List.mem_filter.1 hf
    refine ⟨h1, ?_⟩
    rw [progE_decl, dsOf_decl, keep_decl h1, Option.isNone_iff_eq_none.1 h2]; rfl
  have hprim : ∀ f ∈ bsOf R ds, ∀ fn, Comp (progE e R ds) f fn →
      fn = (primLit f).getD default ∧ fn.name = mangle (nameStr f) := by
    intro f hf fn hc
    have hp := hBs f hf
    have hE := (hbs' f hf).2
    have : fn = (primLit f).getD default := by
      rcases hc with ⟨d, _, _, h1, -⟩ | ⟨-, -, h2⟩ | ⟨-, h2, -⟩
      · rw [hE] at h1; cases h1
      · rw [compileBuiltin_eq _ hp] at h2; cases h2; rfl
      · rw [builtinSig_natPrimsC hp] at h2; cases h2
    refine ⟨this, ?_⟩
    obtain ⟨fn', h1⟩ := Option.isSome_iff_exists.1 (primLit_natPrimsC hp)
    rw [this, h1]
    exact primLit_name h1
  -- a companion and its function
  have hclo : ∀ g ∈ csOf R ds, ∀ fn ms1 ms2, compileClo (progE e R ds) ms1 g = .ok (fn, ms2) →
      fn = cloLitN (mangle (nameStr g)) (arC (dsOf e R ds) g) ∧
        fn.name = mangle (nameStr g) ++ "._clo" := by
    intro g hg fn ms1 ms2 hc
    obtain ⟨⟨h1, h2⟩, -⟩ := hCs g hg
    have hgR := mem_dsOf_name h1
    refine ⟨?_, compileClo_name hc⟩
    cases hd : (progC (keep R ds)).decl? g with
    | none =>
      exfalso
      obtain ⟨d, hd1, hd2⟩ := List.mem_map.1 h1
      have h3 : (dsOf e R ds).find? (fun d => d.name == g) = none := by
        have := dsOf_decl (e := e) (R := R) (ds := ds) g
        rw [hd] at this; exact this
      have := List.find?_eq_none.1 h3 d hd1
      simp [hd2] at this
    | some d₀ =>
      obtain ⟨b₀, b', A⟩ := G.at hd
      have hf := A.frag
      unfold declC at hf
      split at hf
      · rename_i b tys hv htys hr
        simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hf
        have hobj := hf.1.1.1.1
        have hE : (progE e R ds).decl? g =
            some (RC.rcDecl (progC (dsOf e R ds)) (subD e d₀) true) := by
          rw [progE_decl, A.decl]; rfl
        have hpt : ∀ (P : IProg) (d : Decl .impure), (RC.rcDecl P d true).params = d.params ∧
            (RC.rcDecl P d true).type = d.type := by
          intro P d; unfold RC.rcDecl; split <;> exact ⟨rfl, rfl⟩
        have hs : SigT (progE e R ds) g _ tys .obj :=
          ⟨hE, ⟨b', A.value⟩, by rw [(hpt _ _).1]; exact htys, by rw [(hpt _ _).2]; exact hr⟩
        have hl : arC (dsOf e R ds) g = tys.length := by
          rw [mapM_rtyOf_length _ _ htys]
          simp [arC, IProg.arity?, A.decl]
        rw [compileClo_eq hs hobj (by omega) ms1] at hc
        cases hc
        rw [hl]
      · cases hf
  have hclos : ∀ g, g ∈ ms.clos ↔ g ∈ csOf R ds := by
    intro g
    unfold csOf
    rw [List.mem_eraseDups, List.mem_flatMap]
    constructor
    · intro hg
      obtain ⟨f, d, b, h1, h2, h3, h4⟩ := W.clos g hg
      obtain ⟨d₀, hd₀, rfl⟩ := progE_some h2
      obtain ⟨b₀, b', A⟩ := G.at hd₀
      rw [A.value] at h3; cases h3
      rw [A.eff] at h4
      exact ⟨d₀, A.mem₀, (mem_closD A.value₀).2 h4⟩
    · rintro ⟨d₁, h1, h2⟩
      -- the declaration found at the name of `d₁` is `d₁`: the names are distinct
      have hn1 : d₁.name ∈ R := mem_dsOf_name (e := e) (ds := ds) (List.mem_map.2 ⟨subD e d₁,
        List.mem_map.2 ⟨d₁, h1, rfl⟩, subD_name e d₁⟩)
      have hd : (progC (keep R ds)).decl? d₁.name = some d₁ := by
        cases hd : (progC (keep R ds)).decl? d₁.name with
        | none =>
          have := List.find?_eq_none.1 (show (keep R ds).find? _ = none from hd) d₁ h1
          simp at this
        | some d₂ =>
          obtain ⟨m2, n2⟩ := IProg.ofDecls_decl hd
          have hk : ((keep R ds).map fun d => mangle (nameStr d.name)).Nodup := by
            have := (List.nodup_append.1 hnd).1
            simpa [dsOf, List.map_map, Function.comp_def, subD_name] using this
          exact congrArg some (inj_of_nodup_map hk m2 h1 (by rw [n2]))
      obtain ⟨b₀, b', A⟩ := G.at hd
      refine (W.refs d₁.name _ b' (hdon _ (hRr _ hn1)) (by rw [progE_decl, A.decl]; rfl) A.value).2 g ?_
      rw [A.eff]; exact (mem_closD A.value₀).1 h2
  -- the symbols
  have mD : ∀ d₀ ∈ keep R ds, mangle (nameStr d₀.name) ∈
      (dsOf e R ds).map (fun d => mangle (nameStr d.name)) := fun d₀ hd =>
    List.mem_map.2 ⟨subD e d₀, List.mem_map.2 ⟨d₀, hd, rfl⟩, by rw [subD_name]⟩
  have hap1 : ∀ s ∈ (dsOf e R ds).map (fun d => mangle (nameStr d.name)), s ≠ "pg_apply_1" := by
    rintro s hs rfl
    exact (List.nodup_append.1 hnd).2.2 _ hs _ (List.mem_append_right _ List.mem_cons_self) rfl
  have hap2 : ∀ g ∈ csOf R ds, mangle (nameStr g) ++ "._clo" ≠ "pg_apply_1" := by
    intro g hg he
    have h2 := (List.nodup_append.1 hnd).2.1
    exact (List.nodup_append.1 h2).2.2 _ (List.mem_map.2 ⟨g, hg, rfl⟩) _ List.mem_cons_self he
  have hap3 : ∀ f ∈ bsOf R ds, mangle (nameStr f) ≠ "pg_apply_1" := by
    intro f hf he
    have h2 := (List.nodup_append.1 (List.nodup_append.1 hnd).2.1).2.1
    exact (List.nodup_cons.1 h2).1 (List.mem_map.2 ⟨f, hf, he⟩)
  -- every function of the module is in the table or has a fixed name
  have hA : ∀ fn ∈ C.module.funcs, fn.name ∈ auxNames ∨
      (sym fn.name, fn) ∈ tableC (dsOf e R ds) (csOf R ds) (bsOf R ds) := by
    intro fn hf
    rw [hC] at hf
    rcases List.mem_append.1 hf with hf | hf
    · obtain ⟨fn₀, hf₀, rfl⟩ := List.mem_map.1 hf
      have hlit : (sym applyRCLit.name, applyRCLit) ∈
          tableC (dsOf e R ds) (csOf R ds) (bsOf R ds) :=
        List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self)
      split
      · exact .inr hlit
      · rename_i hne
        have hne : fn₀.name ≠ "pg_apply_1" := by simpa using hne
        rcases r4 fn₀ hf₀ with h1 | ⟨g, hg, ms1, ms2, hc⟩ | rfl | h1
        · obtain ⟨f, hfd, hc⟩ := W.funcs fn₀ h1
          have hfR := W.inS f (W.sub f hfd)
          cases hd : (progC (keep R ds)).decl? f with
          | some d₀ =>
            obtain ⟨h2, h3⟩ := hdecl f d₀ fn₀ hd hc
            obtain ⟨b₀, b', A⟩ := G.at hd
            refine .inr (List.mem_append_left _ (List.mem_map.2 ⟨subD e d₀, A.mem, ?_⟩))
            rw [h2, A.name, h3]; rfl
          | none =>
            have hb := hbs f hfR hd
            obtain ⟨h2, h3⟩ := hprim f hb fn₀ hc
            refine .inr (List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_of_mem _
              (List.mem_map.2 ⟨f, hb, ?_⟩))))
            rw [h3, ← h2]
        · have hg' := (hclos g).1 hg
          obtain ⟨h2, h3⟩ := hclo g hg' fn₀ ms1 ms2 hc
          refine .inr (List.mem_append_right _ (List.mem_append_left _
            (List.mem_map.2 ⟨g, hg', ?_⟩)))
          rw [h3, ← h2]
        · exact absurd hapn hne
        · exact .inl h1
    · exact .inl (haux fn hf)
  -- every symbol of the table has a function in the module
  have hfix : ∀ fn ∈ fs, fn.name ≠ "pg_apply_1" → fn ∈ C.module.funcs := fun fn hf hne => by
    rw [hC]
    refine List.mem_append_left _ (List.mem_map.2 ⟨fn, hf, ?_⟩)
    simp [hne]
  have hBd : ∀ q ∈ tableC (dsOf e R ds) (csOf R ds) (bsOf R ds),
      ∃ fn ∈ C.module.funcs, sym fn.name = q.1 := by
    intro q hq
    rcases List.mem_append.1 hq with hq | hq
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hq
      obtain ⟨d₀, hd₀, rfl⟩ := List.mem_map.1 hd
      have hn1 : (subD e d₀).name ∈ R := mem_dsOf_name (List.mem_map.2 ⟨_, hd, rfl⟩)
      obtain ⟨fn, h1, h2⟩ := hcomp _ hn1
      cases hd' : (progC (keep R ds)).decl? (subD e d₀).name with
      | none =>
        have := List.find?_eq_none.1 (show (keep R ds).find? _ = none from hd') d₀ hd₀
        simp [subD_name] at this
      | some d₁ =>
        obtain ⟨-, h3⟩ := hdecl _ d₁ fn hd' h2
        refine ⟨fn, hfix fn (r1 fn h1) ?_, by rw [h3]⟩
        rw [h3]; exact hap1 _ (List.mem_map.2 ⟨_, hd, rfl⟩)
    · rcases List.mem_append.1 hq with hq | hq
      · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hq
        obtain ⟨fn, h1, ms1, ms2, h2⟩ := r2 g ((hclos g).2 hg)
        obtain ⟨-, h3⟩ := hclo g hg fn ms1 ms2 h2
        exact ⟨fn, hfix fn h1 (by rw [h3]; exact hap2 g hg), by rw [h3]⟩
      · rcases List.mem_cons.1 hq with rfl | hq
        · refine ⟨applyRCLit, ?_, rfl⟩
          rw [hC]
          exact List.mem_append_left _ (List.mem_map.2 ⟨ap, r3, by simp [hapn]⟩)
        · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hq
          obtain ⟨fn, h1, h2⟩ := hcomp f (hbs' f hf).1
          obtain ⟨-, h3⟩ := hprim f hf fn h2
          exact ⟨fn, hfix fn (r1 fn h1) (by rw [h3]; exact hap3 f hf), by rw [h3]⟩
  refine ⟨List.all_eq_true.2 fun d hd => ?_, fun q hq => ?_⟩
  · obtain ⟨d₀, hd₀, rfl⟩ := List.mem_map.1 hd
    have hn1 : (subD e d₀).name ∈ R := mem_dsOf_name (List.mem_map.2 ⟨_, hd, rfl⟩)
    obtain ⟨fn, h1, h2⟩ := hcomp _ hn1
    have hd' : (progC (keep R ds)).decl? (subD e d₀).name = some d₀ := by
      cases hd' : (progC (keep R ds)).decl? (subD e d₀).name with
      | none =>
        have := List.find?_eq_none.1 (show (keep R ds).find? _ = none from hd') d₀ hd₀
        simp [subD_name] at this
      | some d₂ =>
        obtain ⟨m2, n2⟩ := IProg.ofDecls_decl hd'
        have hk : ((keep R ds).map fun d => mangle (nameStr d.name)).Nodup := by
          have := (List.nodup_append.1 hnd).1
          simpa [dsOf, List.map_map, Function.comp_def, subD_name] using this
        exact congrArg some (inj_of_nodup_map hk m2 hd₀ (by rw [n2, subD_name]))
    rw [(hdecl _ d₀ fn hd' h2).1]; rfl
  · obtain ⟨fn, h1, h2⟩ := hBd q hq
    cases hf : C.module.funcs.find? (fun fn => sym fn.name == q.1) with
    | none =>
      have := List.find?_eq_none.1 hf fn h1
      simp [h2] at this
    | some fn' =>
      have hm := List.mem_of_find?_eq_some hf
      have hs : sym fn'.name = q.1 := by simpa using List.find?_some hf
      have hkey : q.1 ∈ (namesC (dsOf e R ds) (csOf R ds) (bsOf R ds)).map sym := by
        rw [← tableC_fst]; exact List.mem_map.2 ⟨q, hq, rfl⟩
      obtain ⟨s, hs1, hs2⟩ := List.mem_map.1 hkey
      have hs3 : fn'.name = s := sym_inj (hs.trans hs2.symm)
      rcases hA fn' hm with h3 | h3
      · exact absurd h3 (by rw [hs3]; exact G.aux s hs1)
      · have hndt : ((tableC (dsOf e R ds) (csOf R ds) (bsOf R ds)).map (·.1)).Nodup := by
          rw [tableC_fst]
          exact List.Pairwise.map _ (fun _ _ hne e => hne (sym_inj e)) hnd
        have := inj_of_nodup_map hndt h3 hq hs
        rw [← this]
where
  inj_of_nodup_map {α β : Type} {g : α → β} : ∀ {l : List α}, (l.map g).Nodup → ∀ {a b : α},
      a ∈ l → b ∈ l → g a = g b → a = b
    | [], _, _, _, h, _, _ => by cases h
    | x :: l, hn, a, b, ha, hb, hab => by
      rw [List.map_cons, List.nodup_cons] at hn
      rcases List.mem_cons.1 ha with ea | ha'
      · rcases List.mem_cons.1 hb with eb | hb'
        · rw [ea, eb]
        · exact absurd (List.mem_map.2 ⟨b, hb', by rw [← hab, ea]⟩) hn.1
      · rcases List.mem_cons.1 hb with eb | hb'
        · exact absurd (List.mem_map.2 ⟨a, ha', by rw [hab, eb]⟩) hn.1
        · exact inj_of_nodup_map hn.2 ha' hb' hab

/-- The knot's table of the program. -/
def tableG (e : FVarId) (root : Name) (ds : List (Decl .impure)) : List (ByteArray × MFunc) :=
  tableC (dsOf e (reachD root ds) ds) (csOf (reachD root ds) ds) (bsOf (reachD root ds) ds)

/-- **From the check and one successful run of the emitter**: `compB` for the program the emitter
    compiles, and the module's function at each symbol of the knot's table. -/
theorem emit_link (h : rcCheckB e root ds = true) {C : Compiled} (hC : emitRC0 e root ds = .ok C) :
    compB (dsOf e (reachD root ds) ds) = true ∧
      ∀ q ∈ tableG e root ds, C.module.funcs.find? (fun fn => sym fn.name == q.1) = some q.2 :=
  have L := emit_linkR (gateR_sound h) (fun _ hr hM => reachD_sound hr hM) hC
  ⟨L.comp, L.link⟩

/-! ## The end theorem -/

/-- A run of `root` in the program with **all builtins of λpure** is a run in the program of the
    reached declarations with the 13 builtins of `progC`. -/
theorem callDecl_gate (h : rcCheckB e root ds = true) {n : Nat} {v : IVal}
    (hr : callDecl (progFull ds) n root [] = .ok v) :
    callDecl (progC (keep (reachD root ds) ds)) n root [] = .ok v := by
  have G := gateR_sound h
  have hfr := G.frag
  simp only [rcFragB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hfr
  refine callDecl_agree (S := (· ∈ reachD root ds)) (agree_progC (fun f hf => (keep_decl hf).symm)
    (fun f d b hf hd hv g hg => ?_) fun f hf hn => ?_) G.root_in hr
  · refine G.closed f hf g ?_
    unfold refsN
    rw [hd]; exact (mem_refsD hv).2 hg
  · exact hfr.1.1.2 f (List.mem_filter.2 ⟨hf, by rw [hn]; rfl⟩)

open Veir Veir.Data in
/-- **The program theorem from the check and one successful run of the counted emitter.** `ds` is a
    λpure program, `root` its main function without parameters. If the check holds, the emitter
    succeeds with the module `C`, and `root` returns the number `k` in λpure (with the full table of
    builtins), then every run of the symbol of `root` in the counted knot fails or returns the box
    of `k`; the functions of the knot are the functions of `C`.

    A failing run is allowed by `OkOrFail`: in particular a run that meets a number `≥ 2^63`, for
    which the knot has no runtime entry points, fails. -/
theorem rcEmit_num [OvfRt] {sg8 sg : IntegerType.Signedness} {T : MTy → Veir.TypeAttr}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi fuel : Nat)
    (h : rcCheckB e root ds = true) {C : Compiled} (hC : emitRC0 e root ds = .ok C)
    {n₀ k : Nat} (hrun : callDecl (progFull ds) n₀ root [] = .ok (.num k))
    (hcost : costF (progC (dsOf e (reachD root ds) ds)) root [] < 2 ^ 32)
    {m : MemoryState} (hinv : HeapInv m) (hgl : GlobalsOK m) (n : Nat) :
    (∀ q ∈ tableG e root ds, C.module.funcs.find? (fun fn => sym fn.name == q.1) = some q.2) ∧
    OkOrFail (knotRC T fi (fueled fuel (tableG e root ds)) n (sym (mangle (nameStr root))) #[] m)
      (RunNum k) := by
  have G := gateR_sound h
  obtain ⟨h1, h2⟩ := emit_link h hC
  exact ⟨h2, rcMainE_num hT8 hT hT16 hT64 hTp fi fuel G.ok G.frag h1 G.root_decl G.root_ar
    (callDecl_gate h hrun) hcost hinv hgl n⟩

end PureVeir.Proof.RcMain
