module

public import PureVeir.Proof.RCCall
public import PureVeir.Proof.RCPass
import all Lean.Compiler.LCNF.Basic

/-!
# The pass's output is in the counted fragment

The derivations of `RCFragL` for the pass's output are built by hand elsewhere (`add_hF`, `eo_hF`,
`cp_hF`). This file derives them from the pass in general:

* `SrcL`: a judgment on the *source* code (before the pass), with the semantic premises of
  `RCFragL` (the values of the variables, the callee specifications, the budget) but without the
  owned and borrowed lists, the `inc`/`dec` instructions and their budget bookkeeping;
* `rcCode_fragL`: for source code with `SrcL`, the pass's output `rcCode C Δ c` is in `RCFragL`
  with the owned list `Δ`, under the pass's invariant (the owned list has no repetitions and
  contains every live object variable; every variable of the environment is an object);
* `rcDecl_fragL`: the same for the body of a declaration after `rcDecl`.

The pass's counting invariant (every owned reference is consumed or decremented exactly once on
every path) is the content of `rcCode_fragL`: `RCFragL` admits a `return` only with the returned
variable as the only owned reference.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {R : RtCtx} {Pg : IProg} {call : CallOracle} {Tx : List Nat}

/-! ## Weakening of the budget -/

/-- A derivation of `RCFragL` holds with any larger budget. -/
theorem RCFragL.mono_budget {env : Compiler.Env} {ρ : IEnv} {O V : List FVarId} {B : Nat}
    {c : Code .impure} (h : RCFragL R Pg call Tx env ρ O V B c) :
    ∀ {B'}, B ≤ B' → RCFragL R Pg call Tx env ρ O V B' c := by
  induction h with
  | ret env ρ V B x q w hq hx hfc => intro B' _; exact .ret env ρ V B' x q w hq hx hfc
  | inc env ρ O V B x N cc pp k h q hq hacc hN hm _ ih =>
    intro B' hB
    exact .inc env ρ O V B' x N cc pp k h q hq hacc (by omega) hm (ih (by omega))
  | dec env ρ O' V V' B x N cc pp o k h q hq hV' _ ih =>
    intro B' hB
    exact .dec env ρ O' V V' B' x N cc pp o k h q hq hV' (ih (by omega))
  | oproj env ρ O V B d k i x q ci objs sc w hval hty hq hx htag hw hfc hacc hyO hyV _ ih =>
    intro B' hB
    exact .oproj env ρ O V B' d k i x q ci objs sc w hval hty hq hx htag hw hfc hacc hyO hyV
      fun r => ih r hB
  | cases env ρ O V B cs q ci os sc code₀ ρs Os Vs Bs hq hx hw halt hacc _ hall ih0 _ =>
    intro B' hB
    exact .cases env ρ O V B' cs q ci os sc code₀ ρs Os Vs Bs hq hx hw halt hacc (ih0 hB) hall
  | perm env ρ O O' V B c hp _ ih =>
    intro B' hB
    exact .perm env ρ O O' V B' c hp (ih hB)
  | ctor env ρ xs O V B d k ci args vs hval hty hargs hxv hxo hsz htag hsz256 hpos hus hss hyO hyV
      hB1 _ ih =>
    intro B' hB
    exact .ctor env ρ xs O V B' d k ci args vs hval hty hargs hxv hxo hsz htag hsz256 hpos hus hss
      hyO hyV (by omega) fun r => ih r (by omega)
  | call env ρ xs O V V' B Bf Pre Bk d k f args vs fd ps hval hty hargs hxv hxo hsig hps hlen
      hspec hpre hV' hyO hyV hB1 hk _ =>
    intro B' hB
    exact .call env ρ xs O V V' B' Bf Pre Bk d k f args vs fd ps hval hty hargs hxv hxo hsig hps hlen
      hspec hpre hV' hyO hyV (by omega) hk
  | lit env ρ O V B d k n hval hn hty hyO hyV hB1 _ ih =>
    intro B' hB
    exact .lit env ρ O V B' d k n hval hn hty hyO hyV (by omega) fun r => ih r (by omega)
  | erased env ρ O V B d k hval hty hyO hyV hB1 _ ih =>
    intro B' hB
    exact .erased env ρ O V B' d k hval hty hyO hyV (by omega) fun r => ih r (by omega)
  | ctor0 env ρ O V B d k ci args hval hty hsz hz htag hyO hyV hB1 _ ih =>
    intro B' hB
    exact .ctor0 env ρ O V B' d k ci args hval hty hsz hz htag hyO hyV (by omega)
      fun r => ih r (by omega)

/-- `RCFragL` up to a permutation of the owned list. -/
theorem RCFragL.of_perm {env : Compiler.Env} {ρ : IEnv} {O O' V : List FVarId} {B : Nat}
    {c : Code .impure} (hp : O.Perm O') (h : RCFragL R Pg call Tx env ρ O' V B c) :
    RCFragL R Pg call Tx env ρ O V B c :=
  .perm env ρ O O' V B c hp h

/-! ## The inserted increments and decrements -/

/-- The owned references after the increments `l`. -/
def incsList (l : List (FVarId × Nat)) : List FVarId := l.flatMap fun p => List.replicate p.2 p.1

/-- The number of increments. -/
def incsSum (l : List (FVarId × Nat)) : Nat := (l.map (·.2)).sum

theorem incsList_length (l : List (FVarId × Nat)) : (incsList l).length = incsSum l := by
  induction l with
  | nil => rfl
  | cons p l ih => simp [incsList, incsSum] at *

/-- **The increments of the pass**: each variable of `l` is owned or accessible and an object;
    the increments use up `incsSum l` of the budget and add the references `incsList l`. -/
theorem fragL_incs {env : Compiler.Env} {ρ : IEnv} {V : List FVarId} {k : Code .impure} :
    ∀ (l : List (FVarId × Nat)) {O : List FVarId} {B : Nat},
      (∀ p ∈ l, p.1 ∈ O ∨ p.1 ∈ V) → (∀ p ∈ l, ∃ q, env.vars[p.1]? = some (q, .obj)) →
      incsSum l ≤ B → RCFragL R Pg call Tx env ρ (incsList l ++ O) V (B - incsSum l) k →
      RCFragL R Pg call Tx env ρ O V B (RC.incs l k)
  | [], O, B, _, _, _, h => by simpa [incsList, incsSum, RC.incs] using h
  | (x, n) :: l, O, B, hacc, hobj, hB, h => by
    simp only [RC.incs]
    split
    · rename_i hn
      have hn' : n = 0 := by simpa using hn
      subst hn'
      refine fragL_incs l (fun p hp => hacc p (List.mem_cons_of_mem _ hp))
        (fun p hp => hobj p (List.mem_cons_of_mem _ hp)) (by simpa [incsSum] using hB) ?_
      simpa [incsList, incsSum] using h
    · obtain ⟨q, hq⟩ := hobj (x, n) List.mem_cons_self
      have hs : incsSum ((x, n) :: l) = n + incsSum l := by simp [incsSum]
      refine .inc env ρ O V B x n true false _ rfl q hq (hacc (x, n) List.mem_cons_self)
        (by omega) rfl ?_
      refine fragL_incs l (fun p hp => ?_) (fun p hp => hobj p (List.mem_cons_of_mem _ hp))
        (by omega) ?_
      · rcases hacc p (List.mem_cons_of_mem _ hp) with h1 | h1
        · exact .inl (List.mem_append_right _ h1)
        · exact .inr h1
      · have e : B - n - incsSum l = B - incsSum ((x, n) :: l) := by omega
        rw [e]
        refine RCFragL.of_perm ?_ h
        simp only [incsList, List.flatMap_cons, List.append_assoc]
        exact List.perm_append_comm_assoc _ _ _

/-- Increments by zero insert nothing. -/
theorem incs_zero : ∀ (l : List (FVarId × Nat)) (k : Code .impure), (∀ p ∈ l, p.2 = 0) →
    RC.incs l k = k
  | [], _, _ => rfl
  | (x, n) :: l, k, h => by
    have hn : n = 0 := h (x, n) List.mem_cons_self
    subst hn
    simp only [RC.incs, beq_self_eq_true, ite_true]
    exact incs_zero l k fun p hp => h p (List.mem_cons_of_mem _ hp)

/-- **The decrements of the pass**: each decremented variable is an object; after the first
    decrement the accessible borrowed variables are `W`, which must be owned. -/
theorem fragL_decs {env : Compiler.Env} {ρ : IEnv} {k : Code .impure} :
    ∀ (xs : List FVarId) {O V W : List FVarId} {B : Nat},
      (∀ x ∈ xs, ∃ q, env.vars[x]? = some (q, .obj)) → (xs = [] → W = V) →
      (xs ≠ [] → ∀ y ∈ W, y ∈ O) → RCFragL R Pg call Tx env ρ O W B k →
      RCFragL R Pg call Tx env ρ (xs ++ O) V B (RC.decs xs k)
  | [], O, V, W, B, _, hW, _, h => by
    rw [hW rfl] at h; simpa [RC.decs] using h
  | x :: xs, O, V, W, B, hobj, _, hWO, h => by
    obtain ⟨q, hq⟩ := hobj x List.mem_cons_self
    simp only [RC.decs, RC.mkDec]
    refine .dec env ρ (xs ++ O) V W B x 1 true false none _ rfl q hq
      (fun y hy => List.mem_append_right _ (hWO (List.cons_ne_nil _ _) y hy)) ?_
    exact fragL_decs xs (fun z hz => hobj z (List.mem_cons_of_mem _ hz)) (fun _ => rfl)
      (fun _ => hWO (List.cons_ne_nil _ _)) (h.mono_budget (by omega))

/-! ## List facts for the pass -/

theorem count_filter_eq {α : Type} [BEq α] [LawfulBEq α] (p : α → Bool) (a : α)
    (l : List α) : List.count a (l.filter p) = if p a then List.count a l else 0 := by
  split
  · exact List.count_filter ‹_›
  · rename_i h
    exact List.count_eq_zero.2 fun hm => h (List.mem_filter.1 hm).2

theorem nodup_eraseDups' : ∀ (l : List FVarId), l.eraseDups.Nodup
  | [] => by simp
  | a :: as => by
    rw [List.eraseDups_cons]
    refine List.nodup_cons.2 ⟨?_, nodup_eraseDups' _⟩
    intro h
    rw [List.mem_eraseDups, List.mem_filter] at h
    simp at h
termination_by l => l.length
decreasing_by simp_wf; exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem count_incsList_filterMap {Δ : List FVarId} (f : FVarId → Nat) (a : FVarId) :
    ∀ {D : List FVarId}, D.Nodup →
      List.count a (incsList (D.filterMap fun x => if Δ.contains x = true then some (x, f x) else none))
        = if a ∈ D ∧ a ∈ Δ then f a else 0
  | [], _ => by simp [incsList]
  | b :: D, hD => by
    have hbD : b ∉ D := (List.nodup_cons.1 hD).1
    have ih := count_incsList_filterMap (Δ := Δ) f a (List.nodup_cons.1 hD).2
    by_cases hb : b ∈ Δ
    · have hc : Δ.contains b = true := List.contains_iff_mem.2 hb
      simp only [List.filterMap_cons, hc, ite_true, incsList, List.flatMap_cons, List.count_append,
        List.count_replicate] at ih ⊢
      rw [ih]
      by_cases hab : b = a
      · subst hab; simp [hbD, hb]
      · have : (b == a) = false := by simpa using hab
        simp only [this, Bool.false_eq_true, ite_false, Nat.zero_add, List.mem_cons]
        have : a ≠ b := fun h => hab h.symm
        simp [this]
    · have hc : Δ.contains b = false := by
        cases h : Δ.contains b
        · rfl
        · exact absurd (List.contains_iff_mem.1 h) hb
      simp only [List.filterMap_cons, hc, Bool.false_eq_true, ite_false] at ih ⊢
      rw [ih]
      by_cases hab : a = b
      · subst hab; simp [hbD, hb]
      · simp [hab]

/-- **The increments before a consuming `let`**: with the owned references `Δ` (no repetitions,
    containing the consumed variables `xs`), the references after the increments of the pass are
    those consumed (`xs`) and the owned variables that are not consumed or live after (`L`). -/
theorem pre_perm {Δ xs L : List FVarId} (hΔ : Δ.Nodup) (hxs : ∀ x ∈ xs, x ∈ Δ) :
    (incsList (xs.eraseDups.filterMap fun x => if Δ.contains x = true then
        some (x, (RC.count xs x + if L.contains x = true then 1 else 0) - 1) else none) ++ Δ).Perm
      (xs ++ (Δ.filter (fun x => !L.contains x && !xs.eraseDups.contains x) ++
        Δ.filter (fun x => L.contains x))) := by
  refine List.perm_iff_count.2 fun a => ?_
  rw [List.count_append, count_incsList_filterMap _ _ (nodup_eraseDups' xs), List.count_append,
    List.count_append, count_filter_eq, count_filter_eq]
  have hRC : RC.count xs a = List.count a xs := rfl
  rw [hRC]
  have h1 : List.count a Δ ≤ 1 := List.nodup_iff_count.1 hΔ a
  by_cases ha : a ∈ xs
  · have haΔ : a ∈ Δ := hxs a ha
    have hcΔ : List.count a Δ = 1 := hΔ.count_of_mem haΔ
    have hcx : 0 < List.count a xs := List.count_pos_iff.2 ha
    have hD : a ∈ xs.eraseDups := List.mem_eraseDups.2 ha
    have hDc : xs.eraseDups.contains a = true := List.contains_iff_mem.2 hD
    simp only [hD, haΔ, and_self, ite_true, hDc, Bool.not_true, Bool.and_false, Bool.false_eq_true,
      ite_false, hcΔ]
    split <;> omega
  · have hD : a ∉ xs.eraseDups := fun h => ha (List.mem_eraseDups.1 h)
    have hDc : xs.eraseDups.contains a = false := by
      cases h : xs.eraseDups.contains a
      · rfl
      · exact absurd (List.contains_iff_mem.1 h) hD
    have hcx : List.count a xs = 0 := List.count_eq_zero.2 ha
    simp only [hD, false_and, ite_false, hDc, Bool.not_false, Bool.and_true, hcx]
    cases L.contains a <;> simp

theorem length_filter_two {Δ : List FVarId} (p q : FVarId → Bool) :
    (Δ.filter (fun x => !p x && q x)).length + (Δ.filter p).length ≤ Δ.length := by
  induction Δ with
  | nil => simp
  | cons b Δ ih =>
    simp only [List.filter_cons, List.length_cons]
    cases hp : p b <;> cases hq : q b <;> simp <;> omega

/-- The owned arguments of an application of object variables, all flags `true`. -/
theorem filterMap_zipIdx_fvar {F : Arg .impure × Nat → Option FVarId} :
    ∀ (xs : List FVarId) (n : Nat), (∀ x ∈ xs, ∀ i, F (.fvar x, i) = some x) →
      ((xs.map Arg.fvar).zipIdx n).filterMap F = xs
  | [], _, _ => rfl
  | x :: xs, n, h => by
    simp only [List.map_cons, List.zipIdx_cons, List.filterMap_cons, h x List.mem_cons_self n]
    rw [filterMap_zipIdx_fvar xs (n + 1) fun z hz i => h z (List.mem_cons_of_mem _ hz) i]

theorem ownedArgs_fvars {C : RC.Ctx} {fl : List Bool} (hfl : ∀ b ∈ fl, b = true)
    {args : Array (Arg .impure)} {xs : List FVarId} (hargs : args.toList = xs.map Arg.fvar)
    (hobj : ∀ x ∈ xs, C.isObj x = true) : RC.ownedArgs C fl args = xs := by
  unfold RC.ownedArgs
  rw [hargs]
  refine filterMap_zipIdx_fvar xs 0 fun x hx i => ?_
  have hg : fl[i]?.getD true = true := by
    cases h : fl[i]? with
    | none => rfl
    | some b => exact hfl b (List.mem_of_getElem? h)
  simp [List.getD_eq_getElem?_getD, hg, hobj x hx]

/-! ## Liveness -/

theorem live_let_mem {C : RC.Ctx} {d : LetDecl .impure} {k : Code .impure} {z : FVarId}
    (hz : z ∈ RC.live C k) (hne : z ≠ d.fvarId) : z ∈ RC.live C (.let d k) := by
  unfold RC.live at *
  rw [RC.fv]
  refine List.mem_append_right _ (List.mem_filter.2 ⟨hz, ?_⟩)
  simpa using hne

theorem live_letVars_mem {C : RC.Ctx} {d : LetDecl .impure} {k : Code .impure} {z : FVarId}
    (hz : z ∈ RC.letVars d.value) : z ∈ RC.live C (.let d k) := by
  unfold RC.live
  rw [RC.fv]
  exact List.mem_append_left _ hz

theorem live_cases_discr {C : RC.Ctx} {cs : Cases .impure} : cs.discr ∈ RC.live C (.cases cs) := by
  unfold RC.live; rw [RC.fv]; exact List.mem_cons_self

theorem live_cases_alt {C : RC.Ctx} {cs : Cases .impure} {j : Nat} (hj : j < cs.alts.size)
    {z : FVarId} (hz : z ∈ RC.live C cs.alts[j].getCode) : z ∈ RC.live C (.cases cs) := by
  unfold RC.live at *; rw [RC.fv]
  refine List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨⟨cs.alts[j], Array.getElem_mem hj⟩, ?_, hz⟩)
  simp

theorem live_return {C : RC.Ctx} {x : FVarId} : x ∈ RC.live C (.return x) := by
  unfold RC.live; rw [RC.fv]; exact List.mem_cons_self

theorem altForTag_mem {l : List (Alt .impure)} {t : Nat} {c : Code .impure}
    (h : altForTag l t = some c) : ∃ a ∈ l, a.getCode = c := by
  rw [altForTag_eq] at h
  cases h1 : l.findSome? (fun a => if ctorTag? a = some t then some a.getCode else none) with
  | some c' =>
    rw [h1] at h
    have hc : c' = c := by simpa using h
    subst hc
    obtain ⟨a, ha, hfa⟩ := List.exists_of_findSome?_eq_some h1
    refine ⟨a, ha, ?_⟩
    split at hfa
    · simpa using hfa
    · cases hfa
  | none =>
    rw [h1] at h
    have h2 : l.findSome? (fun a => if isDflt a then some a.getCode else none) = some c := by
      simpa using h
    obtain ⟨a, ha, hfa⟩ := List.exists_of_findSome?_eq_some h2
    refine ⟨a, ha, ?_⟩
    split at hfa
    · simpa using hfa
    · cases hfa

/-! ## The source judgment -/

/-- A variable of the environment of object representation. -/
def InEnv (env : Compiler.Env) (z : FVarId) : Prop := ∃ q, env.vars[z]? = some (q, .obj)

/-- Every variable of the environment is an object, and the pass's context knows it. -/
def EnvObj (C : RC.Ctx) (env : Compiler.Env) : Prop :=
  ∀ z q t, env.vars[z]? = some (q, t) → t = .obj ∧ C.isObj z = true

theorem InEnv.insert {env env' : Compiler.Env} {z y : FVarId} {r : String}
    (hv : env'.vars = env.vars.insert y (r, .obj)) (h : InEnv env z) : InEnv env' z := by
  obtain ⟨q, hq⟩ := h
  unfold InEnv; rw [hv]
  by_cases hyz : y = z
  · subst hyz; exact ⟨r, by simp⟩
  · exact ⟨q, by simp [Std.HashMap.getElem?_insert, hyz, hq]⟩

theorem InEnv.self {env env' : Compiler.Env} {y : FVarId} {r : String}
    (hv : env'.vars = env.vars.insert y (r, .obj)) : InEnv env' y := by
  unfold InEnv; rw [hv]; exact ⟨r, by simp⟩

theorem EnvObj.insert {C : RC.Ctx} {env env' : Compiler.Env} {y : FVarId} {r : String}
    (hv : env'.vars = env.vars.insert y (r, .obj)) (h : EnvObj C env) (hy : C.isObj y = true) :
    EnvObj C env' := by
  intro z q t hz
  rw [hv] at hz
  by_cases hyz : y = z
  · subst hyz
    simp at hz
    exact ⟨hz.2.symm, hy⟩
  · have : env.vars[z]? = some (q, t) := by simpa [Std.HashMap.getElem?_insert, hyz] using hz
    exact h z q t this

theorem InEnv.ne {env : Compiler.Env} {z y : FVarId} (h : InEnv env z) (hy : env.vars[y]? = none) :
    z ≠ y := by
  rintro rfl; obtain ⟨q, hq⟩ := h; rw [hq] at hy; cases hy

theorem InEnv.obj {C : RC.Ctx} {env : Compiler.Env} {z : FVarId} (h : InEnv env z)
    (hEO : EnvObj C env) : C.isObj z = true := by
  obtain ⟨q, hq⟩ := h; exact (hEO z q .obj hq).2

theorem perm_filter_not {α : Type} (p : α → Bool) (l : List α) :
    l.Perm (l.filter (fun x => !p x) ++ l.filter p) :=
  ((List.filter_append_perm p l).symm.trans (List.perm_append_comm))

theorem nodup_append_single {l : List FVarId} {y : FVarId} (h : l.Nodup) (hy : y ∉ l) :
    (l ++ [y]).Nodup :=
  List.nodup_append.2 ⟨h, by simp, fun a ha b hb => by
    rw [List.mem_singleton] at hb; subst hb; exact fun e => hy (e ▸ ha)⟩

/-- **The source judgment**: the semantic premises of `RCFragL` on code before the pass (the
    values of the variables, the constructors of the discriminants, the callee specifications,
    the budget), without owned or borrowed lists and without `inc`/`dec`. The budget is an upper
    bound on the increments and allocations of the pass's output: one per projection and per
    allocated object, and one per argument of a constructor or call; a call needs the callee's
    budget besides. `C` is the pass's context (the callee's parameter flags, the object
    variables); every binder is new in the environment. Non-taken alternatives are derived for
    some environment and budget (`ρs`, `Bs`), as in `RCFragL`. -/
inductive SrcL (R : RtCtx) (Pg : IProg) (call : CallOracle) (C : RC.Ctx) :
    Compiler.Env → IEnv → Nat → Code .impure → Prop
  | ret (env : Compiler.Env) (ρ : IEnv) (B : Nat) (x : FVarId) (q : String) (w : IVal) :
      env.vars[x]? = some (q, .obj) → ρ.find? x = some w → IVal.FirstClass w →
      SrcL R Pg call C env ρ B (.return x)
  | oproj (env : Compiler.Env) (ρ : IEnv) (B : Nat) (d : LetDecl .impure) (k : Code .impure)
      (i : Nat) (x : FVarId) (q : String) (ci : CtorInfo) (objs : List IVal) (sc : List (Nat × Nat))
      (w : IVal) :
      d.value = .oproj i x → rtyOf d.type = .ok .obj → env.vars[x]? = some (q, .obj) →
      ρ.find? x = some (.ctor ci objs sc) → ci.cidx < 245 → objs[i]? = some w → IVal.FirstClass w →
      env.vars[d.fvarId]? = none → C.isObj d.fvarId = true → 1 ≤ B →
      (∀ r, SrcL R Pg call C { env with vars := env.vars.insert d.fvarId (r, .obj) }
        ((d.fvarId, w) :: ρ) (B - 1) k) →
      SrcL R Pg call C env ρ B (.let d k)
  | cases (env : Compiler.Env) (ρ : IEnv) (B : Nat) (cs : Cases .impure) (q : String)
      (ci : CtorInfo) (os : List IVal) (sc : List (Nat × Nat)) (code₀ : Code .impure)
      (ρs : Nat → IEnv) (Bs : Nat → Nat) :
      env.vars[cs.discr]? = some (q, .obj) → ρ.find? cs.discr = some (.ctor ci os sc) →
      (∀ (j k : Nat), (cs.alts[j]?.bind ctorTag?) = some k → k < 2 ^ 64) →
      altForTag cs.alts.toList ci.cidx = some code₀ →
      SrcL R Pg call C env ρ B code₀ →
      (∀ (j : Nat) (h : j < cs.alts.size), SrcL R Pg call C env (ρs j) (Bs j) cs.alts[j].getCode) →
      SrcL R Pg call C env ρ B (.cases cs)
  | ctor (env : Compiler.Env) (ρ : IEnv) (xs : List FVarId) (B : Nat) (d : LetDecl .impure)
      (k : Code .impure) (ci : CtorInfo) (args : Array (Arg .impure)) (vs : List IVal) :
      d.value = .ctor ci args → rtyOf d.type = .ok .obj → args.toList = xs.map Arg.fvar →
      ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) xs vs →
      (∀ x ∈ xs, ∃ q, env.vars[x]? = some (q, .obj)) → xs.length = ci.size → ci.cidx < 245 →
      ci.size < 256 → 0 < ci.size → ci.usize = 0 → ci.ssize = 0 →
      env.vars[d.fvarId]? = none → C.isObj d.fvarId = true → xs.length + 1 ≤ B →
      (∀ r, SrcL R Pg call C (ctorEnv env d.fvarId r ci) ((d.fvarId, .ctor ci vs []) :: ρ)
        (B - xs.length - 1) k) →
      SrcL R Pg call C env ρ B (.let d k)
  | call (env : Compiler.Env) (ρ : IEnv) (xs : List FVarId) (B : Nat) (Bf : List IVal → Nat)
      (Pre : List IVal → Prop) (Bk : Nat) (d : LetDecl .impure) (k : Code .impure) (f : Name)
      (args : Array (Arg .impure)) (vs : List IVal) (fd : Decl .impure) (ps : List RTy)
      (fl : List Bool) :
      d.value = .fap f args → rtyOf d.type = .ok .obj → args.toList = xs.map Arg.fvar →
      ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) xs vs →
      (∀ x ∈ xs, ∃ q, env.vars[x]? = some (q, .obj)) →
      SigT Pg f fd ps .obj → (∀ t ∈ ps, t = .obj) → xs.length = ps.length →
      C.params f = some fl → (∀ b ∈ fl, b = true) →
      CallSpecC R Pg call f ps.length Bf Pre → Pre vs →
      env.vars[d.fvarId]? = none → C.isObj d.fvarId = true → Bf vs + xs.length + Bk ≤ B →
      (∀ r w, IVal.FirstClass w → SrcL R Pg call C
        { env with vars := env.vars.insert d.fvarId (r, .obj) } ((d.fvarId, w) :: ρ) Bk k) →
      SrcL R Pg call C env ρ B (.let d k)
  | lit (env : Compiler.Env) (ρ : IEnv) (B : Nat) (d : LetDecl .impure) (k : Code .impure)
      (n : Nat) :
      d.value = .lit (.nat n) → n < 2 ^ 63 → rtyOf d.type = .ok .obj →
      env.vars[d.fvarId]? = none → C.isObj d.fvarId = true → 1 ≤ B →
      (∀ r, SrcL R Pg call C { env with vars := env.vars.insert d.fvarId (r, .obj) }
        ((d.fvarId, .num n) :: ρ) (B - 1) k) →
      SrcL R Pg call C env ρ B (.let d k)
  | erased (env : Compiler.Env) (ρ : IEnv) (B : Nat) (d : LetDecl .impure) (k : Code .impure) :
      d.value = .erased → rtyOf d.type = .ok .obj → env.vars[d.fvarId]? = none →
      C.isObj d.fvarId = true → 1 ≤ B →
      (∀ r, SrcL R Pg call C { env with vars := env.vars.insert d.fvarId (r, .obj) }
        ((d.fvarId, .erased) :: ρ) (B - 1) k) →
      SrcL R Pg call C env ρ B (.let d k)
  | ctor0 (env : Compiler.Env) (ρ : IEnv) (B : Nat) (d : LetDecl .impure) (k : Code .impure)
      (ci : CtorInfo) (args : Array (Arg .impure)) :
      d.value = .ctor ci args → rtyOf d.type = .ok .obj → args.size = ci.size →
      (ci.size == 0 && ci.usize == 0 && ci.ssize == 0) = true → ci.cidx < 2 ^ 63 →
      env.vars[d.fvarId]? = none → C.isObj d.fvarId = true → 1 ≤ B →
      (∀ r, SrcL R Pg call C (ctorEnv env d.fvarId r ci) ((d.fvarId, .ctor ci [] []) :: ρ)
        (B - 1) k) →
      SrcL R Pg call C env ρ B (.let d k)

/-- The statement of `rcCode_fragL` for one piece of code: under the pass's invariant on the owned
    list `Δ`, the pass's output is in `RCFragL`. -/
def PassFrag (R : RtCtx) (Pg : IProg) (call : CallOracle) (Tx : List Nat) (C : RC.Ctx)
    (env : Compiler.Env) (ρ : IEnv) (B : Nat) (c : Code .impure) : Prop :=
  ∀ (Δ V : List FVarId), Δ.Nodup → (∀ z ∈ Δ, InEnv env z) → (∀ z ∈ V, InEnv env z) →
    EnvObj C env → (∀ z ∈ RC.live C c, C.isObj z = true → z ∈ Δ) →
    RCFragL R Pg call Tx env ρ Δ V B (RC.rcCode C Δ c)

/-- **The tail of a block**: the decrements `D`, then the pass's output with the owned list `Δk`
    (the owned references `O` are those of `D` and `Δk`). -/
theorem fragL_tail {C : RC.Ctx} {env : Compiler.Env} {ρ : IEnv} {B : Nat} {k : Code .impure}
    (ih : PassFrag R Pg call Tx C env ρ B k) {D Δk O V : List FVarId} (hO : O.Perm (D ++ Δk))
    (hΔk : Δk.Nodup) (hΔe : ∀ z ∈ Δk, InEnv env z) (hD : ∀ z ∈ D, InEnv env z)
    (hV : ∀ z ∈ V, InEnv env z) (hEO : EnvObj C env)
    (hlive : ∀ z ∈ RC.live C k, C.isObj z = true → z ∈ Δk) :
    RCFragL R Pg call Tx env ρ O V B (RC.decs D (RC.rcCode C Δk k)) := by
  refine RCFragL.of_perm hO (fragL_decs D hD (W := if D = [] then V else []) (fun h => by simp [h])
    (fun h => by simp [h]) ?_)
  refine ih Δk _ hΔk hΔe ?_ hEO hlive
  intro z hz
  split at hz
  · exact hV z hz
  · cases hz

/-- The tail after a `let` whose result `y` is owned and live: the decrements of the dead `D`,
    then the pass's output with the owned list `Δ` restricted to the live variables, and `y`. -/
theorem fragL_tailY_live {C : RC.Ctx} {env env' : Compiler.Env} {ρ' : IEnv} {B : Nat}
    {k : Code .impure} {y : FVarId} {r : String} (hv : env'.vars = env.vars.insert y (r, .obj))
    (ih : PassFrag R Pg call Tx C env' ρ' B k) {Δ D Orest V : List FVarId}
    (hO : Orest.Perm (D ++ Δ.filter fun x => (RC.live C k).contains x))
    (hΔ : Δ.Nodup) (hΔe : ∀ z ∈ Δ, InEnv env z) (hD : ∀ z ∈ D, InEnv env z)
    (hV : ∀ z ∈ V, InEnv env' z) (hEO : EnvObj C env) (hyn : env.vars[y]? = none)
    (hyobj : C.isObj y = true)
    (hlive : ∀ z ∈ RC.live C k, C.isObj z = true → z ≠ y → z ∈ Δ) :
    RCFragL R Pg call Tx env' ρ' (y :: Orest) V B
      (RC.decs D (RC.rcCode C (Δ.filter (fun x => (RC.live C k).contains x) ++ [y]) k)) := by
  refine fragL_tail ih ?_ (nodup_append_single (hΔ.filter _) fun h =>
      (hΔe y (List.mem_filter.1 h).1).ne hyn rfl) ?_ (fun z hz => (hD z hz).insert hv) hV
    (hEO.insert hv hyobj) ?_
  · refine (List.Perm.cons y hO).trans ?_
    refine (List.perm_append_singleton _ _).symm.trans ?_
    rw [List.append_assoc]
  · intro z hz
    rcases List.mem_append.1 hz with h | h
    · exact (hΔe z (List.mem_filter.1 h).1).insert hv
    · rw [List.mem_singleton] at h; subst h; exact InEnv.self hv
  · intro z hz hzo
    by_cases hzy : z = y
    · subst hzy; exact List.mem_append_right _ List.mem_cons_self
    · exact List.mem_append_left _ (List.mem_filter.2 ⟨hlive z hz hzo hzy, List.contains_iff_mem.2 hz⟩)

/-- The tail after a `let` whose result `y` is owned and dead: `dec y`, the decrements of the
    dead `D`, then the pass's output with the owned list `Δ` restricted to the live variables. -/
theorem fragL_tailY_dead {C : RC.Ctx} {env env' : Compiler.Env} {ρ' : IEnv} {B : Nat}
    {k : Code .impure} {y : FVarId} {r : String} (hv : env'.vars = env.vars.insert y (r, .obj))
    (ih : PassFrag R Pg call Tx C env' ρ' B k) {Δ D Orest V : List FVarId}
    (hO : Orest.Perm (D ++ Δ.filter fun x => (RC.live C k).contains x))
    (hΔ : Δ.Nodup) (hΔe : ∀ z ∈ Δ, InEnv env z) (hD : ∀ z ∈ D, InEnv env z)
    (hV : ∀ z ∈ V, InEnv env' z) (hEO : EnvObj C env) (hyobj : C.isObj y = true)
    (hyL : y ∉ RC.live C k)
    (hlive : ∀ z ∈ RC.live C k, C.isObj z = true → z ≠ y → z ∈ Δ) :
    RCFragL R Pg call Tx env' ρ' (y :: Orest) V B
      (RC.mkDec y (RC.decs D (RC.rcCode C (Δ.filter (fun x => (RC.live C k).contains x)) k))) := by
  show RCFragL R Pg call Tx env' ρ' (y :: Orest) V B
    (RC.decs (y :: D) (RC.rcCode C (Δ.filter (fun x => (RC.live C k).contains x)) k))
  refine fragL_tail ih (List.Perm.cons y hO) (hΔ.filter _) (fun z hz => (hΔe z (List.mem_filter.1 hz).1).insert hv)
    ?_ hV (hEO.insert hv hyobj) ?_
  · intro z hz
    rcases List.mem_cons.1 hz with h | h
    · subst h; exact InEnv.self hv
    · exact (hD z h).insert hv
  · intro z hz hzo
    have hzy : z ≠ y := fun e => hyL (e ▸ hz)
    exact List.mem_filter.2 ⟨hlive z hz hzo hzy, List.contains_iff_mem.2 hz⟩

/-! ## The cases -/

/-- An alternative after the pass: the owned variables not live in it decremented, then the pass
    with the owned variables live in it. -/
def altTail (C : RC.Ctx) (Δ : List FVarId) (c : Code .impure) : Code .impure :=
  RC.decs (Δ.filter fun x => !(RC.live C c).contains x)
    (RC.rcCode C (Δ.filter fun x => (RC.live C c).contains x) c)

theorem rcCode_cases (C : RC.Ctx) (Δ : List FVarId) (cs : Cases .impure) :
    RC.rcCode C Δ (.cases cs) =
      .cases (cs.updateAlts (cs.alts.map fun a => RC.altWith a (altTail C Δ a.getCode))) := by
  rw [RC.rcCode]
  congr 2
  apply Array.ext
  · simp
  · intro i h1 h2; simp [altTail]

theorem ctorTag?_altWith (a : Alt .impure) (c : Code .impure) : ctorTag? (RC.altWith a c) = ctorTag? a := by
  cases a <;> rfl

theorem altForTag_map (G : Code .impure → Code .impure) (alts : List (Alt .impure)) (t : Nat) :
    altForTag (alts.map fun a => RC.altWith a (G a.getCode)) t = (altForTag alts t).map G := by
  unfold altForTag
  refine RCPass.orElse_findSome_map _ _ _ _ _ ?_ ?_
  · intro a; cases a with
    | ctorAlt i c h =>
      simp only [RC.altWith, Alt.getCode]
      split <;> rfl
    | _ => rfl
  · intro a; cases a <;> rfl

theorem fragL_altTail {C : RC.Ctx} {env : Compiler.Env} {ρ : IEnv} {B : Nat} {c : Code .impure}
    (ih : PassFrag R Pg call Tx C env ρ B c) {Δ V : List FVarId} (hΔ : Δ.Nodup)
    (hΔe : ∀ z ∈ Δ, InEnv env z) (hV : ∀ z ∈ V, InEnv env z) (hEO : EnvObj C env)
    (hlive : ∀ z ∈ RC.live C c, C.isObj z = true → z ∈ Δ) :
    RCFragL R Pg call Tx env ρ Δ V B (altTail C Δ c) :=
  fragL_tail ih (perm_filter_not _ Δ) (hΔ.filter _) (fun z hz => hΔe z (List.mem_filter.1 hz).1)
    (fun z hz => hΔe z (List.mem_filter.1 hz).1) hV hEO
    (fun z hz hzo => List.mem_filter.2 ⟨hlive z hz hzo, List.contains_iff_mem.2 hz⟩)

theorem passFrag_cases {C : RC.Ctx} {env : Compiler.Env} {ρ : IEnv} {B : Nat} {cs : Cases .impure}
    {q : String} {ci : CtorInfo} {os : List IVal} {sc : List (Nat × Nat)} {code₀ : Code .impure}
    {ρs : Nat → IEnv} {Bs : Nat → Nat}
    (hq : env.vars[cs.discr]? = some (q, .obj)) (hx : ρ.find? cs.discr = some (.ctor ci os sc))
    (hw : ∀ (j k : Nat), (cs.alts[j]?.bind ctorTag?) = some k → k < 2 ^ 64)
    (halt : altForTag cs.alts.toList ci.cidx = some code₀)
    (ih0 : PassFrag R Pg call Tx C env ρ B code₀)
    (ih : ∀ (j : Nat) (h : j < cs.alts.size), PassFrag R Pg call Tx C env (ρs j) (Bs j) cs.alts[j].getCode) :
    PassFrag R Pg call Tx C env ρ B (.cases cs) := by
  intro Δ V hΔ hΔe hV hEO hlive
  rw [rcCode_cases]
  have hd : (cs.updateAlts (cs.alts.map fun a => RC.altWith a (altTail C Δ a.getCode))).discr = cs.discr :=
    RCPass.updateAlts_discr _ _
  have ha : (cs.updateAlts (cs.alts.map fun a => RC.altWith a (altTail C Δ a.getCode))).alts =
      cs.alts.map fun a => RC.altWith a (altTail C Δ a.getCode) := RCPass.updateAlts_alts _ _
  have hmem : ∀ c ∈ cs.alts.toList.map Alt.getCode, ∀ z ∈ RC.live C c, C.isObj z = true → z ∈ Δ := by
    intro c hc z hz hzo
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hc
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
    exact hlive z (live_cases_alt (by simpa using hj) (by simpa using hz)) hzo
  refine RCFragL.cases env ρ Δ V B _ q ci os sc (altTail C Δ code₀) ρs (fun _ => Δ) (fun _ => V) Bs
    (by rw [hd]; exact hq) (by rw [hd]; exact hx) ?_ ?_ ?_ ?_ ?_
  · intro j k hk
    rw [ha, Array.getElem?_map] at hk
    refine hw j k ?_
    cases h : cs.alts[j]? with
    | none => rw [h] at hk; cases hk
    | some a => rw [h] at hk; simpa [ctorTag?_altWith] using hk
  · rw [ha, Array.toList_map, altForTag_map, halt]; rfl
  · rw [hd]; exact .inl (hlive _ live_cases_discr (InEnv.obj (env := env) ⟨q, hq⟩ hEO))
  · obtain ⟨a, ha', hac⟩ := altForTag_mem halt
    refine fragL_altTail ih0 hΔ hΔe hV hEO ?_
    exact hmem code₀ (List.mem_map.2 ⟨a, ha', hac⟩)
  · intro j hj
    have hj' : j < cs.alts.size := by rw [ha] at hj; simpa using hj
    have e : (cs.updateAlts (cs.alts.map fun a => RC.altWith a (altTail C Δ a.getCode))).alts[j].getCode =
        altTail C Δ cs.alts[j].getCode := by
      simp only [ha, Array.getElem_map, RCPass.altWith_getCode]
    rw [e]
    exact fragL_altTail (ih j hj') hΔ hΔe hV hEO fun z hz hzo => hlive z (live_cases_alt hj' hz) hzo

/-! ## `return` -/

theorem count_single_self (x : FVarId) : RC.count [x] x = 1 := by
  unfold RC.count; simp

theorem count_single_ne {x z : FVarId} (h : z ≠ x) : RC.count [x] z = 0 := by
  unfold RC.count
  have : (x == z) = false := beq_false_of_ne fun e => h e.symm
  simp [this]

theorem passFrag_ret {C : RC.Ctx} {env : Compiler.Env} {ρ : IEnv} {B : Nat} {x : FVarId} {q : String}
    {w : IVal} (hq : env.vars[x]? = some (q, .obj)) (hx : ρ.find? x = some w) (hfc : IVal.FirstClass w) :
    PassFrag R Pg call Tx C env ρ B (.return x) := by
  intro Δ V hΔ hΔe hV hEO hlive
  have hobj : C.isObj x = true := (hEO x q .obj hq).2
  have hxΔ : x ∈ Δ := hlive x live_return hobj
  rw [RC.rcCode]
  simp only [hobj, ite_true]
  unfold RC.settle
  rw [incs_zero _ _ (by
    intro p hp
    obtain ⟨z, -, rfl⟩ := List.mem_map.1 hp
    by_cases hz : z = x
    · subst hz; simp [count_single_self]
    · simp [count_single_ne hz])]
  have hperm : Δ.Perm (Δ.filter (fun z => RC.count [x] z == 0) ++ [x]) := by
    refine List.perm_iff_count.2 fun a => ?_
    rw [List.count_append, count_filter_eq]
    by_cases hax : a = x
    · subst hax
      simp [count_single_self, hΔ.count_of_mem hxΔ]
    · have : (x == a) = false := beq_false_of_ne fun e => hax e.symm
      simp [count_single_ne hax, List.count_cons, this]
  refine RCFragL.of_perm hperm (fragL_decs _ (fun z hz => hΔe z (List.mem_filter.1 hz).1)
    (W := if Δ.filter (fun z => RC.count [x] z == 0) = [] then V else []) (fun h => by simp [h])
    (fun h => by simp [h]) (.ret env ρ _ B x q w hq hx hfc))

/-! ## `let` -/

theorem initAfter_none {C : RC.Ctx} {y : FVarId} {v : LetValue .impure} {k : Code .impure}
    (h : RC.initHdr v = none) : RC.initAfter C y v k = k := by
  unfold RC.initAfter; split <;> simp [h]

theorem initAfter_ctor {C : RC.Ctx} {y : FVarId} {ci : CtorInfo} {args : Array (Arg .impure)}
    {k : Code .impure} (hinit : C.init = true) (hy : C.isObj y = true) (hpos : 0 < ci.size) :
    RC.initAfter C y (.ctor ci args) k =
      RC.mkInit y (RC.initWord ci.cidx ci.size (ctorBytes ci.size ci.usize ci.ssize)) k := by
  unfold RC.initAfter RC.initHdr
  have : (ci.size == 0) = false := by simp; omega
  simp [hinit, hy, this]

theorem flatMap_argVars_fvars : ∀ xs : List FVarId, (xs.map Arg.fvar).flatMap RC.argVars = xs
  | [] => rfl
  | x :: xs => by simp [RC.argVars, flatMap_argVars_fvars xs]

theorem argsVars_fvars {args : Array (Arg .impure)} {xs : List FVarId}
    (hargs : args.toList = xs.map Arg.fvar) : RC.argsVars args = xs := by
  unfold RC.argsVars; rw [hargs]; exact flatMap_argVars_fvars xs

theorem passFrag_oproj {C : RC.Ctx} {env : Compiler.Env} {ρ : IEnv} {B : Nat} {d : LetDecl .impure}
    {k : Code .impure} {i : Nat} {x : FVarId} {q : String} {ci : CtorInfo} {objs : List IVal}
    {sc : List (Nat × Nat)} {w : IVal}
    (hval : d.value = .oproj i x) (hty : rtyOf d.type = .ok .obj) (hq : env.vars[x]? = some (q, .obj))
    (hx : ρ.find? x = some (.ctor ci objs sc)) (htag : ci.cidx < 245) (hw : objs[i]? = some w) (hfc : IVal.FirstClass w)
    (hyn : env.vars[d.fvarId]? = none) (hyobj : C.isObj d.fvarId = true) (hB : 1 ≤ B)
    (ih : ∀ r, PassFrag R Pg call Tx C { env with vars := env.vars.insert d.fvarId (r, .obj) }
      ((d.fvarId, w) :: ρ) (B - 1) k) :
    PassFrag R Pg call Tx C env ρ B (.let d k) := by
  intro Δ V hΔ hΔe hV hEO hlive
  have hxΔ : x ∈ Δ := hlive x (live_letVars_mem (by rw [hval]; simp [RC.letVars]))
    (InEnv.obj (env := env) ⟨q, hq⟩ hEO)
  have hyΔ : d.fvarId ∉ Δ := fun h => (hΔe _ h).ne hyn rfl
  have hyV : d.fvarId ∉ V := fun h => (hV _ h).ne hyn rfl
  have hlive' : ∀ z ∈ RC.live C k, C.isObj z = true → z ≠ d.fvarId → z ∈ Δ :=
    fun z hz hzo hne => hlive z (live_let_mem hz hne) hzo
  rw [RC.rcCode]
  simp only [hval, RC.consumed, List.eraseDups_nil, List.filterMap_nil, RC.incs,
    initAfter_none (show RC.initHdr (.oproj i x) = none from rfl), List.contains_nil, Bool.not_false,
    Bool.and_true, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false, Bool.true_and, hyobj]
  refine RCFragL.oproj env ρ Δ V B d _ i x q ci objs sc w hval hty hq hx htag hw hfc (.inl hxΔ) hyΔ hyV
    fun r => ?_
  have hV' : ∀ z ∈ d.fvarId :: V, InEnv { env with vars := env.vars.insert d.fvarId (r, .obj) } z := by
    intro z hz
    rcases List.mem_cons.1 hz with h | h
    · subst h; exact InEnv.self rfl
    · exact (hV z h).insert rfl
  by_cases hyL : d.fvarId ∈ RC.live C k
  · have hc : (RC.live C k).contains d.fvarId = true := List.contains_iff_mem.2 hyL
    simp only [hc, ite_true]
    refine .inc _ _ Δ (d.fvarId :: V) B d.fvarId 1 true false _ rfl r (by simp) (.inr List.mem_cons_self)
      hB rfl ?_
    exact fragL_tailY_live rfl (ih r) (perm_filter_not _ Δ) hΔ hΔe
      (fun z hz => hΔe z (List.mem_filter.1 hz).1) hV' hEO hyn hyobj hlive'
  · have hc : (RC.live C k).contains d.fvarId = false := by
      cases h : (RC.live C k).contains d.fvarId
      · rfl
      · exact absurd (List.contains_iff_mem.1 h) hyL
    simp only [hc, Bool.false_eq_true, ite_false, List.append_nil]
    refine (fragL_tail (ih r) (perm_filter_not _ Δ) (hΔ.filter _)
      (fun z hz => (hΔe z (List.mem_filter.1 hz).1).insert rfl)
      (fun z hz => (hΔe z (List.mem_filter.1 hz).1).insert rfl) hV' (hEO.insert rfl hyobj) ?_).mono_budget
      (by omega)
    intro z hz hzo
    have hzy : z ≠ d.fvarId := fun e => hyL (e ▸ hz)
    exact List.mem_filter.2 ⟨hlive' z hz hzo hzy, List.contains_iff_mem.2 hz⟩

/-- The increments before a consuming `let`: their variables are owned, their number is at most
    the number of consumed references. -/
theorem pre_facts {Δ xs L : List FVarId} (hΔ : Δ.Nodup) (hxs : ∀ x ∈ xs, x ∈ Δ) :
    let pre := xs.eraseDups.filterMap fun x => if Δ.contains x = true then
        some (x, (RC.count xs x + if L.contains x = true then 1 else 0) - 1) else none
    (∀ p ∈ pre, p.1 ∈ Δ) ∧ incsSum pre ≤ xs.length := by
  intro pre
  refine ⟨fun p hp => ?_, ?_⟩
  · obtain ⟨z, -, hz⟩ := List.mem_filterMap.1 hp
    split at hz
    · rename_i h; cases hz; exact List.contains_iff_mem.1 h
    · cases hz
  · have hl := (pre_perm (L := L) hΔ hxs).length_eq
    simp only [List.length_append, incsList_length] at hl
    have := length_filter_two (Δ := Δ) (fun x => L.contains x) (fun x => !xs.eraseDups.contains x)
    simp only [pre]
    omega

/-- The owned list after the increments of a consuming `let`, rearranged: the consumed `xs`,
    then the dead and the live owned variables. -/
theorem fragL_consume {env : Compiler.Env} {ρ : IEnv} {Δ V xs : List FVarId} {B : Nat}
    {L : List FVarId} {c : Code .impure} (hΔ : Δ.Nodup) (hxs : ∀ x ∈ xs, x ∈ Δ)
    (hΔe : ∀ z ∈ Δ, InEnv env z)
    (h : ∀ B', B - xs.length ≤ B' →
      RCFragL R Pg call Tx env ρ (xs ++ (Δ.filter (fun x => !L.contains x && !xs.eraseDups.contains x) ++
        Δ.filter (fun x => L.contains x))) V B' c) (hB : xs.length ≤ B) :
    RCFragL R Pg call Tx env ρ Δ V B (RC.incs (xs.eraseDups.filterMap fun x => if Δ.contains x = true then
        some (x, (RC.count xs x + if L.contains x = true then 1 else 0) - 1) else none) c) := by
  obtain ⟨hpre, hsum⟩ := pre_facts (L := L) hΔ hxs
  refine fragL_incs _ (fun p hp => .inl (hpre p hp)) (fun p hp => hΔe _ (hpre p hp)) (by omega) ?_
  exact RCFragL.of_perm (pre_perm hΔ hxs) (h _ (by omega))

theorem passFrag_ctor {C : RC.Ctx} (hinit : C.init = true) {env : Compiler.Env} {ρ : IEnv}
    {xs : List FVarId} {B : Nat} {d : LetDecl .impure} {k : Code .impure} {ci : CtorInfo}
    {args : Array (Arg .impure)} {vs : List IVal}
    (hval : d.value = .ctor ci args) (hty : rtyOf d.type = .ok .obj) (hargs : args.toList = xs.map Arg.fvar)
    (hxv : ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) xs vs)
    (hxo : ∀ x ∈ xs, ∃ q, env.vars[x]? = some (q, .obj)) (hsz : xs.length = ci.size)
    (htag : ci.cidx < 245) (hsz256 : ci.size < 256) (hpos : 0 < ci.size) (hus : ci.usize = 0)
    (hss : ci.ssize = 0) (hyn : env.vars[d.fvarId]? = none) (hyobj : C.isObj d.fvarId = true)
    (hB : xs.length + 1 ≤ B)
    (ih : ∀ r, PassFrag R Pg call Tx C (ctorEnv env d.fvarId r ci) ((d.fvarId, .ctor ci vs []) :: ρ)
      (B - xs.length - 1) k) :
    PassFrag R Pg call Tx C env ρ B (.let d k) := by
  intro Δ V hΔ hΔe hV hEO hlive
  have hxobj : ∀ x ∈ xs, C.isObj x = true := fun x hx => InEnv.obj (hxo x hx) hEO
  have hcons : RC.consumed C d.value = xs := by
    rw [hval]; exact ownedArgs_fvars (fl := []) (by simp) hargs hxobj
  have hxΔ : ∀ x ∈ xs, x ∈ Δ := fun x hx =>
    hlive x (live_letVars_mem (by rw [hval]; simp only [RC.letVars, argsVars_fvars hargs]; exact hx))
      (hxobj x hx)
  have hyΔ : d.fvarId ∉ Δ := fun h => (hΔe _ h).ne hyn rfl
  have hyV : d.fvarId ∉ V := fun h => (hV _ h).ne hyn rfl
  have hlive' : ∀ z ∈ RC.live C k, C.isObj z = true → z ≠ d.fvarId → z ∈ Δ :=
    fun z hz hzo hne => hlive z (live_let_mem hz hne) hzo
  rw [RC.rcCode]
  simp only [hcons]
  simp only [hval, initAfter_ctor hinit hyobj hpos, Bool.not_false, Bool.and_true, Bool.false_and,
    Bool.false_eq_true, ite_false, hyobj, Bool.true_and]
  refine fragL_consume hΔ hxΔ hΔe (fun B' hB' => ?_) (by omega)
  have hyO : d.fvarId ∉ Δ.filter (fun x => !(RC.live C k).contains x && !xs.eraseDups.contains x) ++
      Δ.filter (fun x => (RC.live C k).contains x) := by
    intro h
    rcases List.mem_append.1 h with h | h <;> exact hyΔ (List.mem_filter.1 h).1
  refine RCFragL.ctor env ρ xs _ V B' d _ ci args vs hval hty hargs hxv hxo hsz htag hsz256 hpos hus hss
    hyO hyV (by omega) fun r => ?_
  have hV' : ∀ z ∈ V, InEnv (ctorEnv env d.fvarId r ci) z := fun z hz => (hV z hz).insert rfl
  have hD : ∀ z ∈ Δ.filter (fun x => !(RC.live C k).contains x && !xs.eraseDups.contains x), InEnv env z :=
    fun z hz => hΔe z (List.mem_filter.1 hz).1
  by_cases hyL : d.fvarId ∈ RC.live C k
  · have hc : (RC.live C k).contains d.fvarId = true := List.contains_iff_mem.2 hyL
    simp only [hc, ite_true, Bool.not_true, Bool.false_eq_true, ite_false]
    exact (fragL_tailY_live rfl (ih r) (List.Perm.refl _) hΔ hΔe hD hV' hEO hyn hyobj hlive').mono_budget
      (by omega)
  · have hc : (RC.live C k).contains d.fvarId = false := by
      cases h : (RC.live C k).contains d.fvarId
      · rfl
      · exact absurd (List.contains_iff_mem.1 h) hyL
    simp only [hc, Bool.not_false, ite_true, Bool.false_eq_true, ite_false, List.append_nil]
    exact (fragL_tailY_dead rfl (ih r) (List.Perm.refl _) hΔ hΔe hD hV' hEO hyobj hyL hlive').mono_budget
      (by omega)

theorem passFrag_call {C : RC.Ctx} {env : Compiler.Env} {ρ : IEnv} {xs : List FVarId} {B : Nat}
    {Bf : List IVal → Nat} {Pre : List IVal → Prop} {Bk : Nat} {d : LetDecl .impure}
    {k : Code .impure} {f : Name} {args : Array (Arg .impure)} {vs : List IVal} {fd : Decl .impure}
    {ps : List RTy} {fl : List Bool}
    (hval : d.value = .fap f args) (hty : rtyOf d.type = .ok .obj) (hargs : args.toList = xs.map Arg.fvar)
    (hxv : ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) xs vs)
    (hxo : ∀ x ∈ xs, ∃ q, env.vars[x]? = some (q, .obj))
    (hsig : SigT Pg f fd ps .obj) (hps : ∀ t ∈ ps, t = .obj) (hlen : xs.length = ps.length)
    (hpar : C.params f = some fl) (hfl : ∀ b ∈ fl, b = true)
    (hspec : CallSpecC R Pg call f ps.length Bf Pre) (hpre : Pre vs)
    (hyn : env.vars[d.fvarId]? = none) (hyobj : C.isObj d.fvarId = true) (hB : Bf vs + xs.length + Bk ≤ B)
    (ih : ∀ r w, IVal.FirstClass w → PassFrag R Pg call Tx C
      { env with vars := env.vars.insert d.fvarId (r, .obj) } ((d.fvarId, w) :: ρ) Bk k) :
    PassFrag R Pg call Tx C env ρ B (.let d k) := by
  intro Δ V hΔ hΔe hV hEO hlive
  have hxobj : ∀ x ∈ xs, C.isObj x = true := fun x hx => InEnv.obj (hxo x hx) hEO
  have hcons : RC.consumed C d.value = xs := by
    rw [hval]; simp only [RC.consumed, hpar]; exact ownedArgs_fvars hfl hargs hxobj
  have hxΔ : ∀ x ∈ xs, x ∈ Δ := fun x hx =>
    hlive x (live_letVars_mem (by rw [hval]; simp only [RC.letVars, argsVars_fvars hargs]; exact hx))
      (hxobj x hx)
  have hyΔ : d.fvarId ∉ Δ := fun h => (hΔe _ h).ne hyn rfl
  have hlive' : ∀ z ∈ RC.live C k, C.isObj z = true → z ≠ d.fvarId → z ∈ Δ :=
    fun z hz hzo hne => hlive z (live_let_mem hz hne) hzo
  rw [RC.rcCode]
  simp only [hcons]
  simp only [hval, initAfter_none (show RC.initHdr (.fap f args) = none from rfl), Bool.not_false,
    Bool.and_true, Bool.false_and, Bool.false_eq_true, ite_false, hyobj, Bool.true_and]
  refine fragL_consume hΔ hxΔ hΔe (fun B' hB' => ?_) (by omega)
  have hyO : d.fvarId ∉ Δ.filter (fun x => !(RC.live C k).contains x && !xs.eraseDups.contains x) ++
      Δ.filter (fun x => (RC.live C k).contains x) := by
    intro h
    rcases List.mem_append.1 h with h | h <;> exact hyΔ (List.mem_filter.1 h).1
  refine RCFragL.call env ρ xs _ V [] B' Bf Pre Bk d _ f args vs fd ps hval hty hargs hxv hxo hsig hps
    hlen hspec hpre (fun _ h => by cases h) hyO (by simp) (by omega) fun r w hw => ?_
  have hV' : ∀ z ∈ ([] : List FVarId), InEnv { env with vars := env.vars.insert d.fvarId (r, .obj) } z :=
    fun z hz => by cases hz
  have hD : ∀ z ∈ Δ.filter (fun x => !(RC.live C k).contains x && !xs.eraseDups.contains x), InEnv env z :=
    fun z hz => hΔe z (List.mem_filter.1 hz).1
  by_cases hyL : d.fvarId ∈ RC.live C k
  · have hc : (RC.live C k).contains d.fvarId = true := List.contains_iff_mem.2 hyL
    simp only [hc, ite_true, Bool.not_true, Bool.false_eq_true, ite_false]
    exact fragL_tailY_live rfl (ih r w hw) (List.Perm.refl _) hΔ hΔe hD hV' hEO hyn hyobj hlive'
  · have hc : (RC.live C k).contains d.fvarId = false := by
      cases h : (RC.live C k).contains d.fvarId
      · rfl
      · exact absurd (List.contains_iff_mem.1 h) hyL
    simp only [hc, Bool.not_false, ite_true, Bool.false_eq_true, ite_false, List.append_nil]
    exact fragL_tailY_dead rfl (ih r w hw) (List.Perm.refl _) hΔ hΔe hD hV' hEO hyobj hyL hlive'

/-- A `let` that allocates or binds without consuming (a literal, an erased value, a nullary
    constructor): the pass's output after the binding, with `y` owned at the head. -/
theorem fragL_bindTail {C : RC.Ctx} {env env' : Compiler.Env} {ρ' : IEnv} {B : Nat}
    {k : Code .impure} {y : FVarId} {r : String} (hv : env'.vars = env.vars.insert y (r, .obj))
    (ih : PassFrag R Pg call Tx C env' ρ' B k) {Δ V : List FVarId} (hΔ : Δ.Nodup)
    (hΔe : ∀ z ∈ Δ, InEnv env z) (hV : ∀ z ∈ V, InEnv env z) (hEO : EnvObj C env)
    (hyn : env.vars[y]? = none) (hyobj : C.isObj y = true)
    (hlive : ∀ z ∈ RC.live C k, C.isObj z = true → z ≠ y → z ∈ Δ) :
    RCFragL R Pg call Tx env' ρ' (y :: Δ) V B
      (if (C.isObj y && !(RC.live C k).contains y) = true then
        RC.mkDec y (RC.decs (Δ.filter fun x => !(RC.live C k).contains x)
          (RC.rcCode C (Δ.filter (fun x => (RC.live C k).contains x) ++
            if (C.isObj y && (RC.live C k).contains y) = true then [y] else []) k))
      else RC.decs (Δ.filter fun x => !(RC.live C k).contains x)
          (RC.rcCode C (Δ.filter (fun x => (RC.live C k).contains x) ++
            if (C.isObj y && (RC.live C k).contains y) = true then [y] else []) k)) := by
  have hV' : ∀ z ∈ V, InEnv env' z := fun z hz => (hV z hz).insert hv
  have hD : ∀ z ∈ Δ.filter (fun x => !(RC.live C k).contains x), InEnv env z :=
    fun z hz => hΔe z (List.mem_filter.1 hz).1
  by_cases hyL : y ∈ RC.live C k
  · have hc : (RC.live C k).contains y = true := List.contains_iff_mem.2 hyL
    simp only [hc, hyobj, ite_true, Bool.not_true, Bool.and_false, Bool.true_and, Bool.false_eq_true,
      ite_false]
    exact fragL_tailY_live hv ih (perm_filter_not _ Δ) hΔ hΔe hD hV' hEO hyn hyobj hlive
  · have hc : (RC.live C k).contains y = false := by
      cases h : (RC.live C k).contains y
      · rfl
      · exact absurd (List.contains_iff_mem.1 h) hyL
    simp only [hc, hyobj, Bool.not_false, Bool.and_true, ite_true, Bool.and_false, Bool.false_eq_true,
      ite_false, List.append_nil]
    exact fragL_tailY_dead hv ih (perm_filter_not _ Δ) hΔ hΔe hD hV' hEO hyobj hyL hlive

theorem passFrag_lit {C : RC.Ctx} {env : Compiler.Env} {ρ : IEnv} {B : Nat} {d : LetDecl .impure}
    {k : Code .impure} {n : Nat}
    (hval : d.value = .lit (.nat n)) (hn : n < 2 ^ 63) (hty : rtyOf d.type = .ok .obj)
    (hyn : env.vars[d.fvarId]? = none) (hyobj : C.isObj d.fvarId = true) (hB : 1 ≤ B)
    (ih : ∀ r, PassFrag R Pg call Tx C { env with vars := env.vars.insert d.fvarId (r, .obj) }
      ((d.fvarId, .num n) :: ρ) (B - 1) k) :
    PassFrag R Pg call Tx C env ρ B (.let d k) := by
  intro Δ V hΔ hΔe hV hEO hlive
  have hyΔ : d.fvarId ∉ Δ := fun h => (hΔe _ h).ne hyn rfl
  have hyV : d.fvarId ∉ V := fun h => (hV _ h).ne hyn rfl
  rw [RC.rcCode]
  simp only [hval, RC.consumed, List.eraseDups_nil, List.filterMap_nil, RC.incs,
    initAfter_none (show RC.initHdr (.lit (.nat n)) = none from rfl), List.contains_nil, Bool.not_false,
    Bool.and_true]
  refine RCFragL.lit env ρ Δ V B d _ n hval hn hty hyΔ hyV hB fun r => ?_
  exact fragL_bindTail rfl (ih r) hΔ hΔe hV hEO hyn hyobj
    fun z hz hzo hne => hlive z (live_let_mem hz hne) hzo

theorem passFrag_erased {C : RC.Ctx} {env : Compiler.Env} {ρ : IEnv} {B : Nat} {d : LetDecl .impure}
    {k : Code .impure}
    (hval : d.value = .erased) (hty : rtyOf d.type = .ok .obj)
    (hyn : env.vars[d.fvarId]? = none) (hyobj : C.isObj d.fvarId = true) (hB : 1 ≤ B)
    (ih : ∀ r, PassFrag R Pg call Tx C { env with vars := env.vars.insert d.fvarId (r, .obj) }
      ((d.fvarId, .erased) :: ρ) (B - 1) k) :
    PassFrag R Pg call Tx C env ρ B (.let d k) := by
  intro Δ V hΔ hΔe hV hEO hlive
  have hyΔ : d.fvarId ∉ Δ := fun h => (hΔe _ h).ne hyn rfl
  have hyV : d.fvarId ∉ V := fun h => (hV _ h).ne hyn rfl
  rw [RC.rcCode]
  simp only [hval, RC.consumed, List.eraseDups_nil, List.filterMap_nil, RC.incs,
    initAfter_none (show RC.initHdr .erased = none from rfl), List.contains_nil, Bool.not_false,
    Bool.and_true]
  refine RCFragL.erased env ρ Δ V B d _ hval hty hyΔ hyV hB fun r => ?_
  exact fragL_bindTail rfl (ih r) hΔ hΔe hV hEO hyn hyobj
    fun z hz hzo hne => hlive z (live_let_mem hz hne) hzo

theorem passFrag_ctor0 {C : RC.Ctx} {env : Compiler.Env} {ρ : IEnv} {B : Nat} {d : LetDecl .impure}
    {k : Code .impure} {ci : CtorInfo} {args : Array (Arg .impure)}
    (hval : d.value = .ctor ci args) (hty : rtyOf d.type = .ok .obj) (hsz : args.size = ci.size)
    (hz : (ci.size == 0 && ci.usize == 0 && ci.ssize == 0) = true) (htag : ci.cidx < 2 ^ 63)
    (hyn : env.vars[d.fvarId]? = none) (hyobj : C.isObj d.fvarId = true) (hB : 1 ≤ B)
    (ih : ∀ r, PassFrag R Pg call Tx C (ctorEnv env d.fvarId r ci) ((d.fvarId, .ctor ci [] []) :: ρ)
      (B - 1) k) :
    PassFrag R Pg call Tx C env ρ B (.let d k) := by
  intro Δ V hΔ hΔe hV hEO hlive
  have hyΔ : d.fvarId ∉ Δ := fun h => (hΔe _ h).ne hyn rfl
  have hyV : d.fvarId ∉ V := fun h => (hV _ h).ne hyn rfl
  have hs0 : ci.size = 0 := by simp at hz; exact hz.1.1
  have hargs0 : args.toList = [] := List.eq_nil_of_length_eq_zero (by simp [hsz, hs0])
  have hcons : RC.consumed C d.value = [] := by
    rw [hval]; simp [RC.consumed, RC.ownedArgs, hargs0]
  have hhdr : RC.initHdr (.ctor ci args) = none := by
    simp only [RC.initHdr, hz, ite_true]
  rw [RC.rcCode]
  simp only [hcons]
  simp only [hval, List.eraseDups_nil, List.filterMap_nil, RC.incs, initAfter_none hhdr,
    List.contains_nil, Bool.not_false, Bool.and_true]
  refine RCFragL.ctor0 env ρ Δ V B d _ ci args hval hty hsz hz htag hyΔ hyV hB fun r => ?_
  exact fragL_bindTail rfl (ih r) hΔ hΔe hV hEO hyn hyobj
    fun z hz hzo hne => hlive z (live_let_mem hz hne) hzo

/-! ## The theorem -/

/-- **The pass's output is in the counted fragment**: for source code with the source judgment
    `SrcL`, the output `rcCode C Δ c` of the pass (with counted headers, `C.init`) is in `RCFragL`
    for every owned list `Δ` without repetitions that holds every live object variable of `c`,
    and every accessible list `V` of variables of the environment, all of whose variables are
    objects. -/
theorem rcCode_fragL {C : RC.Ctx} (hinit : C.init = true) {env : Compiler.Env} {ρ : IEnv} {B : Nat}
    {c : Code .impure} (h : SrcL R Pg call C env ρ B c) : PassFrag R Pg call Tx C env ρ B c := by
  induction h with
  | ret env ρ B x q w hq hx hfc => exact passFrag_ret hq hx hfc
  | oproj env ρ B d k i x q ci objs sc w hval hty hq hx htag hw hfc hyn hyobj hB _ ih =>
    exact passFrag_oproj hval hty hq hx htag hw hfc hyn hyobj hB ih
  | cases env ρ B cs q ci os sc code₀ ρs Bs hq hx hw halt _ _ ih0 ih =>
    exact passFrag_cases hq hx hw halt ih0 ih
  | ctor env ρ xs B d k ci args vs hval hty hargs hxv hxo hsz htag hsz256 hpos hus hss hyn hyobj hB _ ih =>
    exact passFrag_ctor hinit hval hty hargs hxv hxo hsz htag hsz256 hpos hus hss hyn hyobj hB ih
  | call env ρ xs B Bf Pre Bk d k f args vs fd ps fl hval hty hargs hxv hxo hsig hps hlen hpar hfl
      hspec hpre hyn hyobj hB _ ih =>
    exact passFrag_call hval hty hargs hxv hxo hsig hps hlen hpar hfl hspec hpre hyn hyobj hB ih
  | lit env ρ B d k n hval hn hty hyn hyobj hB _ ih => exact passFrag_lit hval hn hty hyn hyobj hB ih
  | erased env ρ B d k hval hty hyn hyobj hB _ ih => exact passFrag_erased hval hty hyn hyobj hB ih
  | ctor0 env ρ B d k ci args hval hty hsz hz htag hyn hyobj hB _ ih =>
    exact passFrag_ctor0 hval hty hsz hz htag hyn hyobj hB ih

/-! ## Declarations -/

/-- The environment of a declaration's parameters, as the generator builds it. -/
abbrev paramEnv (d : Decl .impure) (tys : List RTy) (k : Nat) : Compiler.Env :=
  { vars := foldVars (d.params.toList.zip (((List.range' k d.params.size).map (nm "x")).zip tys)) ∅ }

theorem paramEnv_fst {d : Decl .impure} {tys : List RTy} {k : Nat} (htl : tys.length = d.params.size) :
    (d.params.toList.zip (((List.range' k d.params.size).map (nm "x")).zip tys)).map (·.1.fvarId) =
      declParams d := by
  rw [show (fun x : Param .impure × (String × RTy) => x.1.fvarId) =
      (fun p : Param .impure => p.fvarId) ∘ Prod.fst from rfl, ← List.map_map,
    List.map_fst_zip (by simp [htl])]
  rfl

theorem paramEnv_inEnv {d : Decl .impure} {tys : List RTy} {k : Nat} (htl : tys.length = d.params.size)
    (hobj : ∀ t ∈ tys, t = .obj) (hnd : (declParams d).Nodup) :
    ∀ z ∈ declParams d, InEnv (paramEnv d tys k) z := by
  intro z hz
  rw [← paramEnv_fst (k := k) htl] at hz hnd
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hz
  have hget := foldVars_get _ ∅ hnd e he
  have ht : e.2.2 ∈ tys := List.of_mem_zip (List.of_mem_zip he).2 |>.2
  refine ⟨e.2.1, ?_⟩
  show (foldVars _ ∅)[e.1.fvarId]? = _
  rw [hget, ← hobj _ ht]

theorem paramEnv_envObj {C : RC.Ctx} {d : Decl .impure} {tys : List RTy} {k : Nat}
    (htl : tys.length = d.params.size) (hobj : ∀ t ∈ tys, t = .obj) (hnd : (declParams d).Nodup)
    (hC : ∀ z ∈ declParams d, C.isObj z = true) : EnvObj C (paramEnv d tys k) := by
  intro z q t hz
  have hzm : z ∈ (d.params.toList.zip (((List.range' k d.params.size).map (nm "x")).zip tys)).map
      (·.1.fvarId) := by
    refine Classical.byContradiction fun hn => ?_
    have := foldVars_get_not _ ∅ z hn
    change (foldVars _ ∅)[z]? = some (q, t) at hz
    rw [this] at hz; simp at hz
  have hnd' := hnd
  rw [← paramEnv_fst (k := k) htl] at hnd'
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hzm
  have hget := foldVars_get _ ∅ hnd' e he
  change (foldVars _ ∅)[e.1.fvarId]? = some (q, t) at hz
  rw [hget] at hz
  have ht : e.2.2 ∈ tys := List.of_mem_zip (List.of_mem_zip he).2 |>.2
  rw [paramEnv_fst htl] at hzm
  refine ⟨?_, hC _ hzm⟩
  have e2 : e.2 = (q, t) := Option.some.inj hz
  rw [← hobj _ ht, e2]

theorem objParams_all {C : RC.Ctx} :
    ∀ (l : List (Param .impure)), (∀ p ∈ l, C.isObj p.fvarId = true) →
      l.filterMap (fun p => if C.isObj p.fvarId then some p.fvarId else none) = l.map (·.fvarId)
  | [], _ => rfl
  | p :: l, h => by
    simp only [List.filterMap_cons, h p List.mem_cons_self, ite_true, List.map_cons]
    rw [objParams_all l fun q hq => h q (List.mem_cons_of_mem _ hq)]

/-- The pass on a declaration whose parameters are all objects: the body is `altTail` of the
    parameters. -/
theorem rcDecl_eq {P : IProg} {d : Decl .impure} {b : Code .impure} (hb : d.value = .code b)
    (hC : ∀ z ∈ declParams d, (RC.declCtx P d true).isObj z = true) :
    RC.rcDecl P d true = { d with value := .code (altTail (RC.declCtx P d true) (declParams d) b) } := by
  unfold RC.rcDecl
  rw [hb]
  have e : RC.objParams (RC.declCtx P d true) d.params = declParams d := by
    unfold RC.objParams declParams
    exact objParams_all _ fun p hp => hC _ (List.mem_map.2 ⟨p, hp, rfl⟩)
  simp only [e]
  rfl

/-- **The pass's output meets the knot's hypothesis**: for a declaration `d` of the source
    program whose parameters are objects, whose body's free variables are parameters, and whose
    body has the source judgment `SrcL` under the callee's specification for every admissible
    input (budget `Bf vs`, precondition `Pre vs`), the body of `rcDecl P d true` is in `RCFragL`
    with the parameters owned: the hypothesis `hF` of `callSpecC_knot` for the pass's output. -/
theorem rcDecl_hF {P Pg : IProg} {f : Name} {d : Decl .impure} {b : Code .impure} {tys : List RTy} (htl : tys.length = d.params.size)
    (hobj : ∀ t ∈ tys, t = .obj) (hnd : (declParams d).Nodup)
    (hC : ∀ z ∈ declParams d, (RC.declCtx P d true).isObj z = true)
    (hfv : ∀ z ∈ RC.live (RC.declCtx P d true) b, z ∈ declParams d)
    {Bf : List IVal → Nat} {Pre : List IVal → Prop}
    (hS : ∀ c : CallOracle, CallSpecC R Pg c f d.params.size Bf Pre →
      ∀ (vs : List IVal), vs.length = d.params.size → (∀ v ∈ vs, IVal.FirstClass v) → Pre vs →
      ∀ k, SrcL R Pg c (RC.declCtx P d true) (paramEnv d tys k) (bindParams [] (declParams d) vs)
        (Bf vs) b) :
    ∀ c : CallOracle, CallSpecC R Pg c f d.params.size Bf Pre →
      ∀ (Tx : List Nat) (vs : List IVal), vs.length = d.params.size →
      (∀ v ∈ vs, IVal.FirstClass v) → Pre vs → ∀ k,
      RCFragL R Pg c Tx (paramEnv d tys k) (bindParams [] (declParams d) vs) (declParams d) []
        (Bf vs) (altTail (RC.declCtx P d true) (declParams d) b) := by
  intro c hspec Tx vs hlen hfc hpre k
  have hS' := rcCode_fragL (Tx := Tx) rfl (hS c hspec vs hlen hfc hpre k)
  exact fragL_altTail hS' hnd (paramEnv_inEnv htl hobj hnd) (fun z hz => by cases hz)
    (paramEnv_envObj htl hobj hnd hC) fun z hz _ => hfv z hz

end PureVeir.Proof
