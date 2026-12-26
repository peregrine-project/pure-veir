module

public import PureVeir.Proof.RCPassFrag
public import PureVeir.Proof.RCBorrowY
public import PureVeir.Compiler.RCBorrow
import all Lean.Compiler.LCNF.Basic

/-!
# The borrowed pass's output is in the fragment with borrowed variables

The owned-only `PureVeir.Proof.RCPassFrag` (`SrcL`, `rcCode_fragL`, `rcDecl_hF`) for the pass with
borrowed parameters `RCB.rcCodeB` and the fragment `RCFragY` (borrowed variables `Yv` accessible
throughout), with projections of borrowed variables incremented (`C.projB = false`, so that the
borrowed variables of the pass are fixed: the borrowed parameters `C.bor`):

* `SrcLB`: the owned-only source judgment `SrcL` whose calls have the callee's parameter flags `fl`
  (`C.params f = some fl`) and the callee specification with flags, `CallSpecCB`; a `return` of a
  borrowed variable needs one unit of budget (the pass increments it);
* `rcCodeB_fragY`: for source code with `SrcLB`, the pass's output `rcCodeB C Δ c` is in
  `RCFragY` with the borrowed variables `C.bor` and the owned list `Δ`, under the pass's
  invariant (`Δ` without repetitions and disjoint from `C.bor`, every live object variable in `Δ`
  or in `C.bor`, every variable of the environment an object);
* `rcDeclB_hF`: for a declaration whose parameter flags in the signature are `fl`, the body of
  `rcDeclB P S d true false` is in `RCFragY` with the borrowed parameters `selF fl` accessible and
  the owned parameters `selT fl` owned: the hypothesis `hF` of `callSpecCBY_knot`.

Join points are not covered (`SrcLB` has no `jp`/`jmp` rule).
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {R : RtCtx} {Pg : IProg} {call : CallOracle} {Tx : List Nat} {Yv : List FVarId}

/-! ## Weakening -/

/-- A derivation of `RCFragY` holds with any larger budget. -/
theorem RCFragY.mono_budget {env : Compiler.Env} {ρ : IEnv} {O V : List FVarId} {B : Nat}
    {c : Code .impure} (h : RCFragY R Pg call Tx Yv env ρ O V B c) :
    ∀ {B'}, B ≤ B' → RCFragY R Pg call Tx Yv env ρ O V B' c := by
  induction h with
  | ret env ρ V B x q w hq hx hfc => intro B' _; exact .ret env ρ V B' x q w hq hx hfc
  | inc env ρ O V B x N cc pp k h q hq hacc hN hm _ ih =>
    intro B' hB
    exact .inc env ρ O V B' x N cc pp k h q hq hacc (by omega) hm (ih (by omega))
  | dec env ρ O' V V' B x N cc pp o k h q hq hV' _ ih =>
    intro B' hB
    exact .dec env ρ O' V V' B' x N cc pp o k h q hq hV' (ih (by omega))
  | oproj env ρ O V B d k i x q ci objs sc w hval hty hq hx htag hw hfc hacc hyO hyV hyY _ ih =>
    intro B' hB
    exact .oproj env ρ O V B' d k i x q ci objs sc w hval hty hq hx htag hw hfc hacc hyO hyV hyY
      fun r => ih r hB
  | cases env ρ O V B cs q ci os sc code₀ ρs Os Vs Bs hq hx hw halt hacc _ hall ih0 _ =>
    intro B' hB
    exact .cases env ρ O V B' cs q ci os sc code₀ ρs Os Vs Bs hq hx hw halt hacc (ih0 hB) hall
  | perm env ρ O O' V B c hp _ ih =>
    intro B' hB
    exact .perm env ρ O O' V B' c hp (ih hB)
  | ctor env ρ xs O V B d k ci args vs hval hty hargs hxv hxo hsz htag hsz256 hpos hus hss hyO hyV
      hyY hB1 _ ih =>
    intro B' hB
    exact .ctor env ρ xs O V B' d k ci args vs hval hty hargs hxv hxo hsz htag hsz256 hpos hus hss
      hyO hyV hyY (by omega) fun r => ih r (by omega)
  | callB env ρ xs O V V' B Bf Pre Bk d k f args vs fd ps fl hval hty hargs hxv hxo hsig hps hlen
      hfl hspec hpre hbor hV' hyO hyV hyY hB1 hk _ =>
    intro B' hB
    exact .callB env ρ xs O V V' B' Bf Pre Bk d k f args vs fd ps fl hval hty hargs hxv hxo hsig hps
      hlen hfl hspec hpre hbor hV' hyO hyV hyY (by omega) hk
  | lit env ρ O V B d k n hval hn hty hyO hyV hyY hB1 _ ih =>
    intro B' hB
    exact .lit env ρ O V B' d k n hval hn hty hyO hyV hyY (by omega) fun r => ih r (by omega)
  | erased env ρ O V B d k hval hty hyO hyV hyY hB1 _ ih =>
    intro B' hB
    exact .erased env ρ O V B' d k hval hty hyO hyV hyY (by omega) fun r => ih r (by omega)
  | ctor0 env ρ O V B d k ci args hval hty hsz hz htag hyO hyV hyY hB1 _ ih =>
    intro B' hB
    exact .ctor0 env ρ O V B' d k ci args hval hty hsz hz htag hyO hyV hyY (by omega)
      fun r => ih r (by omega)

/-- `RCFragY` up to a permutation of the owned list. -/
theorem RCFragY.of_perm {env : Compiler.Env} {ρ : IEnv} {O O' V : List FVarId} {B : Nat}
    {c : Code .impure} (hp : O.Perm O') (h : RCFragY R Pg call Tx Yv env ρ O' V B c) :
    RCFragY R Pg call Tx Yv env ρ O V B c :=
  .perm env ρ O O' V B c hp h

/-! ## The inserted increments and decrements -/

/-- **The increments of the pass**: each variable of `l` is owned, accessible or borrowed, and an
    object; the increments use up `incsSum l` of the budget and add the references
    `incsList l`. -/
theorem fragY_incs {env : Compiler.Env} {ρ : IEnv} {V : List FVarId} {k : Code .impure} :
    ∀ (l : List (FVarId × Nat)) {O : List FVarId} {B : Nat},
      (∀ p ∈ l, p.1 ∈ O ∨ p.1 ∈ V ∨ p.1 ∈ Yv) → (∀ p ∈ l, ∃ q, env.vars[p.1]? = some (q, .obj)) →
      incsSum l ≤ B → RCFragY R Pg call Tx Yv env ρ (incsList l ++ O) V (B - incsSum l) k →
      RCFragY R Pg call Tx Yv env ρ O V B (RC.incs l k)
  | [], O, B, _, _, _, h => by simpa [incsList, incsSum, RC.incs] using h
  | (x, n) :: l, O, B, hacc, hobj, hB, h => by
    simp only [RC.incs]
    split
    · rename_i hn
      have hn' : n = 0 := by simpa using hn
      subst hn'
      refine fragY_incs l (fun p hp => hacc p (List.mem_cons_of_mem _ hp))
        (fun p hp => hobj p (List.mem_cons_of_mem _ hp)) (by simpa [incsSum] using hB) ?_
      simpa [incsList, incsSum] using h
    · obtain ⟨q, hq⟩ := hobj (x, n) List.mem_cons_self
      have hs : incsSum ((x, n) :: l) = n + incsSum l := by simp [incsSum]
      refine .inc env ρ O V B x n true false _ rfl q hq (hacc (x, n) List.mem_cons_self)
        (by omega) rfl ?_
      refine fragY_incs l (fun p hp => ?_) (fun p hp => hobj p (List.mem_cons_of_mem _ hp))
        (by omega) ?_
      · rcases hacc p (List.mem_cons_of_mem _ hp) with h1 | h1
        · exact .inl (List.mem_append_right _ h1)
        · exact .inr h1
      · have e : B - n - incsSum l = B - incsSum ((x, n) :: l) := by omega
        rw [e]
        refine RCFragY.of_perm ?_ h
        simp only [incsList, List.flatMap_cons, List.append_assoc]
        exact List.perm_append_comm_assoc _ _ _

/-- **The decrements of the pass**: each decremented variable is an object; after the first
    decrement the accessible variables are `W`, which must be owned. -/
theorem fragY_decs {env : Compiler.Env} {ρ : IEnv} {k : Code .impure} :
    ∀ (xs : List FVarId) {O V W : List FVarId} {B : Nat},
      (∀ x ∈ xs, ∃ q, env.vars[x]? = some (q, .obj)) → (xs = [] → W = V) →
      (xs ≠ [] → ∀ y ∈ W, y ∈ O) → RCFragY R Pg call Tx Yv env ρ O W B k →
      RCFragY R Pg call Tx Yv env ρ (xs ++ O) V B (RC.decs xs k)
  | [], O, V, W, B, _, hW, _, h => by
    rw [hW rfl] at h; simpa [RC.decs] using h
  | x :: xs, O, V, W, B, hobj, _, hWO, h => by
    obtain ⟨q, hq⟩ := hobj x List.mem_cons_self
    simp only [RC.decs, RC.mkDec]
    refine .dec env ρ (xs ++ O) V W B x 1 true false none _ rfl q hq
      (fun y hy => List.mem_append_right _ (hWO (List.cons_ne_nil _ _) y hy)) ?_
    exact fragY_decs xs (fun z hz => hobj z (List.mem_cons_of_mem _ hz)) (fun _ => rfl)
      (fun _ => hWO (List.cons_ne_nil _ _)) (h.mono_budget (by omega))

/-! ## List facts -/

/-- The elements at the flags `true` of a `zipIdx` (as `RC.ownedArgs`). -/
theorem filterMap_zipIdx_selT {α β : Type} (F : α × Nat → Option β) :
    ∀ (l : List α) (r : List β) (fl : List Bool) (n : Nat), r.length = l.length → fl.length = l.length →
      (∀ j (h : j < l.length) (hr : j < r.length) (hf : j < fl.length),
        F (l[j], n + j) = if fl[j] then some r[j] else none) →
      (l.zipIdx n).filterMap F = selT fl r
  | [], r, fl, n, hr, hf, _ => by
    rw [List.length_eq_zero_iff.1 hr]; cases fl <;> rfl
  | a :: l, [], _, _, hr, _, _ => by simp at hr
  | a :: l, _ :: _, [], _, _, hf, _ => by simp at hf
  | a :: l, b :: r, f :: fl, n, hr, hf, h => by
    have h0 := h 0 (by simp) (by simp) (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero] at h0
    rw [List.zipIdx_cons, List.filterMap_cons, h0]
    have ih := filterMap_zipIdx_selT F l r fl (n + 1) (by simpa using hr) (by simpa using hf)
      (fun j hj hjr hjf => by
        have := h (j + 1) (by simpa using hj) (by simpa using hjr) (by simpa using hjf)
        simpa [Nat.add_assoc, Nat.add_comm 1 j] using this)
    cases f <;> simp [selT, ih]

/-- The elements at the flags `false` of a `zipIdx` (as `RCB.unflaggedVars`). -/
theorem filterMap_zipIdx_selF {α β : Type} (F : α × Nat → Option β) :
    ∀ (l : List α) (r : List β) (fl : List Bool) (n : Nat), r.length = l.length → fl.length = l.length →
      (∀ j (h : j < l.length) (hr : j < r.length) (hf : j < fl.length),
        F (l[j], n + j) = if fl[j] then none else some r[j]) →
      (l.zipIdx n).filterMap F = selF fl r
  | [], r, fl, n, hr, hf, _ => by
    rw [List.length_eq_zero_iff.1 hr]; cases fl <;> rfl
  | a :: l, [], _, _, hr, _, _ => by simp at hr
  | a :: l, _ :: _, [], _, _, hf, _ => by simp at hf
  | a :: l, b :: r, f :: fl, n, hr, hf, h => by
    have h0 := h 0 (by simp) (by simp) (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero] at h0
    rw [List.zipIdx_cons, List.filterMap_cons, h0]
    have ih := filterMap_zipIdx_selF F l r fl (n + 1) (by simpa using hr) (by simpa using hf)
      (fun j hj hjr hjf => by
        have := h (j + 1) (by simpa using hj) (by simpa using hjr) (by simpa using hjf)
        simpa [Nat.add_assoc, Nat.add_comm 1 j] using this)
    cases f <;> simp [selF, ih]

theorem mem_of_mem_selT {α : Type} : ∀ {fl : List Bool} {xs : List α} {x : α}, x ∈ selT fl xs → x ∈ xs
  | [], [], _, h => by cases h
  | [], _ :: _, _, h => by cases h
  | _ :: _, [], _, h => by cases h
  | b :: fl, y :: xs, x, h => by
    cases b
    · exact List.mem_cons_of_mem _ (mem_of_mem_selT (fl := fl) (by simpa [selT] using h))
    · simp only [selT, ite_true, List.mem_cons] at h
      rcases h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_of_mem_selT h)

theorem mem_of_mem_selF {α : Type} : ∀ {fl : List Bool} {xs : List α} {x : α}, x ∈ selF fl xs → x ∈ xs
  | [], [], _, h => by cases h
  | [], _ :: _, _, h => by cases h
  | _ :: _, [], _, h => by cases h
  | b :: fl, y :: xs, x, h => by
    cases b
    · simp only [selF, Bool.false_eq_true, ite_false, List.mem_cons] at h
      rcases h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_of_mem_selF h)
    · exact List.mem_cons_of_mem _ (mem_of_mem_selF (fl := fl) (by simpa [selF] using h))

theorem length_selT_le {α : Type} : ∀ (fl : List Bool) (xs : List α), (selT fl xs).length ≤ xs.length
  | [], [] => Nat.le_refl _
  | [], _ :: _ => Nat.zero_le _
  | _ :: _, [] => Nat.le_refl _
  | b :: fl, _ :: xs => by
    have := length_selT_le fl xs
    cases b <;> simp [selT] <;> omega

/-- An element of `selT` is not in `selF` (no repetitions). -/
theorem not_mem_selF_of_mem_selT {α : Type} : ∀ {fl : List Bool} {xs : List α}, xs.Nodup →
    ∀ {x : α}, x ∈ selT fl xs → x ∉ selF fl xs
  | [], [], _, _, h => by cases h
  | [], _ :: _, _, _, h => by cases h
  | _ :: _, [], _, _, h => by cases h
  | b :: fl, y :: xs, hnd, x, h => by
    have hy : y ∉ xs := (List.nodup_cons.1 hnd).1
    have ih : ∀ {z : α}, z ∈ selT fl xs → z ∉ selF fl xs := fun hz =>
      not_mem_selF_of_mem_selT (List.nodup_cons.1 hnd).2 hz
    cases b
    · simp only [selT, Bool.false_eq_true, ite_false] at h
      simp only [selF, Bool.false_eq_true, ite_false, List.mem_cons, not_or]
      exact ⟨fun e => hy (e ▸ mem_of_mem_selT h), ih h⟩
    · simp only [selT, ite_true, List.mem_cons] at h
      simp only [selF, ite_true]
      rcases h with rfl | h
      · exact fun h' => hy (mem_of_mem_selF h')
      · exact ih h

/-- The variables of `xs` not in `selF fl xs` are those of `selT fl xs` (no repetitions). -/
theorem filter_not_selF {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (fl : List Bool) (xs : List α), xs.Nodup → fl.length = xs.length →
      xs.filter (fun x => !(selF fl xs).contains x) = selT fl xs
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | b :: fl, y :: xs, hnd, hl => by
    have hy : y ∉ xs := (List.nodup_cons.1 hnd).1
    have ih := filter_not_selF fl xs (List.nodup_cons.1 hnd).2 (by simpa using hl)
    cases b
    · simp only [selF, selT, Bool.false_eq_true, ite_false, List.filter_cons, List.contains_cons,
        BEq.rfl, Bool.true_or, Bool.not_true]
      rw [← ih]
      refine List.filter_congr fun z hz => ?_
      have : (z == y) = false := by
        simp only [beq_eq_false_iff_ne]; exact fun e => hy (e ▸ hz)
      simp [this]
    · have hn : (selF fl xs).contains y = false := by
        cases h : (selF fl xs).contains y
        · rfl
        · exact absurd (mem_of_mem_selF (List.contains_iff_mem.1 h)) hy
      simp only [selF, selT, ite_true, List.filter_cons, hn, Bool.not_false]
      rw [ih]

theorem ownedArgs_selT {C : RC.Ctx} {fl : List Bool} {args : Array (Arg .impure)} {xs : List FVarId}
    (hfl : fl.length = xs.length) (hargs : args.toList = xs.map Arg.fvar)
    (hobj : ∀ x ∈ xs, C.isObj x = true) : RC.ownedArgs C fl args = selT fl xs := by
  unfold RC.ownedArgs
  rw [hargs]
  refine filterMap_zipIdx_selT _ _ _ _ 0 (by simp) (by simpa using hfl) fun j hj hjr hjf => ?_
  have hx : C.isObj xs[j] = true := hobj _ (List.getElem_mem hjr)
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjf, hx]

theorem borUses_selF {C : RCB.CtxB} {fl : List Bool} {args : Array (Arg .impure)} {xs : List FVarId}
    (hfl : fl.length = xs.length) (hargs : args.toList = xs.map Arg.fvar)
    (hobj : ∀ x ∈ xs, C.isObj x = true) :
    (RCB.unflaggedVars fl args).filter C.isObj = selF fl xs := by
  have e : RCB.unflaggedVars fl args = selF fl xs := by
    unfold RCB.unflaggedVars
    rw [hargs]
    refine filterMap_zipIdx_selF _ _ _ _ 0 (by simp) (by simpa using hfl) fun j hj hjr hjf => ?_
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjf]
  rw [e]
  exact List.filter_eq_self.2 fun x hx => hobj x (mem_of_mem_selF hx)

/-! ## The increments before a `let` -/

theorem count_incsList_filterMapB (a : FVarId) (g : FVarId → Option (FVarId × Nat))
    (hg : ∀ x p, g x = some p → p.1 = x) :
    ∀ {D : List FVarId}, D.Nodup →
      List.count a (incsList (D.filterMap g)) = if a ∈ D then ((g a).map (·.2)).getD 0 else 0
  | [], _ => by simp [incsList]
  | b :: D, hD => by
    have hbD : b ∉ D := (List.nodup_cons.1 hD).1
    have ih := count_incsList_filterMapB a g hg (List.nodup_cons.1 hD).2
    rw [List.filterMap_cons]
    cases hb : g b with
    | none =>
      simp only
      rw [ih]
      by_cases hab : a = b
      · subst hab; simp [hbD, hb]
      · simp [hab]
    | some p =>
      have hp1 := hg b p hb
      simp only [incsList, List.flatMap_cons, List.count_append, List.count_replicate] at ih ⊢
      rw [ih]
      by_cases hab : a = b
      · subst hab
        have : (p.1 == a) = true := by rw [hp1]; exact BEq.rfl
        simp [hbD, hb, this]
      · have : (p.1 == a) = false := by
          rw [hp1]; simp only [beq_eq_false_iff_ne]; exact fun e => hab e.symm
        simp [this, hab]

/-- The increments of the pass before a `let` consuming `xs`, with the owned variables `Δ`, the
    borrowed variables `Y`, the variables `bu` passed to borrowed parameters and the variables `L`
    live after. -/
def preB (Δ Y xs bu L : List FVarId) : List (FVarId × Nat) :=
  xs.eraseDups.filterMap fun x => if Δ.contains x = true then
      some (x, (RC.count xs x + if (L.contains x || bu.contains x) = true then 1 else 0) - 1)
    else if Y.contains x = true then some (x, RC.count xs x) else none

theorem preB_fst {Δ Y xs bu L : List FVarId} :
    ∀ x p, (fun x => if Δ.contains x = true then
      some (x, (RC.count xs x + if (L.contains x || bu.contains x) = true then 1 else 0) - 1)
    else if Y.contains x = true then some (x, RC.count xs x) else none) x = some p → p.1 = x := by
  intro x p h
  simp only at h
  split at h
  · cases h; rfl
  · split at h
    · cases h; rfl
    · cases h

theorem contains_false {l : List FVarId} {a : FVarId} (h : a ∉ l) : l.contains a = false := by
  cases hc : l.contains a
  · rfl
  · exact absurd (List.contains_iff_mem.1 hc) h

/-- **The references after the increments of the pass before a `let`**: those consumed (`xs`),
    the owned variables that die there and are not consumed or passed to a borrowed parameter
    (the decremented ones), and the owned variables live after. -/
theorem pre_permB {Δ Y xs bu L : List FVarId} (hΔ : Δ.Nodup) (hdisj : ∀ x ∈ Δ, x ∉ Y)
    (hxs : ∀ x ∈ xs, x ∈ Δ ∨ x ∈ Y) :
    (incsList (preB Δ Y xs bu L) ++ Δ).Perm
      (xs ++ (Δ.filter (fun x => !L.contains x && (!xs.eraseDups.contains x || bu.contains x)) ++
        Δ.filter (fun x => L.contains x))) := by
  refine List.perm_iff_count.2 fun a => ?_
  unfold preB
  rw [List.count_append, count_incsList_filterMapB a _ preB_fst (nodup_eraseDups' xs), List.count_append,
    List.count_append, count_filter_eq, count_filter_eq]
  have hRC : RC.count xs a = List.count a xs := rfl
  have h1 : List.count a Δ ≤ 1 := List.nodup_iff_count.1 hΔ a
  by_cases ha : a ∈ xs
  · have hD : a ∈ xs.eraseDups := List.mem_eraseDups.2 ha
    have hDc : xs.eraseDups.contains a = true := List.contains_iff_mem.2 hD
    have hcx : 0 < List.count a xs := List.count_pos_iff.2 ha
    rcases hxs a ha with haΔ | haY
    · have hcΔ : List.count a Δ = 1 := hΔ.count_of_mem haΔ
      have hc : Δ.contains a = true := List.contains_iff_mem.2 haΔ
      simp only [hD, ite_true, hc, Option.map_some, Option.getD_some, hRC, hDc, Bool.not_true,
        Bool.false_or, hcΔ]
      cases L.contains a <;> cases bu.contains a <;> simp <;> omega
    · have haΔ : a ∉ Δ := fun h => hdisj a h haY
      have hc : Δ.contains a = false := contains_false haΔ
      have hcY : Y.contains a = true := List.contains_iff_mem.2 haY
      have hcΔ : List.count a Δ = 0 := List.count_eq_zero.2 haΔ
      simp only [hD, ite_true, hc, Bool.false_eq_true, ite_false, hcY, Option.map_some,
        Option.getD_some, hRC, hcΔ]
      split <;> split <;> omega
  · have hD : a ∉ xs.eraseDups := fun h => ha (List.mem_eraseDups.1 h)
    have hDc : xs.eraseDups.contains a = false := contains_false hD
    have hcx : List.count a xs = 0 := List.count_eq_zero.2 ha
    simp only [hD, ite_false, hDc, Bool.not_false, Bool.true_or, Bool.and_true, hcx]
    cases L.contains a <;> simp

/-- The increments before a consuming `let`: their variables are owned or borrowed, their number
    is at most the number of consumed references. -/
theorem pre_factsB {Δ Y xs bu L : List FVarId} (hΔ : Δ.Nodup) (hdisj : ∀ x ∈ Δ, x ∉ Y)
    (hxs : ∀ x ∈ xs, x ∈ Δ ∨ x ∈ Y) :
    (∀ p ∈ preB Δ Y xs bu L, p.1 ∈ Δ ∨ p.1 ∈ Y) ∧ incsSum (preB Δ Y xs bu L) ≤ xs.length := by
  refine ⟨fun p hp => ?_, ?_⟩
  · unfold preB at hp
    obtain ⟨z, -, hz⟩ := List.mem_filterMap.1 hp
    split at hz
    · rename_i h; cases hz; exact .inl (List.contains_iff_mem.1 h)
    · split at hz
      · rename_i _ h; cases hz; exact .inr (List.contains_iff_mem.1 h)
      · cases hz
  · have hl := (pre_permB (bu := bu) (L := L) hΔ hdisj hxs).length_eq
    simp only [List.length_append, incsList_length] at hl
    have := length_filter_two (Δ := Δ) (fun x => L.contains x)
      (fun x => !xs.eraseDups.contains x || bu.contains x)
    omega

/-- **The increments before a consuming `let`**, rearranged: the consumed `xs`, then the dead and
    the live owned variables. -/
theorem fragY_consumeB {env : Compiler.Env} {ρ : IEnv} {Δ V xs bu L : List FVarId} {B : Nat}
    {c : Code .impure} (hΔ : Δ.Nodup) (hdisj : ∀ x ∈ Δ, x ∉ Yv) (hxs : ∀ x ∈ xs, x ∈ Δ ∨ x ∈ Yv)
    (hΔe : ∀ z ∈ Δ, InEnv env z) (hYe : ∀ z ∈ Yv, InEnv env z)
    (h : ∀ B', B - xs.length ≤ B' →
      RCFragY R Pg call Tx Yv env ρ (xs ++ (Δ.filter (fun x => !L.contains x &&
        (!xs.eraseDups.contains x || bu.contains x)) ++ Δ.filter (fun x => L.contains x))) V B' c)
    (hB : xs.length ≤ B) :
    RCFragY R Pg call Tx Yv env ρ Δ V B (RC.incs (preB Δ Yv xs bu L) c) := by
  obtain ⟨hpre, hsum⟩ := pre_factsB (bu := bu) (L := L) hΔ hdisj hxs
  refine fragY_incs _ (fun p hp => ?_) (fun p hp => ?_) (by omega) ?_
  · rcases hpre p hp with h1 | h1
    · exact .inl h1
    · exact .inr (.inr h1)
  · rcases hpre p hp with h1 | h1
    · exact hΔe _ h1
    · exact hYe _ h1
  · exact RCFragY.of_perm (pre_permB hΔ hdisj hxs) (h _ (by omega))

/-! ## The source judgment -/

/-- **The source judgment for the pass with borrowed parameters**: the owned-only `SrcL` where a call has
    the callee's parameter flags `fl` of the pass's context (`C.params f = some fl`, any flags) and
    the callee specification with these flags (`CallSpecCB`), and a `return` of a borrowed
    variable has one unit of budget (the pass increments the returned borrowed variable). -/
inductive SrcLB (R : RtCtx) (Pg : IProg) (call : CallOracle) (C : RCB.CtxB) :
    Compiler.Env → IEnv → Nat → Code .impure → Prop
  | ret (env : Compiler.Env) (ρ : IEnv) (B : Nat) (x : FVarId) (q : String) (w : IVal) :
      env.vars[x]? = some (q, .obj) → ρ.find? x = some w → IVal.FirstClass w →
      (x ∈ C.bor → 1 ≤ B) →
      SrcLB R Pg call C env ρ B (.return x)
  | oproj (env : Compiler.Env) (ρ : IEnv) (B : Nat) (d : LetDecl .impure) (k : Code .impure)
      (i : Nat) (x : FVarId) (q : String) (ci : CtorInfo) (objs : List IVal) (sc : List (Nat × Nat))
      (w : IVal) :
      d.value = .oproj i x → rtyOf d.type = .ok .obj → env.vars[x]? = some (q, .obj) →
      ρ.find? x = some (.ctor ci objs sc) → ci.cidx < 245 → objs[i]? = some w → IVal.FirstClass w →
      env.vars[d.fvarId]? = none → C.isObj d.fvarId = true → 1 ≤ B →
      (∀ r, SrcLB R Pg call C { env with vars := env.vars.insert d.fvarId (r, .obj) }
        ((d.fvarId, w) :: ρ) (B - 1) k) →
      SrcLB R Pg call C env ρ B (.let d k)
  | cases (env : Compiler.Env) (ρ : IEnv) (B : Nat) (cs : Cases .impure) (q : String)
      (ci : CtorInfo) (os : List IVal) (sc : List (Nat × Nat)) (code₀ : Code .impure)
      (ρs : Nat → IEnv) (Bs : Nat → Nat) :
      env.vars[cs.discr]? = some (q, .obj) → ρ.find? cs.discr = some (.ctor ci os sc) →
      (∀ (j k : Nat), (cs.alts[j]?.bind ctorTag?) = some k → k < 2 ^ 64) →
      altForTag cs.alts.toList ci.cidx = some code₀ →
      SrcLB R Pg call C env ρ B code₀ →
      (∀ (j : Nat) (h : j < cs.alts.size), SrcLB R Pg call C env (ρs j) (Bs j) cs.alts[j].getCode) →
      SrcLB R Pg call C env ρ B (.cases cs)
  | ctor (env : Compiler.Env) (ρ : IEnv) (xs : List FVarId) (B : Nat) (d : LetDecl .impure)
      (k : Code .impure) (ci : CtorInfo) (args : Array (Arg .impure)) (vs : List IVal) :
      d.value = .ctor ci args → rtyOf d.type = .ok .obj → args.toList = xs.map Arg.fvar →
      ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) xs vs →
      (∀ x ∈ xs, ∃ q, env.vars[x]? = some (q, .obj)) → xs.length = ci.size → ci.cidx < 245 →
      ci.size < 256 → 0 < ci.size → ci.usize = 0 → ci.ssize = 0 →
      env.vars[d.fvarId]? = none → C.isObj d.fvarId = true → xs.length + 1 ≤ B →
      (∀ r, SrcLB R Pg call C (ctorEnv env d.fvarId r ci) ((d.fvarId, .ctor ci vs []) :: ρ)
        (B - xs.length - 1) k) →
      SrcLB R Pg call C env ρ B (.let d k)
  | call (env : Compiler.Env) (ρ : IEnv) (xs : List FVarId) (B : Nat) (Bf : List IVal → Nat)
      (Pre : List IVal → Prop) (Bk : Nat) (d : LetDecl .impure) (k : Code .impure) (f : Name)
      (args : Array (Arg .impure)) (vs : List IVal) (fd : Decl .impure) (ps : List RTy)
      (fl : List Bool) :
      d.value = .fap f args → rtyOf d.type = .ok .obj → args.toList = xs.map Arg.fvar →
      ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) xs vs →
      (∀ x ∈ xs, ∃ q, env.vars[x]? = some (q, .obj)) →
      SigT Pg f fd ps .obj → (∀ t ∈ ps, t = .obj) → xs.length = ps.length →
      C.params f = some fl → fl.length = ps.length →
      CallSpecCB R Pg call f fl Bf Pre → Pre vs →
      env.vars[d.fvarId]? = none → C.isObj d.fvarId = true → Bf vs + xs.length + Bk ≤ B →
      (∀ r w, IVal.FirstClass w → SrcLB R Pg call C
        { env with vars := env.vars.insert d.fvarId (r, .obj) } ((d.fvarId, w) :: ρ) Bk k) →
      SrcLB R Pg call C env ρ B (.let d k)
  | lit (env : Compiler.Env) (ρ : IEnv) (B : Nat) (d : LetDecl .impure) (k : Code .impure)
      (n : Nat) :
      d.value = .lit (.nat n) → n < 2 ^ 63 → rtyOf d.type = .ok .obj →
      env.vars[d.fvarId]? = none → C.isObj d.fvarId = true → 1 ≤ B →
      (∀ r, SrcLB R Pg call C { env with vars := env.vars.insert d.fvarId (r, .obj) }
        ((d.fvarId, .num n) :: ρ) (B - 1) k) →
      SrcLB R Pg call C env ρ B (.let d k)
  | erased (env : Compiler.Env) (ρ : IEnv) (B : Nat) (d : LetDecl .impure) (k : Code .impure) :
      d.value = .erased → rtyOf d.type = .ok .obj → env.vars[d.fvarId]? = none →
      C.isObj d.fvarId = true → 1 ≤ B →
      (∀ r, SrcLB R Pg call C { env with vars := env.vars.insert d.fvarId (r, .obj) }
        ((d.fvarId, .erased) :: ρ) (B - 1) k) →
      SrcLB R Pg call C env ρ B (.let d k)
  | ctor0 (env : Compiler.Env) (ρ : IEnv) (B : Nat) (d : LetDecl .impure) (k : Code .impure)
      (ci : CtorInfo) (args : Array (Arg .impure)) :
      d.value = .ctor ci args → rtyOf d.type = .ok .obj → args.size = ci.size →
      (ci.size == 0 && ci.usize == 0 && ci.ssize == 0) = true → ci.cidx < 2 ^ 63 →
      env.vars[d.fvarId]? = none → C.isObj d.fvarId = true → 1 ≤ B →
      (∀ r, SrcLB R Pg call C (ctorEnv env d.fvarId r ci) ((d.fvarId, .ctor ci [] []) :: ρ)
        (B - 1) k) →
      SrcLB R Pg call C env ρ B (.let d k)

/-- The statement of `rcCodeB_fragY` for one piece of code: under the pass's invariant on the
    owned list `Δ` (no repetitions, disjoint from the borrowed variables `C.bor`, every live object
    variable owned or borrowed), the pass's output is in `RCFragY` with the borrowed variables
    `C.bor`. -/
def PassFragB (R : RtCtx) (Pg : IProg) (call : CallOracle) (Tx : List Nat) (C : RCB.CtxB)
    (env : Compiler.Env) (ρ : IEnv) (B : Nat) (c : Code .impure) : Prop :=
  ∀ (Δ V : List FVarId), Δ.Nodup → (∀ z ∈ Δ, z ∉ C.bor) → (∀ z ∈ Δ, InEnv env z) →
    (∀ z ∈ V, InEnv env z) → (∀ z ∈ C.bor, InEnv env z) → EnvObj C.toCtx env →
    (∀ z ∈ RC.live C.toCtx c, C.isObj z = true → z ∈ Δ ∨ z ∈ C.bor) →
    RCFragY R Pg call Tx C.bor env ρ Δ V B (RCB.rcCodeB C Δ c)

/-! ## Tails -/

/-- **The tail of a block**: the decrements `D`, then the pass's output with the owned list `Δk`
    (the owned references `O` are those of `D` and `Δk`). -/
theorem fragY_tail {C : RCB.CtxB} {env : Compiler.Env} {ρ : IEnv} {B : Nat} {k : Code .impure}
    (ih : PassFragB R Pg call Tx C env ρ B k) {D Δk O V : List FVarId} (hO : O.Perm (D ++ Δk))
    (hΔk : Δk.Nodup) (hΔkY : ∀ z ∈ Δk, z ∉ C.bor) (hΔe : ∀ z ∈ Δk, InEnv env z)
    (hD : ∀ z ∈ D, InEnv env z) (hV : ∀ z ∈ V, InEnv env z) (hYe : ∀ z ∈ C.bor, InEnv env z)
    (hEO : EnvObj C.toCtx env)
    (hlive : ∀ z ∈ RC.live C.toCtx k, C.isObj z = true → z ∈ Δk ∨ z ∈ C.bor) :
    RCFragY R Pg call Tx C.bor env ρ O V B (RC.decs D (RCB.rcCodeB C Δk k)) := by
  refine RCFragY.of_perm hO (fragY_decs D hD (W := if D = [] then V else []) (fun h => by simp [h])
    (fun h => by simp [h]) ?_)
  refine ih Δk _ hΔk hΔkY hΔe ?_ hYe hEO hlive
  intro z hz
  split at hz
  · exact hV z hz
  · cases hz

theorem InEnv.not_mem_of_none {env : Compiler.Env} {l : List FVarId} {y : FVarId}
    (h : ∀ z ∈ l, InEnv env z) (hy : env.vars[y]? = none) : y ∉ l :=
  fun hm => (h y hm).ne hy rfl

/-- The tail after a `let` whose result `y` is owned and live. -/
theorem fragY_tailY_live {C : RCB.CtxB} {env env' : Compiler.Env} {ρ' : IEnv} {B : Nat}
    {k : Code .impure} {y : FVarId} {r : String} (hv : env'.vars = env.vars.insert y (r, .obj))
    (ih : PassFragB R Pg call Tx C env' ρ' B k) {Δ D Orest V : List FVarId}
    (hO : Orest.Perm (D ++ Δ.filter fun x => (RC.live C.toCtx k).contains x))
    (hΔ : Δ.Nodup) (hΔY : ∀ z ∈ Δ, z ∉ C.bor) (hΔe : ∀ z ∈ Δ, InEnv env z)
    (hD : ∀ z ∈ D, InEnv env z) (hV : ∀ z ∈ V, InEnv env' z) (hYe : ∀ z ∈ C.bor, InEnv env z)
    (hEO : EnvObj C.toCtx env) (hyn : env.vars[y]? = none) (hyobj : C.isObj y = true)
    (hlive : ∀ z ∈ RC.live C.toCtx k, C.isObj z = true → z ≠ y → z ∈ Δ ∨ z ∈ C.bor) :
    RCFragY R Pg call Tx C.bor env' ρ' (y :: Orest) V B
      (RC.decs D (RCB.rcCodeB C (Δ.filter (fun x => (RC.live C.toCtx k).contains x) ++ [y]) k)) := by
  have hyY : y ∉ C.bor := InEnv.not_mem_of_none hYe hyn
  refine fragY_tail ih ?_ (nodup_append_single (hΔ.filter _) fun h =>
      (hΔe y (List.mem_filter.1 h).1).ne hyn rfl) ?_ ?_ (fun z hz => (hD z hz).insert hv) hV
    (fun z hz => (hYe z hz).insert hv) (hEO.insert hv hyobj) ?_
  · refine (List.Perm.cons y hO).trans ?_
    refine (List.perm_append_singleton _ _).symm.trans ?_
    rw [List.append_assoc]
  · intro z hz
    rcases List.mem_append.1 hz with h | h
    · exact hΔY z (List.mem_filter.1 h).1
    · rw [List.mem_singleton] at h; subst h; exact hyY
  · intro z hz
    rcases List.mem_append.1 hz with h | h
    · exact (hΔe z (List.mem_filter.1 h).1).insert hv
    · rw [List.mem_singleton] at h; subst h; exact InEnv.self hv
  · intro z hz hzo
    by_cases hzy : z = y
    · subst hzy; exact .inl (List.mem_append_right _ List.mem_cons_self)
    · rcases hlive z hz hzo hzy with h | h
      · exact .inl (List.mem_append_left _ (List.mem_filter.2 ⟨h, List.contains_iff_mem.2 hz⟩))
      · exact .inr h

/-- The tail after a `let` whose result `y` is owned and dead: `dec y`, the decrements of the
    dead `D`, then the pass's output with the owned list `Δ` restricted to the live variables. -/
theorem fragY_tailY_dead {C : RCB.CtxB} {env env' : Compiler.Env} {ρ' : IEnv} {B : Nat}
    {k : Code .impure} {y : FVarId} {r : String} (hv : env'.vars = env.vars.insert y (r, .obj))
    (ih : PassFragB R Pg call Tx C env' ρ' B k) {Δ D Orest V : List FVarId}
    (hO : Orest.Perm (D ++ Δ.filter fun x => (RC.live C.toCtx k).contains x))
    (hΔ : Δ.Nodup) (hΔY : ∀ z ∈ Δ, z ∉ C.bor) (hΔe : ∀ z ∈ Δ, InEnv env z)
    (hD : ∀ z ∈ D, InEnv env z) (hV : ∀ z ∈ V, InEnv env' z) (hYe : ∀ z ∈ C.bor, InEnv env z)
    (hEO : EnvObj C.toCtx env) (hyobj : C.isObj y = true) (hyL : y ∉ RC.live C.toCtx k)
    (hlive : ∀ z ∈ RC.live C.toCtx k, C.isObj z = true → z ≠ y → z ∈ Δ ∨ z ∈ C.bor) :
    RCFragY R Pg call Tx C.bor env' ρ' (y :: Orest) V B
      (RC.mkDec y (RC.decs D (RCB.rcCodeB C (Δ.filter (fun x => (RC.live C.toCtx k).contains x)) k))) := by
  show RCFragY R Pg call Tx C.bor env' ρ' (y :: Orest) V B
    (RC.decs (y :: D) (RCB.rcCodeB C (Δ.filter (fun x => (RC.live C.toCtx k).contains x)) k))
  refine fragY_tail ih (List.Perm.cons y hO) (hΔ.filter _) (fun z hz => hΔY z (List.mem_filter.1 hz).1)
    (fun z hz => (hΔe z (List.mem_filter.1 hz).1).insert hv) ?_ hV
    (fun z hz => (hYe z hz).insert hv) (hEO.insert hv hyobj) ?_
  · intro z hz
    rcases List.mem_cons.1 hz with h | h
    · subst h; exact InEnv.self hv
    · exact (hD z h).insert hv
  · intro z hz hzo
    have hzy : z ≠ y := fun e => hyL (e ▸ hz)
    rcases hlive z hz hzo hzy with h | h
    · exact .inl (List.mem_filter.2 ⟨h, List.contains_iff_mem.2 hz⟩)
    · exact .inr h

/-! ## The cases -/

/-- An alternative after the pass with borrowed variables: the owned variables not live in it
    decremented, then the pass with the owned variables live in it. -/
def altTailB (C : RCB.CtxB) (Δ : List FVarId) (c : Code .impure) : Code .impure :=
  RC.decs (Δ.filter fun x => !(RC.live C.toCtx c).contains x)
    (RCB.rcCodeB C (Δ.filter fun x => (RC.live C.toCtx c).contains x) c)

theorem rcCodeB_cases (C : RCB.CtxB) (Δ : List FVarId) (cs : Cases .impure) :
    RCB.rcCodeB C Δ (.cases cs) =
      .cases (cs.updateAlts (cs.alts.map fun a => RC.altWith a (altTailB C Δ a.getCode))) := by
  rw [RCB.rcCodeB]
  congr 2
  apply Array.ext
  · simp
  · intro i h1 h2; simp [altTailB]

theorem altForTag_mapB (G : Code .impure → Code .impure) (alts : List (Alt .impure)) (t : Nat) :
    altForTag (alts.map fun a => RC.altWith a (G a.getCode)) t = (altForTag alts t).map G :=
  altForTag_map G alts t

theorem fragY_altTail {C : RCB.CtxB} {env : Compiler.Env} {ρ : IEnv} {B : Nat} {c : Code .impure}
    (ih : PassFragB R Pg call Tx C env ρ B c) {Δ V : List FVarId} (hΔ : Δ.Nodup)
    (hΔY : ∀ z ∈ Δ, z ∉ C.bor) (hΔe : ∀ z ∈ Δ, InEnv env z) (hV : ∀ z ∈ V, InEnv env z)
    (hYe : ∀ z ∈ C.bor, InEnv env z) (hEO : EnvObj C.toCtx env)
    (hlive : ∀ z ∈ RC.live C.toCtx c, C.isObj z = true → z ∈ Δ ∨ z ∈ C.bor) :
    RCFragY R Pg call Tx C.bor env ρ Δ V B (altTailB C Δ c) :=
  fragY_tail ih (perm_filter_not _ Δ) (hΔ.filter _) (fun z hz => hΔY z (List.mem_filter.1 hz).1)
    (fun z hz => hΔe z (List.mem_filter.1 hz).1)
    (fun z hz => hΔe z (List.mem_filter.1 hz).1) hV hYe hEO
    (fun z hz hzo => (hlive z hz hzo).imp_left fun h => List.mem_filter.2 ⟨h, List.contains_iff_mem.2 hz⟩)

theorem passFragB_cases {C : RCB.CtxB} {env : Compiler.Env} {ρ : IEnv} {B : Nat} {cs : Cases .impure}
    {q : String} {ci : CtorInfo} {os : List IVal} {sc : List (Nat × Nat)} {code₀ : Code .impure}
    {ρs : Nat → IEnv} {Bs : Nat → Nat}
    (hq : env.vars[cs.discr]? = some (q, .obj)) (hx : ρ.find? cs.discr = some (.ctor ci os sc))
    (hw : ∀ (j k : Nat), (cs.alts[j]?.bind ctorTag?) = some k → k < 2 ^ 64)
    (halt : altForTag cs.alts.toList ci.cidx = some code₀)
    (ih0 : PassFragB R Pg call Tx C env ρ B code₀)
    (ih : ∀ (j : Nat) (h : j < cs.alts.size), PassFragB R Pg call Tx C env (ρs j) (Bs j) cs.alts[j].getCode) :
    PassFragB R Pg call Tx C env ρ B (.cases cs) := by
  intro Δ V hΔ hΔY hΔe hV hYe hEO hlive
  rw [rcCodeB_cases]
  have hd : (cs.updateAlts (cs.alts.map fun a => RC.altWith a (altTailB C Δ a.getCode))).discr = cs.discr :=
    RCPass.updateAlts_discr _ _
  have ha : (cs.updateAlts (cs.alts.map fun a => RC.altWith a (altTailB C Δ a.getCode))).alts =
      cs.alts.map fun a => RC.altWith a (altTailB C Δ a.getCode) := RCPass.updateAlts_alts _ _
  have hmem : ∀ c ∈ cs.alts.toList.map Alt.getCode, ∀ z ∈ RC.live C.toCtx c, C.isObj z = true →
      z ∈ Δ ∨ z ∈ C.bor := by
    intro c hc z hz hzo
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hc
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
    exact hlive z (live_cases_alt (by simpa using hj) (by simpa using hz)) hzo
  refine RCFragY.cases env ρ Δ V B _ q ci os sc (altTailB C Δ code₀) ρs (fun _ => Δ) (fun _ => V) Bs
    (by rw [hd]; exact hq) (by rw [hd]; exact hx) ?_ ?_ ?_ ?_ ?_
  · intro j k hk
    rw [ha, Array.getElem?_map] at hk
    refine hw j k ?_
    cases h : cs.alts[j]? with
    | none => rw [h] at hk; cases hk
    | some a => rw [h] at hk; simpa [ctorTag?_altWith] using hk
  · rw [ha, Array.toList_map, altForTag_mapB, halt]; rfl
  · rw [hd]
    rcases hlive _ live_cases_discr (InEnv.obj (env := env) ⟨q, hq⟩ hEO) with h | h
    · exact .inl h
    · exact .inr (.inr h)
  · obtain ⟨a, ha', hac⟩ := altForTag_mem halt
    refine fragY_altTail ih0 hΔ hΔY hΔe hV hYe hEO ?_
    exact hmem code₀ (List.mem_map.2 ⟨a, ha', hac⟩)
  · intro j hj
    have hj' : j < cs.alts.size := by rw [ha] at hj; simpa using hj
    have e : (cs.updateAlts (cs.alts.map fun a => RC.altWith a (altTailB C Δ a.getCode))).alts[j].getCode =
        altTailB C Δ cs.alts[j].getCode := by
      simp only [ha, Array.getElem_map, RCPass.altWith_getCode]
    rw [e]
    exact fragY_altTail (ih j hj') hΔ hΔY hΔe hV hYe hEO fun z hz hzo => hlive z (live_cases_alt hj' hz) hzo

/-! ## `return` -/

theorem passFragB_ret {C : RCB.CtxB} {env : Compiler.Env} {ρ : IEnv} {B : Nat} {x : FVarId}
    {q : String} {w : IVal} (hq : env.vars[x]? = some (q, .obj)) (hx : ρ.find? x = some w)
    (hfc : IVal.FirstClass w) (hBx : x ∈ C.bor → 1 ≤ B) :
    PassFragB R Pg call Tx C env ρ B (.return x) := by
  intro Δ V hΔ hΔY hΔe hV hYe hEO hlive
  have hobj : C.isObj x = true := (hEO x q .obj hq).2
  rw [RCB.rcCodeB]
  simp only [hobj, ite_true]
  unfold RCB.settleB
  rw [incs_zero (Δ.map fun z => (z, RC.count [x] z - 1)) _ (by
    intro p hp
    obtain ⟨z, -, rfl⟩ := List.mem_map.1 hp
    by_cases hz : z = x
    · subst hz; simp [count_single_self]
    · simp [count_single_ne hz])]
  rcases hlive x live_return hobj with hxΔ | hxY
  · have hc : Δ.contains x = true := List.contains_iff_mem.2 hxΔ
    have hf : ([x].eraseDups.filter fun z => C.bor.contains z && !Δ.contains z) = [] := by
      rw [show [x].eraseDups = [x] by rw [List.eraseDups_cons]; simp]
      simp only [List.filter_cons, hc, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false,
        List.filter_nil]
    rw [hf, List.map_nil, show ∀ k : Code .impure, RC.incs [] k = k from fun _ => rfl]
    have hperm : Δ.Perm (Δ.filter (fun z => RC.count [x] z == 0) ++ [x]) := by
      refine List.perm_iff_count.2 fun a => ?_
      rw [List.count_append, count_filter_eq]
      by_cases hax : a = x
      · subst hax
        simp [count_single_self, hΔ.count_of_mem hxΔ]
      · have : (x == a) = false := beq_false_of_ne fun e => hax e.symm
        simp [count_single_ne hax, List.count_cons, this]
    exact RCFragY.of_perm hperm (fragY_decs _ (fun z hz => hΔe z (List.mem_filter.1 hz).1)
      (W := if Δ.filter (fun z => RC.count [x] z == 0) = [] then V else []) (fun h => by simp [h])
      (fun h => by simp [h]) (.ret env ρ _ B x q w hq hx hfc))
  · have hxΔ : x ∉ Δ := fun h => hΔY x h hxY
    have hc : Δ.contains x = false := contains_false hxΔ
    have hcY : C.bor.contains x = true := List.contains_iff_mem.2 hxY
    have hf : ([x].eraseDups.filter fun z => C.bor.contains z && !Δ.contains z) = [x] := by
      rw [show [x].eraseDups = [x] by rw [List.eraseDups_cons]; simp]
      simp only [List.filter_cons, hc, hcY, Bool.not_false, Bool.and_true, ite_true, List.filter_nil]
    rw [hf, List.map_cons, List.map_nil, count_single_self,
      show RC.incs [(x, 1)] (Code.return x) = RC.mkInc x 1 (Code.return x) from rfl]
    have hd : Δ.filter (fun z => RC.count [x] z == 0) = Δ := by
      refine List.filter_eq_self.2 fun z hz => ?_
      have : z ≠ x := fun e => hxΔ (e ▸ hz)
      simp [count_single_ne this]
    rw [hd]
    have h : RCFragY R Pg call Tx C.bor env ρ (Δ ++ []) V B (RC.decs Δ (RC.mkInc x 1 (.return x))) :=
      fragY_decs Δ (fun z hz => hΔe z hz)
      (W := if Δ = [] then V else []) (fun h => by simp [h]) (fun h => by simp [h])
      (.inc env ρ [] _ B x 1 true false _ rfl q hq (.inr (.inr hxY)) (hBx hxY) rfl
        (.ret env ρ _ (B - 1) x q w hq hx hfc))
    rwa [List.append_nil] at h

/-! ## `let` -/

theorem passFragB_oproj {C : RCB.CtxB} (hp : C.projB = false) {env : Compiler.Env} {ρ : IEnv}
    {B : Nat} {d : LetDecl .impure}
    {k : Code .impure} {i : Nat} {x : FVarId} {q : String} {ci : CtorInfo} {objs : List IVal}
    {sc : List (Nat × Nat)} {w : IVal}
    (hval : d.value = .oproj i x) (hty : rtyOf d.type = .ok .obj) (hq : env.vars[x]? = some (q, .obj))
    (hx : ρ.find? x = some (.ctor ci objs sc)) (htag : ci.cidx < 245) (hw : objs[i]? = some w) (hfc : IVal.FirstClass w)
    (hyn : env.vars[d.fvarId]? = none) (hyobj : C.isObj d.fvarId = true) (hB : 1 ≤ B)
    (ih : ∀ r, PassFragB R Pg call Tx C { env with vars := env.vars.insert d.fvarId (r, .obj) }
      ((d.fvarId, w) :: ρ) (B - 1) k) :
    PassFragB R Pg call Tx C env ρ B (.let d k) := by
  intro Δ V hΔ hΔY hΔe hV hYe hEO hlive
  have hxΔ : x ∈ Δ ∨ x ∈ C.bor := hlive x (live_letVars_mem (by rw [hval]; simp [RC.letVars]))
    (InEnv.obj (env := env) ⟨q, hq⟩ hEO)
  have hyΔ : d.fvarId ∉ Δ := InEnv.not_mem_of_none hΔe hyn
  have hyV : d.fvarId ∉ V := InEnv.not_mem_of_none hV hyn
  have hyY : d.fvarId ∉ C.bor := InEnv.not_mem_of_none hYe hyn
  have hlive' : ∀ z ∈ RC.live C.toCtx k, C.isObj z = true → z ≠ d.fvarId → z ∈ Δ ∨ z ∈ C.bor :=
    fun z hz hzo hne => hlive z (live_let_mem hz hne) hzo
  rw [RCB.rcCodeB]
  simp only [hval, hp, RC.consumed, RCB.borUses, List.eraseDups_nil, List.filterMap_nil, RC.incs,
    initAfter_none (show RC.initHdr (.oproj i x) = none from rfl), List.contains_nil, Bool.not_false,
    Bool.or_false, Bool.and_true, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false,
    Bool.true_and, Bool.false_and, hyobj]
  refine RCFragY.oproj env ρ Δ V B d _ i x q ci objs sc w hval hty hq hx htag hw hfc
    (hxΔ.elim .inl fun h => .inr (.inr h)) hyΔ hyV hyY fun r => ?_
  have hV' : ∀ z ∈ d.fvarId :: V, InEnv { env with vars := env.vars.insert d.fvarId (r, .obj) } z := by
    intro z hz
    rcases List.mem_cons.1 hz with h | h
    · subst h; exact InEnv.self rfl
    · exact (hV z h).insert rfl
  by_cases hyL : d.fvarId ∈ RC.live C.toCtx k
  · have hc : (RC.live C.toCtx k).contains d.fvarId = true := List.contains_iff_mem.2 hyL
    simp only [hc, ite_true]
    refine .inc _ _ Δ (d.fvarId :: V) B d.fvarId 1 true false _ rfl r (by simp) (.inr (.inl List.mem_cons_self))
      hB rfl ?_
    exact fragY_tailY_live rfl (ih r) (perm_filter_not _ Δ) hΔ hΔY hΔe
      (fun z hz => hΔe z (List.mem_filter.1 hz).1) hV' hYe hEO hyn hyobj hlive'
  · have hc : (RC.live C.toCtx k).contains d.fvarId = false := contains_false hyL
    simp only [hc, Bool.false_eq_true, ite_false, List.append_nil]
    refine (fragY_tail (ih r) (perm_filter_not _ Δ) (hΔ.filter _)
      (fun z hz => hΔY z (List.mem_filter.1 hz).1)
      (fun z hz => (hΔe z (List.mem_filter.1 hz).1).insert rfl)
      (fun z hz => (hΔe z (List.mem_filter.1 hz).1).insert rfl) hV' (fun z hz => (hYe z hz).insert rfl)
      (hEO.insert rfl hyobj) ?_).mono_budget (by omega)
    intro z hz hzo
    have hzy : z ≠ d.fvarId := fun e => hyL (e ▸ hz)
    exact (hlive' z hz hzo hzy).imp_left fun h => List.mem_filter.2 ⟨h, List.contains_iff_mem.2 hz⟩

theorem passFragB_ctor {C : RCB.CtxB} (hinit : C.init = true) (hp : C.projB = false)
    {env : Compiler.Env} {ρ : IEnv}
    {xs : List FVarId} {B : Nat} {d : LetDecl .impure} {k : Code .impure} {ci : CtorInfo}
    {args : Array (Arg .impure)} {vs : List IVal}
    (hval : d.value = .ctor ci args) (hty : rtyOf d.type = .ok .obj) (hargs : args.toList = xs.map Arg.fvar)
    (hxv : ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) xs vs)
    (hxo : ∀ x ∈ xs, ∃ q, env.vars[x]? = some (q, .obj)) (hsz : xs.length = ci.size)
    (htag : ci.cidx < 245) (hsz256 : ci.size < 256) (hpos : 0 < ci.size) (hus : ci.usize = 0)
    (hss : ci.ssize = 0) (hyn : env.vars[d.fvarId]? = none) (hyobj : C.isObj d.fvarId = true)
    (hB : xs.length + 1 ≤ B)
    (ih : ∀ r, PassFragB R Pg call Tx C (ctorEnv env d.fvarId r ci) ((d.fvarId, .ctor ci vs []) :: ρ)
      (B - xs.length - 1) k) :
    PassFragB R Pg call Tx C env ρ B (.let d k) := by
  intro Δ V hΔ hΔY hΔe hV hYe hEO hlive
  have hxobj : ∀ x ∈ xs, C.isObj x = true := fun x hx => InEnv.obj (hxo x hx) hEO
  have hcons : RC.consumed C.toCtx d.value = xs := by
    rw [hval]; exact ownedArgs_fvars (fl := []) (by simp) hargs hxobj
  have hbu : RCB.borUses C d.value = [] := by rw [hval]; rfl
  have hxΔ : ∀ x ∈ xs, x ∈ Δ ∨ x ∈ C.bor := fun x hx =>
    hlive x (live_letVars_mem (by rw [hval]; simp only [RC.letVars, argsVars_fvars hargs]; exact hx))
      (hxobj x hx)
  have hyΔ : d.fvarId ∉ Δ := InEnv.not_mem_of_none hΔe hyn
  have hyV : d.fvarId ∉ V := InEnv.not_mem_of_none hV hyn
  have hyY : d.fvarId ∉ C.bor := InEnv.not_mem_of_none hYe hyn
  have hlive' : ∀ z ∈ RC.live C.toCtx k, C.isObj z = true → z ≠ d.fvarId → z ∈ Δ ∨ z ∈ C.bor :=
    fun z hz hzo hne => hlive z (live_let_mem hz hne) hzo
  rw [RCB.rcCodeB]
  show RCFragY R Pg call Tx C.bor env ρ Δ V B (RC.incs (preB Δ C.bor _ _ _) _)
  simp only [hcons, hbu]
  simp only [hval, hp, initAfter_ctor hinit hyobj hpos, Bool.not_false, Bool.and_true, Bool.false_and,
    Bool.false_eq_true, ite_false, hyobj, Bool.true_and]
  refine fragY_consumeB hΔ hΔY hxΔ hΔe hYe (fun B' hB' => ?_) (by omega)
  have hyO : d.fvarId ∉ Δ.filter (fun x => !(RC.live C.toCtx k).contains x &&
      (!xs.eraseDups.contains x || ([] : List FVarId).contains x)) ++
      Δ.filter (fun x => (RC.live C.toCtx k).contains x) := by
    intro h
    rcases List.mem_append.1 h with h | h <;> exact hyΔ (List.mem_filter.1 h).1
  refine RCFragY.ctor env ρ xs _ V B' d _ ci args vs hval hty hargs hxv hxo hsz htag hsz256 hpos hus hss
    hyO hyV hyY (by omega) fun r => ?_
  have hV' : ∀ z ∈ V, InEnv (ctorEnv env d.fvarId r ci) z := fun z hz => (hV z hz).insert rfl
  have hD : ∀ z ∈ Δ.filter (fun x => !(RC.live C.toCtx k).contains x &&
      (!xs.eraseDups.contains x || ([] : List FVarId).contains x)), InEnv env z :=
    fun z hz => hΔe z (List.mem_filter.1 hz).1
  by_cases hyL : d.fvarId ∈ RC.live C.toCtx k
  · have hc : (RC.live C.toCtx k).contains d.fvarId = true := List.contains_iff_mem.2 hyL
    simp only [hc, ite_true, Bool.not_true, Bool.false_eq_true, ite_false]
    exact (fragY_tailY_live rfl (ih r) (List.Perm.refl _) hΔ hΔY hΔe hD hV' hYe hEO hyn hyobj
      hlive').mono_budget (by omega)
  · have hc : (RC.live C.toCtx k).contains d.fvarId = false := contains_false hyL
    simp only [hc, Bool.not_false, ite_true, Bool.false_eq_true, ite_false, List.append_nil]
    exact (fragY_tailY_dead rfl (ih r) (List.Perm.refl _) hΔ hΔY hΔe hD hV' hYe hEO hyobj hyL
      hlive').mono_budget (by omega)

theorem passFragB_call {C : RCB.CtxB} (hp : C.projB = false) {env : Compiler.Env} {ρ : IEnv}
    {xs : List FVarId} {B : Nat}
    {Bf : List IVal → Nat} {Pre : List IVal → Prop} {Bk : Nat} {d : LetDecl .impure}
    {k : Code .impure} {f : Name} {args : Array (Arg .impure)} {vs : List IVal} {fd : Decl .impure}
    {ps : List RTy} {fl : List Bool}
    (hval : d.value = .fap f args) (hty : rtyOf d.type = .ok .obj) (hargs : args.toList = xs.map Arg.fvar)
    (hxv : ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) xs vs)
    (hxo : ∀ x ∈ xs, ∃ q, env.vars[x]? = some (q, .obj))
    (hsig : SigT Pg f fd ps .obj) (hps : ∀ t ∈ ps, t = .obj) (hlen : xs.length = ps.length)
    (hpar : C.params f = some fl) (hfl : fl.length = ps.length)
    (hspec : CallSpecCB R Pg call f fl Bf Pre) (hpre : Pre vs)
    (hyn : env.vars[d.fvarId]? = none) (hyobj : C.isObj d.fvarId = true) (hB : Bf vs + xs.length + Bk ≤ B)
    (ih : ∀ r w, IVal.FirstClass w → PassFragB R Pg call Tx C
      { env with vars := env.vars.insert d.fvarId (r, .obj) } ((d.fvarId, w) :: ρ) Bk k) :
    PassFragB R Pg call Tx C env ρ B (.let d k) := by
  intro Δ V hΔ hΔY hΔe hV hYe hEO hlive
  have hxobj : ∀ x ∈ xs, C.isObj x = true := fun x hx => InEnv.obj (hxo x hx) hEO
  have hflx : fl.length = xs.length := by omega
  have hcons : RC.consumed C.toCtx d.value = selT fl xs := by
    rw [hval]; simp only [RC.consumed, hpar]; exact ownedArgs_selT hflx hargs hxobj
  have hbu : RCB.borUses C d.value = selF fl xs := by
    rw [hval]; simp only [RCB.borUses, hpar]; exact borUses_selF hflx hargs hxobj
  have hxΔ : ∀ x ∈ xs, x ∈ Δ ∨ x ∈ C.bor := fun x hx =>
    hlive x (live_letVars_mem (by rw [hval]; simp only [RC.letVars, argsVars_fvars hargs]; exact hx))
      (hxobj x hx)
  have hyΔ : d.fvarId ∉ Δ := InEnv.not_mem_of_none hΔe hyn
  have hyY : d.fvarId ∉ C.bor := InEnv.not_mem_of_none hYe hyn
  have hlive' : ∀ z ∈ RC.live C.toCtx k, C.isObj z = true → z ≠ d.fvarId → z ∈ Δ ∨ z ∈ C.bor :=
    fun z hz hzo hne => hlive z (live_let_mem hz hne) hzo
  have hsl := length_selT_le fl xs
  rw [RCB.rcCodeB]
  show RCFragY R Pg call Tx C.bor env ρ Δ V B (RC.incs (preB Δ C.bor _ _ _) _)
  simp only [hcons, hbu]
  simp only [hval, hp, initAfter_none (show RC.initHdr (.fap f args) = none from rfl), Bool.not_false,
    Bool.and_true, Bool.false_and, Bool.false_eq_true, ite_false, hyobj, Bool.true_and]
  refine fragY_consumeB hΔ hΔY (fun x hx => hxΔ x (mem_of_mem_selT hx)) hΔe hYe (fun B' hB' => ?_)
    (by omega)
  have hyO : d.fvarId ∉ Δ.filter (fun x => !(RC.live C.toCtx k).contains x &&
      (!(selT fl xs).eraseDups.contains x || (selF fl xs).contains x)) ++
      Δ.filter (fun x => (RC.live C.toCtx k).contains x) := by
    intro h
    rcases List.mem_append.1 h with h | h <;> exact hyΔ (List.mem_filter.1 h).1
  have hbor : ∀ x ∈ selF fl xs, x ∈ Δ.filter (fun x => !(RC.live C.toCtx k).contains x &&
      (!(selT fl xs).eraseDups.contains x || (selF fl xs).contains x)) ++
      Δ.filter (fun x => (RC.live C.toCtx k).contains x) ∨ x ∈ C.bor := by
    intro x hx
    rcases hxΔ x (mem_of_mem_selF hx) with h | h
    · refine .inl ?_
      cases hL : (RC.live C.toCtx k).contains x
      · refine List.mem_append_left _ (List.mem_filter.2 ⟨h, ?_⟩)
        simp only [hL, List.contains_iff_mem.2 hx, Bool.not_false, Bool.or_true, Bool.and_self]
      · exact List.mem_append_right _ (List.mem_filter.2 ⟨h, hL⟩)
    · exact .inr h
  refine RCFragY.callB env ρ xs _ V [] B' Bf Pre Bk d _ f args vs fd ps fl hval hty hargs hxv hxo hsig hps
    hlen hfl hspec hpre hbor (fun _ h => by cases h) hyO (by simp) hyY (by omega) fun r w hw => ?_
  have hV' : ∀ z ∈ ([] : List FVarId), InEnv { env with vars := env.vars.insert d.fvarId (r, .obj) } z :=
    fun z hz => by cases hz
  have hD : ∀ z ∈ Δ.filter (fun x => !(RC.live C.toCtx k).contains x &&
      (!(selT fl xs).eraseDups.contains x || (selF fl xs).contains x)), InEnv env z :=
    fun z hz => hΔe z (List.mem_filter.1 hz).1
  by_cases hyL : d.fvarId ∈ RC.live C.toCtx k
  · have hc : (RC.live C.toCtx k).contains d.fvarId = true := List.contains_iff_mem.2 hyL
    simp only [hc, ite_true, Bool.not_true, Bool.false_eq_true, ite_false]
    exact fragY_tailY_live rfl (ih r w hw) (List.Perm.refl _) hΔ hΔY hΔe hD hV' hYe hEO hyn hyobj hlive'
  · have hc : (RC.live C.toCtx k).contains d.fvarId = false := contains_false hyL
    simp only [hc, Bool.not_false, ite_true, Bool.false_eq_true, ite_false, List.append_nil]
    exact fragY_tailY_dead rfl (ih r w hw) (List.Perm.refl _) hΔ hΔY hΔe hD hV' hYe hEO hyobj hyL hlive'

/-- A `let` that binds without consuming (a literal, an erased value, a nullary constructor): the
    pass's output after the binding, with `y` owned at the head. -/
theorem fragY_bindTail {C : RCB.CtxB} {env env' : Compiler.Env} {ρ' : IEnv} {B : Nat}
    {k : Code .impure} {y : FVarId} {r : String} (hv : env'.vars = env.vars.insert y (r, .obj))
    (ih : PassFragB R Pg call Tx C env' ρ' B k) {Δ V : List FVarId} (hΔ : Δ.Nodup)
    (hΔY : ∀ z ∈ Δ, z ∉ C.bor) (hΔe : ∀ z ∈ Δ, InEnv env z) (hV : ∀ z ∈ V, InEnv env z)
    (hYe : ∀ z ∈ C.bor, InEnv env z) (hEO : EnvObj C.toCtx env)
    (hyn : env.vars[y]? = none) (hyobj : C.isObj y = true)
    (hlive : ∀ z ∈ RC.live C.toCtx k, C.isObj z = true → z ≠ y → z ∈ Δ ∨ z ∈ C.bor) :
    RCFragY R Pg call Tx C.bor env' ρ' (y :: Δ) V B
      (if (C.isObj y && !(RC.live C.toCtx k).contains y) = true then
        RC.mkDec y (RC.decs (Δ.filter fun x => !(RC.live C.toCtx k).contains x)
          (RCB.rcCodeB C (Δ.filter (fun x => (RC.live C.toCtx k).contains x) ++
            if (C.isObj y && (RC.live C.toCtx k).contains y) = true then [y] else []) k))
      else RC.decs (Δ.filter fun x => !(RC.live C.toCtx k).contains x)
          (RCB.rcCodeB C (Δ.filter (fun x => (RC.live C.toCtx k).contains x) ++
            if (C.isObj y && (RC.live C.toCtx k).contains y) = true then [y] else []) k)) := by
  have hV' : ∀ z ∈ V, InEnv env' z := fun z hz => (hV z hz).insert hv
  have hD : ∀ z ∈ Δ.filter (fun x => !(RC.live C.toCtx k).contains x), InEnv env z :=
    fun z hz => hΔe z (List.mem_filter.1 hz).1
  by_cases hyL : y ∈ RC.live C.toCtx k
  · have hc : (RC.live C.toCtx k).contains y = true := List.contains_iff_mem.2 hyL
    simp only [hc, hyobj, ite_true, Bool.not_true, Bool.and_false, Bool.true_and, Bool.false_eq_true,
      ite_false]
    exact fragY_tailY_live hv ih (perm_filter_not _ Δ) hΔ hΔY hΔe hD hV' hYe hEO hyn hyobj hlive
  · have hc : (RC.live C.toCtx k).contains y = false := contains_false hyL
    simp only [hc, hyobj, Bool.not_false, Bool.and_true, ite_true, Bool.and_false, Bool.false_eq_true,
      ite_false, List.append_nil]
    exact fragY_tailY_dead hv ih (perm_filter_not _ Δ) hΔ hΔY hΔe hD hV' hYe hEO hyobj hyL hlive

theorem passFragB_lit {C : RCB.CtxB} (hp : C.projB = false) {env : Compiler.Env} {ρ : IEnv} {B : Nat}
    {d : LetDecl .impure} {k : Code .impure} {n : Nat}
    (hval : d.value = .lit (.nat n)) (hn : n < 2 ^ 63) (hty : rtyOf d.type = .ok .obj)
    (hyn : env.vars[d.fvarId]? = none) (hyobj : C.isObj d.fvarId = true) (hB : 1 ≤ B)
    (ih : ∀ r, PassFragB R Pg call Tx C { env with vars := env.vars.insert d.fvarId (r, .obj) }
      ((d.fvarId, .num n) :: ρ) (B - 1) k) :
    PassFragB R Pg call Tx C env ρ B (.let d k) := by
  intro Δ V hΔ hΔY hΔe hV hYe hEO hlive
  have hyΔ : d.fvarId ∉ Δ := InEnv.not_mem_of_none hΔe hyn
  have hyV : d.fvarId ∉ V := InEnv.not_mem_of_none hV hyn
  have hyY : d.fvarId ∉ C.bor := InEnv.not_mem_of_none hYe hyn
  rw [RCB.rcCodeB]
  simp only [hval, hp, RC.consumed, RCB.borUses, List.eraseDups_nil, List.filterMap_nil, RC.incs,
    initAfter_none (show RC.initHdr (.lit (.nat n)) = none from rfl), List.contains_nil, Bool.not_false,
    Bool.or_false, Bool.and_true, Bool.false_and, Bool.false_eq_true, ite_false]
  refine RCFragY.lit env ρ Δ V B d _ n hval hn hty hyΔ hyV hyY hB fun r => ?_
  exact fragY_bindTail rfl (ih r) hΔ hΔY hΔe hV hYe hEO hyn hyobj
    fun z hz hzo hne => hlive z (live_let_mem hz hne) hzo

theorem passFragB_erased {C : RCB.CtxB} (hp : C.projB = false) {env : Compiler.Env} {ρ : IEnv}
    {B : Nat} {d : LetDecl .impure} {k : Code .impure}
    (hval : d.value = .erased) (hty : rtyOf d.type = .ok .obj)
    (hyn : env.vars[d.fvarId]? = none) (hyobj : C.isObj d.fvarId = true) (hB : 1 ≤ B)
    (ih : ∀ r, PassFragB R Pg call Tx C { env with vars := env.vars.insert d.fvarId (r, .obj) }
      ((d.fvarId, .erased) :: ρ) (B - 1) k) :
    PassFragB R Pg call Tx C env ρ B (.let d k) := by
  intro Δ V hΔ hΔY hΔe hV hYe hEO hlive
  have hyΔ : d.fvarId ∉ Δ := InEnv.not_mem_of_none hΔe hyn
  have hyV : d.fvarId ∉ V := InEnv.not_mem_of_none hV hyn
  have hyY : d.fvarId ∉ C.bor := InEnv.not_mem_of_none hYe hyn
  rw [RCB.rcCodeB]
  simp only [hval, hp, RC.consumed, RCB.borUses, List.eraseDups_nil, List.filterMap_nil, RC.incs,
    initAfter_none (show RC.initHdr .erased = none from rfl), List.contains_nil, Bool.not_false,
    Bool.or_false, Bool.and_true, Bool.false_and, Bool.false_eq_true, ite_false]
  refine RCFragY.erased env ρ Δ V B d _ hval hty hyΔ hyV hyY hB fun r => ?_
  exact fragY_bindTail rfl (ih r) hΔ hΔY hΔe hV hYe hEO hyn hyobj
    fun z hz hzo hne => hlive z (live_let_mem hz hne) hzo

theorem passFragB_ctor0 {C : RCB.CtxB} (hp : C.projB = false) {env : Compiler.Env} {ρ : IEnv}
    {B : Nat} {d : LetDecl .impure} {k : Code .impure} {ci : CtorInfo} {args : Array (Arg .impure)}
    (hval : d.value = .ctor ci args) (hty : rtyOf d.type = .ok .obj) (hsz : args.size = ci.size)
    (hz : (ci.size == 0 && ci.usize == 0 && ci.ssize == 0) = true) (htag : ci.cidx < 2 ^ 63)
    (hyn : env.vars[d.fvarId]? = none) (hyobj : C.isObj d.fvarId = true) (hB : 1 ≤ B)
    (ih : ∀ r, PassFragB R Pg call Tx C (ctorEnv env d.fvarId r ci) ((d.fvarId, .ctor ci [] []) :: ρ)
      (B - 1) k) :
    PassFragB R Pg call Tx C env ρ B (.let d k) := by
  intro Δ V hΔ hΔY hΔe hV hYe hEO hlive
  have hyΔ : d.fvarId ∉ Δ := InEnv.not_mem_of_none hΔe hyn
  have hyV : d.fvarId ∉ V := InEnv.not_mem_of_none hV hyn
  have hyY : d.fvarId ∉ C.bor := InEnv.not_mem_of_none hYe hyn
  have hs0 : ci.size = 0 := by simp at hz; exact hz.1.1
  have hargs0 : args.toList = [] := List.eq_nil_of_length_eq_zero (by simp [hsz, hs0])
  have hcons : RC.consumed C.toCtx d.value = [] := by
    rw [hval]; simp [RC.consumed, RC.ownedArgs, hargs0]
  have hbu : RCB.borUses C d.value = [] := by rw [hval]; rfl
  have hhdr : RC.initHdr (.ctor ci args) = none := by
    simp only [RC.initHdr, hz, ite_true]
  rw [RCB.rcCodeB]
  simp only [hcons, hbu]
  simp only [hval, hp, List.eraseDups_nil, List.filterMap_nil, RC.incs, initAfter_none hhdr,
    List.contains_nil, Bool.not_false, Bool.or_false, Bool.and_true, Bool.false_and, Bool.false_eq_true,
    ite_false]
  refine RCFragY.ctor0 env ρ Δ V B d _ ci args hval hty hsz hz htag hyΔ hyV hyY hB fun r => ?_
  exact fragY_bindTail rfl (ih r) hΔ hΔY hΔe hV hYe hEO hyn hyobj
    fun z hz hzo hne => hlive z (live_let_mem hz hne) hzo

/-! ## The theorem -/

/-- **The borrowed pass's output is in the fragment with borrowed variables**: for source code
    with the source judgment `SrcLB`, the output `rcCodeB C Δ c` of the pass (counted headers,
    `C.init`; projections of borrowed variables incremented, `C.projB = false`) is in `RCFragY`
    with the borrowed variables `C.bor`, for every owned list `Δ` without repetitions and disjoint
    from `C.bor` such that every live object variable of `c` is owned or borrowed, and every
    accessible list `V`, where the variables of `Δ`, `V` and `C.bor` are objects of the
    environment, all of whose variables are objects. -/
theorem rcCodeB_fragY {C : RCB.CtxB} (hinit : C.init = true) (hp : C.projB = false)
    {env : Compiler.Env} {ρ : IEnv} {B : Nat}
    {c : Code .impure} (h : SrcLB R Pg call C env ρ B c) : PassFragB R Pg call Tx C env ρ B c := by
  induction h with
  | ret env ρ B x q w hq hx hfc hBx => exact passFragB_ret hq hx hfc hBx
  | oproj env ρ B d k i x q ci objs sc w hval hty hq hx htag hw hfc hyn hyobj hB _ ih =>
    exact passFragB_oproj hp hval hty hq hx htag hw hfc hyn hyobj hB ih
  | cases env ρ B cs q ci os sc code₀ ρs Bs hq hx hw halt _ _ ih0 ih =>
    exact passFragB_cases hq hx hw halt ih0 ih
  | ctor env ρ xs B d k ci args vs hval hty hargs hxv hxo hsz htag hsz256 hpos hus hss hyn hyobj hB _ ih =>
    exact passFragB_ctor hinit hp hval hty hargs hxv hxo hsz htag hsz256 hpos hus hss hyn hyobj hB ih
  | call env ρ xs B Bf Pre Bk d k f args vs fd ps fl hval hty hargs hxv hxo hsig hps hlen hpar hfl
      hspec hpre hyn hyobj hB _ ih =>
    exact passFragB_call hp hval hty hargs hxv hxo hsig hps hlen hpar hfl hspec hpre hyn hyobj hB ih
  | lit env ρ B d k n hval hn hty hyn hyobj hB _ ih => exact passFragB_lit hp hval hn hty hyn hyobj hB ih
  | erased env ρ B d k hval hty hyn hyobj hB _ ih => exact passFragB_erased hp hval hty hyn hyobj hB ih
  | ctor0 env ρ B d k ci args hval hty hsz hz htag hyn hyobj hB _ ih =>
    exact passFragB_ctor0 hp hval hty hsz hz htag hyn hyobj hB ih

/-! ## Declarations -/

theorem nodup_selT {α : Type} : ∀ {fl : List Bool} {xs : List α}, xs.Nodup → (selT fl xs).Nodup
  | [], [], _ => List.nodup_nil
  | [], _ :: _, _ => List.nodup_nil
  | _ :: _, [], _ => List.nodup_nil
  | b :: fl, y :: xs, hnd => by
    have hy : y ∉ xs := (List.nodup_cons.1 hnd).1
    have ih := nodup_selT (fl := fl) (List.nodup_cons.1 hnd).2
    cases b
    · simpa [selT] using ih
    · simp only [selT, ite_true]
      exact List.nodup_cons.2 ⟨fun h => hy (mem_of_mem_selT h), ih⟩

/-- **The borrowed variables of a declaration's context**: with the signature's flags `fl` for the
    declaration (one per parameter) and object parameters, the borrowed parameters are those of
    the flags `false`. -/
theorem declCtxB_bor {P : IProg} {S : RCB.Sig} {d : Decl .impure} {fl : List Bool} {init projB : Bool}
    (hC : ∀ z ∈ declParams d, (RC.declCtx P d init).isObj z = true)
    (hS : S.flags d.name = some fl) (hfl : fl.length = d.params.size) :
    (RCB.declCtxB P S d init projB).bor = selF fl (declParams d) := by
  simp only [RCB.declCtxB]
  refine filterMap_zipIdx_selF _ _ _ _ 0 (by simp [declParams]) (by simpa using hfl)
    fun j hj hjr hjf => ?_
  have hx : (RC.declCtx P d init).isObj d.params.toList[j].fvarId = true :=
    hC _ (List.mem_map.2 ⟨_, List.getElem_mem hj, rfl⟩)
  have ho : S.owned d.name (0 + j) = fl[j] := by
    simp [RCB.Sig.owned, hS, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjf]
  have hr : (declParams d)[j] = d.params.toList[j].fvarId := by simp [declParams]
  simp only [hx, ho, hr, Bool.true_and]
  cases fl[j] <;> rfl

/-- **The pass on a declaration with flags `fl`**: the owned parameters `selT fl` are those the
    body starts with (`altTailB`). -/
theorem rcDeclB_eq {P : IProg} {S : RCB.Sig} {d : Decl .impure} {b : Code .impure} {fl : List Bool}
    (hb : d.value = .code b) (hC : ∀ z ∈ declParams d, (RC.declCtx P d true).isObj z = true)
    (hnd : (declParams d).Nodup) (hS : S.flags d.name = some fl) (hfl : fl.length = d.params.size) :
    RCB.rcDeclB P S d true false =
      { d with value := .code (altTailB (RCB.declCtxB P S d true false) (selT fl (declParams d)) b) } := by
  unfold RCB.rcDeclB
  rw [hb]
  have e1 : RC.objParams (RCB.declCtxB P S d true false).toCtx d.params = declParams d := by
    unfold RC.objParams declParams
    exact objParams_all _ fun p hp => hC _ (List.mem_map.2 ⟨p, hp, rfl⟩)
  have e2 : (declParams d).filter (fun x => !(RCB.declCtxB P S d true false).bor.contains x) =
      selT fl (declParams d) := by
    rw [declCtxB_bor hC hS hfl]; exact filter_not_selF fl _ hnd (by simp [declParams, hfl])
  simp only [e1, e2]
  rfl

/-- **The borrowed pass's output meets the knot's hypothesis**: for a declaration `d` of the
    source program whose parameters are objects (distinct), whose flags in the signature `S` are
    `fl`, whose body's free variables are parameters, and whose body has the source judgment
    `SrcLB` (under the context of the pass, `declCtxB P S d true false`) under the callee's
    specification for every admissible input (budget `Bf vs`, precondition `Pre vs`), the body of
    `rcDeclB P S d true false` (`altTailB … (selT fl (declParams d)) b`, `rcDeclB_eq`) is in `RCFragY`
    with the borrowed parameters `selF fl (declParams d)` and the owned parameters
    `selT fl (declParams d)`: the hypothesis `hF` of `callSpecCBY_knot` for the pass's output. -/
theorem rcDeclB_hF {P : IProg} {S : RCB.Sig} {f : Name} {d : Decl .impure} {b : Code .impure}
    {tys : List RTy} {fl : List Bool} (htl : tys.length = d.params.size)
    (hobj : ∀ t ∈ tys, t = .obj) (hnd : (declParams d).Nodup)
    (hC : ∀ z ∈ declParams d, (RC.declCtx P d true).isObj z = true)
    (hS : S.flags d.name = some fl) (hfl : fl.length = d.params.size)
    (hfv : ∀ z ∈ RC.live (RCB.declCtxB P S d true false).toCtx b, z ∈ declParams d)
    {Bf : List IVal → Nat} {Pre : List IVal → Prop}
    (hSrc : ∀ c : CallOracle, CallSpecCB R Pg c f fl Bf Pre →
      ∀ (vs : List IVal), vs.length = d.params.size → (∀ v ∈ vs, IVal.FirstClass v) → Pre vs →
      ∀ k, SrcLB R Pg c (RCB.declCtxB P S d true false) (paramEnv d tys k)
        (bindParams [] (declParams d) vs) (Bf vs) b) :
    ∀ c : CallOracle, CallSpecCB R Pg c f fl Bf Pre →
      ∀ (Tx : List Nat) (vs : List IVal), vs.length = d.params.size →
      (∀ v ∈ vs, IVal.FirstClass v) → Pre vs → ∀ k,
      RCFragY R Pg c Tx (selF fl (declParams d)) (paramEnv d tys k) (bindParams [] (declParams d) vs)
        (selT fl (declParams d)) [] (Bf vs)
        (altTailB (RCB.declCtxB P S d true false) (selT fl (declParams d)) b) := by
  intro c hspec Tx vs hlen hfc hpre k
  have hbor := declCtxB_bor (init := true) (projB := false) hC hS hfl
  have hS' := rcCodeB_fragY (Tx := Tx) rfl rfl (hSrc c hspec vs hlen hfc hpre k)
  have hin := paramEnv_inEnv (k := k) htl hobj hnd
  have hlenp : (declParams d).length ≤ fl.length := by simp [declParams, hfl]
  have h := fragY_altTail hS' (Δ := selT fl (declParams d)) (V := []) (nodup_selT hnd)
    (fun z hz => by rw [hbor]; exact not_mem_selF_of_mem_selT hnd hz)
    (fun z hz => hin z (mem_of_mem_selT hz)) (fun z hz => by cases hz)
    (fun z hz => by rw [hbor] at hz; exact hin z (mem_of_mem_selF hz))
    (paramEnv_envObj htl hobj hnd hC)
    (fun z hz _ => by
      rw [hbor]
      exact mem_selT_or_selF fl (declParams d) hlenp z (hfv z hz))
  rw [hbor] at h
  exact h

end PureVeir.Proof
