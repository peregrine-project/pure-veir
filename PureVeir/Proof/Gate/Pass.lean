module

public import PureVeir.Proof.Gate.State
import all PureVeir.Compiler.RC
import all PureVeir.Compiler.RCBorrow
import all Lean.Compiler.LCNF.Basic

/-!
# The ownership check accepts the output of the counting pass

`ownB_pass`: for typed code with token variables (`DSynR`), the check `Reu.ownB` accepts the output of
`RCB.rcCodeB`. Nothing is asked of the program beyond its typing and the borrowed variables: a projection
of a borrowed variable is borrowed, every other bound variable is not, and no borrowed parameter is returned.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Gate

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler
open PureVeir.Proof.RcMain.Live.Bor (rdB pfT stepO lbC initK)
open PureVeir.Proof.RcMain.Live.Reu (Sp spOf rdV stepZ ownB JCtx ctxK entJ entJ_cons crJ ownJ tokJ)

variable {Cs Bs : List Name} {Pg : IProg} {F : Name → List Bool} {io tk : FVarId → Bool}
  {Y Yp : List FVarId} {sp : Name → Option Sp} {K : JCtx} {JT : JTok} {Γ : TEnv} {T : List (FVarId × Nat)}
  {Δ O V : List FVarId} {W : List (FVarId × Nat)} {Z : List (FVarId × FVarId × Nat)}
  {C : RCB.CtxB} {σ δ : Nat}

/-- What the check needs of the signature `F`: one flag for each parameter, and the functions of reset and
    reuse own all their parameters. -/
structure FOK (Pg : IProg) (F : Name → List Bool) (sp : Name → Option Sp) : Prop where
  obj : ObjPar Pg
  len : ∀ f fd ps, SigT Pg f fd ps .obj → (F f).length = ps.length
  sp : ∀ f s, sp f = some s → ∀ b ∈ F f, b = true

/-- The live variables are owned or borrowed. -/
def Live (C : RCB.CtxB) (Γ : TEnv) (Δ : List FVarId) (c : Code .impure) : Prop :=
  ∀ x ∈ RC.live C.toCtx c, Γ.find x = some .obj → x ∈ Δ ∨ x ∈ C.bor

/-- **The check accepts the output of the pass on `c`**, in every state in step with the pass. -/
def Acc (Pg : IProg) (F : Name → List Bool) (Cs Bs : List Name) (sp : Name → Option Sp) (io tk : FVarId → Bool)
    (Y Yp : List FVarId) (JT : JTok) (Γ : TEnv) (T : List (FVarId × Nat)) (c : Code .impure) : Prop :=
  ∀ (C : RCB.CtxB) (K : JCtx) (Δ O V : List FVarId) (W : List (FVarId × Nat))
    (Z : List (FVarId × FVarId × Nat)) (σ δ : Nat),
    CtxOK Pg F io tk Y Yp C K JT Γ σ δ → St tk Y Γ T Δ O W → Live C Γ Δ c → (∀ x ∈ V, Γ.find x ≠ none) →
    ownB Pg F Cs Bs sp Y K Γ O V W Z σ δ (RCB.rcCodeB C Δ c) = true

theorem rdB_of (hC : CtxOK Pg F io tk Y Yp C K JT Γ σ δ) (hS : St tk Y Γ T Δ O W) {x : FVarId}
    (ht : tk x = false) (h : x ∈ Δ ∨ x ∈ C.bor) : rdB Y O V x = true := by
  simp only [rdB, Bool.or_eq_true, List.contains_iff_mem]
  rcases h with h | h
  · exact .inl (.inl (hS.memO h ht))
  · exact .inr (hC.bor x h).1

/-! ## The end of a block -/

theorem incsSum_append (a b : List (FVarId × Nat)) : incsSum (a ++ b) = incsSum a + incsSum b := by
  simp [incsSum]

theorem incs_append (k : Code .impure) (b : List (FVarId × Nat)) : ∀ a, RC.incs (a ++ b) k = RC.incs a (RC.incs b k)
  | [] => rfl
  | (x, n) :: a => by
    simp only [List.cons_append, RC.incs]
    rw [incs_append k b a]

/-- The references after the increments of the end of a block: those needed. -/
theorem settle_permB {Δ B need : List FVarId} (hΔ : Δ.Nodup) (hd : ∀ x ∈ Δ, x ∉ B)
    (hn : ∀ x ∈ need, x ∈ Δ ∨ x ∈ B) :
    (incsList ((Δ.map fun x => (x, RC.count need x - 1)) ++
        (need.eraseDups.filter fun x => B.contains x && !Δ.contains x).map fun x => (x, RC.count need x)) ++
      Δ.filter (fun x => !(RC.count need x == 0))).Perm need := by
  refine List.perm_iff_count.2 fun a => ?_
  have e : ∀ a b : List (FVarId × Nat), incsList (a ++ b) = incsList a ++ incsList b := fun a b =>
    List.flatMap_append
  rw [List.count_append, e, List.count_append, count_incsList_map _ _ hΔ,
    count_incsList_map _ _ ((nodup_eraseDups' need).filter _), count_filter_eq]
  have hRC : RC.count need a = List.count a need := rfl
  rw [hRC]
  by_cases ha : a ∈ Δ
  · have h1 : List.count a Δ = 1 := hΔ.count_of_mem ha
    have h2 : a ∉ need.eraseDups.filter fun x => B.contains x && !Δ.contains x := fun h => by
      have := (List.mem_filter.1 h).2; simp [ha] at this
    simp only [ha, h2, ite_true, ite_false, h1]
    by_cases h0 : List.count a need = 0
    · simp [h0]
    · have : (List.count a need == 0) = false := by simpa using h0
      simp only [this, Bool.not_false, ite_true]; omega
  · have h1 : List.count a Δ = 0 := List.count_eq_zero.2 ha
    simp only [ha, ite_false, h1, ite_self, Nat.zero_add, Nat.add_zero]
    by_cases hm : a ∈ need
    · have h2 : a ∈ need.eraseDups.filter fun x => B.contains x && !Δ.contains x :=
        List.mem_filter.2 ⟨List.mem_eraseDups.2 hm, by simp [ha, (hn a hm).resolve_left ha]⟩
      rw [if_pos h2]
    · have h2 : a ∉ need.eraseDups.filter fun x => B.contains x && !Δ.contains x := fun h =>
        hm (List.mem_eraseDups.1 (List.mem_filter.1 h).1)
      rw [if_neg h2, List.count_eq_zero.2 hm]

/-- **The end of a block.** `need`: the references that `k` takes, owned or borrowed; a token variable once. -/
theorem ownB_settle {need : List FVarId} {k : Code .impure} (hC : CtxOK Pg F io tk Y Yp C K JT Γ σ δ)
    (hS : St tk Y Γ T Δ O W) (hV : ∀ x ∈ V, Γ.find x ≠ none) (hn : ∀ x ∈ need, x ∈ Δ ∨ x ∈ C.bor)
    (ht : ∀ x ∈ need, tk x = true → x ∉ C.bor ∧ List.count x need ≤ 1)
    (hN : ∀ s, s + (Δ.filter fun x => !(RC.count need x == 0)).length = need.length → s + δ ≤ σ + lbC k)
    (hk : ∀ O' V' W' Z' σ' s, σ ≤ σ' → s + (Δ.filter fun x => !(RC.count need x == 0)).length = need.length →
      O'.Perm (nt tk need) → W'.Perm (tin T need) → ownB Pg F Cs Bs sp Y K Γ O' V' W' Z' σ' (δ + s) k = true) :
    ownB Pg F Cs Bs sp Y K Γ O V W Z σ δ (RCB.settleB C Δ need k) = true := by
  have hd : ∀ x ∈ Δ, x ∉ C.bor := fun x hx h => hS.dis x hx (hC.bor x h).1
  have hp := settle_permB hS.nd hd hn
  have hl := hp.length_eq
  rw [List.length_append, incsList_length] at hl
  have hpos : ∀ x, RC.count need x ≠ 0 → x ∈ need := fun x h =>
    List.count_pos_iff.1 (Nat.pos_of_ne_zero (show List.count x need ≠ 0 from h))
  -- a token variable gets no increment
  have hinc : ∀ p ∈ (Δ.map fun x => (x, RC.count need x - 1)) ++
      (need.eraseDups.filter fun x => C.bor.contains x && !Δ.contains x).map (fun x => (x, RC.count need x)),
      p.2 ≠ 0 → tk p.1 = false := by
    intro p hp h0
    cases h : tk p.1 with
    | false => rfl
    | true =>
      rcases List.mem_append.1 hp with hp | hp
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
        dsimp only at h h0
        have := (ht x (hpos x (by omega)) h).2
        change List.count x need - 1 ≠ 0 at h0
        omega
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
        obtain ⟨h1, h2⟩ := List.mem_filter.1 hx
        simp only [Bool.and_eq_true, List.contains_iff_mem] at h2
        exact absurd h2.1 (ht x (List.mem_eraseDups.1 h1) h).1
  unfold RCB.settleB
  rw [← incs_append]
  refine ownB_decs (Δ := Δ.filter fun x => !(RC.count need x == 0)) _
    (hS.perm (List.filter_append_perm (fun x => RC.count need x == 0) Δ).symm) hV
    fun O' V' W' Z' σ' hσ hV' hS' => ?_
  have hO' := hS'.own
  have hW' : W'.Perm (tin T need) := by
    refine hS'.wp.trans (.of_eq (tin_congr fun p hp => ⟨fun h => ?_, fun h => ?_⟩))
    · exact hpos _ (by simpa using (List.mem_filter.1 h).2)
    · refine List.mem_filter.2 ⟨(hn _ h).resolve_right (ht _ h (hS.ttk p hp)).1, ?_⟩
      have h1 : RC.count need p.1 ≠ 0 := Nat.pos_iff_ne_zero.1 (List.count_pos_iff.2 h)
      simpa using h1
  refine ownB_incs _ (fun p hp h0 => ?_) (by have := hN _ hl; omega) fun O₁ Z₁ hO₁ => ?_
  · have htp := hinc p hp h0
    rcases List.mem_append.1 hp with hp | hp
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
      refine ⟨hS.obj x hx, ?_⟩
      have h2 : ¬ RC.count need x = 0 := by dsimp only at h0; omega
      simp only [rdB, Bool.or_eq_true, List.contains_iff_mem]
      exact .inl (.inl (hO'.symm.subset (mem_nt.2 ⟨List.mem_filter.2 ⟨hx, by simpa using h2⟩, htp⟩)))
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
      have h1 := (List.mem_filter.1 hx).2
      simp only [Bool.and_eq_true, List.contains_iff_mem] at h1
      refine ⟨(hC.bor x h1.1).2, ?_⟩
      simp only [rdB, Bool.or_eq_true, List.contains_iff_mem]
      exact .inr (hC.bor x h1.1).1
  · refine hk O₁ V' W' Z₁ σ' _ hσ hl ?_ hW'
    have h1 := hp.filter fun x => !tk x
    change (nt tk _).Perm (nt tk _) at h1
    rw [nt_append, nt_self (l := incsList _) fun x hx => ?_] at h1
    · exact hO₁.trans ((List.Perm.append_left _ hO').trans h1)
    · obtain ⟨p, hp, hx⟩ := List.mem_flatMap.1 hx
      obtain ⟨h0, rfl⟩ := List.mem_replicate.1 hx
      exact hinc p hp h0

theorem acc_ret {x : FVarId} (hx : Γ.find x = some .obj) (ht : tk x = false) (hp : x ∉ Yp) :
    Acc Pg F Cs Bs sp io tk Y Yp JT Γ T (.return x) := by
  intro C K Δ O V W Z σ δ hC hS hL hV
  rw [RCB.rcCodeB, hC.isObj, hC.io x hx, if_pos rfl]
  have hm := hL x live_return hx
  refine ownB_settle hC hS hV (by simpa using hm)
    (fun y hy h => by rw [List.mem_singleton.1 hy, ht] at h; cases h) (fun s hs => ?_) fun O' V' W' Z' σ' s _ _ hO hW => ?_
  · rcases hm with hm | hm
    · have : 0 < (Δ.filter fun y => !(RC.count [x] y == 0)).length :=
        List.length_pos_of_mem (List.mem_filter.2 ⟨hm, by simp [RC.count]⟩)
      have := hC.le
      simp only [List.length_singleton] at hs; omega
    · have := hC.bud x hm hp
      simp only [List.length_singleton] at hs; omega
  · rw [nt_self (l := [x]) (by simpa using ht)] at hO
    obtain rfl : W' = [] := by
      refine List.eq_nil_iff_forall_not_mem.2 fun p hp => ?_
      obtain ⟨h1, h2⟩ := mem_tin.1 (hW.subset hp)
      have := hS.ttk p h1
      rw [List.mem_singleton.1 h2, ht] at this; cases this
    rw [List.perm_singleton.1 hO]; exact ownB_ret hx

theorem acc_jmp (hYt : ∀ x ∈ Y, tk x = false) {j : FVarId} {args : Array (Arg .impure)} {xs : List FVarId}
    (ha : args.toList = xs.map Arg.fvar) (hx : ∀ x ∈ xs, Γ.find x = some .obj) (ht : ∀ x ∈ xs, tk x = false)
    (hsT : SubT (JT j) T) :
    Acc Pg F Cs Bs sp io tk Y Yp JT Γ T (.jmp j args) := by
  intro C K Δ O V W Z σ δ hC hS hL hV
  have hobj : ∀ x ∈ xs, C.isObj x = true := fun x h => by rw [hC.isObj]; exact hC.io x (hx x h)
  rw [RCB.rcCodeB, ownedArgs_fvars (hC.jpFl j) ha hobj]
  have hown : ∀ x ∈ C.jpFV j, x ∈ Δ := fun x h => (hL x (live_jmp_fv h) (hC.jpObj j x h).2).resolve_right
    fun hb => (hC.jpObj j x h).1.2 (hC.bor x hb).1
  have hneed : ∀ x ∈ xs ++ C.jpFV j, x ∈ Δ ∨ x ∈ C.bor := fun x h => by
    rcases List.mem_append.1 h with h | h
    · exact hL x (live_jmp_arg (by rw [argsVars_fvars ha]; exact h)) (hx x h)
    · exact .inl (hown x h)
  have hle : ∀ s, s + (Δ.filter fun x => !(RC.count (xs ++ C.jpFV j) x == 0)).length = (xs ++ C.jpFV j).length →
      s ≤ xs.length := by
    intro s hs
    have : (C.jpFV j).length ≤ (Δ.filter fun x => !(RC.count (xs ++ C.jpFV j) x == 0)).length := by
      refine length_le_of_nodup_sub (hC.jpNd j) (hS.nd.filter _) fun z hz => List.mem_filter.2 ⟨hown z hz, ?_⟩
      have h1 : 0 < List.count z (xs ++ C.jpFV j) := List.count_pos_iff.2 (List.mem_append_right _ hz)
      have e : RC.count (xs ++ C.jpFV j) z = List.count z (xs ++ C.jpFV j) := rfl
      have h2 : List.count z (xs ++ C.jpFV j) ≠ 0 := by omega
      rw [e]; simpa using h2
    rw [List.length_append] at hs; omega
  refine ownB_settle hC hS hV hneed (fun x h htx => ?_) (fun s hs => ?_) fun O' V' W' Z' σ' s hσ hs hO hW => ?_
  · refine ⟨fun hb => ?_, ?_⟩
    · rw [hYt x (hC.bor x hb).1] at htx; cases htx
    · have h0 : List.count x xs = 0 := List.count_eq_zero.2 fun h => by rw [ht x h] at htx; cases htx
      have := List.nodup_iff_count.1 (hC.jpNd j) x
      rw [List.count_append]; omega
  · have := hle s hs
    have := hC.le
    simp only [lbC, args_size_eq ha]; omega
  · rw [nt_append, nt_self ht] at hO
    refine ownB_jmp ha hx (hO.trans (List.Perm.append_left _ (hC.jpFV j))) ?_
      (hW.trans ((tin_sub hsT hS.tnd fun p hp => ?_).trans (hC.jpW j)))
    · have := hle s hs
      have := hC.cr j
      omega
    · have htp := hS.ttk p hp
      rw [List.mem_append]
      constructor
      · rintro (h | h)
        · rw [ht _ h] at htp; cases htp
        · exact ⟨h, (hC.jpObj j _ h).1.1 htp⟩
      · exact fun h => .inr h.1

/-! ## `let` -/

theorem borUses_sub {v : LetValue .impure} {x : FVarId} (h : x ∈ RCB.borUses C v) : x ∈ RC.letVars v := by
  unfold RCB.borUses at h
  split at h
  · rename_i f args _
    split at h
    · have h := (List.mem_filter.1 h).1
      unfold RCB.unflaggedVars at h
      obtain ⟨⟨a, i⟩, ha, hz⟩ := List.mem_filterMap.1 h
      have ha' : a ∈ args.toList := List.fst_mem_of_mem_zipIdx ha
      dsimp only at hz
      split at hz
      · split at hz
        · cases hz
        · cases hz
          exact List.mem_flatMap.2 ⟨_, ha', List.mem_singleton.2 rfl⟩
      · cases hz
    · cases h
  · cases h

/-- The owned variables that the pass still has after `let y := v`, without `y`. -/
def restV (C : RCB.CtxB) (Δ : List FVarId) (v : LetValue .impure) (k : Code .impure) : List FVarId :=
  deadV C Δ v k ++ Δ.filter fun x => (RC.live C.toCtx k).contains x

theorem mem_restV {v : LetValue .impure} {k : Code .impure} {x : FVarId} : x ∈ restV C Δ v k ↔
    x ∈ Δ ∧ (x ∈ RC.live C.toCtx k ∨ x ∉ RC.consumed C.toCtx v ∨ x ∈ RCB.borUses C v) := by
  unfold restV deadV
  rw [List.mem_append, List.mem_filter, List.mem_filter]
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, List.contains_iff_mem,
    List.contains_eq_mem, decide_eq_false_iff_not, List.mem_eraseDups, decide_eq_true_eq]
  by_cases h : x ∈ RC.live C.toCtx k <;> simp [h]

theorem nodup_restV {v : LetValue .impure} {k : Code .impure} (h : Δ.Nodup) : (restV C Δ v k).Nodup := by
  refine List.nodup_append.2 ⟨h.filter _, h.filter _, fun a ha b hb e => ?_⟩
  subst e
  have h1 := (List.mem_filter.1 ha).2
  have h2 := (List.mem_filter.1 hb).2
  rw [h2] at h1; simp at h1

/-- **The increments before a `let`**: after them the check has the consumed references and those of `restV`.
    A token variable is consumed once and not live after. -/
theorem ownB_pre {v : LetValue .impure} {k k' : Code .impure} (hC : CtxOK Pg F io tk Y Yp C K JT Γ σ δ)
    (hS : St tk Y Γ T Δ O W) (hc : ∀ x ∈ RC.consumed C.toCtx v, x ∈ Δ ∨ x ∈ C.bor)
    (ht : ∀ p ∈ preB Δ C.bor (RC.consumed C.toCtx v) (RCB.borUses C v) (RC.live C.toCtx k), tk p.1 = true → p.2 = 0)
    (hN : (RC.consumed C.toCtx v).length ≤ lbC k')
    (hk : ∀ O' Z' s, s ≤ (nt tk (RC.consumed C.toCtx v)).length →
      O'.Perm (nt tk (RC.consumed C.toCtx v) ++ nt tk (restV C Δ v k)) → (∀ x ∈ O, x ∈ O') →
      ownB Pg F Cs Bs sp Y K Γ O' V W Z' σ (δ + s) k' = true) :
    ownB Pg F Cs Bs sp Y K Γ O V W Z σ δ (RC.incs
      (preB Δ C.bor (RC.consumed C.toCtx v) (RCB.borUses C v) (RC.live C.toCtx k)) k') = true := by
  have hd : ∀ x ∈ Δ, x ∉ C.bor := fun x hx h => hS.dis x hx (hC.bor x h).1
  obtain ⟨h1, h2⟩ := pre_factsB (bu := RCB.borUses C v) (L := RC.live C.toCtx k) hS.nd hd hc
  have h3 := pre_permB (bu := RCB.borUses C v) (L := RC.live C.toCtx k) hS.nd hd hc
  have := hC.le
  refine ownB_incs _ (fun p hp h0 => ?_) (by omega) fun O' Z' hO => ?_
  · have hpt : tk p.1 = false := by
      cases h : tk p.1 with
      | false => rfl
      | true => exact absurd (ht p hp h) h0
    refine ⟨?_, rdB_of hC hS hpt (h1 p hp)⟩
    exact (h1 p hp).elim (hS.obj _) fun h => (hC.bor _ h).2
  · have h4 := h3.filter fun x => !tk x
    change (nt tk _).Perm (nt tk _) at h4
    rw [nt_append, nt_append] at h4
    have hnt : ∀ x ∈ incsList (preB Δ C.bor (RC.consumed C.toCtx v) (RCB.borUses C v) (RC.live C.toCtx k)),
        tk x = false := by
      intro x hx
      obtain ⟨p, hp, hx⟩ := List.mem_flatMap.1 hx
      obtain ⟨h0, rfl⟩ := List.mem_replicate.1 hx
      cases h : tk p.1 with
      | false => rfl
      | true => exact absurd (ht p hp h) h0
    have hO₂ : O'.Perm (nt tk (RC.consumed C.toCtx v) ++ nt tk (restV C Δ v k)) := by
      refine (hO.trans (List.Perm.append_left _ hS.own)).trans (.trans (.of_eq ?_) h4)
      congr 1
      exact (nt_self hnt).symm
    refine hk O' Z' _ ?_ hO₂ fun x hx => hO.symm.subset (List.mem_append_right _ hx)
    have l1 := hO.length_eq
    have l2 := hO₂.length_eq
    have l3 := hS.own.length_eq
    have l4 : (nt tk (restV C Δ v k)).length ≤ (nt tk Δ).length :=
      length_le_of_nodup_sub ((nodup_restV hS.nd).filter _) (hS.nd.filter _) fun x hx =>
        mem_nt.2 ⟨(mem_restV.1 (mem_nt.1 hx).1).1, (mem_nt.1 hx).2⟩
    rw [List.length_append, incsList_length] at l1
    rw [List.length_append] at l2
    omega

/-- The state of the pass after `let y := v` when `y` is an object and `v` no projection. -/
theorem ownB_post {d : LetDecl .impure} {k kk : Code .impure} {T' : List (FVarId × Nat)}
    (hio : C.isObj d.fvarId = true) (hnp : isProjV d.value = false)
    (hS : St tk Y ((d.fvarId, .obj) :: Γ) T' (d.fvarId :: restV C Δ d.value k) O W)
    (hV : ∀ x ∈ V, TEnv.find ((d.fvarId, .obj) :: Γ) x ≠ none)
    (hk : ∀ O' V' W' Z' σ', σ ≤ σ' → (∀ x ∈ V', TEnv.find ((d.fvarId, .obj) :: Γ) x ≠ none) →
      St tk Y ((d.fvarId, .obj) :: Γ) T' (ownV C Δ d.fvarId d.value k) O' W' →
      ownB Pg F Cs Bs sp Y K ((d.fvarId, .obj) :: Γ) O' V' W' Z' σ' δ kk = true) :
    ownB Pg F Cs Bs sp Y K ((d.fvarId, .obj) :: Γ) O V W Z σ δ
      (postV C (deadV C Δ d.value k) d.fvarId d.value ((RC.live C.toCtx k).contains d.fvarId) kk) = true := by
  have hyb : yBorV C d.fvarId d.value = false := by
    unfold yBorV
    cases hv : d.value <;> simp_all [isProjV]
  unfold postV
  rw [hio, hnp, hyb]
  cases hl : (RC.live C.toCtx k).contains d.fvarId with
  | true =>
    simp only [Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false]
    refine ownB_decs (Δ := ownV C Δ d.fvarId d.value k) _ (hS.perm ?_) hV hk
    have : ownV C Δ d.fvarId d.value k = (Δ.filter fun x => (RC.live C.toCtx k).contains x) ++ [d.fvarId] := by
      unfold ownV; rw [hio, hl, hyb]; rfl
    rw [this, ← List.append_assoc]
    exact (List.perm_append_singleton _ _).symm
  | false =>
    simp only [Bool.not_false, Bool.and_self, ite_true]
    refine ownB_decs (Δ := ownV C Δ d.fvarId d.value k) (d.fvarId :: deadV C Δ d.value k) (hS.perm ?_) hV hk
    have : ownV C Δ d.fvarId d.value k = Δ.filter fun x => (RC.live C.toCtx k).contains x := by
      unfold ownV; rw [hio, hl]; simp
    rw [this]; exact .refl _

/-- The live variables after a `let`. -/
theorem Live.let {d : LetDecl .impure} {k : Code .impure} {t : RTy} (hL : Live C Γ Δ (.let d k))
    (hio : C.isObj d.fvarId = (t == .obj)) :
    Live (ctxV C d.fvarId d.value) ((d.fvarId, t) :: Γ) (ownV C Δ d.fvarId d.value k) k := by
  intro x hx hxo
  rw [ctxV_toCtx] at hx
  have eb : ∀ x ∈ C.bor, x ∈ (ctxV C d.fvarId d.value).bor := by
    intro x hx; unfold ctxV; split
    · exact List.mem_cons_of_mem _ hx
    · exact hx
  rw [TEnv.find_cons] at hxo
  split at hxo
  · rename_i he
    obtain rfl : d.fvarId = x := by simpa using he
    cases hxo
    have h5 : C.isObj d.fvarId = true := by rw [hio]; rfl
    cases hb : yBorV C d.fvarId d.value with
    | true => refine .inr ?_; unfold ctxV; rw [hb]; exact List.mem_cons_self
    | false =>
      refine .inl (List.mem_append_right _ ?_)
      rw [h5, List.contains_iff_mem.2 hx, hb]; exact List.mem_cons_self
  · rename_i he
    have hne : x ≠ d.fvarId := fun e => he (by simp [e])
    rcases hL x (live_let_mem hx hne) hxo with h6 | h6
    · exact .inl (List.mem_append_left _ (List.mem_filter.2 ⟨h6, List.contains_iff_mem.2 hx⟩))
    · exact .inr (eb x h6)

theorem ctxV_np {y : FVarId} {v : LetValue .impure} (h : isProjV v = false) : ctxV C y v = C := by
  have : yBorV C y v = false := by unfold yBorV; cases v <;> simp_all [isProjV]
  unfold ctxV; rw [this]; rfl

/-- What a call with owned parameters passes to borrowed ones: nothing. -/
theorem borUses_true {f : Name} {args : Array (Arg .impure)} (h : ∀ fl, C.params f = some fl → ∀ b ∈ fl, b = true) :
    RCB.borUses C (.fap f args) = [] := by
  simp only [RCB.borUses]
  split
  · rename_i fl hf
    rw [List.filter_eq_nil_iff]
    intro x hx
    unfold RCB.unflaggedVars at hx
    obtain ⟨⟨a, i⟩, -, hz⟩ := List.mem_filterMap.1 hx
    have : fl.getD i true = true := by
      rw [List.getD_eq_getElem?_getD]
      cases hi : fl[i]? with
      | none => rfl
      | some b => exact h fl hf b (List.mem_of_getElem? hi)
    dsimp only at hz
    split at hz
    · rw [this] at hz; cases hz
    · cases hz
  · rfl

/-- The variables that a typed value consumes or passes to borrowed parameters are objects. -/
theorem uses_obj (hC : CtxOK Pg F io tk Y Yp C K JT Γ σ δ) {v : LetValue .impure} {t : RTy}
    (hv : LetOK Pg (pfT Pg) Cs Bs Γ v t) {x : FVarId}
    (h : x ∈ RC.consumed C.toCtx v ∨ x ∈ RCB.borUses C v) : Γ.find x = some .obj := by
  have hl : x ∈ RC.letVars v := h.elim consumed_sub borUses_sub
  cases hv with
  | oproj i z hz => rcases h with h | h <;> cases h
  | ctor ci args xs ha hx => simp only [RC.letVars, argsVars_fvars ha] at hl; exact hx x hl
  | ctor0 ci args ha =>
    simp only [RC.letVars, argsVars_fvars (xs := []) (args := args) (by simpa using ha)] at hl; cases hl
  | erased => cases hl
  | lit n => cases hl
  | slit l n w => cases hl
  | call f args xs fd ps fl ha hx => rw [letVars_reuse ha] at hl; exact hx x hl
  | prim f args xs ps rt ha hpos hx hf hs =>
    simp only [RC.consumed, RCB.borUses, hC.par0 f hs.1] at h
    rcases h with h | h <;> cases h
  | pap g args xs fd ps ha hx => simp only [RC.letVars, argsVars_fvars ha] at hl; exact hx x hl
  | app h z hh hz =>
    simp only [RC.letVars, argsVars_fvars (xs := [z]) (args := #[.fvar z]) rfl] at hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact hh
    · exact hz

/-- **The rule of the check for a `let` with an object result**, after the increments of the pass. -/
theorem stepO_obj (hF : FOK Pg F sp) (hC : CtxOK Pg F io tk Y Yp C K JT Γ σ δ) {v : LetValue .impure}
    (hv : LetOK Pg (pfT Pg) Cs Bs Γ v .obj) (hnp : isProjV v = false) {y : FVarId} (hy : y ∉ Y) {R : List FVarId}
    (hO : O.Perm (RC.consumed C.toCtx v ++ R)) (hb : ∀ x ∈ RCB.borUses C v, x ∈ R ∨ x ∈ Y) :
    ∃ O₂ V₂ a, stepO Pg F Y O V y v .obj = some (O₂, V₂, a) ∧ O₂.Perm (y :: R) ∧ (∀ x ∈ V₂, x ∈ V) ∧
      (RC.consumed C.toCtx v).length ≤ a ∧
      ∀ (d : LetDecl .impure) (k : Code .impure), d.value = v → (RC.consumed C.toCtx v).length ≤ lbC (.let d k) := by
  have hy' : Y.contains y = false := contains_false hy
  have hobj : ∀ {xs : List FVarId}, (∀ x ∈ xs, Γ.find x = some .obj) → ∀ x ∈ xs, C.isObj x = true :=
    fun h x hx => by rw [hC.isObj]; exact hC.io x (h x hx)
  cases hv with
  | oproj i x => cases hnp
  | ctor ci args xs ha hx hl h1 h2 h3 =>
    have e : RC.consumed C.toCtx (.ctor ci args) = xs := by
      simp only [RC.consumed]; exact ownedArgs_fvars (by simp) ha (hobj hx)
    rw [e] at hO ⊢
    obtain ⟨O₁, g1, g2⟩ := takeL_complete hO
    have h0 : (ci.size == 0) = false := by simp; omega
    refine ⟨y :: O₁, V, args.size, ?_, g2.cons y, fun _ h => h, Nat.le_of_eq (args_size_eq ha).symm,
      fun d k hd => ?_⟩
    · simp [stepO, hy, h0, argsVars_fvars ha, g1]
    · simp only [lbC, hd]; exact Nat.le_of_eq (args_size_eq ha).symm
  | ctor0 ci args ha hz =>
    have e : RC.consumed C.toCtx (.ctor ci args) = [] := by simp [RC.consumed, RC.ownedArgs, ha]
    rw [e] at hO ⊢
    exact ⟨y :: O, V, 0, by simp [stepO, hy, hz], hO.cons y, fun _ h => h, Nat.le_refl _, fun _ _ _ => Nat.zero_le _⟩
  | erased =>
    exact ⟨y :: O, V, 0, by simp [stepO, hy], List.Perm.cons y hO, fun _ h => h, Nat.le_refl _, fun _ _ _ => Nat.zero_le _⟩
  | lit n hn =>
    exact ⟨y :: O, V, 0, by simp [stepO, hy], List.Perm.cons y hO, fun _ h => h, Nat.le_refl _, fun _ _ _ => Nat.zero_le _⟩
  | call f args xs fd ps fl ha hx hs hp hl =>
    have hlen : (F f).length = xs.length := by rw [hF.len f fd ps hs, hl]
    have e : RC.consumed C.toCtx (.fap f args) = selT (F f) xs := by
      simp only [RC.consumed, hC.par f fd hs.1]; exact ownedArgs_selT hlen ha (hobj hx)
    have e2 : RCB.borUses C (.fap f args) = selF (F f) xs := by
      simp only [RCB.borUses, hC.par f fd hs.1]; exact borUses_selF hlen ha (hobj hx)
    rw [e] at hO ⊢
    rw [e2] at hb
    obtain ⟨O₁, g1, g2⟩ := takeL_complete hO
    have hsz := args_size_eq ha
    have hall : (selF (F f) xs).all (rdB Y O₁ []) = true := by
      refine List.all_eq_true.2 fun x h => ?_
      simp only [rdB, Bool.or_eq_true, List.contains_iff_mem]
      rcases hb x h with h | h
      · exact .inl (.inl (g2.symm.subset h))
      · exact .inr h
    have hle := length_selT_le (F f) xs
    refine ⟨y :: O₁, [], args.size, ?_, g2.cons y, fun _ h => absurd h List.not_mem_nil, by omega, fun d k hd => ?_⟩
    · have hl2 : ((F f).length == args.size) = true := by simp [hlen, hsz]
      simp only [stepO, hy', hs.1, argsVars_fvars ha, g1, hl2, hall, Bool.false_eq_true, ite_false, Bool.and_self,
        ite_true]
    · simp only [lbC, hd]; omega
  | prim f args xs ps rt ha hpos hx hf hs =>
    have e : RC.consumed C.toCtx (.fap f args) = [] := by simp only [RC.consumed, hC.par0 f hs.1]
    rw [e] at hO ⊢
    exact ⟨y :: O, V, args.size - 1, by simp [stepO, hy, hs.1], hO.cons y, fun _ h => h, Nat.zero_le _,
      fun _ _ _ => Nat.zero_le _⟩
  | pap g args xs fd ps ha hx =>
    have e : RC.consumed C.toCtx (.pap g args) = xs := by
      simp only [RC.consumed]; exact ownedArgs_fvars (by simp) ha (hobj hx)
    rw [e] at hO ⊢
    obtain ⟨O₁, g1, g2⟩ := takeL_complete hO
    refine ⟨y :: O₁, V, args.size, ?_, g2.cons y, fun _ h => h, Nat.le_of_eq (args_size_eq ha).symm,
      fun d k hd => ?_⟩
    · simp [stepO, hy, argsVars_fvars ha, g1]
    · simp only [lbC, hd]; exact Nat.le_of_eq (args_size_eq ha).symm
  | app h x hh hx =>
    have ha : (#[.fvar x] : Array (Arg .impure)).toList = [x].map Arg.fvar := rfl
    have e : RC.consumed C.toCtx (.fvar h #[.fvar x]) = [h, x] := by
      simp only [RC.consumed]
      rw [ownedArgs_fvars (by simp) ha (hobj (by simpa using hx)), hobj (xs := [h]) (by simpa using hh) h (by simp)]
      rfl
    rw [e] at hO ⊢
    obtain ⟨O₁, g1, g2⟩ := takeL_complete hO
    refine ⟨y :: O₁, [], 2, ?_, g2.cons y, fun _ h => absurd h List.not_mem_nil, Nat.le_refl _, fun d k hd => ?_⟩
    · simp only [stepO, hy', argsVars_fvars ha, g1, Bool.false_eq_true, ite_false, Option.map_some]
    · simp [lbC, hd]

/-- A `let` with a scalar result consumes nothing. -/
theorem stepO_u (hC : CtxOK Pg F io tk Y Yp C K JT Γ σ δ) {v : LetValue .impure} {w : Nat}
    (hv : LetOK Pg (pfT Pg) Cs Bs Γ v (.u w)) {y : FVarId} (hy : y ∉ Y) :
    RC.consumed C.toCtx v = [] ∧ isProjV v = false ∧ stepO Pg F Y O V y v (.u w) = some (O, V, 0) := by
  cases hv with
  | slit l n w hl => exact ⟨rfl, rfl, by simp [stepO, hy]⟩
  | prim f args xs ps rt ha hpos hx hf hs =>
    exact ⟨by simp only [RC.consumed, hC.par0 f hs.1], rfl, by simp [stepO, hy, hs.1]⟩

theorem rdV_of {v : LetValue .impure} (h : ∀ x ∈ RC.letVars v, Γ.find x = some .obj → rdB Y O V x = true) :
    rdV Pg Γ Y O V v = true := by
  unfold rdV
  split
  · rename_i f args _
    rw [Bool.or_eq_true]
    refine .inr (List.all_eq_true.2 fun x hx => ?_)
    by_cases hxo : Γ.find x = some .obj
    · rw [h x hx hxo]; rfl
    · simp [hxo]
  · rfl

theorem rdB_mono {O' : List FVarId} {x : FVarId} (hs : ∀ x ∈ O, x ∈ O') (h : rdB Y O V x = true) :
    rdB Y O' V x = true := by
  simp only [rdB, Bool.or_eq_true, List.contains_iff_mem] at h ⊢
  exact h.imp (Or.imp (hs x) id) id

theorem notV {y : FVarId} (hV : ∀ x ∈ V, Γ.find x ≠ none) (hy : Γ.find y = none) : y ∉ V := fun h => hV y h hy

/-- An ordinary `let` that is no projection. -/
theorem acc_let (hF : FOK Pg F sp) {d : LetDecl .impure} {k : Code .impure} {t : RTy}
    (hsp : spOf sp d.value = none) (hv : LetOK Pg (pfT Pg) Cs Bs Γ d.value t) (hty : rtyOf d.type = .ok t)
    (hy : Γ.find d.fvarId = none) (hio : io d.fvarId = (t == .obj)) (hyt : tk d.fvarId = false)
    (hvt : ∀ x ∈ RC.letVars d.value, tk x = false) (hyY : d.fvarId ∉ Y) (hnp : isProjV d.value = false)
    (ih : Acc Pg F Cs Bs sp io tk Y Yp JT ((d.fvarId, t) :: Γ) T k) :
    Acc Pg F Cs Bs sp io tk Y Yp JT Γ T (.let d k) := by
  intro C K Δ O V W Z σ δ hC hS hL hV
  have hio' : C.isObj d.fvarId = (t == .obj) := by rw [hC.isObj]; exact hio
  obtain ⟨f1, f2, f3, f4⟩ := hS.fresh hy
  have hrd : ∀ O', (∀ x ∈ O, x ∈ O') → rdV Pg Γ Y O' V d.value = true := fun O' hs =>
    rdV_of fun x hx hxo => rdB_mono hs (rdB_of hC hS (hvt x hx) (hL x (live_letVars_mem hx) hxo))
  have hLk := hL.let hio'
  rw [ctxV_np hnp] at hLk
  have hle := hC.le
  rw [rcCodeB_letV, Free.Bor.initAfter_eq hC.init hio' hv, ctxV_np hnp]
  have hct : ∀ x ∈ RC.consumed C.toCtx d.value, tk x = false := fun x hx => hvt x (consumed_sub hx)
  cases t with
  | u w =>
    obtain ⟨e1, -, e3⟩ := stepO_u (O := O) (V := V) hC hv hyY
    have ep : preB Δ C.bor (RC.consumed C.toCtx d.value) (RCB.borUses C d.value) (RC.live C.toCtx k) = [] := by
      rw [e1]; rfl
    rw [ep]
    have hio0 : C.isObj d.fvarId = false := hio'
    refine ownB_let hF.obj hsp hv hty hy f2 (notV hV hy) f3 (hrd O fun _ h => h) e3 (by omega) fun Z' => ?_
    unfold postV
    rw [hio0]
    simp only [Bool.false_and, Bool.and_false, Bool.false_eq_true, ite_false]
    have hp : Δ.Perm (deadV C Δ d.value k ++ ownV C Δ d.fvarId d.value k) := by
      have : ownV C Δ d.fvarId d.value k = Δ.filter fun x => (RC.live C.toCtx k).contains x := by
        unfold ownV; rw [hio0]; simp
      rw [this]
      refine (List.perm_ext_iff_of_nodup hS.nd (nodup_restV hS.nd)).2 fun x => ?_
      change _ ↔ x ∈ restV C Δ d.value k
      rw [mem_restV, e1]; simp
    refine ownB_decs _ ((hS.weaken (t := .u w) hy).perm hp) (fun x hx => find_ne (hV x hx))
      fun O' V' W' Z' σ' hσ hV' hS' => ih C K _ O' V' W' Z' σ' δ ((hC.cons hy fun _ => hio).mono (by omega)) hS' hLk hV'
  | obj =>
    have hio1 : C.isObj d.fvarId = true := hio'
    have hstep := fun (O' : List FVarId) (hO' : O'.Perm (nt tk (RC.consumed C.toCtx d.value) ++ nt tk (restV C Δ d.value k))) =>
      stepO_obj (V := V) hF hC hv hnp hyY (y := d.fvarId) (R := nt tk (restV C Δ d.value k)) (O := O')
        (by rwa [nt_self hct] at hO') fun x hx => by
          have hxl := borUses_sub hx
          rcases hL x (live_letVars_mem hxl) (uses_obj hC hv (.inr hx)) with h | h
          · exact .inl (mem_nt.2 ⟨mem_restV.2 ⟨h, .inr (.inr hx)⟩, hvt x hxl⟩)
          · exact .inr (hC.bor x h).1
    have hco : ∀ x ∈ RC.consumed C.toCtx d.value, x ∈ Δ ∨ x ∈ C.bor := fun x hx =>
      hL x (live_letVars_mem (consumed_sub hx)) (uses_obj hC hv (.inl hx))
    refine ownB_pre hC hS hco (fun p hp h => ?_) ?_ fun O' Z' s hs hO' hsub => ?_
    · rw [hct _ (preB_sub hp)] at h; cases h
    · obtain ⟨O₂, V₂, a, -, -, -, -, h⟩ := hstep (nt tk (RC.consumed C.toCtx d.value) ++ nt tk (restV C Δ d.value k)) (.refl _)
      exact h _ _ rfl
    · rw [nt_self hct] at hs
      obtain ⟨O₂, V₂, a, g1, g2, g3, g4, -⟩ := hstep O' hO'
      have hyO' : d.fvarId ∉ O' := fun h => by
        rcases List.mem_append.1 (hO'.subset h) with h | h
        · exact (hco _ (mem_nt.1 h).1).elim f1 fun h => by
            have := (hC.bor _ h).2; rw [hy] at this; cases this
        · exact f1 (mem_restV.1 (mem_nt.1 h).1).1
      refine ownB_let hF.obj hsp hv hty hy hyO' (notV hV hy) f3 (hrd O' hsub) g1 (by omega) fun Z'' => ?_
      have hS' : St tk Y Γ T (restV C Δ d.value k) (nt tk (restV C Δ d.value k)) W :=
        hS.keep (nodup_restV hS.nd) (fun x hx => (mem_restV.1 hx).1)
          (fun x hx htx => mem_restV.2 ⟨hx, .inr (.inl fun h => by rw [hct x h] at htx; cases htx)⟩) (.refl _)
      refine ownB_post hio1 hnp (hS'.push hy hyt hyY g2) (fun x hx => find_ne (hV x (g3 x hx)))
        fun O₃ V₃ W₃ Z₃ σ₃ hσ hV₃ hS₃ => ih C K _ O₃ V₃ W₃ Z₃ σ₃ (δ + s) ((hC.cons hy fun _ => hio).mono (by omega)) hS₃ hLk hV₃

/-- A projection. -/
theorem acc_proj (hF : FOK Pg F sp) {d : LetDecl .impure} {k : Code .impure} {i : Nat} {x : FVarId}
    (hval : d.value = .oproj i x) (hx : Γ.find x = some .obj) (hty : rtyOf d.type = .ok .obj)
    (hy : Γ.find d.fvarId = none) (hio : io d.fvarId = true) (hyt : tk d.fvarId = false) (hxt : tk x = false)
    (hYy : d.fvarId ∈ Y ↔ x ∈ Y) (ih : Acc Pg F Cs Bs sp io tk Y Yp JT ((d.fvarId, .obj) :: Γ) T k) :
    Acc Pg F Cs Bs sp io tk Y Yp JT Γ T (.let d k) := by
  intro C K Δ O V W Z σ δ hC hS hL hV
  have hio' : C.isObj d.fvarId = true := by rw [hC.isObj]; exact hio
  have hv : LetOK Pg (pfT Pg) Cs Bs Γ d.value .obj := by rw [hval]; exact .oproj i x hx
  obtain ⟨f1, f2, f3, f4⟩ := hS.fresh hy
  have hLk := hL.let (t := .obj) hio'
  have hxl : x ∈ Δ ∨ x ∈ C.bor := hL x (live_letVars_mem (by rw [hval]; exact List.mem_singleton.2 rfl)) hx
  have hle := hC.le
  have e1 : RC.consumed C.toCtx d.value = [] := by rw [hval]; rfl
  have ep : preB Δ C.bor (RC.consumed C.toCtx d.value) (RCB.borUses C d.value) (RC.live C.toCtx k) = [] := by
    rw [e1]; rfl
  have hpr : isProjV d.value = true := by rw [hval]; rfl
  have hyb : yBorV C d.fvarId d.value = C.bor.contains x := by
    unfold yBorV; rw [hval, hC.projB, hio']; rfl
  have hst : stepO Pg F Y O V d.fvarId d.value .obj = some (O, d.fvarId :: V, 1) := by
    rw [hval]
    have : (!Y.contains d.fvarId || Y.contains x) = true := by
      by_cases h : d.fvarId ∈ Y
      · simp [hYy.1 h]
      · simp [h]
    simp only [stepO, rdB_of hC hS hxt hxl, this, Bool.and_self, ite_true]
  have hp : Δ.Perm (deadV C Δ d.value k ++ Δ.filter fun x => (RC.live C.toCtx k).contains x) := by
    refine (List.perm_ext_iff_of_nodup hS.nd (nodup_restV hS.nd)).2 fun z => ?_
    change _ ↔ z ∈ restV C Δ d.value k
    rw [mem_restV, e1]; simp
  have hV' : ∀ z ∈ d.fvarId :: V, TEnv.find ((d.fvarId, .obj) :: Γ) z ≠ none := by
    intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · rw [TEnv.find_cons]; simp
    · exact find_ne (hV z hz)
  have hfy : TEnv.find ((d.fvarId, .obj) :: Γ) d.fvarId = some .obj := by rw [TEnv.find_cons]; simp
  have hCc := hC.cons hy (t := .obj) fun _ => hio
  rw [rcCodeB_letV, Free.Bor.initAfter_eq (t := .obj) hC.init hio' hv, ep]
  refine ownB_let hF.obj (by rw [hval]; rfl) hv hty hy f2 (notV hV hy) f3 (by rw [hval]; rfl) hst (by omega) fun Z' => ?_
  unfold postV
  rw [hio', hpr, hyb]
  by_cases hxb : x ∈ C.bor
  · -- a borrowed projection
    have hc : C.bor.contains x = true := List.contains_iff_mem.2 hxb
    have eo : ownV C Δ d.fvarId d.value k = Δ.filter fun x => (RC.live C.toCtx k).contains x := by
      unfold ownV; rw [hyb, hc]; simp
    have ec : ctxV C d.fvarId d.value = { C with bor := d.fvarId :: C.bor } := by
      unfold ctxV; rw [hyb, hc]; rfl
    rw [eo, ec] at hLk ⊢
    simp only [hc, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false]
    exact ownB_decs _ ((hS.weaken hy).perm hp) hV' fun O' V' W' Z' σ' hσ hV' hS' =>
      ih _ K _ O' V' W' Z' σ' δ ((hCc.mono (by omega)).addBor (hYy.2 (hC.bor x hxb).1) hfy (by omega)) hS' hLk hV'
  · have hc : C.bor.contains x = false := contains_false hxb
    have ec : ctxV C d.fvarId d.value = C := by unfold ctxV; rw [hyb, hc]; rfl
    have hyY : d.fvarId ∉ Y := fun h => hS.dis x (hxl.resolve_right hxb) (hYy.1 h)
    rw [ec] at hLk ⊢
    cases hl : (RC.live C.toCtx k).contains d.fvarId with
    | false =>
      have eo : ownV C Δ d.fvarId d.value k = Δ.filter fun x => (RC.live C.toCtx k).contains x := by
        unfold ownV; rw [hl]; simp
      rw [eo] at hLk ⊢
      simp only [Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false]
      exact ownB_decs _ ((hS.weaken hy).perm hp) hV' fun O' V' W' Z' σ' hσ hV' hS' =>
        ih _ K _ O' V' W' Z' σ' δ (hCc.mono (by omega)) hS' hLk hV'
    | true =>
      have eo : ownV C Δ d.fvarId d.value k = (Δ.filter fun x => (RC.live C.toCtx k).contains x) ++ [d.fvarId] := by
        unfold ownV; rw [hio', hl, hyb, hc]; rfl
      rw [eo] at hLk ⊢
      simp only [hc, Bool.not_true, Bool.not_false, Bool.and_false, Bool.and_self, Bool.false_eq_true, ite_false,
        ite_true]
      refine ownB_inc hfy (by simp [rdB]) (by omega) ?_
      refine ownB_decs _ ((hS.push hy hyt hyY (.refl _)).perm ?_) hV' fun O' V' W' Z' σ' hσ hV' hS' =>
        ih _ K _ O' V' W' Z' σ' (δ + 1) (hCc.mono (by omega)) hS' hLk hV'
      rw [← List.append_assoc]
      exact (hp.cons _).trans (List.perm_append_singleton _ _).symm

/-! ## Reset and reuse -/

theorem initAfter_fap {y : FVarId} {f : Name} {args : Array (Arg .impure)} (k : Code .impure) :
    RC.initAfter C.toCtx y (.fap f args) k = k := by
  unfold RC.initAfter; split <;> rfl

theorem acc_reset (hF : FOK Pg F sp) {d : LetDecl .impure} {k : Code .impure} {f : Name} {x : FVarId} {n : Nat}
    {fd : Decl .impure} (hval : d.value = .fap f #[.fvar x]) (hsp : sp f = some (.reset n 0))
    (hs : SigT Pg f fd [.obj] .obj) (hty : rtyOf d.type = .ok .obj) (hx : Γ.find x = some .obj) (hxt : tk x = false)
    (hy : Γ.find d.fvarId = none) (hio : io d.fvarId = true) (hyt : tk d.fvarId = true) (hyY : d.fvarId ∉ Y)
    (hn : 0 < n) (ih : Acc Pg F Cs Bs sp io tk Y Yp JT ((d.fvarId, .obj) :: Γ) ((d.fvarId, n) :: T) k) :
    Acc Pg F Cs Bs sp io tk Y Yp JT Γ T (.let d k) := by
  intro C K Δ O V W Z σ δ hC hS hL hV
  have hio' : C.isObj d.fvarId = true := by rw [hC.isObj]; exact hio
  have ha : (#[.fvar x] : Array (Arg .impure)).toList = [x].map Arg.fvar := rfl
  have hfl : ∀ fl, C.params f = some fl → ∀ b ∈ fl, b = true := fun fl h => by
    rw [hC.par f fd hs.1] at h; cases h; exact hF.sp f _ hsp
  have e1 : RC.consumed C.toCtx d.value = [x] := by
    rw [hval]
    simp only [RC.consumed, hC.par f fd hs.1]
    exact ownedArgs_fvars (hF.sp f _ hsp) ha (by simpa [hC.isObj] using hC.io x hx)
  have hnp : isProjV d.value = false := by rw [hval]; rfl
  obtain ⟨f1, f2, f3, f4⟩ := hS.fresh hy
  have hLk := hL.let (t := .obj) hio'
  rw [ctxV_np hnp] at hLk
  have hle := hC.le
  have hco : ∀ z ∈ RC.consumed C.toCtx d.value, z ∈ Δ ∨ z ∈ C.bor := by
    intro z hz
    rw [e1, List.mem_singleton] at hz; subst hz
    refine hL z (live_letVars_mem (consumed_sub (C := C.toCtx) ?_)) hx
    rw [e1]; exact List.mem_singleton.2 rfl
  have hct : ∀ z ∈ RC.consumed C.toCtx d.value, tk z = false := by
    intro z hz; rw [e1, List.mem_singleton] at hz; subst hz; exact hxt
  rw [rcCodeB_letV, ctxV_np hnp]
  have ei : ∀ kk, RC.initAfter C.toCtx d.fvarId d.value kk = kk := fun kk => by rw [hval]; exact initAfter_fap kk
  rw [ei]
  refine ownB_pre hC hS hco (fun p hp h => ?_) ?_ fun O' Z' s hs' hO' hsub => ?_
  · rw [hct _ (preB_sub hp)] at h; cases h
  · rw [e1]; simp only [lbC, hval]; exact Nat.le_refl _
  · rw [nt_self hct, e1] at hO'
    rw [nt_self hct, e1, List.length_singleton] at hs'
    have hS' : St tk Y Γ T (restV C Δ d.value k) (nt tk (restV C Δ d.value k)) W :=
      hS.keep (nodup_restV hS.nd) (fun x hx => (mem_restV.1 hx).1)
        (fun x hx htx => mem_restV.2 ⟨hx, .inr (.inl fun h => by rw [hct x h] at htx; cases htx)⟩) (.refl _)
    have hyO' : d.fvarId ∉ O' := fun h => by
      rcases List.mem_cons.1 (hO'.subset h) with h | h
      · rw [h, hx] at hy; cases hy
      · exact f1 (mem_restV.1 (mem_nt.1 h).1).1
    refine ownB_reset hval hsp hs hty hx hy hyO' (notV hV hy) hyY f3 hO' hn (by omega) fun O₁ hO₁ => ?_
    have hS₁ := hS'.pushTok (n := n) hy hyt hyY
    refine ownB_post hio' hnp { hS₁ with own := hO₁.trans hS₁.own } (by simp)
      fun O₃ V₃ W₃ Z₃ σ₃ hσ hV₃ hS₃ => ih C K _ O₃ V₃ W₃ Z₃ σ₃ (δ + s) ((hC.cons (t := .obj) hy fun _ => hio).mono (by omega)) hS₃ hLk hV₃

theorem acc_reuse (hF : FOK Pg F sp) (hYt : ∀ x ∈ Y, tk x = false) {T' : List (FVarId × Nat)}
    {d : LetDecl .impure} {k : Code .impure} {f : Name} {args : Array (Arg .impure)} {w : FVarId} {ys : List FVarId}
    {t : Nat} {fd : Decl .impure} {ps : List RTy}
    (hval : d.value = .fap f args) (hsp : sp f = some (.reuse t ys.length)) (hs : SigT Pg f fd ps .obj)
    (hps : ∀ t ∈ ps, t = .obj) (hl : ys.length + 1 = ps.length) (ha : args.toList = (w :: ys).map Arg.fvar)
    (hty : rtyOf d.type = .ok .obj) (hx : ∀ x ∈ w :: ys, Γ.find x = some .obj) (hyst : ∀ x ∈ ys, tk x = false)
    (hT : T.Perm ((w, ys.length) :: T')) (hy : Γ.find d.fvarId = none) (hio : io d.fvarId = true)
    (hyt : tk d.fvarId = false) (hyY : d.fvarId ∉ Y)
    (hk : DSynR Pg io Cs Bs sp tk Y Yp JT ((d.fvarId, .obj) :: Γ) T' k)
    (ih : Acc Pg F Cs Bs sp io tk Y Yp JT ((d.fvarId, .obj) :: Γ) T' k) :
    Acc Pg F Cs Bs sp io tk Y Yp JT Γ T (.let d k) := by
  intro C K Δ O V W Z σ δ hC hS hL hV
  have hio' : C.isObj d.fvarId = true := by rw [hC.isObj]; exact hio
  have hfl : ∀ fl, C.params f = some fl → ∀ b ∈ fl, b = true := fun fl h => by
    rw [hC.par f fd hs.1] at h; cases h; exact hF.sp f _ hsp
  have e1 : RC.consumed C.toCtx d.value = w :: ys := by
    rw [hval]
    simp only [RC.consumed, hC.par f fd hs.1]
    exact ownedArgs_fvars (hF.sp f _ hsp) ha fun x h => by rw [hC.isObj]; exact hC.io x (hx x h)
  have e2 : RCB.borUses C d.value = [] := by rw [hval]; exact borUses_true hfl
  have hnp : isProjV d.value = false := by rw [hval]; rfl
  have hwt : tk w = true := hS.ttk _ (hT.symm.subset List.mem_cons_self)
  have hkey := (hT.map Prod.fst).nodup_iff.1 hS.tnd
  rw [List.map_cons, List.nodup_cons] at hkey
  have hwl : w ∉ RC.live C.toCtx k := fun h =>
    hkey.1 (fv_tok hk _ (fun j z hz => (hC.jpObj j z hz).1.1) w h hwt)
  have hwys : w ∉ ys := fun h => by rw [hyst w h] at hwt; cases hwt
  obtain ⟨f1, f2, f3, f4⟩ := hS.fresh hy
  have hLk := hL.let (t := .obj) hio'
  rw [ctxV_np hnp] at hLk
  have hle := hC.le
  have hco : ∀ z ∈ RC.consumed C.toCtx d.value, z ∈ Δ ∨ z ∈ C.bor := by
    intro z hz
    exact hL z (live_letVars_mem (consumed_sub hz)) (hx z (e1 ▸ hz))
  have hwΔ : w ∈ Δ := (hco w (by rw [e1]; exact List.mem_cons_self)).resolve_right fun h => by
    rw [hYt w (hC.bor w h).1] at hwt; cases hwt
  have hwr : ∀ x ∈ restV C Δ d.value k, x ∈ Δ ∧ x ≠ w := by
    intro x hx
    obtain ⟨h1, h2⟩ := mem_restV.1 hx
    refine ⟨h1, ?_⟩
    rintro rfl
    rw [e1, e2] at h2
    rcases h2 with h2 | h2 | h2
    · exact hwl h2
    · exact h2 List.mem_cons_self
    · cases h2
  rw [rcCodeB_letV, ctxV_np hnp]
  have ei : ∀ kk, RC.initAfter C.toCtx d.fvarId d.value kk = kk := fun kk => by rw [hval]; exact initAfter_fap kk
  rw [ei]
  refine ownB_pre hC hS hco (fun p hp h => ?_) ?_ fun O' Z' s hs' hO' hsub => ?_
  · have hpw : p.1 = w := by
      have := preB_sub hp
      rw [e1] at this
      exact (List.mem_cons.1 this).resolve_right fun h' => by rw [hyst _ h'] at h; cases h
    unfold preB at hp
    obtain ⟨z, -, hz⟩ := List.mem_filterMap.1 hp
    have hzw : z = w := by rw [← preB_fst _ _ hz]; exact hpw
    subst hzw
    have hcw : RC.count (z :: ys) z = 1 := by
      change List.count z (z :: ys) = 1
      rw [List.count_cons_self, List.count_eq_zero.2 hwys]
    rw [if_pos (List.contains_iff_mem.2 hwΔ), e1, e2, contains_false hwl, hcw] at hz
    cases hz; rfl
  · rw [e1]; simp only [lbC, hval]; exact Nat.le_of_eq (args_size_eq ha).symm
  · have ent : nt tk (RC.consumed C.toCtx d.value) = ys := by
      rw [e1]
      unfold nt
      rw [List.filter_cons_of_neg (by simp [hwt])]
      exact nt_self hyst
    rw [ent] at hO' hs'
    obtain ⟨hwW, hS'⟩ := hS.useTok hT hwΔ (nodup_restV (C := C) (v := d.value) (k := k) hS.nd) hwr
      (fun x hx htx hne => mem_restV.2 ⟨hx, .inr (.inl fun h => by
        rw [e1] at h
        rw [hyst x ((List.mem_cons.1 h).resolve_left hne)] at htx; cases htx)⟩) (.refl _)
    have hyO' : d.fvarId ∉ O' := fun h => by
      rcases List.mem_append.1 (hO'.subset h) with h | h
      · rw [hx _ (List.mem_cons_of_mem _ h)] at hy; cases hy
      · exact f1 (mem_restV.1 (mem_nt.1 h).1).1
    refine ownB_reuse hval hsp hs hps hl ha hty hx hy hyO' (notV hV hy) hyY f3 hwW hO' (by omega) fun O₁ hO₁ => ?_
    refine ownB_post hio' hnp (hS'.push hy hyt hyY hO₁) (fun x hx => find_ne (hV x hx))
      fun O₃ V₃ W₃ Z₃ σ₃ hσ hV₃ hS₃ => ih C K _ O₃ V₃ W₃ Z₃ σ₃ (δ + s)
        ((hC.cons (t := .obj) hy fun _ => hio).mono (by omega)) hS₃ hLk hV₃

/-! ## `cases` -/

/-- An alternative after the pass. -/
theorem acc_alt {c : Code .impure} (ih : Acc Pg F Cs Bs sp io tk Y Yp JT Γ T c) (hC : CtxOK Pg F io tk Y Yp C K JT Γ σ δ)
    (hS : St tk Y Γ T Δ O W) (hL : Live C Γ Δ c) (hV : ∀ x ∈ V, Γ.find x ≠ none) :
    ownB Pg F Cs Bs sp Y K Γ O V W Z σ δ (altTailB C Δ c) = true := by
  unfold altTailB
  refine ownB_decs (Δ := Δ.filter fun x => (RC.live C.toCtx c).contains x) _ (hS.perm (perm_filter_not _ Δ)) hV
    fun O' V' W' Z' σ' hσ hV' hS' => ih C K _ O' V' W' Z' σ' δ (hC.mono (by omega)) hS' (fun x hx hxo => ?_) hV'
  rcases hL x hx hxo with h | h
  · exact .inl (List.mem_filter.2 ⟨h, List.contains_iff_mem.2 hx⟩)
  · exact .inr h

theorem ctorTag_map {G : Code .impure → Code .impure} {alts : Array (Alt .impure)} (j : Nat) :
    ((alts.map fun a => RC.altWith a (G a.getCode))[j]?.bind ctorTag?) = (alts[j]?.bind ctorTag?) := by
  rw [Array.getElem?_map]
  cases alts[j]? with
  | none => rfl
  | some a => exact Free.Bor.ctorTag_altWith a _

theorem live_alt {cs : Cases .impure} (hL : Live C Γ Δ (.cases cs)) {a : Alt .impure} (ha : a ∈ cs.alts.toList) :
    Live C Γ Δ a.getCode := fun x hx hxo => by
  obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem (Array.mem_toList_iff.1 ha)
  exact hL x (live_cases_alt hj hx) hxo

theorem updateAlts_discr (cs : Cases .impure) (x : Array (Alt .impure)) : (cs.updateAlts x).discr = cs.discr := by
  cases cs; rfl

theorem acc_casesO {cs : Cases .impure} (hx : Γ.find cs.discr = some .obj) (hxt : tk cs.discr = false)
    (ht : ∀ (j k : Nat), (cs.alts[j]?.bind ctorTag?) = some k → k < 2 ^ 64)
    (ih : ∀ a ∈ cs.alts.toList, Acc Pg F Cs Bs sp io tk Y Yp JT Γ T a.getCode) :
    Acc Pg F Cs Bs sp io tk Y Yp JT Γ T (.cases cs) := by
  intro C K Δ O V W Z σ δ hC hS hL hV
  rw [rcCodeB_cases]
  refine ownB_casesO (by rw [updateAlts_discr]; exact hx)
    (by rw [updateAlts_discr]; exact rdB_of hC hS hxt (hL _ live_cases_discr hx))
    (by rw [RCPass.updateAlts_alts]; intro j k h; rw [ctorTag_map] at h; exact ht j k h) fun a' ha' => ?_
  rw [RCPass.updateAlts_alts] at ha'
  obtain ⟨a, ha, rfl⟩ := Array.mem_map.1 (Array.mem_toList_iff.1 ha')
  rw [RCPass.altWith_getCode]
  have ha := Array.mem_toList_iff.2 ha
  exact acc_alt (ih a ha) hC hS (live_alt hL ha) hV

theorem acc_casesS {cs : Cases .impure} {w : Nat} (hx : Γ.find cs.discr = some (.u w))
    (ht : ∀ (j k : Nat), (cs.alts[j]?.bind ctorTag?) = some k → k < 2 ^ w)
    (ih : ∀ a ∈ cs.alts.toList, Acc Pg F Cs Bs sp io tk Y Yp JT Γ T a.getCode) :
    Acc Pg F Cs Bs sp io tk Y Yp JT Γ T (.cases cs) := by
  intro C K Δ O V W Z σ δ hC hS hL hV
  rw [rcCodeB_cases]
  refine ownB_casesS (w := w) (by rw [updateAlts_discr]; exact hx)
    (by rw [RCPass.updateAlts_alts]; intro j k h; rw [ctorTag_map] at h; exact ht j k h) fun a' ha' => ?_
  rw [RCPass.updateAlts_alts] at ha'
  obtain ⟨a, ha, rfl⟩ := Array.mem_map.1 (Array.mem_toList_iff.1 ha')
  rw [RCPass.altWith_getCode]
  have ha := Array.mem_toList_iff.2 ha
  exact acc_alt (ih a ha) hC hS (live_alt hL ha) hV

/-! ## Join points -/

theorem mem_objParams {d : FunDecl .impure} (h : ∀ p ∈ jpParams d, C.isObj p = true) :
    RC.objParams C.toCtx d.params = jpParams d := by
  unfold RC.objParams jpParams
  have : ∀ (l : List (Param .impure)), (∀ p ∈ l, C.isObj p.fvarId = true) →
      l.filterMap (fun p => if C.isObj p.fvarId then some p.fvarId else none) = l.map (·.fvarId) := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons p l ih =>
      intro h
      rw [List.filterMap_cons, h p List.mem_cons_self, List.map_cons, ← ih fun q hq => h q (List.mem_cons_of_mem _ hq)]
      rfl
  exact this _ fun p hp => h _ (List.mem_map.2 ⟨p, hp, rfl⟩)

theorem jpObj_cons (C : RC.Ctx) (i j : FVarId) (fl : List Bool) (own : List FVarId) :
    ({ C with jps := (i, fl, own) :: C.jps } : RC.Ctx).jpObj j = if i == j then fl else C.jpObj j := by
  unfold RC.Ctx.jpObj
  simp only [List.find?_cons]
  cases i == j <;> rfl

theorem ownJ_cons (K : JCtx) (i j : FVarId) (fl : List Bool) (own : List FVarId) (Wj : List (FVarId × Nat)) :
    ownJ ((i, fl, own, Wj) :: K) j = if i == j then own else ownJ K j := by
  unfold ownJ; rw [entJ_cons]; split <;> rfl

theorem tokJ_cons (K : JCtx) (i j : FVarId) (fl : List Bool) (own : List FVarId) (Wj : List (FVarId × Nat)) :
    tokJ ((i, fl, own, Wj) :: K) j = if i == j then Wj else tokJ K j := by
  unfold tokJ; rw [entJ_cons]; split <;> rfl

theorem crJ_cons (K : JCtx) (i j : FVarId) (fl : List Bool) (own : List FVarId) (Wj : List (FVarId × Nat)) :
    crJ ((i, fl, own, Wj) :: K) j = if i == j then fl else crJ K j := by
  unfold crJ; rw [entJ_cons]; split <;> rfl

/-- Typed code with token variables has no `inc` and `dec`. -/
theorem eraseRC_dsynR {c : Code .impure} (h : DSynR Pg io Cs Bs sp tk Y Yp JT Γ T c) : RC.eraseRC c = c := by
  induction h with
  | ret Γ T x => exact RCPass.eraseRC_return x
  | «let» Γ T d k t _ _ _ _ _ _ _ _ _ ih => rw [RCPass.eraseRC_let, ih]
  | reset Γ T d k f x n fd _ _ _ _ _ _ _ _ _ _ _ _ _ ih => rw [RCPass.eraseRC_let, ih]
  | reuse Γ T T' d k f args w ys t fd ps _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih => rw [RCPass.eraseRC_let, ih]
  | casesO Γ T cs _ _ _ _ ih | casesS Γ T cs w _ _ _ _ ih =>
    rw [RCPass.eraseRC_cases_eq]
    have e : (cs.alts.attach.map fun ⟨a, _⟩ => RC.altWith a (RC.eraseRC a.getCode)) = cs.alts := by
      apply Array.ext
      · simp
      · intro i h1 h2
        have hm : cs.alts[i] ∈ cs.alts.toList := by simp
        simp only [Array.getElem_map, Array.getElem_attach]
        rw [ih _ hm]
        cases cs.alts[i] <;> rfl
    rw [e]; cases cs; rfl
  | jp Γ T d k ps _ _ _ _ _ _ _ _ _ _ _ _ _ ihb ihk => rw [RCPass.eraseRC_jp, ihb, ihk]; cases d; rfl
  | jmp Γ T j args => exact RCPass.eraseRC_jmp j args

theorem acc_jp {d : FunDecl .impure} {k : Code .impure} {ps : List RTy}
    (hps : d.params.toList.mapM (fun p => rtyOf p.type) = .ok ps) (hpo : ∀ t ∈ ps, t = .obj)
    (hnd : (jpParams d).Nodup) (hpio : ∀ p ∈ jpParams d, io p = true) (hpn : ∀ p ∈ jpParams d, Γ.find p = none)
    (hpt : ∀ p ∈ jpParams d, tk p = false) (hpY : ∀ p ∈ jpParams d, p ∉ Y) (hj : Γ.find d.fvarId = none)
    (hu : usesJ d.fvarId k = true) {Tb : List (FVarId × Nat)} (hsT : SubT Tb T)
    (hdb : DSynR Pg io Cs Bs sp tk Y Yp JT (tParams Γ (jpParams d)) Tb d.value)
    (hdk : DSynR Pg io Cs Bs sp tk Y Yp (upJ JT d.fvarId Tb) Γ T k)
    (ihb : Acc Pg F Cs Bs sp io tk Y Yp JT (tParams Γ (jpParams d)) Tb d.value)
    (ihk : Acc Pg F Cs Bs sp io tk Y Yp (upJ JT d.fvarId Tb) Γ T k) : Acc Pg F Cs Bs sp io tk Y Yp JT Γ T (.jp d k) := by
  intro C K Δ O V W Z σ δ hC hS hL hV
  have hle := hC.le
  have hop : RC.objParams C.toCtx d.params = jpParams d :=
    mem_objParams fun p hp => by rw [hC.isObj]; exact hpio p hp
  rw [RCB.rcCodeB]
  dsimp only
  rw [hop]
  obtain ⟨own, hown⟩ : ∃ own, own = Δ.filter fun x => (bodyFV C.jpFV d).contains x := ⟨_, rfl⟩
  obtain ⟨body, hbody⟩ : ∃ body, body = RC.decs ((jpParams d).filter fun x => !((RC.live C.toCtx d.value).contains x))
      (RCB.rcCodeB C (own ++ (jpParams d).filter fun x => (RC.live C.toCtx d.value).contains x) d.value) := ⟨_, rfl⟩
  change ownB Pg F Cs Bs sp Y K Γ O V W Z σ δ (.jp (RC.funWith d (RC.decs ((jpParams d).filter fun x =>
      !((RC.live C.toCtx d.value).contains x)) (RCB.rcCodeB C ((Δ.filter fun x => (bodyFV C.jpFV d).contains x) ++
        (jpParams d).filter fun x => (RC.live C.toCtx d.value).contains x) d.value)))
    (RCB.rcCodeB { C with jps := (d.fvarId, d.params.toList.map (fun p => C.isObj p.fvarId),
      Δ.filter fun x => (bodyFV C.jpFV d).contains x) :: C.jps } Δ k)) = true
  rw [← hown, ← hbody]
  have e1 : (RC.funWith d body).fvarId = d.fvarId := by cases d; rfl
  have e2 : (RC.funWith d body).params = d.params := by cases d; rfl
  have e3 : jpParams (RC.funWith d body) = jpParams d := by unfold jpParams; rw [e2]
  have hownm : ∀ x, x ∈ own ↔ x ∈ Δ ∧ x ∈ RC.live C.toCtx d.value ∧ x ∉ jpParams d := by
    intro x
    rw [hown, List.mem_filter, List.contains_iff_mem, mem_bodyFV]; rfl
  have hownt : ∀ x ∈ own, tk x = true → x ∈ Tb.map Prod.fst := fun x hx h =>
    fv_tok hdb _ (fun j z hz => (hC.jpObj j z hz).1.1) x ((hownm x).1 hx).2.1 h
  have hownnd : own.Nodup := hown ▸ hS.nd.filter _
  -- the owned variables of the pass are those of the check
  have hbfv : ∀ x, x ∉ jpParams d → (x ∈ RC.fv (ctxK K).jpFV body ↔ x ∈ RC.live C.toCtx d.value) := by
    intro x hxp
    constructor
    · intro h
      rw [hbody] at h
      rcases mem_fv_decs h with h | h
      · exact absurd (List.mem_filter.1 h).1 hxp
      · rcases fv_rcCodeB hdb C _ _ C.jpFV (fun j z hz => (hC.fv j z).1 hz) (fun _ _ hz => hz) x h with h | h
        · exact h
        · rcases List.mem_append.1 h with h | h
          · exact ((hownm x).1 h).2.1
          · exact absurd (List.mem_filter.1 h).1 hxp
    · intro h
      refine Free.Bor.fv_erase body _ x ?_
      rw [hbody, RCPass.eraseRC_decs, RCBorrowPass.eraseRC_rcCodeB, eraseRC_dsynR hdb]
      exact fv_mono d.value _ _ (fun j z hz => (hC.fv j z).2 hz) x h
  have hOown : (O.filter fun x => (RC.fv (ctxK K).jpFV body).contains x && !(jpParams d).contains x).Perm (nt tk own) := by
    have h1 := hS.own.filter fun x => (RC.live C.toCtx d.value).contains x && !(jpParams d).contains x
    have h2 : (O.filter fun x => (RC.fv (ctxK K).jpFV body).contains x && !(jpParams d).contains x) =
        O.filter fun x => (RC.live C.toCtx d.value).contains x && !(jpParams d).contains x := by
      refine List.filter_congr fun x hx => ?_
      by_cases hxp : x ∈ jpParams d
      · simp [hxp]
      · have e : (RC.fv (ctxK K).jpFV body).contains x = (RC.live C.toCtx d.value).contains x := by
          rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem]; exact hbfv x hxp
        rw [e]
    rw [h2]
    refine h1.trans ((List.perm_ext_iff_of_nodup ((hS.nd.filter _).filter _) (hownnd.filter _)).2 fun x => ?_)
    change x ∈ (nt tk Δ).filter _ ↔ x ∈ nt tk own
    rw [List.mem_filter, mem_nt, mem_nt, hownm]
    simp only [Bool.and_eq_true, List.contains_iff_mem, Bool.not_eq_true', List.contains_eq_mem, decide_eq_true_eq,
      decide_eq_false_iff_not]
    exact ⟨fun h => ⟨⟨h.1.1, h.2.1, h.2.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2.1, h.1.2.2⟩⟩
  -- the token variables of the body
  have hWown : (W.filter fun w => (RC.fv (ctxK K).jpFV body).contains w.1 && !(jpParams d).contains w.1).Perm
      (tin Tb own) := by
    have h1 := hS.wp.filter fun w => (RC.fv (ctxK K).jpFV body).contains w.1 && !(jpParams d).contains w.1
    have h2 : (tin T Δ).filter (fun w => (RC.fv (ctxK K).jpFV body).contains w.1 && !(jpParams d).contains w.1) =
        tin T own := by
      unfold tin
      rw [List.filter_filter]
      refine List.filter_congr fun p _ => ?_
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, List.contains_iff_mem, Bool.not_eq_true', List.contains_eq_mem, decide_eq_true_eq,
        decide_eq_false_iff_not]
      rw [hownm]
      exact ⟨fun h => ⟨h.2, (hbfv _ h.1.2).1 h.1.1, h.1.2⟩, fun h => ⟨⟨(hbfv _ h.2.2).2 h.2.1, h.2.2⟩, h.1⟩⟩
    rw [h2] at h1
    exact h1.trans (tin_sub hsT hS.tnd fun p hp => ⟨fun h => ⟨h, hownt _ h (hS.ttk p hp)⟩, fun h => h.1⟩)
  have hownO : ∀ x ∈ nt tk own, x ∈ own := fun x hx => (mem_nt.1 hx).1
  have hfp : ∀ {x : FVarId} {u : RTy}, x ∉ jpParams d → Γ.find x = some u → TEnv.find (tParams Γ (jpParams d)) x = some u :=
    fun hxp h => by rw [tParams_find, if_neg hxp]; exact h
  have hnp : ∀ {x : FVarId} {u : RTy}, Γ.find x = some u → x ∉ jpParams d := fun h hp => by
    rw [hpn _ hp] at h; cases h
  refine ownB_jp (own := O.filter fun x => (RC.fv (ctxK K).jpFV body).contains x && !(jpParams d).contains x)
    (Wj := W.filter fun w => (RC.fv (ctxK K).jpFV body).contains w.1 && !(jpParams d).contains w.1)
    (by rw [e3, RCPass.funWith_value]) (by rw [e3, RCPass.funWith_value]) (by rw [e2]; exact hps) hpo
    (by rw [e3]; exact hnd) (by rw [e3]; exact hpn)
    (by rw [e1]; exact hj) (hOown.nodup_iff.2 (hownnd.filter _))
    (fun z hz => hS.obj z ((hownm z).1 (hownO z (hOown.subset hz))).1)
    (fun w hw => hS.obj _ (hS.ofW (List.mem_map.2 ⟨w, (List.mem_filter.1 hw).1, rfl⟩)).1)
    (by rw [e3]; exact fun y hy hp => hpY y hp hy) ?_ ?_
  · rw [e3, RCPass.funWith_value]
    revert hOown hWown
    generalize (O.filter fun x => (RC.fv (ctxK K).jpFV body).contains x && !(jpParams d).contains x) = OO
    generalize (W.filter fun w => (RC.fv (ctxK K).jpFV body).contains w.1 && !(jpParams d).contains w.1) = WW
    intro hOown hWown
    rw [hbody]
    have hCb : CtxOK Pg F io tk Y Yp C K JT (tParams Γ (jpParams d)) (min 1 (σ - δ)) 0 :=
      { hC with
        io := fun x hx => by
          rw [tParams_find] at hx
          split at hx
          · exact hpio x ‹_›
          · exact hC.io x hx
        bor := fun x hx => ⟨(hC.bor x hx).1, hfp (hnp (hC.bor x hx).2) (hC.bor x hx).2⟩
        jpObj := fun j x hx => ⟨(hC.jpObj j x hx).1, hfp (hnp (hC.jpObj j x hx).2) (hC.jpObj j x hx).2⟩
        cr := fun j => by have := hC.cr j; have := hC.cr1 j; omega
        bud := fun x hx hp => by have := hC.bud x hx hp; omega }
    have hSb : St tk Y (tParams Γ (jpParams d)) Tb ((jpParams d).filter (fun x => !((RC.live C.toCtx d.value).contains x)) ++
        (own ++ (jpParams d).filter fun x => (RC.live C.toCtx d.value).contains x))
        (jpParams d ++ OO) WW := by
      have hp1 : (jpParams d ++ own).Perm ((jpParams d).filter (fun x => !((RC.live C.toCtx d.value).contains x)) ++
          (own ++ (jpParams d).filter fun x => (RC.live C.toCtx d.value).contains x)) := by
        refine ((perm_filter_not (fun x => (RC.live C.toCtx d.value).contains x) (jpParams d)).append_right own).trans ?_
        rw [List.append_assoc]
        exact List.Perm.append_left _ List.perm_append_comm
      refine St.perm ⟨?_, fun x hx => ?_, fun x hx => ?_, fun x hx ht => ?_, hsT.nodup hS.tnd,
        fun p hp => hS.ttk p (hsT.subset p hp), fun p hp => ?_, ?_, ?_⟩ hp1
      · exact List.nodup_append.2 ⟨hnd, hownnd, fun a ha b hb e => ((hownm b).1 hb).2.2 (e ▸ ha)⟩
      · rw [tParams_find]
        split
        · rfl
        · exact hS.obj x ((hownm x).1 ((List.mem_append.1 hx).resolve_left ‹_›)).1
      · rcases List.mem_append.1 hx with hx | hx
        · exact hpY x hx
        · exact hS.dis x ((hownm x).1 hx).1
      · rcases List.mem_append.1 hx with hx | hx
        · rw [hpt x hx] at ht; cases ht
        · exact hownt x hx ht
      · have h := hS.tob p (hsT.subset p hp)
        exact hfp (hnp h) h
      · rw [nt_append, nt_self hpt]
        exact List.Perm.append_left _ hOown
      · refine hWown.trans (.of_eq (tin_congr fun p hp => ⟨List.mem_append_right _, fun h => ?_⟩))
        refine (List.mem_append.1 h).resolve_left fun h => ?_
        have := hS.ttk p (hsT.subset p hp)
        rw [hpt _ h] at this; cases this
    refine ownB_decs _ hSb (by simp) fun O' V' W' Z' σ' hσ hV' hS' =>
      ihb C K _ O' V' W' Z' σ' 0 (hCb.mono (by omega)) hS' (fun x hx hxo => ?_) hV'
    rw [tParams_find] at hxo
    split at hxo
    · exact .inl (List.mem_append_right _ (List.mem_filter.2 ⟨‹_›, List.contains_iff_mem.2 hx⟩))
    · rename_i hxp
      have h5 : x ∈ RC.live C.toCtx (.jp d k) := by
        unfold RC.live
        rw [fv_jp]
        refine fv_usesR hdk _ d.fvarId x hu ?_ (by rw [hxo]; simp)
        rw [if_pos (by simp)]
        exact mem_bodyFV.2 ⟨hx, hxp⟩
      rcases hL x h5 hxo with h6 | h6
      · exact .inl (List.mem_append_left _ ((hownm x).2 ⟨h6, hx, hxp⟩))
      · exact .inr h6
  · rw [e1]
    have hfv : ∀ j, ({ C with jps := (d.fvarId, d.params.toList.map (fun p => C.isObj p.fvarId), own) :: C.jps } :
        RCB.CtxB).jpFV j = if d.fvarId == j then own else C.jpFV j := fun j => Free.Bor.jpFV_cons C.toCtx _ _ _ _
    have hob : ∀ j, ({ C with jps := (d.fvarId, d.params.toList.map (fun p => C.isObj p.fvarId), own) :: C.jps } :
        RCB.CtxB).jpObj j = if d.fvarId == j then d.params.toList.map (fun p => C.isObj p.fvarId) else C.jpObj j :=
      fun j => jpObj_cons C.toCtx _ _ _ _
    have hup : ∀ j, upJ JT d.fvarId Tb j = if d.fvarId == j then Tb else JT j := fun j => by
      unfold upJ; by_cases h : d.fvarId = j
      · subst h; simp
      · rw [if_neg (by simpa using fun e => h e.symm), if_neg (by simpa using h)]
    refine ihk _ _ Δ O V W [] σ δ ⟨hC.isObj, hC.init, hC.projB, hC.par, hC.par0, hC.io, hC.bor, fun j => ?_, fun j => ?_,
      fun j => ?_, fun j x hx => ?_, fun j b hb => ?_, fun j => ?_, fun j => ?_, hC.bud⟩ hS
      (fun x hx hxo => hL x ?_ hxo) hV
    · rw [hfv, ownJ_cons]
      split
      · exact hOown.symm
      · exact hC.jpFV j
    · rw [hfv, hup, tokJ_cons]
      split
      · exact hWown.symm
      · exact hC.jpW j
    · rw [hfv]; split
      · exact hownnd
      · exact hC.jpNd j
    · rw [hup]
      rw [hfv] at hx; split at hx
      · rename_i hdj
        rw [if_pos hdj]
        have h := (hownm x).1 hx
        exact ⟨⟨hownt x hx, hS.dis x h.1⟩, hS.obj x h.1⟩
      · rename_i hdj
        rw [if_neg hdj]; exact hC.jpObj j x hx
    · rw [hob] at hb; split at hb
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hb
        rw [hC.isObj]; exact hpio _ (List.mem_map.2 ⟨p, hp, rfl⟩)
      · exact hC.jpFl j b hb
    · rw [crJ_cons]
      split
      · rw [List.length_replicate]; omega
      · exact hC.cr1 j
    · rw [crJ_cons]
      split
      · rw [List.length_replicate]; omega
      · exact hC.cr j
    · unfold RC.live at hx ⊢
      rw [fv_jp]
      refine fv_mono k _ _ (fun j z hz => ?_) x hx
      rw [hfv] at hz
      by_cases hjd : d.fvarId = j
      · subst hjd
        rw [if_pos (by simp)] at hz ⊢
        obtain ⟨-, h2, h3⟩ := (hownm z).1 hz
        exact mem_bodyFV.2 ⟨h2, h3⟩
      · rw [if_neg (by simpa using hjd)] at hz
        rw [if_neg (by simpa using fun h => hjd h.symm)]
        exact hz

/-! ## The theorem -/

/-- **The ownership check accepts the output of the counting pass** on typed code with token variables. -/
theorem ownB_pass (hF : FOK Pg F sp) (hYt : ∀ x ∈ Y, tk x = false) {c : Code .impure}
    (hd : DSynR Pg io Cs Bs sp tk Y Yp JT Γ T c) : Acc Pg F Cs Bs sp io tk Y Yp JT Γ T c := by
  induction hd with
  | ret Γ T x hx ht hp => exact acc_ret hx ht hp
  | «let» Γ T d k t hsp hv hty hy hio hyt hvt hyY _ ih =>
    cases hp : isProjV d.value with
    | false =>
      refine acc_let hF hsp hv hty hy hio hyt hvt ?_ hp ih
      cases hvv : d.value <;> rw [hvv] at hyY hp <;> first | exact hyY | cases hp
    | true =>
      cases hvv : d.value <;> rw [hvv] at hp <;> first | (cases hp; done) | skip
      rename_i i x _
      rw [hvv] at hv hyY hvt
      cases hv with
      | oproj _ _ hx =>
        exact acc_proj hF hvv hx hty hy hio hyt (hvt x (List.mem_singleton.2 rfl)) hyY ih
  | reset Γ T d k f x n fd hval hsp hs hty hx hxt hy hio hyt _ hyY hn _ ih =>
    exact acc_reset hF hval hsp hs hty hx hxt hy hio hyt hyY hn ih
  | reuse Γ T T' d k f args w ys t fd ps hval hsp hs hps hl ha hty hx hyst hT hy hio hyt hyY hk ih =>
    exact acc_reuse hF hYt hval hsp hs hps hl ha hty hx hyst hT hy hio hyt hyY hk ih
  | casesO Γ T cs hx hxt ht _ ih => exact acc_casesO hx hxt ht ih
  | casesS Γ T cs w hx hxt ht _ ih => exact acc_casesS hx ht ih
  | jp Γ T d k ps hps hpo hnd hpio hpn hpt hpY _ hj hu hsT hdb hdk ihb ihk =>
    exact acc_jp hps hpo hnd hpio hpn hpt hpY hj hu hsT hdb hdk ihb ihk
  | jmp Γ T j args xs ha hx ht hsT => exact acc_jmp hYt ha hx ht hsT

end PureVeir.Proof.RcMain.Gate
