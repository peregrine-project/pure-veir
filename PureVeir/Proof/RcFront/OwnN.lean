module

public import PureVeir.Proof.RcBorrow.ProgB
public import PureVeir.Proof.RCBorrowPassFrag
public import PureVeir.Proof.RcBig.TagCheck
import all PureVeir.Compiler.RC
import all PureVeir.Compiler.RCBorrow
import all Lean.Compiler.LCNF.Basic

/-!
# The arguments of builtins are readable in the output of the pass

With number objects a builtin reads the heap: each object argument must be owned or borrowed at the call. The
ownership check `ownB` of the borrow-check development does not ask this (with numbers below `2^63` only, a builtin reads no
memory). It holds for the output of the pass, which decrements a variable only after its last use.

* `OSynN`: `OSyn` with this condition at each builtin call, and with the check on tags at `cases` on an object.
* `osynN_pass`: the output of `RCB.rcCodeB` on code of the fragment, when it passes `ownB`, is in `OSynN`.
* `osynN_decl`: the same for a declaration, from the computed checks of the program.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Free.Bor

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler
open PureVeir.Proof.RcBig (tagNB altNB altNB_let altNB_jp altNB_cases tagsNB tagsNB_sound)
open PureVeir.Proof.RcMain.Live.Bor (takeL takeL_sound rdB pfT stepO lbC initK JCtx ctxK OSyn ownB ownB_sound
  argsVars_eq flagsB ownDeclB)

variable {Cs Bs : List Name} {ar : Name → Nat} {Pg : IProg} {F : Name → List Bool} {Y : List FVarId}

/-- Some syntactic lemmas of `RcBorrow/OwnDeriv.lean` have this parameter, which they do not use. -/
local instance : PureVeir.Proof.RcMain.Live.LiveB := ⟨False, 0⟩

/-- **`OSyn` for a heap with number objects**: the object arguments of a builtin are readable, and no alternative of
    a `cases` on an object has the tag of a number object. -/
inductive OSynN (Pg : IProg) (F : Name → List Bool) (Cs Bs : List Name) (Y : List FVarId) :
    JCtx → TEnv → List FVarId → List FVarId → Nat → Nat → Code .impure → Prop
  | ret (K : JCtx) (Γ : TEnv) (V : List FVarId) (σ δ : Nat) (x : FVarId) : Γ.find x = some .obj →
      OSynN Pg F Cs Bs Y K Γ [x] V σ δ (.return x)
  | inc (K : JCtx) (Γ : TEnv) (O V : List FVarId) (σ δ : Nat) (x : FVarId) (N : Nat) (cc pp : Bool)
      (k : Code .impure) (h : Purity.impure = .impure) : Γ.find x = some .obj → rdB Y O V x = true →
      (!cc && pp) = false → N + δ ≤ σ + lbC k →
      OSynN Pg F Cs Bs Y K Γ (List.replicate N x ++ O) V σ (δ + N) k →
      OSynN Pg F Cs Bs Y K Γ O V σ δ (.inc x N cc pp k h)
  | dec (K : JCtx) (Γ : TEnv) (O O' V : List FVarId) (σ δ : Nat) (x : FVarId) (N : Nat) (cc pp : Bool)
      (o : Option Nat) (k : Code .impure) (h : Purity.impure = .impure) : Γ.find x = some .obj →
      O.Perm (List.replicate N x ++ O') → OSynN Pg F Cs Bs Y K Γ O' [] (σ + N) δ k →
      OSynN Pg F Cs Bs Y K Γ O V σ δ (.dec x N cc pp o k h)
  | «let» (K : JCtx) (Γ : TEnv) (O V O' V' : List FVarId) (σ δ a : Nat) (d : LetDecl .impure)
      (k : Code .impure) (t : RTy) : LetOK Pg (pfT Pg) Cs Bs Γ d.value t → rtyOf d.type = .ok t →
      Γ.find d.fvarId = none → d.fvarId ∉ O → d.fvarId ∉ V →
      (∀ f args, d.value = .fap f args → Pg.decl? f = none → ∀ x ∈ RC.argsVars args,
        Γ.find x = some .obj → rdB Y O V x = true) →
      stepO Pg F Y O V d.fvarId d.value t = some (O', V', a) → δ ≤ σ + a →
      OSynN Pg F Cs Bs Y K ((d.fvarId, t) :: Γ) O' V' (σ + a) δ k →
      OSynN Pg F Cs Bs Y K Γ O V σ δ (.let d (initK d.value d.fvarId k))
  | casesO (K : JCtx) (Γ : TEnv) (O V : List FVarId) (σ δ : Nat) (cs : Cases .impure) :
      Γ.find cs.discr = some .obj → rdB Y O V cs.discr = true →
      (∀ (j k : Nat), (cs.alts[j]?.bind ctorTag?) = some k → k < 2 ^ 64) →
      cs.alts.toList.all tagNB = true →
      (∀ a ∈ cs.alts.toList, OSynN Pg F Cs Bs Y K Γ O V σ δ a.getCode) →
      OSynN Pg F Cs Bs Y K Γ O V σ δ (.cases cs)
  | casesS (K : JCtx) (Γ : TEnv) (O V : List FVarId) (σ δ : Nat) (cs : Cases .impure) (w : Nat) :
      Γ.find cs.discr = some (.u w) →
      (∀ (j k : Nat), (cs.alts[j]?.bind ctorTag?) = some k → k < 2 ^ w) →
      (∀ a ∈ cs.alts.toList, OSynN Pg F Cs Bs Y K Γ O V σ δ a.getCode) →
      OSynN Pg F Cs Bs Y K Γ O V σ δ (.cases cs)
  | jp (K : JCtx) (Γ : TEnv) (O V own : List FVarId) (σ δ : Nat) (d : FunDecl .impure)
      (k : Code .impure) (ps : List RTy) :
      d.params.toList.mapM (fun p => rtyOf p.type) = .ok ps → (∀ t ∈ ps, t = .obj) →
      (jpParams d).Nodup → (∀ p ∈ jpParams d, Γ.find p = none) → Γ.find d.fvarId = none →
      own.Nodup → (∀ z ∈ own, Γ.find z = some .obj) → (∀ y ∈ Y, y ∉ jpParams d) →
      OSynN Pg F Cs Bs Y K (tParams Γ (jpParams d)) (jpParams d ++ own) [] 0 0 d.value →
      OSynN Pg F Cs Bs Y ((d.fvarId, [], own) :: K) Γ O V σ δ k →
      OSynN Pg F Cs Bs Y K Γ O V σ δ (.jp d k)
  | jmp (K : JCtx) (Γ : TEnv) (O V : List FVarId) (σ δ : Nat) (j : FVarId)
      (args : Array (Arg .impure)) (xs : List FVarId) : args.toList = xs.map Arg.fvar →
      (∀ x ∈ xs, Γ.find x = some .obj) → O.Perm (xs ++ (ctxK K).jpFV j) → δ ≤ σ + args.size →
      OSynN Pg F Cs Bs Y K Γ O V σ δ (.jmp j args)

/-! ## The inserted instructions -/

theorem osynN_incs {K : JCtx} {Γ : TEnv} {V : List FVarId} {σ : Nat} {k : Code .impure} :
    ∀ (l : List (FVarId × Nat)) (O : List FVarId) (δ : Nat),
      ownB Pg F Cs Bs Y K Γ O V σ δ (RC.incs l k) = true →
      (∀ O₁ δ₁, (∀ x, List.count x O₁ = List.count x O + List.count x (incsList l)) →
        ownB Pg F Cs Bs Y K Γ O₁ V σ δ₁ k = true → OSynN Pg F Cs Bs Y K Γ O₁ V σ δ₁ k) →
      OSynN Pg F Cs Bs Y K Γ O V σ δ (RC.incs l k)
  | [], O, δ, h, hk => hk O δ (fun x => by simp [incsList]) h
  | (x, n) :: l, O, δ, h, hk => by
    simp only [RC.incs] at h ⊢
    split at h
    · rename_i hn
      rw [if_pos hn]
      have hn0 : n = 0 := by simpa using hn
      refine osynN_incs l O δ h fun O₁ δ₁ hc h1 => hk O₁ δ₁ (fun z => ?_) h1
      rw [hc z]; simp [incsList, hn0]
    · rename_i hn
      rw [if_neg hn]
      unfold RC.mkInc at h ⊢
      rw [ownB] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
      obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
      refine .inc K Γ O V σ δ x n true false _ rfl h1 h2 h3 h4 (osynN_incs l _ _ h5 fun O₁ δ₁ hc h6 =>
        hk O₁ δ₁ (fun z => ?_) h6)
      rw [hc z]
      simp only [incsList, List.flatMap_cons, List.count_append]
      omega

theorem osynN_decs {K : JCtx} {Γ : TEnv} {δ : Nat} {k : Code .impure} :
    ∀ (l : List FVarId) (O V : List FVarId) (σ : Nat),
      ownB Pg F Cs Bs Y K Γ O V σ δ (RC.decs l k) = true →
      (∀ O₁ V₁ σ₁, (∀ x, x ∉ l → List.count x O₁ = List.count x O) →
        ownB Pg F Cs Bs Y K Γ O₁ V₁ σ₁ δ k = true → OSynN Pg F Cs Bs Y K Γ O₁ V₁ σ₁ δ k) →
      OSynN Pg F Cs Bs Y K Γ O V σ δ (RC.decs l k)
  | [], O, V, σ, h, hk => hk O V σ (fun _ _ => rfl) h
  | x :: l, O, V, σ, h, hk => by
    simp only [RC.decs, RC.mkDec] at h ⊢
    rw [ownB] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := h
    split at h2
    · rename_i O' hO
      have hp := takeL_sound hO
      refine .dec K Γ O O' V σ δ x 1 true false none _ rfl h1 hp (osynN_decs l O' [] (σ + 1) h2
        fun O₁ V₁ σ₁ hc h3 => hk O₁ V₁ σ₁ (fun z hz => ?_) h3)
      simp only [List.mem_cons, not_or] at hz
      rw [hc z hz.2, hp.count_eq z]
      simp [List.replicate, Ne.symm hz.1]
    · cases h2

/-- The parts of the check at a `let`. -/
theorem ownB_let {K : JCtx} {Γ : TEnv} {O V : List FVarId} {σ δ : Nat} {d : LetDecl .impure} {k : Code .impure}
    (h : ownB Pg F Cs Bs Y K Γ O V σ δ (.let d k) = true) :
    ∃ t O' V' a k', LetOK Pg (pfT Pg) Cs Bs Γ d.value t ∧ rtyOf d.type = .ok t ∧ Γ.find d.fvarId = none ∧
      d.fvarId ∉ O ∧ d.fvarId ∉ V ∧ stepO Pg F Y O V d.fvarId d.value t = some (O', V', a) ∧ δ ≤ σ + a ∧
      k = initK d.value d.fvarId k' ∧ ownB Pg F Cs Bs Y K ((d.fvarId, t) :: Γ) O' V' (σ + a) δ k' = true := by
  rw [ownB] at h
  split at h
  · rename_i t t' ht ht'
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    subst h1
    split at h5
    · rename_i O' V' a hs
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h5
      obtain ⟨h5, h6⟩ := h5
      split at h6
      · rename_i w hw
        split at h6
        · rename_i x N cc pp k' hh
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_iff_eq] at h6
          obtain ⟨⟨⟨⟨h6, h7⟩, h8⟩, h9⟩, h10⟩ := h6
          subst h6 h7 h8 h9
          exact ⟨t, O', V', a, k', letT_sound ht, ht', h2, by simpa using h3, by simpa using h4, hs, h5,
            by simp only [initK, hw, RC.mkInit], h10⟩
        · cases h6
      · rename_i hw
        exact ⟨t, O', V', a, k, letT_sound ht, ht', h2, by simpa using h3, by simpa using h4, hs, h5,
          by simp only [initK, hw], h6⟩
    · cases h5
  · cases h

theorem initK_inj {v : LetValue .impure} {y : FVarId} {a b : Code .impure} (h : initK v y a = initK v y b) :
    a = b := by
  unfold initK at h
  split at h
  · simp only [RC.mkInit, Code.inc.injEq] at h
    exact h.2.2.2.2
  · exact h

/-- `initAfter` of the pass is `initK`, when the pass knows the type of the bound variable. -/
theorem initAfter_eq {C : RC.Ctx} {Γ : TEnv} {y : FVarId} {v : LetValue .impure} {t : RTy}
    (hi : C.init = true) (hio : C.isObj y = (t == .obj)) (hv : LetOK Pg (pfT Pg) Cs Bs Γ v t) (k : Code .impure) :
    RC.initAfter C y v k = initK v y k := by
  unfold RC.initAfter initK
  rw [hi, hio]
  cases hv with
  | slit l n w => simp [RC.initHdr]
  | prim f args xs ps rt => simp [RC.initHdr]
  | _ => exact if_pos rfl

/-! ## The references that a `let` takes -/

/-- `stepO` takes the references that the pass counts as consumed. -/
theorem stepO_count {C : RC.Ctx} {Γ : TEnv} {O V O' V' : List FVarId} {y : FVarId} {v : LetValue .impure} {t : RTy}
    {a : Nat} (hΓ : ∀ x, Γ.find x = some .obj → C.isObj x = true)
    (hp : ∀ f fd, Pg.decl? f = some fd → C.params f = some (F f)) (hp0 : ∀ f, Pg.decl? f = none → C.params f = none)
    (hv : LetOK Pg (pfT Pg) Cs Bs Γ v t) (hst : stepO Pg F Y O V y v t = some (O', V', a)) {x : FVarId}
    (hx : x ≠ y) : List.count x O = List.count x (RC.consumed C v) + List.count x O' := by
  have hcons : ∀ (l : List FVarId), List.count x (y :: l) = List.count x l := fun l => by
    rw [List.count_cons]; simp [Ne.symm hx]
  cases hv with
  | oproj i z hz =>
    simp only [stepO] at hst
    split at hst
    · cases hst; simp [RC.consumed]
    · cases hst
  | ctor ci args xs ha hxs hsz hlt h256 hpos =>
    have hne : (ci.size == 0) = false := by simp; omega
    simp only [stepO, hne, argsVars_eq ha] at hst
    split at hst
    · cases hst
    · simp only [Bool.false_eq_true, ite_false, Option.map_eq_some_iff] at hst
      obtain ⟨O₁, hO₁, hst⟩ := hst
      cases hst
      rw [(takeL_sound hO₁).count_eq x, List.count_append, hcons]
      simp only [RC.consumed]
      rw [ownedArgs_fvars (fun _ h => by cases h) ha fun z hz => hΓ z (hxs z hz)]
  | ctor0 ci args ha hsz =>
    have hne : (ci.size == 0) = true := by simp [hsz]
    simp only [stepO, hne, ite_true] at hst
    split at hst
    · cases hst
    · cases hst
      rw [hcons]
      simp [RC.consumed, RC.ownedArgs, ha]
  | erased =>
    simp only [stepO] at hst
    split at hst
    · cases hst
    · cases hst; rw [hcons]; simp [RC.consumed]
  | lit m hm =>
    simp only [stepO] at hst
    split at hst
    · cases hst
    · simp only [ite_true] at hst
      cases hst; rw [hcons]; simp [RC.consumed]
  | slit l m wd hl =>
    simp only [stepO] at hst
    split at hst
    · cases hst
    · simp only [reduceCtorEq, ite_false] at hst
      cases hst; simp [RC.consumed]
  | call f args xs fd ps fl ha hxs hs hps hlen =>
    have hsz' := args_size_eq ha
    simp only [stepO, hs.1, argsVars_eq ha] at hst
    split at hst
    · cases hst
    · split at hst
      · rename_i O₁ hO₁
        split at hst
        · rename_i hc
          cases hst
          simp only [Bool.and_eq_true, beq_iff_eq] at hc
          rw [(takeL_sound hO₁).count_eq x, List.count_append, hcons]
          simp only [RC.consumed, hp f fd hs.1]
          rw [ownedArgs_selT (by omega) ha fun z hz => hΓ z (hxs z hz)]
        · cases hst
      · cases hst
  | prim f args xs ps rt ha hpos hxs hf hs =>
    simp only [stepO, hs.1] at hst
    split at hst
    · cases hst
    · have e : RC.consumed C (.fap f args) = [] := by simp only [RC.consumed, hp0 f hs.1]
      rw [e]
      split at hst
      · cases hst; rw [hcons]; simp
      · cases hst; simp
  | pap g args xs fd ps ha hxs =>
    simp only [stepO, argsVars_eq ha] at hst
    split at hst
    · cases hst
    · simp only [Option.map_eq_some_iff] at hst
      obtain ⟨O₁, hO₁, hst⟩ := hst
      cases hst
      rw [(takeL_sound hO₁).count_eq x, List.count_append, hcons]
      simp only [RC.consumed]
      rw [ownedArgs_fvars (fun _ h => by cases h) ha fun z hz => hΓ z (hxs z hz)]
  | app h z hh hz =>
    have ha : (#[.fvar z] : Array (Arg .impure)).toList = [z].map Arg.fvar := rfl
    simp only [stepO, argsVars_eq ha] at hst
    split at hst
    · cases hst
    · simp only [Option.map_eq_some_iff] at hst
      obtain ⟨O₁, hO₁, hst⟩ := hst
      cases hst
      rw [(takeL_sound hO₁).count_eq x, List.count_append, hcons]
      simp only [RC.consumed, hΓ h hh, ite_true]
      rw [ownedArgs_fvars (fun _ h => by cases h) ha fun u hu => by
        simp only [List.mem_singleton] at hu; subst hu; exact hΓ _ hz]
      rfl

/-- An object result that is no projection is owned. -/
theorem stepO_res {Γ : TEnv} {O V O' V' : List FVarId} {y : FVarId} {v : LetValue .impure} {t : RTy} {a : Nat}
    (hv : LetOK Pg (pfT Pg) Cs Bs Γ v t) (hst : stepO Pg F Y O V y v t = some (O', V', a)) (ht : t = .obj)
    (hnp : ∀ i x, v ≠ .oproj i x) : y ∈ O' := by
  subst ht
  cases hv with
  | oproj i z hz => exact absurd rfl (hnp i z)
  | ctor ci args xs ha hxs hsz hlt h256 hpos =>
    have hne : (ci.size == 0) = false := by simp; omega
    simp only [stepO, hne] at hst
    split at hst
    · cases hst
    · simp only [Bool.false_eq_true, ite_false, Option.map_eq_some_iff] at hst
      obtain ⟨O₁, -, hst⟩ := hst
      cases hst; exact List.mem_cons_self
  | ctor0 ci args ha hsz =>
    have hne : (ci.size == 0) = true := by simp [hsz]
    simp only [stepO, hne, ite_true] at hst
    split at hst
    · cases hst
    · cases hst; exact List.mem_cons_self
  | erased =>
    simp only [stepO] at hst
    split at hst
    · cases hst
    · cases hst; exact List.mem_cons_self
  | lit m hm =>
    simp only [stepO, ite_true] at hst
    split at hst
    · cases hst
    · cases hst; exact List.mem_cons_self
  | call f args xs fd ps fl ha hxs hs hps hlen =>
    simp only [stepO, hs.1] at hst
    split at hst
    · cases hst
    · split at hst
      · split at hst
        · cases hst; exact List.mem_cons_self
        · cases hst
      · cases hst
  | prim f args xs ps rt ha hpos hxs hf hs =>
    simp only [stepO, hs.1, ite_true] at hst
    split at hst
    · cases hst
    · cases hst; exact List.mem_cons_self
  | pap g args xs fd ps ha hxs =>
    simp only [stepO, Option.map_eq_some_iff] at hst
    split at hst
    · cases hst
    · simp only [Option.map_eq_some_iff] at hst
      obtain ⟨O₁, -, hst⟩ := hst
      cases hst; exact List.mem_cons_self
  | app h z hh hz =>
    simp only [stepO] at hst
    split at hst
    · cases hst
    · simp only [Option.map_eq_some_iff] at hst
      obtain ⟨O₁, -, hst⟩ := hst
      cases hst; exact List.mem_cons_self

/-! ## Free variables of the output -/

theorem fv_incs {J : FVarId → List FVarId} {k : Code .impure} {z : FVarId} (h : z ∈ RC.fv J k) :
    ∀ l, z ∈ RC.fv J (RC.incs l k)
  | [] => h
  | (x, n) :: l => by
    simp only [RC.incs]
    split
    · exact fv_incs h l
    · unfold RC.mkInc; rw [RC.fv]; exact List.mem_cons_of_mem _ (fv_incs h l)

/-- Erasing `inc` and `dec` adds no free variable. -/
theorem fv_erase : ∀ (c : Code .impure) (J : FVarId → List FVarId) (z : FVarId), z ∈ RC.fv J (RC.eraseRC c) →
    z ∈ RC.fv J c
  | .let d k, J, z, h => by
    rw [RC.eraseRC, RC.fv] at h
    rw [RC.fv]
    rcases List.mem_append.1 h with h | h
    · exact List.mem_append_left _ h
    · obtain ⟨h1, h2⟩ := List.mem_filter.1 h
      exact List.mem_append_right _ (List.mem_filter.2 ⟨fv_erase k J z h1, h2⟩)
  | .jp d k, J, z, h => by
    rw [RC.eraseRC, RC.fv] at h
    rw [RC.fv]
    refine fv_mono k _ _ (fun j y hy => ?_) z (fv_erase k _ z h)
    have e1 : (RC.funWith d (RC.eraseRC d.value)).fvarId = d.fvarId := by cases d; rfl
    have e2 : (RC.funWith d (RC.eraseRC d.value)).params = d.params := by cases d; rfl
    rw [e1, e2, RCPass.funWith_value] at hy
    split at hy
    · rename_i hj
      rw [if_pos hj]
      obtain ⟨h1, h2⟩ := List.mem_filter.1 hy
      exact List.mem_filter.2 ⟨fv_erase d.value J y h1, h2⟩
    · rename_i hj
      rw [if_neg hj]; exact hy
  | .cases cs, J, z, h => by
    rw [RC.eraseRC, RC.fv] at h
    rw [RC.fv]
    have ed : ∀ x, (cs.updateAlts x).discr = cs.discr := fun x => by cases cs; rfl
    rcases List.mem_cons.1 h with h | h
    · rw [ed] at h; exact h ▸ List.mem_cons_self
    · obtain ⟨⟨a', ha'⟩, -, hz⟩ := List.mem_flatMap.1 h
      rw [RCPass.updateAlts_alts] at ha'
      obtain ⟨⟨a, ha⟩, -, rfl⟩ := Array.mem_map.1 ha'
      change z ∈ RC.fv J (RC.altWith a (RC.eraseRC a.getCode)).getCode at hz
      rw [RCPass.altWith_getCode] at hz
      exact List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨⟨a, ha⟩, Array.mem_toList_iff.2 (Array.mem_attach _ _), fv_erase a.getCode J z hz⟩)
  | .uset x i y k hh, J, z, h => by
    rw [RC.eraseRC, RC.fv] at h
    rw [RC.fv]
    simp only [List.mem_cons] at h ⊢
    rcases h with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (fv_erase k J z h))
  | .sset x i off y ty k hh, J, z, h => by
    rw [RC.eraseRC, RC.fv] at h
    rw [RC.fv]
    simp only [List.mem_cons] at h ⊢
    rcases h with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (fv_erase k J z h))
  | .inc x n cc pp k hh, J, z, h => by
    rw [RC.eraseRC] at h
    rw [RC.fv]; exact List.mem_cons_of_mem _ (fv_erase k J z h)
  | .dec x n cc pp o k hh, J, z, h => by
    rw [RC.eraseRC] at h
    rw [RC.fv]; exact List.mem_cons_of_mem _ (fv_erase k J z h)
  | .jmp j args, J, z, h => by rwa [RC.eraseRC] at h <;> simp
  | .return x, J, z, h => by rwa [RC.eraseRC] at h <;> simp
  | .unreach ty, J, z, h => by rwa [RC.eraseRC] at h <;> simp
  | .oset x i y k hh, J, z, h => by rwa [RC.eraseRC] at h <;> simp
  | .setTag x i k hh, J, z, h => by rwa [RC.eraseRC] at h <;> simp
  | .del x k hh, J, z, h => by rwa [RC.eraseRC] at h <;> simp
  | .fun d k hh, _, _, _ => by cases hh
termination_by c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (cases d; simp [FunDecl.value]; omega)
    | (have := Array.sizeOf_lt_of_mem ha; have := Alt.sizeOf_getCode_lt a
       have := Cases.sizeOf_alts_lt cs; omega)

end PureVeir.Proof.RcMain.Free.Bor
