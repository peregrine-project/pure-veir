module

public import PureVeir.Proof.RcMain.ProgKnotP
public import PureVeir.Proof.RcBorrow.KnotB
import all PureVeir.Compiler.RC
import all Lean.Compiler.LCNF.Basic

/-!
# A computed ownership check on counted code

The leak-freedom development derives the fragment from the source code through the pass (`RcLive/Pass.lean`). Here the
**output** of the pass is checked: `ownB` runs through code with `inc` and `dec` with the multiset
`O` of owned references, the list `V` of readable projections and a fixed list `Y` of borrowed
variables. It knows nothing about the pass, so it covers every signature and both values of `projB`.

* `OSyn`: the check as an inductive predicate; `ownB`: its computation; `ownB_sound`.
* `frag_of_own`: checked code that evaluates has a derivation of `RCFragJ`. The budget is
  `costCode` of the counted code, in which `inc` costs nothing: the increments before an
  instruction are paid by the cost of that instruction (`lbC`), with `σ` the units saved and `δ`
  the units used in advance.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Live.Bor

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler

variable {Cs Bs : List Name} {ar : Name → Nat} {Pg : IProg} {F : Name → List Bool} {Y : List FVarId}

/-! ## The owned references as a multiset -/

/-- `O` without the references `xs`, if it has them. -/
def takeL : List FVarId → List FVarId → Option (List FVarId)
  | [], O => some O
  | x :: xs, O => if O.contains x then takeL xs (O.erase x) else none

theorem takeL_sound : ∀ {xs O O₁ : List FVarId}, takeL xs O = some O₁ → O.Perm (xs ++ O₁)
  | [], O, O₁, h => by simp only [takeL, Option.some.injEq] at h; subst h; exact .refl _
  | x :: xs, O, O₁, h => by
    simp only [takeL] at h
    split at h
    · rename_i hx
      have hx' : x ∈ O := by simpa using hx
      exact (List.perm_cons_erase hx').trans ((takeL_sound h).cons x)
    · cases h

/-- `x` can be read: owned, a projection still valid, or borrowed from the caller. -/
def rdB (Y O V : List FVarId) (x : FVarId) : Bool := O.contains x || V.contains x || Y.contains x

/-- Every declaration is known, with no condition on its flags (for `letT`). -/
def pfT (Pg : IProg) (f : Name) : Option (List Bool) := (Pg.decl? f).map fun _ => []

/-- The owned references and the readable projections after `let y := v`, and the units of the cost
    of `v` that its rule does not use. -/
def stepO (Pg : IProg) (F : Name → List Bool) (Y O V : List FVarId) (y : FVarId) :
    LetValue .impure → RTy → Option (List FVarId × List FVarId × Nat)
  | .oproj _ x _, _ => if rdB Y O V x && (!Y.contains y || Y.contains x) then some (O, y :: V, 1) else none
  | .ctor ci args _, _ =>
    if Y.contains y then none
    else if ci.size == 0 then some (y :: O, V, 0)
    else (takeL (RC.argsVars args) O).map fun O₁ => (y :: O₁, V, args.size)
  | .pap _ args _, _ =>
    if Y.contains y then none
    else (takeL (RC.argsVars args) O).map fun O₁ => (y :: O₁, V, args.size)
  | .fvar h args, _ =>
    if Y.contains y then none
    else (takeL (h :: RC.argsVars args) O).map fun O₁ => (y :: O₁, [], 2)
  | .fap f args _, t =>
    if Y.contains y then none
    else match Pg.decl? f with
    | some _ =>
      match takeL (selT (F f) (RC.argsVars args)) O with
      | some O₁ =>
        if (F f).length == args.size && (selF (F f) (RC.argsVars args)).all (rdB Y O₁ [])
        then some (y :: O₁, [], args.size) else none
      | none => none
    | none => if t = .obj then some (y :: O, V, args.size - 1) else some (O, V, 0)
  | .erased, _ => if Y.contains y then none else some (y :: O, V, 0)
  | .lit _, t => if Y.contains y then none else if t = .obj then some (y :: O, V, 0) else some (O, V, 0)
  | _, _ => none

/-- A lower bound of the cost of code, up to the next instruction with a cost. -/
def lbC : Code .impure → Nat
  | .inc _ _ _ _ k _ => lbC k
  | .dec _ _ _ _ _ k _ => lbC k
  | .let d _ => match d.value with
    | .ctor _ args _ | .pap _ args _ | .fap _ args _ => args.size
    | .fvar _ args => if args.size = 1 then 2 else 0
    | _ => 0
  | .jmp _ args => args.size
  | _ => 0

/-- `k` after the initialisation of the header of the object that `v` allocates. -/
def initK (v : LetValue .impure) (y : FVarId) (k : Code .impure) : Code .impure :=
  match RC.initHdr v with
  | some w => RC.mkInit y w k
  | none => k

/-- The join points in scope with their owned free variables, as a context of the pass. -/
abbrev JCtx := List (FVarId × List Bool × List FVarId)

/-- The context of the pass with the join points `K` (only `jpFV` is used). -/
def ctxK (K : JCtx) : RC.Ctx := { isObj := fun _ => true, params := fun _ => none, jps := K }

/-! ## The check as a predicate -/

/-- **Counted code whose references balance**: with one reference for each element of `O`, the
    readable projections `V` and the borrowed variables `Y`, every path gives back or consumes each
    reference exactly once. `σ`, `δ`: units of the budget saved and used in advance. -/
inductive OSyn (Pg : IProg) (F : Name → List Bool) (Cs Bs : List Name) (Y : List FVarId) :
    JCtx → TEnv → List FVarId → List FVarId → Nat → Nat → Code .impure → Prop
  | ret (K : JCtx) (Γ : TEnv) (V : List FVarId) (σ δ : Nat) (x : FVarId) : Γ.find x = some .obj →
      OSyn Pg F Cs Bs Y K Γ [x] V σ δ (.return x)
  | inc (K : JCtx) (Γ : TEnv) (O V : List FVarId) (σ δ : Nat) (x : FVarId) (N : Nat) (cc pp : Bool)
      (k : Code .impure) (h : Purity.impure = .impure) : Γ.find x = some .obj → rdB Y O V x = true →
      (!cc && pp) = false → N + δ ≤ σ + lbC k →
      OSyn Pg F Cs Bs Y K Γ (List.replicate N x ++ O) V σ (δ + N) k →
      OSyn Pg F Cs Bs Y K Γ O V σ δ (.inc x N cc pp k h)
  | dec (K : JCtx) (Γ : TEnv) (O O' V : List FVarId) (σ δ : Nat) (x : FVarId) (N : Nat) (cc pp : Bool)
      (o : Option Nat) (k : Code .impure) (h : Purity.impure = .impure) : Γ.find x = some .obj →
      O.Perm (List.replicate N x ++ O') → OSyn Pg F Cs Bs Y K Γ O' [] (σ + N) δ k →
      OSyn Pg F Cs Bs Y K Γ O V σ δ (.dec x N cc pp o k h)
  | «let» (K : JCtx) (Γ : TEnv) (O V O' V' : List FVarId) (σ δ a : Nat) (d : LetDecl .impure)
      (k : Code .impure) (t : RTy) : LetOK Pg (pfT Pg) Cs Bs Γ d.value t → rtyOf d.type = .ok t →
      Γ.find d.fvarId = none → d.fvarId ∉ O → d.fvarId ∉ V →
      stepO Pg F Y O V d.fvarId d.value t = some (O', V', a) → δ ≤ σ + a →
      OSyn Pg F Cs Bs Y K ((d.fvarId, t) :: Γ) O' V' (σ + a) δ k →
      OSyn Pg F Cs Bs Y K Γ O V σ δ (.let d (initK d.value d.fvarId k))
  | casesO (K : JCtx) (Γ : TEnv) (O V : List FVarId) (σ δ : Nat) (cs : Cases .impure) :
      Γ.find cs.discr = some .obj → rdB Y O V cs.discr = true →
      (∀ (j k : Nat), (cs.alts[j]?.bind ctorTag?) = some k → k < 2 ^ 64) →
      (∀ a ∈ cs.alts.toList, OSyn Pg F Cs Bs Y K Γ O V σ δ a.getCode) →
      OSyn Pg F Cs Bs Y K Γ O V σ δ (.cases cs)
  | casesS (K : JCtx) (Γ : TEnv) (O V : List FVarId) (σ δ : Nat) (cs : Cases .impure) (w : Nat) :
      Γ.find cs.discr = some (.u w) →
      (∀ (j k : Nat), (cs.alts[j]?.bind ctorTag?) = some k → k < 2 ^ w) →
      (∀ a ∈ cs.alts.toList, OSyn Pg F Cs Bs Y K Γ O V σ δ a.getCode) →
      OSyn Pg F Cs Bs Y K Γ O V σ δ (.cases cs)
  | jp (K : JCtx) (Γ : TEnv) (O V own : List FVarId) (σ δ : Nat) (d : FunDecl .impure)
      (k : Code .impure) (ps : List RTy) :
      d.params.toList.mapM (fun p => rtyOf p.type) = .ok ps → (∀ t ∈ ps, t = .obj) →
      (jpParams d).Nodup → (∀ p ∈ jpParams d, Γ.find p = none) → Γ.find d.fvarId = none →
      own.Nodup → (∀ z ∈ own, Γ.find z = some .obj) → (∀ y ∈ Y, y ∉ jpParams d) →
      OSyn Pg F Cs Bs Y K (tParams Γ (jpParams d)) (jpParams d ++ own) [] 0 0 d.value →
      OSyn Pg F Cs Bs Y ((d.fvarId, [], own) :: K) Γ O V σ δ k →
      OSyn Pg F Cs Bs Y K Γ O V σ δ (.jp d k)
  | jmp (K : JCtx) (Γ : TEnv) (O V : List FVarId) (σ δ : Nat) (j : FVarId)
      (args : Array (Arg .impure)) (xs : List FVarId) : args.toList = xs.map Arg.fvar →
      (∀ x ∈ xs, Γ.find x = some .obj) → O.Perm (xs ++ (ctxK K).jpFV j) → δ ≤ σ + args.size →
      OSyn Pg F Cs Bs Y K Γ O V σ δ (.jmp j args)

/-! ## The check as a computation -/

/-- **The ownership check** (`OSyn` computed). The owned free variables of a join point are the
    elements of `O` that its body reads. -/
def ownB (Pg : IProg) (F : Name → List Bool) (Cs Bs : List Name) (Y : List FVarId) :
    JCtx → TEnv → List FVarId → List FVarId → Nat → Nat → Code .impure → Bool
  | _, Γ, O, _, _, _, .return x => decide (Γ.find x = some .obj) && O == [x]
  | K, Γ, O, V, σ, δ, .inc x N cc pp k _ =>
    decide (Γ.find x = some .obj) && rdB Y O V x && !(!cc && pp) && decide (N + δ ≤ σ + lbC k) &&
      ownB Pg F Cs Bs Y K Γ (List.replicate N x ++ O) V σ (δ + N) k
  | K, Γ, O, _, σ, δ, .dec x N _ _ _ k _ =>
    decide (Γ.find x = some .obj) && match takeL (List.replicate N x) O with
      | some O' => ownB Pg F Cs Bs Y K Γ O' [] (σ + N) δ k
      | none => false
  | K, Γ, O, V, σ, δ, .let d k =>
    match letT Pg (pfT Pg) Cs Bs Γ d.value, rtyOf d.type with
    | some t, .ok t' =>
      decide (t = t') && decide (Γ.find d.fvarId = none) && !O.contains d.fvarId &&
      !V.contains d.fvarId && match stepO Pg F Y O V d.fvarId d.value t with
        | some (O', V', a) => decide (δ ≤ σ + a) && match RC.initHdr d.value with
          | some w => match hk : k with
            | .inc x N cc pp k' _ => x == d.fvarId && decide (N = w) && !cc && pp &&
                ownB Pg F Cs Bs Y K ((d.fvarId, t) :: Γ) O' V' (σ + a) δ k'
            | _ => false
          | none => ownB Pg F Cs Bs Y K ((d.fvarId, t) :: Γ) O' V' (σ + a) δ k
        | none => false
    | _, _ => false
  | K, Γ, O, V, σ, δ, .cases cs =>
    (match Γ.find cs.discr with
      | some .obj => rdB Y O V cs.discr && tagsB (2 ^ 64) cs.alts.toList
      | some (.u w) => tagsB (2 ^ w) cs.alts.toList
      | none => false) &&
    cs.alts.attach.toList.all fun ⟨a, _⟩ => ownB Pg F Cs Bs Y K Γ O V σ δ a.getCode
  | K, Γ, O, V, σ, δ, .jp d k =>
    let own := O.filter fun x => (RC.fv (ctxK K).jpFV d.value).contains x && !(jpParams d).contains x
    (match d.params.toList.mapM (fun p => rtyOf p.type) with
      | .ok ps => ps.all (fun t => decide (t = .obj))
      | .error _ => false) &&
    nodupB (jpParams d) && (jpParams d).all (fun p => decide (Γ.find p = none)) &&
    decide (Γ.find d.fvarId = none) && nodupB own && own.all (fun z => decide (Γ.find z = some .obj)) &&
    Y.all (fun y => !(jpParams d).contains y) &&
    ownB Pg F Cs Bs Y K (tParams Γ (jpParams d)) (jpParams d ++ own) [] 0 0 d.value &&
    ownB Pg F Cs Bs Y ((d.fvarId, [], own) :: K) Γ O V σ δ k
  | K, Γ, O, _, σ, δ, .jmp j args =>
    match argsF args.toList with
    | some xs => xs.all (fun x => decide (Γ.find x = some .obj)) &&
        takeL (xs ++ (ctxK K).jpFV j) O == some [] && decide (δ ≤ σ + args.size)
    | none => false
  | _, _, _, _, _, _, _ => false
termination_by _ _ _ _ _ _ c => sizeOf c
decreasing_by
  · simp_wf <;> omega
  · simp_wf <;> omega
  · subst hk; simp_wf <;> omega
  · simp_wf <;> omega
  · rename_i hm
    have := Array.sizeOf_lt_of_mem hm; have := Alt.sizeOf_getCode_lt a
    have := Cases.sizeOf_alts_lt cs; simp_wf; omega
  · simp_wf; cases d; simp [FunDecl.value]; omega
  · simp_wf <;> omega

theorem ownB_sound : ∀ (K : JCtx) (Γ : TEnv) (O V : List FVarId) (σ δ : Nat) (c : Code .impure),
    ownB Pg F Cs Bs Y K Γ O V σ δ c = true → OSyn Pg F Cs Bs Y K Γ O V σ δ c
  | K, Γ, O, V, σ, δ, .return x, h => by
    rw [ownB] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨h1, rfl⟩ := h
    exact .ret K Γ V σ δ x h1
  | K, Γ, O, V, σ, δ, .inc x N cc pp k hh, h => by
    rw [ownB] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    exact .inc K Γ O V σ δ x N cc pp k hh h1 h2 h3 h4 (ownB_sound _ _ _ _ _ _ k h5)
  | K, Γ, O, V, σ, δ, .dec x N cc pp o k hh, h => by
    rw [ownB] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := h
    split at h2
    · rename_i O' hO
      exact .dec K Γ O O' V σ δ x N cc pp o k hh h1 (takeL_sound hO) (ownB_sound _ _ _ _ _ _ k h2)
    · cases h2
  | K, Γ, O, V, σ, δ, .let d k, h => by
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
        have mk := fun k' hk' => OSyn.let K Γ O V O' V' σ δ a d k' t (letT_sound ht) ht' h2
          (by simpa using h3) (by simpa using h4) hs h5 hk'
        split at h6
        · rename_i w hw
          split at h6
          · rename_i x N cc pp k' hh
            simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_iff_eq] at h6
            obtain ⟨⟨⟨⟨h6, h7⟩, h8⟩, h9⟩, h10⟩ := h6
            subst h6 h7 h8 h9
            have := mk k' (ownB_sound _ _ _ _ _ _ k' h10)
            simpa only [initK, hw, RC.mkInit] using this
          · cases h6
        · rename_i hw
          have := mk k (ownB_sound _ _ _ _ _ _ k h6)
          simpa only [initK, hw] using this
      · cases h5
    · cases h
  | K, Γ, O, V, σ, δ, .cases cs, h => by
    rw [ownB] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    have hall : ∀ a ∈ cs.alts.toList, OSyn Pg F Cs Bs Y K Γ O V σ δ a.getCode := fun a ha =>
      ownB_sound K Γ O V σ δ a.getCode (List.all_eq_true.1 h2 ⟨a, by simpa using ha⟩ (by simpa using ha))
    split at h1
    · simp only [Bool.and_eq_true] at h1
      exact .casesO K Γ O V σ δ cs ‹_› h1.1 (tagsB_sound h1.2) hall
    · exact .casesS K Γ O V σ δ cs _ ‹_› (tagsB_sound h1) hall
    · cases h1
  | K, Γ, O, V, σ, δ, .jp d k, h => by
    rw [ownB] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
    split at h1
    · rename_i ps hps
      exact .jp K Γ O V _ σ δ d k ps hps (by simpa using h1) (nodupB_sound h2) (by simpa using h3) h4
        (nodupB_sound h5) (all_find h6) (by simpa using h7) (ownB_sound _ _ _ _ _ _ d.value h8)
        (ownB_sound _ _ _ _ _ _ k h9)
    · cases h1
  | K, Γ, O, V, σ, δ, .jmp j args, h => by
    rw [ownB] at h
    split at h
    · rename_i xs hxs
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      exact .jmp K Γ O V σ δ j args xs (argsF_sound hxs) (all_find h.1.1)
        (by simpa using takeL_sound h.1.2) h.2
    · cases h
  | _, _, _, _, _, _, .unreach _, h => by simp [ownB] at h
  | _, _, _, _, _, _, .uset .., h => by simp [ownB] at h
  | _, _, _, _, _, _, .sset .., h => by simp [ownB] at h
  | _, _, _, _, _, _, .oset .., h => by simp [ownB] at h
  | _, _, _, _, _, _, .setTag .., h => by simp [ownB] at h
  | _, _, _, _, _, _, .del .., h => by simp [ownB] at h
  | _, _, _, _, _, _, .fun .., h => by simp [ownB] at h
termination_by _ _ _ _ _ _ c => sizeOf c
decreasing_by
  all_goals first
    | (simp_wf <;> omega)
    | (simp_wf; cases d; simp [FunDecl.value]; omega)
    | (have hm : a ∈ cs.alts := by simpa using ha
       have := Array.sizeOf_lt_of_mem hm; have := Alt.sizeOf_getCode_lt a
       have := Cases.sizeOf_alts_lt cs; simp_wf; omega)
    | (simp_all; omega)

end PureVeir.Proof.RcMain.Live.Bor
