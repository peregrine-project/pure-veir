module

public import PureVeir.Proof.RcBorrow.OwnDeriv
public import PureVeir.Proof.RcReuse.Val
import all PureVeir.Compiler.RC
import all Lean.Compiler.LCNF.Basic

/-!
# A computed ownership check on counted code with reuse

The check of the borrow-check development (`RcBorrow/Own.lean`) with two more parts of the state:

* `W`: the token variables, with the number of fields of their cells. A reset adds one; a reuse or a
  `dec` removes one; none is left at a `return`. The body of a join point may take token variables of the
  code around it: its entry in the context lists them, and exactly these are left at a jump to it.
* `Z`: the projections `(z, x, i)` from owned variables made since the last other instruction. A masked
  reset of `x` turns the variables of the fields in its mask into owned ones.

The body of a join point starts with a credit of at most one unit (`min 1 (σ - δ)`), which every jump
gives back: a body that returns a borrowed field needs one unit for its `inc`, and the projection that
made the field, before the join point, has saved it.

`sp f` tells whether `f` is a runtime function of reset or reuse. As in the borrow-check development the check knows nothing
about the pass; it runs on the output.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Live.Reu

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler
open PureVeir.Proof.RcMain.Live.Bor (takeL takeL_sound rdB pfT stepO lbC initK)

variable {Cs Bs : List Name} {ar : Name → Nat} {Pg : IProg} {F : Name → List Bool} {Y : List FVarId}

/-- The runtime functions of reset and reuse: a reset for `n` fields with the mask `M`, a reuse for the
    constructor `t` with `n` fields. -/
inductive Sp
  | reset (n M : Nat)
  | reuse (t n : Nat)
  deriving DecidableEq

variable {sp : Name → Option Sp}

/-- The runtime function that `v` calls, if it is one. -/
def spOf (sp : Name → Option Sp) : LetValue .impure → Option Sp
  | .fap f _ _ => sp f
  | _ => none

/-- The arguments of a builtin can be read. -/
def rdV (Pg : IProg) (Γ : TEnv) (Y O V : List FVarId) : LetValue .impure → Bool
  | .fap f args _ => (Pg.decl? f).isSome ||
      (RC.argsVars args).all fun x => rdB Y O V x || !decide (Γ.find x = some .obj)
  | _ => true

/-- The projections known after `let y := v`. -/
def stepZ (Y O : List FVarId) (Z : List (FVarId × FVarId × Nat)) (y : FVarId) :
    LetValue .impure → List (FVarId × FVarId × Nat)
  | .oproj i x _ =>
    if O.contains x && !Y.contains y && Z.all (fun t => t.1 != y && t.2.1 != y) then (y, x, i) :: Z else []
  | _ => []

/-- The variables that hold the fields of `x` in the mask. -/
def zsOf (Z : List (FVarId × FVarId × Nat)) (V : List FVarId) (x : FVarId) : List Nat → Option (List FVarId)
  | [] => some []
  | i :: is =>
    match Z.find? (fun t => t.2.1 == x && t.2.2 == i && V.contains t.1), zsOf Z V x is with
    | some t, some zs => some (t.1 :: zs)
    | _, _ => none

theorem zsOf_sound {Z : List (FVarId × FVarId × Nat)} {V : List FVarId} {x : FVarId} :
    ∀ {is : List Nat} {zs : List FVarId}, zsOf Z V x is = some zs →
      ListRel (fun z i => (z, x, i) ∈ Z ∧ z ∈ V) zs is
  | [], zs, h => by simp only [zsOf, Option.some.injEq] at h; subst h; exact .nil
  | i :: is, zs, h => by
    simp only [zsOf] at h
    split at h
    · rename_i t zs' ht hz
      cases h
      have h1 := List.find?_some ht
      have h2 := List.mem_of_find?_eq_some ht
      simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h1
      obtain ⟨⟨h3, h4⟩, h5⟩ := h1
      refine .cons ⟨?_, h5⟩ (zsOf_sound hz)
      rw [← h3, ← h4]; exact h2
    · cases h

/-! ## The check as a predicate -/

/-- **Counted code whose references and tokens balance**: `Bor.OSyn` with the token variables `W` and the
    projections `Z`. -/
inductive OSyn (Pg : IProg) (F : Name → List Bool) (Cs Bs : List Name) (sp : Name → Option Sp)
    (Y : List FVarId) : JCtx → TEnv → List FVarId → List FVarId → List (FVarId × Nat) →
      List (FVarId × FVarId × Nat) → Nat → Nat → Code .impure → Prop
  | ret (K : JCtx) (Γ : TEnv) (V : List FVarId) (Z : List (FVarId × FVarId × Nat)) (σ δ : Nat) (x : FVarId) :
      Γ.find x = some .obj → OSyn Pg F Cs Bs sp Y K Γ [x] V [] Z σ δ (.return x)
  | inc (K : JCtx) (Γ : TEnv) (O V : List FVarId) (W : List (FVarId × Nat)) (Z : List (FVarId × FVarId × Nat))
      (σ δ : Nat) (x : FVarId) (N : Nat) (cc pp : Bool)
      (k : Code .impure) (h : Purity.impure = .impure) : Γ.find x = some .obj → rdB Y O V x = true →
      (!cc && pp) = false → N + δ ≤ σ + lbC k →
      OSyn Pg F Cs Bs sp Y K Γ (List.replicate N x ++ O) V W [] σ (δ + N) k →
      OSyn Pg F Cs Bs sp Y K Γ O V W Z σ δ (.inc x N cc pp k h)
  | dec (K : JCtx) (Γ : TEnv) (O O' V : List FVarId) (W : List (FVarId × Nat))
      (Z : List (FVarId × FVarId × Nat)) (σ δ : Nat) (x : FVarId) (N : Nat) (cc pp : Bool)
      (o : Option Nat) (k : Code .impure) (h : Purity.impure = .impure) : Γ.find x = some .obj →
      O.Perm (List.replicate N x ++ O') → OSyn Pg F Cs Bs sp Y K Γ O' [] W [] (σ + N) δ k →
      OSyn Pg F Cs Bs sp Y K Γ O V W Z σ δ (.dec x N cc pp o k h)
  | decTok (K : JCtx) (Γ : TEnv) (O V : List FVarId) (W W' : List (FVarId × Nat))
      (Z : List (FVarId × FVarId × Nat)) (σ δ : Nat) (x : FVarId) (n : Nat) (cc pp : Bool)
      (o : Option Nat) (k : Code .impure) (h : Purity.impure = .impure) : Γ.find x = some .obj →
      W.Perm ((x, n) :: W') → OSyn Pg F Cs Bs sp Y K Γ O [] W' [] σ δ k →
      OSyn Pg F Cs Bs sp Y K Γ O V W Z σ δ (.dec x 1 cc pp o k h)
  | «let» (K : JCtx) (Γ : TEnv) (O V O' V' : List FVarId) (W : List (FVarId × Nat))
      (Z : List (FVarId × FVarId × Nat)) (σ δ a : Nat) (d : LetDecl .impure)
      (k : Code .impure) (t : RTy) : spOf sp d.value = none →
      LetOK Pg (pfT Pg) Cs Bs Γ d.value t → rtyOf d.type = .ok t →
      Γ.find d.fvarId = none → d.fvarId ∉ O → d.fvarId ∉ V → d.fvarId ∉ W.map Prod.fst →
      rdV Pg Γ Y O V d.value = true →
      stepO Pg F Y O V d.fvarId d.value t = some (O', V', a) → δ ≤ σ + a →
      OSyn Pg F Cs Bs sp Y K ((d.fvarId, t) :: Γ) O' V' W (stepZ Y O Z d.fvarId d.value) (σ + a) δ k →
      OSyn Pg F Cs Bs sp Y K Γ O V W Z σ δ (.let d (initK d.value d.fvarId k))
  /-- `let y := reset x`: the reference of `x` is gone, the variables `zs` of the fields in the mask are
      owned, `y` is a token variable. -/
  | reset (K : JCtx) (Γ : TEnv) (O V O' zs : List FVarId) (W : List (FVarId × Nat))
      (Z : List (FVarId × FVarId × Nat)) (σ δ n M : Nat) (d : LetDecl .impure) (k : Code .impure)
      (f : Name) (x : FVarId) (fd : Decl .impure) : d.value = .fap f #[.fvar x] →
      sp f = some (.reset n M) → SigT Pg f fd [.obj] .obj → rtyOf d.type = .ok .obj →
      Γ.find x = some .obj → Γ.find d.fvarId = none → d.fvarId ∉ O → d.fvarId ∉ V → d.fvarId ∉ Y →
      d.fvarId ∉ W.map Prod.fst → O.Perm (x :: O') →
      ListRel (fun z i => (z, x, i) ∈ Z ∧ z ∈ V) zs ((List.range n).filter M.testBit) → 0 < n →
      zs.length + δ ≤ σ + 1 →
      OSyn Pg F Cs Bs sp Y K ((d.fvarId, .obj) :: Γ) (zs ++ O') [] ((d.fvarId, n) :: W) []
        (σ + 1 - zs.length) δ k →
      OSyn Pg F Cs Bs sp Y K Γ O V W Z σ δ (.let d k)
  /-- `let y := reuse w ys`: the token variable `w` and the references of `ys` are consumed. -/
  | reuse (K : JCtx) (Γ : TEnv) (O V O' ys : List FVarId) (W W' : List (FVarId × Nat))
      (Z : List (FVarId × FVarId × Nat)) (σ δ t n : Nat) (d : LetDecl .impure) (k : Code .impure)
      (f : Name) (args : Array (Arg .impure)) (w : FVarId) (fd : Decl .impure) (ps : List RTy) :
      d.value = .fap f args → sp f = some (.reuse t n) → SigT Pg f fd ps .obj → (∀ t ∈ ps, t = .obj) →
      ys.length + 1 = ps.length → args.toList = (w :: ys).map Arg.fvar → rtyOf d.type = .ok .obj →
      (∀ x ∈ w :: ys, Γ.find x = some .obj) → ys.length = n → Γ.find d.fvarId = none → d.fvarId ∉ O →
      d.fvarId ∉ V → d.fvarId ∉ Y → d.fvarId ∉ W.map Prod.fst → W.Perm ((w, n) :: W') →
      O.Perm (ys ++ O') → δ ≤ σ + n →
      OSyn Pg F Cs Bs sp Y K ((d.fvarId, .obj) :: Γ) (d.fvarId :: O') V W' [] (σ + n) δ k →
      OSyn Pg F Cs Bs sp Y K Γ O V W Z σ δ (.let d k)
  | casesO (K : JCtx) (Γ : TEnv) (O V : List FVarId) (W : List (FVarId × Nat))
      (Z : List (FVarId × FVarId × Nat)) (σ δ : Nat) (cs : Cases .impure) :
      Γ.find cs.discr = some .obj → rdB Y O V cs.discr = true →
      (∀ (j k : Nat), (cs.alts[j]?.bind ctorTag?) = some k → k < 2 ^ 64) →
      (∀ a ∈ cs.alts.toList, OSyn Pg F Cs Bs sp Y K Γ O V W [] σ δ a.getCode) →
      OSyn Pg F Cs Bs sp Y K Γ O V W Z σ δ (.cases cs)
  | casesS (K : JCtx) (Γ : TEnv) (O V : List FVarId) (W : List (FVarId × Nat))
      (Z : List (FVarId × FVarId × Nat)) (σ δ : Nat) (cs : Cases .impure) (w : Nat) :
      Γ.find cs.discr = some (.u w) →
      (∀ (j k : Nat), (cs.alts[j]?.bind ctorTag?) = some k → k < 2 ^ w) →
      (∀ a ∈ cs.alts.toList, OSyn Pg F Cs Bs sp Y K Γ O V W [] σ δ a.getCode) →
      OSyn Pg F Cs Bs sp Y K Γ O V W Z σ δ (.cases cs)
  /-- A join point with the credit `c`: its body starts with `c` units of the budget, and every jump to
      it gives them (`K` keeps `c` as the length of the second component). -/
  | jp (K : JCtx) (Γ : TEnv) (O V own : List FVarId) (W Wj : List (FVarId × Nat))
      (Z : List (FVarId × FVarId × Nat)) (σ δ c : Nat) (d : FunDecl .impure)
      (k : Code .impure) (ps : List RTy) :
      d.params.toList.mapM (fun p => rtyOf p.type) = .ok ps → (∀ t ∈ ps, t = .obj) →
      (jpParams d).Nodup → (∀ p ∈ jpParams d, Γ.find p = none) → Γ.find d.fvarId = none →
      own.Nodup → (∀ z ∈ own, Γ.find z = some .obj) → (∀ w ∈ Wj, Γ.find w.1 = some .obj) →
      (∀ y ∈ Y, y ∉ jpParams d) →
      OSyn Pg F Cs Bs sp Y K (tParams Γ (jpParams d)) (jpParams d ++ own) [] Wj [] c 0 d.value →
      OSyn Pg F Cs Bs sp Y ((d.fvarId, List.replicate c true, own, Wj) :: K) Γ O V W [] σ δ k →
      OSyn Pg F Cs Bs sp Y K Γ O V W Z σ δ (.jp d k)
  | jmp (K : JCtx) (Γ : TEnv) (O V : List FVarId) (W : List (FVarId × Nat))
      (Z : List (FVarId × FVarId × Nat)) (σ δ : Nat) (j : FVarId)
      (args : Array (Arg .impure)) (xs : List FVarId) : args.toList = xs.map Arg.fvar →
      (∀ x ∈ xs, Γ.find x = some .obj) → O.Perm (xs ++ ownJ K j) →
      (crJ K j).length + δ ≤ σ + args.size → W.Perm (tokJ K j) →
      OSyn Pg F Cs Bs sp Y K Γ O V W Z σ δ (.jmp j args)

/-! ## The check as a computation -/

/-- What the reset `let y := f x` with `n` fields and the mask `M` leaves: the owned references, the
    variables of the fields in the mask. -/
def resetO (Pg : IProg) (Y : List FVarId) (Γ : TEnv) (O V : List FVarId) (W : List (FVarId × Nat))
    (Z : List (FVarId × FVarId × Nat)) (σ δ n M : Nat) (y : FVarId) (v : LetValue .impure) :
    Option (List FVarId × List FVarId) :=
  match v with
  | .fap f args _ =>
    match args.toList with
    | [.fvar x] =>
      match takeL [x] O, zsOf Z V x ((List.range n).filter M.testBit) with
      | some O', some zs =>
        if decide (sigO Pg f = some 1) && decide (Γ.find x = some .obj) && decide (Γ.find y = none) &&
          !O.contains y && !V.contains y && !Y.contains y && !(W.map Prod.fst).contains y &&
          decide (0 < n) && decide (zs.length + δ ≤ σ + 1) then some (O', zs) else none
      | _, _ => none
    | _ => none
  | _ => none

/-- What the reuse `let y := f w ys` with `n` fields leaves: the owned references, the token variables. -/
def reuseO (Pg : IProg) (Y : List FVarId) (Γ : TEnv) (O V : List FVarId) (W : List (FVarId × Nat))
    (σ δ n : Nat) (y : FVarId) (v : LetValue .impure) : Option (List FVarId × List (FVarId × Nat)) :=
  match v with
  | .fap f args _ =>
    match argsF args.toList with
    | some (w :: ys) =>
      match takeL ys O with
      | some O' =>
        if decide (sigO Pg f = some (ys.length + 1)) && decide (Γ.find w = some .obj) &&
          ys.all (fun x => decide (Γ.find x = some .obj)) &&
          decide (ys.length = n) && decide (Γ.find y = none) && !O.contains y && !V.contains y &&
          !Y.contains y && !(W.map Prod.fst).contains y && decide ((w, n) ∈ W) && decide (δ ≤ σ + n)
        then some (O', W.erase (w, n)) else none
      | none => none
    | _ => none
  | _ => none

/-- The type is that of an object. -/
def isObjTy (t : Expr) : Bool :=
  match rtyOf t with
  | .ok .obj => true
  | _ => false

theorem isObjTy_sound {t : Expr} (h : isObjTy t = true) : rtyOf t = .ok .obj := by
  unfold isObjTy at h; split at h
  · assumption
  · cases h

/-- **The ownership check** (`OSyn` computed). -/
def ownB (Pg : IProg) (F : Name → List Bool) (Cs Bs : List Name) (sp : Name → Option Sp) (Y : List FVarId) :
    JCtx → TEnv → List FVarId → List FVarId → List (FVarId × Nat) → List (FVarId × FVarId × Nat) →
      Nat → Nat → Code .impure → Bool
  | _, Γ, O, _, W, _, _, _, .return x => decide (Γ.find x = some .obj) && O == [x] && decide (W = [])
  | K, Γ, O, V, W, _, σ, δ, .inc x N cc pp k _ =>
    decide (Γ.find x = some .obj) && rdB Y O V x && !(!cc && pp) && decide (N + δ ≤ σ + lbC k) &&
      ownB Pg F Cs Bs sp Y K Γ (List.replicate N x ++ O) V W [] σ (δ + N) k
  | K, Γ, O, _, W, _, σ, δ, .dec x N _ _ _ k _ =>
    decide (Γ.find x = some .obj) && match W.find? (·.1 == x) with
      | some w => decide (N = 1) && ownB Pg F Cs Bs sp Y K Γ O [] (W.erase w) [] σ δ k
      | none => match takeL (List.replicate N x) O with
        | some O' => ownB Pg F Cs Bs sp Y K Γ O' [] W [] (σ + N) δ k
        | none => false
  | K, Γ, O, V, W, Z, σ, δ, .let d k =>
    match spOf sp d.value with
    | some (.reset n M) =>
      isObjTy d.type && match resetO Pg Y Γ O V W Z σ δ n M d.fvarId d.value with
        | some (O', zs) => ownB Pg F Cs Bs sp Y K ((d.fvarId, .obj) :: Γ) (zs ++ O') []
            ((d.fvarId, n) :: W) [] (σ + 1 - zs.length) δ k
        | none => false
    | some (.reuse _ n) =>
      isObjTy d.type && match reuseO Pg Y Γ O V W σ δ n d.fvarId d.value with
        | some (O', W') => ownB Pg F Cs Bs sp Y K ((d.fvarId, .obj) :: Γ) (d.fvarId :: O') V W' []
            (σ + n) δ k
        | none => false
    | none =>
    match letT Pg (pfT Pg) Cs Bs Γ d.value, rtyOf d.type with
    | some t, .ok t' =>
      decide (t = t') && decide (Γ.find d.fvarId = none) && !O.contains d.fvarId &&
      !V.contains d.fvarId && !(W.map Prod.fst).contains d.fvarId && rdV Pg Γ Y O V d.value &&
      match stepO Pg F Y O V d.fvarId d.value t with
        | some (O', V', a) => decide (δ ≤ σ + a) && match RC.initHdr d.value with
          | some w => match hk : k with
            | .inc x N cc pp k' _ => x == d.fvarId && decide (N = w) && !cc && pp &&
                ownB Pg F Cs Bs sp Y K ((d.fvarId, t) :: Γ) O' V' W (stepZ Y O Z d.fvarId d.value) (σ + a) δ k'
            | _ => false
          | none =>
            ownB Pg F Cs Bs sp Y K ((d.fvarId, t) :: Γ) O' V' W (stepZ Y O Z d.fvarId d.value) (σ + a) δ k
        | none => false
    | _, _ => false
  | K, Γ, O, V, W, _, σ, δ, .cases cs =>
    (match Γ.find cs.discr with
      | some .obj => rdB Y O V cs.discr && tagsB (2 ^ 64) cs.alts.toList
      | some (.u w) => tagsB (2 ^ w) cs.alts.toList
      | none => false) &&
    cs.alts.attach.toList.all fun ⟨a, _⟩ => ownB Pg F Cs Bs sp Y K Γ O V W [] σ δ a.getCode
  | K, Γ, O, V, W, _, σ, δ, .jp d k =>
    let own := O.filter fun x => (RC.fv (ctxK K).jpFV d.value).contains x && !(jpParams d).contains x
    let Wj := W.filter fun w => (RC.fv (ctxK K).jpFV d.value).contains w.1 && !(jpParams d).contains w.1
    (match d.params.toList.mapM (fun p => rtyOf p.type) with
      | .ok ps => ps.all (fun t => decide (t = .obj))
      | .error _ => false) &&
    nodupB (jpParams d) && (jpParams d).all (fun p => decide (Γ.find p = none)) &&
    decide (Γ.find d.fvarId = none) && nodupB own && own.all (fun z => decide (Γ.find z = some .obj)) &&
    Wj.all (fun w => decide (Γ.find w.1 = some .obj)) && Y.all (fun y => !(jpParams d).contains y) &&
    ownB Pg F Cs Bs sp Y K (tParams Γ (jpParams d)) (jpParams d ++ own) [] Wj [] (min 1 (σ - δ)) 0 d.value &&
    ownB Pg F Cs Bs sp Y ((d.fvarId, List.replicate (min 1 (σ - δ)) true, own, Wj) :: K) Γ O V W [] σ δ k
  | K, Γ, O, _, W, _, σ, δ, .jmp j args =>
    match argsF args.toList with
    | some xs => xs.all (fun x => decide (Γ.find x = some .obj)) &&
        takeL (xs ++ ownJ K j) O == some [] &&
        decide ((crJ K j).length + δ ≤ σ + args.size) && W.isPerm (tokJ K j)
    | none => false
  | _, _, _, _, _, _, _, _, _ => false
termination_by _ _ _ _ _ _ _ _ c => sizeOf c
decreasing_by
  · simp_wf <;> omega
  · simp_wf <;> omega
  · simp_wf <;> omega
  · simp_wf <;> omega
  · simp_wf <;> omega
  · subst hk; simp_wf <;> omega
  · simp_wf <;> omega
  · rename_i hm
    have := Array.sizeOf_lt_of_mem hm; have := Alt.sizeOf_getCode_lt a
    have := Cases.sizeOf_alts_lt cs; simp_wf; omega
  · simp_wf; cases d; simp [FunDecl.value]; omega
  · simp_wf <;> omega

theorem resetO_sound {Γ : TEnv} {O V : List FVarId} {W : List (FVarId × Nat)}
    {Z : List (FVarId × FVarId × Nat)} {σ δ n M : Nat} {y : FVarId} {v : LetValue .impure}
    {O' zs : List FVarId} (h : resetO Pg Y Γ O V W Z σ δ n M y v = some (O', zs)) :
    ∃ f x fd, v = .fap f #[.fvar x] ∧ SigT Pg f fd [.obj] .obj ∧ Γ.find x = some .obj ∧ Γ.find y = none ∧
      y ∉ O ∧ y ∉ V ∧ y ∉ Y ∧ y ∉ W.map Prod.fst ∧ O.Perm (x :: O') ∧
      ListRel (fun z i => (z, x, i) ∈ Z ∧ z ∈ V) zs ((List.range n).filter M.testBit) ∧ 0 < n ∧
      zs.length + δ ≤ σ + 1 := by
  unfold resetO at h
  split at h
  · rename_i f args hh
    split at h
    · rename_i x hx
      split at h
      · rename_i O₁ zs₁ hO hz
        split at h
        · rename_i hc
          cases h
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
          obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := hc
          obtain ⟨fd, ps, hs, hp, hl⟩ := sigO_sound h1
          have hps : ps = [.obj] := by
            match ps, hl, hp with
            | [t], _, hp => rw [hp t List.mem_cons_self]
          subst hps
          have ha : args = #[.fvar x] := by
            apply Array.toList_inj.mp; simpa using hx
          subst ha
          exact ⟨f, x, fd, rfl, hs, h2, h3, by simpa using h4, by simpa using h5, by simpa using h6,
            by simpa using h7, takeL_sound hO, zsOf_sound hz, h8, h9⟩
        · cases h
      · cases h
    · cases h
  · cases h

theorem reuseO_sound {Γ : TEnv} {O V : List FVarId} {W W' : List (FVarId × Nat)} {σ δ n : Nat} {y : FVarId}
    {v : LetValue .impure} {O' : List FVarId} (h : reuseO Pg Y Γ O V W σ δ n y v = some (O', W')) :
    ∃ f args w ys fd ps, v = .fap f args ∧ SigT Pg f fd ps .obj ∧ (∀ t ∈ ps, t = .obj) ∧
      ys.length + 1 = ps.length ∧ args.toList = (w :: ys).map Arg.fvar ∧
      (∀ x ∈ w :: ys, Γ.find x = some .obj) ∧ ys.length = n ∧ Γ.find y = none ∧ y ∉ O ∧ y ∉ V ∧ y ∉ Y ∧
      y ∉ W.map Prod.fst ∧ W.Perm ((w, n) :: W') ∧ O.Perm (ys ++ O') ∧ δ ≤ σ + n := by
  unfold reuseO at h
  split at h
  · rename_i f args hh
    split at h
    · rename_i w ys hx
      split at h
      · rename_i O₁ hO
        split at h
        · rename_i hc
          cases h
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
          obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩ := hc
          obtain ⟨fd, ps, hs, hp, hl⟩ := sigO_sound h1
          exact ⟨f, args, w, ys, fd, ps, rfl, hs, hp, hl.symm, argsF_sound hx,
            List.forall_mem_cons.mpr ⟨h2, all_find h3⟩, h4, h5, by simpa using h6, by simpa using h7,
            by simpa using h8, by simpa using h9, List.perm_cons_erase h10, takeL_sound hO, h11⟩
        · cases h
      · cases h
    · cases h
  · cases h

theorem spOf_some {v : LetValue .impure} {f : Name} {args : Array (Arg .impure)} {s : Sp}
    (h : spOf sp v = some s) (hv : v = .fap f args) : sp f = some s := by
  subst hv; exact h

theorem ownB_sound : ∀ (K : JCtx) (Γ : TEnv) (O V : List FVarId) (W : List (FVarId × Nat))
    (Z : List (FVarId × FVarId × Nat)) (σ δ : Nat) (c : Code .impure),
    ownB Pg F Cs Bs sp Y K Γ O V W Z σ δ c = true → OSyn Pg F Cs Bs sp Y K Γ O V W Z σ δ c
  | K, Γ, O, V, W, Z, σ, δ, .return x, h => by
    rw [ownB] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨h1, rfl⟩, rfl⟩ := h
    exact .ret K Γ V Z σ δ x h1
  | K, Γ, O, V, W, Z, σ, δ, .inc x N cc pp k hh, h => by
    rw [ownB] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    exact .inc K Γ O V W Z σ δ x N cc pp k hh h1 h2 h3 h4 (ownB_sound _ _ _ _ _ _ _ _ k h5)
  | K, Γ, O, V, W, Z, σ, δ, .dec x N cc pp o k hh, h => by
    rw [ownB] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := h
    split at h2
    · rename_i w hw
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      obtain ⟨rfl, h2⟩ := h2
      have hx : w.1 = x := by simpa using List.find?_some hw
      have hm := List.mem_of_find?_eq_some hw
      refine .decTok K Γ O V W (W.erase w) Z σ δ x w.2 cc pp o k hh h1 ?_ (ownB_sound _ _ _ _ _ _ _ _ k h2)
      rw [← hx]; exact List.perm_cons_erase hm
    · split at h2
      · rename_i O' hO
        exact .dec K Γ O O' V W Z σ δ x N cc pp o k hh h1 (takeL_sound hO) (ownB_sound _ _ _ _ _ _ _ _ k h2)
      · cases h2
  | K, Γ, O, V, W, Z, σ, δ, .let d k, h => by
    rw [ownB] at h
    split at h
    · rename_i n M hsp
      simp only [Bool.and_eq_true] at h
      obtain ⟨hty, h⟩ := h
      have hty := isObjTy_sound hty
      split at h
      · rename_i O' zs hr
        obtain ⟨f, x, fd, hv, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := resetO_sound hr
        exact .reset K Γ O V O' zs W Z σ δ n M d k f x fd hv (spOf_some hsp hv) h1 hty h2 h3 h4 h5 h6 h7 h8 h9
          h10 h11 (ownB_sound _ _ _ _ _ _ _ _ k h)
      · cases h
    · rename_i t n hsp
      simp only [Bool.and_eq_true] at h
      obtain ⟨hty, h⟩ := h
      have hty := isObjTy_sound hty
      split at h
      · rename_i O' W' hr
        obtain ⟨f, args, w, ys, fd, ps, hv, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ :=
          reuseO_sound hr
        exact .reuse K Γ O V O' ys W W' Z σ δ t n d k f args w fd ps hv (spOf_some hsp hv) h1 h2 h3 h4 hty h5 h6
          h7 h8 h9 h10 h11 h12 h13 h14 (ownB_sound _ _ _ _ _ _ _ _ k h)
      · cases h
    · rename_i hsp
      split at h
      · rename_i t t' ht ht'
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
        obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, hW⟩, hrd⟩, h5⟩ := h
        subst h1
        split at h5
        · rename_i O' V' a hs
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h5
          obtain ⟨h5, h6⟩ := h5
          have mk := fun k' hk' => OSyn.let K Γ O V O' V' W Z σ δ a d k' t hsp (letT_sound ht) ht' h2
            (by simpa using h3) (by simpa using h4) (by simpa using hW) hrd hs h5 hk'
          split at h6
          · rename_i w hw
            split at h6
            · rename_i x N cc pp k' hh
              simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_iff_eq] at h6
              obtain ⟨⟨⟨⟨h6, h7⟩, h8⟩, h9⟩, h10⟩ := h6
              subst h6 h7 h8 h9
              have := mk k' (ownB_sound _ _ _ _ _ _ _ _ k' h10)
              simpa only [initK, hw, RC.mkInit] using this
            · cases h6
          · rename_i hw
            have := mk k (ownB_sound _ _ _ _ _ _ _ _ k h6)
            simpa only [initK, hw] using this
        · cases h5
      · cases h
  | K, Γ, O, V, W, Z, σ, δ, .cases cs, h => by
    rw [ownB] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    have hall : ∀ a ∈ cs.alts.toList, OSyn Pg F Cs Bs sp Y K Γ O V W [] σ δ a.getCode := fun a ha =>
      ownB_sound K Γ O V W [] σ δ a.getCode
        (List.all_eq_true.1 h2 ⟨a, by simpa using ha⟩ (by simpa using ha))
    split at h1
    · simp only [Bool.and_eq_true] at h1
      exact .casesO K Γ O V W Z σ δ cs ‹_› h1.1 (tagsB_sound h1.2) hall
    · exact .casesS K Γ O V W Z σ δ cs _ ‹_› (tagsB_sound h1) hall
    · cases h1
  | K, Γ, O, V, W, Z, σ, δ, .jp d k, h => by
    rw [ownB] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, hWj⟩, h7⟩, h8⟩, h9⟩ := h
    split at h1
    · rename_i ps hps
      exact .jp K Γ O V _ W _ Z σ δ _ d k ps hps (by simpa using h1) (nodupB_sound h2) (by simpa using h3) h4
        (nodupB_sound h5) (all_find h6)
        (fun w hw => of_decide_eq_true (List.all_eq_true.1 hWj w hw)) (by simpa using h7) (ownB_sound _ _ _ _ _ _ _ _ d.value h8)
        (ownB_sound _ _ _ _ _ _ _ _ k h9)
    · cases h1
  | K, Γ, O, V, W, Z, σ, δ, .jmp j args, h => by
    rw [ownB] at h
    split at h
    · rename_i xs hxs
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
      exact .jmp K Γ O V W Z σ δ j args xs (argsF_sound hxs) (all_find h1) (by simpa using takeL_sound h2) h3
        (List.isPerm_iff.1 h4)
    · cases h
  | _, _, _, _, _, _, _, _, .unreach _, h => by simp [ownB] at h
  | _, _, _, _, _, _, _, _, .uset .., h => by simp [ownB] at h
  | _, _, _, _, _, _, _, _, .sset .., h => by simp [ownB] at h
  | _, _, _, _, _, _, _, _, .oset .., h => by simp [ownB] at h
  | _, _, _, _, _, _, _, _, .setTag .., h => by simp [ownB] at h
  | _, _, _, _, _, _, _, _, .del .., h => by simp [ownB] at h
  | _, _, _, _, _, _, _, _, .fun .., h => by simp [ownB] at h
termination_by _ _ _ _ _ _ _ _ c => sizeOf c
decreasing_by
  all_goals first
    | (simp_wf <;> omega)
    | (simp_wf; cases d; simp [FunDecl.value]; omega)
    | (have hm : a ∈ cs.alts := by simpa using ha
       have := Array.sizeOf_lt_of_mem hm; have := Alt.sizeOf_getCode_lt a
       have := Cases.sizeOf_alts_lt cs; simp_wf; omega)
    | (simp_all; omega)

end PureVeir.Proof.RcMain.Live.Reu
