import PureVeir.Compiler.RCFast
import PureVeir.Proof.RcRlink.LinkR
import PureVeir.Proof.RcRlink.FwdB

/-!
# The checks with tokens at join points, in a fast form

Code outside this repository has its own copies of `ownB` and `cfB`. Both checks have changed with the tokens at join points,
so the copies must follow; here are the new ones with the proofs that they are the same functions.

* `ownBF`: `ownB` with `RC.fvD`, computed once for a join point.
* `cfBF`: `cfB` with the credits of the join points in a list, which has no entry for a value.
-/

open Lean Lean.Compiler.LCNF
open PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain
open PureVeir.Proof.RcMain.Live.Reu PureVeir.Proof.RcRlink PureVeir.Proof.Ren
open PureVeir.Proof.RcMain.Live.Bor (takeL rdB pfT stepO lbC)
open RC (fvD mem_fvD contains_congr)

namespace PureVeirTest.ReuseJp.FastCopy

/-! ## The ownership check -/

theorem fvD_contains (J : FVarId → List FVarId) (c : Code .impure) (x : FVarId) : (fvD J c).contains x = (RC.fv J c).contains x :=
  contains_congr (fun _ => mem_fvD c fun _ _ => Iff.rfl) x

/-- `ownB` with `fvD`. -/
def ownBF (Pg : IProg) (F : Name → List Bool) (Cs Bs : List Name) (sp : Name → Option Sp) (Y : List FVarId) :
    JCtx → TEnv → List FVarId → List FVarId → List (FVarId × Nat) → List (FVarId × FVarId × Nat) →
      Nat → Nat → Code .impure → Bool
  | _, Γ, O, _, W, _, _, _, .return x => decide (Γ.find x = some .obj) && O == List.cons x List.nil && decide (W = List.nil)
  | K, Γ, O, V, W, _, σ, δ, .inc x N cc pp k _ =>
    decide (Γ.find x = some .obj) && rdB Y O V x && !(!cc && pp) && decide (N + δ ≤ σ + lbC k) &&
      ownBF Pg F Cs Bs sp Y K Γ (List.replicate N x ++ O) V W List.nil σ (δ + N) k
  | K, Γ, O, _, W, _, σ, δ, .dec x N _ _ _ k _ =>
    decide (Γ.find x = some .obj) && match W.find? (·.1 == x) with
      | some w => decide (N = 1) && ownBF Pg F Cs Bs sp Y K Γ O List.nil (W.erase w) List.nil σ δ k
      | none => match takeL (List.replicate N x) O with
        | some O' => ownBF Pg F Cs Bs sp Y K Γ O' List.nil W List.nil (σ + N) δ k
        | none => false
  | K, Γ, O, V, W, Z, σ, δ, .let d k =>
    match spOf sp d.value with
    | some (.reset n M) =>
      isObjTy d.type && match resetO Pg Y Γ O V W Z σ δ n M d.fvarId d.value with
        | some (O', zs) => ownBF Pg F Cs Bs sp Y K ((d.fvarId, .obj) :: Γ) (zs ++ O') List.nil
            ((d.fvarId, n) :: W) List.nil (σ + 1 - zs.length) δ k
        | none => false
    | some (.reuse _ n) =>
      isObjTy d.type && match reuseO Pg Y Γ O V W σ δ n d.fvarId d.value with
        | some (O', W') => ownBF Pg F Cs Bs sp Y K ((d.fvarId, .obj) :: Γ) (d.fvarId :: O') V W' List.nil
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
                ownBF Pg F Cs Bs sp Y K ((d.fvarId, t) :: Γ) O' V' W (stepZ Y O Z d.fvarId d.value) (σ + a) δ k'
            | _ => false
          | none =>
            ownBF Pg F Cs Bs sp Y K ((d.fvarId, t) :: Γ) O' V' W (stepZ Y O Z d.fvarId d.value) (σ + a) δ k
        | none => false
    | _, _ => false
  | K, Γ, O, V, W, _, σ, δ, .cases cs =>
    (match Γ.find cs.discr with
      | some .obj => rdB Y O V cs.discr && tagsB (2 ^ 64) cs.alts.toList
      | some (.u w) => tagsB (2 ^ w) cs.alts.toList
      | none => false) &&
    cs.alts.attach.toList.all fun ⟨a, _⟩ => ownBF Pg F Cs Bs sp Y K Γ O V W List.nil σ δ a.getCode
  | K, Γ, O, V, W, _, σ, δ, .jp d k =>
    let L := fvD (ctxK K).jpFV d.value
    let own := O.filter fun x => L.contains x && !(jpParams d).contains x
    let Wj := W.filter fun w => L.contains w.1 && !(jpParams d).contains w.1
    (match d.params.toList.mapM (fun p => rtyOf p.type) with
      | .ok ps => ps.all (fun t => decide (t = .obj))
      | .error _ => false) &&
    RcMain.nodupB (jpParams d) && (jpParams d).all (fun p => decide (Γ.find p = none)) &&
    decide (Γ.find d.fvarId = none) && RcMain.nodupB own && own.all (fun z => decide (Γ.find z = some .obj)) &&
    Wj.all (fun w => decide (Γ.find w.1 = some .obj)) && Y.all (fun y => !(jpParams d).contains y) &&
    ownBF Pg F Cs Bs sp Y K (tParams Γ (jpParams d)) (jpParams d ++ own) List.nil Wj List.nil (min 1 (σ - δ)) 0 d.value &&
    ownBF Pg F Cs Bs sp Y ((d.fvarId, List.replicate (min 1 (σ - δ)) true, own, Wj) :: K) Γ O V W List.nil σ δ k
  | K, Γ, O, _, W, _, σ, δ, .jmp j args =>
    match argsF args.toList with
    | some xs => xs.all (fun x => decide (Γ.find x = some .obj)) &&
        takeL (xs ++ ownJ K j) O == some List.nil &&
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

/-- **`ownBF` is `ownB`.** -/
theorem ownBF_eq (Pg : IProg) (F : Name → List Bool) (Cs Bs : List Name) (sp : Name → Option Sp) (Y : List FVarId)
    (K : JCtx) (Γ : TEnv) (O V : List FVarId) (W : List (FVarId × Nat)) (Z : List (FVarId × FVarId × Nat)) (σ δ : Nat)
    (c : Code .impure) : ownBF Pg F Cs Bs sp Y K Γ O V W Z σ δ c = ownB Pg F Cs Bs sp Y K Γ O V W Z σ δ c := by
  induction hn : sizeOf c using Nat.strongRecOn generalizing K Γ O V W Z σ δ c with
  | ind n ih =>
  subst hn
  replace ih : ∀ c' : Code .impure, sizeOf c' < sizeOf c → ∀ K Γ O V W Z σ δ,
      ownBF Pg F Cs Bs sp Y K Γ O V W Z σ δ c' = ownB Pg F Cs Bs sp Y K Γ O V W Z σ δ c' :=
    fun c' h K Γ O V W Z σ δ => ih _ h K Γ O V W Z σ δ c' rfl
  cases c with
  | «let» d k =>
    have hk := ih k (by simp <;> omega)
    rw [ownBF, ownB]
    simp only [hk]
    cases k with
    | inc x N cc pp k' h =>
      have hk' := ih k' (by simp <;> omega)
      simp only [hk']
      rfl
    | _ => rfl
  | inc x N cc pp k h => rw [ownBF, ownB]; simp only [ih k (by simp <;> omega)]
  | dec x N cc pp o k h => rw [ownBF, ownB]; simp only [ih k (by simp <;> omega)]; rfl
  | jp d k =>
    have hd := ih d.value (by cases d; simp [FunDecl.value]; omega)
    rw [ownBF, ownB]; simp only [ih k (by simp <;> omega), hd, fvD_contains]; rfl
  | jmp j args => rw [ownBF, ownB]; rfl
  | cases cs =>
    rw [ownBF, ownB]
    refine congrArg (_ && ·) (congrArg (List.all _) (funext fun ⟨a, hm⟩ => ?_))
    refine ih _ ?_ _ _ _ _ _ _ _ _
    have := Array.sizeOf_lt_of_mem hm; have := Alt.sizeOf_getCode_lt a
    have := Cases.sizeOf_alts_lt cs; simp; omega
  | _ => rw [ownBF, ownB] <;> simp

/-! ## The credits of the join points in a list -/

/-- The resets that the join point `x` needs. -/
def crL (A : List (FVarId × Nat)) (x : FVarId) : Nat := (A.lookup x).getD 0

theorem crL_cons (A : List (FVarId × Nat)) (y : FVarId) (m : Nat) : crL ((y, m) :: A) = upC (crL A) y m := by
  funext x
  simp only [crL, upC, List.lookup_cons]
  split <;> simp_all

theorem crL_filter (A : List (FVarId × Nat)) (p : FVarId → Bool) (x : FVarId) :
    crL (A.filter fun q => !p q.1) x = if p x then 0 else crL A x := by
  induction A with
  | nil => simp [crL]
  | cons q A ih =>
    obtain ⟨y, m⟩ := q
    by_cases hx : x = y
    · subst hx
      cases hp : p x <;> simp_all [crL]
    · have hb : (x == y) = false := by simpa using hx
      simp only [crL] at ih
      cases hp : p y <;> simp [crL, List.lookup_cons, hb, hp, ih]

theorem crL_drop (A : List (FVarId × Nat)) (y : FVarId) : crL (A.filter fun q => !q.1 == y) = upC (crL A) y 0 :=
  funext fun x => crL_filter A (· == y) x

theorem crL_zp (A : List (FVarId × Nat)) (ps : List FVarId) : crL (A.filter fun q => !ps.contains q.1) = zpC (crL A) ps :=
  funext fun x => crL_filter A ps.contains x

/-- `crN` with the list. -/
def crNF : Nat → List (FVarId × Nat) → Code .impure → Nat
  | 0, _, _ => 0
  | n + 1, A, .let d k => if isTok d.fvarId then crNF n A k + 1 else crNF n (A.filter fun q => !q.1 == d.fvarId) k
  | n + 1, A, .inc _ _ _ _ k _ => crNF n A k
  | n + 1, A, .dec _ _ _ _ _ k _ => crNF n A k
  | n + 1, A, .jp d k => crNF n ((d.fvarId, crNF n (A.filter fun q => !(jpParams d).contains q.1) d.value) :: A) k
  | n + 1, A, .cases cs =>
      (cs.alts.toList.map fun a => crNF n A a.getCode - (if altSz a = 0 then 0 else 1)).foldr max 0
  | _ + 1, A, .jmp j _ => crL A j
  | _ + 1, _, _ => 0

theorem crNF_eq : ∀ (n : Nat) (A : List (FVarId × Nat)) (c : Code .impure), crNF n A c = crN n (crL A) c := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih => intro A c; cases c <;> simp only [crNF, crN, ih, crL_drop, crL_cons, crL_zp]

/-! ## The source against the counted program -/

/-- `cfB` for the checks `lf` of a value and `rs` of a reset, with the credits `A` in a list. -/
def cfBF (lf : Szs → List FVarId → LetValue .impure → LetValue .impure → Bool) (rs : Szs → LetValue .impure → Bool) :
    Nat → List (FVarId × Nat) → Szs → List FVarId → Nat → Code .impure → Code .impure → Bool
  | 0, _, _, _, _, _, _ => false
  | n + 1, A, Γ, T, cr, c, .inc _ _ _ _ k' _ => cfBF lf rs n A Γ T cr c k'
  | n + 1, A, Γ, T, cr, c, .dec _ _ _ _ _ k' _ => cfBF lf rs n A Γ T cr c k'
  | n + 1, A, Γ, T, cr, c, .let d' k' =>
    if isTok d'.fvarId then
      match cr with
      | 0 => false
      | cr + 1 => rs Γ d'.value && cfBF lf rs n A (Γ.filter fun q => q.1 != d'.fvarId) (d'.fvarId :: T) cr c k'
    else match c with
      | .let d k => d'.fvarId == d.fvarId && lf Γ T d.value d'.value && ((RC.letVars d.value).all fun x => crL A x == 0) &&
          cfBF lf rs n (A.filter fun q => !q.1 == d.fvarId) ((szsL Γ d.value).filter fun q => q.1 != d.fvarId) T cr k k'
      | _ => false
  | n + 1, A, Γ, T, cr, .jp d k, .jp d' k' =>
      let B := A.filter fun q => !(jpParams d).contains q.1
      let m := crNF n B d'.value
      d'.fvarId == d.fvarId && jpParams d' == jpParams d &&
      cfBF lf rs n B (Γ.filter fun q => !(jpParams d).contains q.1) T m d.value d'.value &&
      cfBF lf rs n ((d.fvarId, m) :: A) (Γ.filter fun q => q.1 != d.fvarId) T cr k k'
  | n + 1, A, Γ, T, cr, .cases cs, .cases cs' => cs'.discr == cs.discr && !isTok cs.discr && crL A cs.discr == 0 &&
      decide (cs'.alts.toList.map altKS = cs.alts.toList.map altKS) &&
      (cs.alts.toList.zip cs'.alts.toList).all fun q => cfBF lf rs n A (szsA Γ cs.discr q.1) T (crA cr q.1) q.1.getCode q.2.getCode
  | _ + 1, A, _, _, cr, .jmp j as, .jmp j' as' => j == j' && !isTok j && argsEq as.toList as'.toList && as.toList.all argNT &&
      ((RC.argsVars as).all fun x => crL A x == 0) && decide (crL A j ≤ cr)
  | _ + 1, A, _, _, _, .return x, .return x' => x == x' && !isTok x && crL A x == 0
  | _, _, _, _, _, _, _ => false

theorem cfBF_eq (ds dr : List (Decl .impure)) (ss : List Sk) : ∀ (n : Nat) (A : List (FVarId × Nat)) (Γ : Szs) (T : List FVarId)
    (cr : Nat) (c c' : Code .impure), cfBF (lfB ds dr ss) (rstB dr ss) n A Γ T cr c c' = cfB ds dr ss n (crL A) Γ T cr c c' := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro A Γ T cr c c'
    cases c' with
    | «let» d' k' => simp only [cfBF, cfB, ih]; cases c <;> first | rfl | (simp only [crL_drop]; rfl)
    | inc => simp only [cfBF, cfB, ih]
    | dec => simp only [cfBF, cfB, ih]
    | _ => cases c <;> simp only [cfBF, cfB, ih, crNF_eq, crL_cons, crL_zp]

/-- The start: no join point is in scope. -/
theorem crL_nil : crL List.nil = noC := rfl

end PureVeirTest.ReuseJp.FastCopy
