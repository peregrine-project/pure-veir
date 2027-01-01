module

public import PureVeir.Proof.Gate.StrTyp
import all PureVeir.Compiler.RC
import all PureVeir.Compiler.RCReuse
import all PureVeir.Compiler.StrSrc
import all PureVeir.Compiler.ArrUSize
import all PureVeir.Compiler.Uniq
import all Lean.Compiler.LCNF.Basic
import all Lean.Expr
import all Init.Prelude
import all Init.Core
import all Init.Meta.Defs

/-!
# The functions that the passes for strings and words add are in the class

`sgN g`: the signature of a name that the passes or the emitter supply. `bdOK l b`: a body of the language `Bd` calls such names, with
the right number of arguments. **`gd_bd`**: the code of such a body meets the conditions `Gd` of the class; the proof is one
induction on the language. It covers the functions `strFns` and the function of each string literal. `gd_usz`: the five functions
of the pass for `USize`.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Gate

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Compiler.Uniq
open PureVeir.Proof.RcMain.ArrF (nmkV nmkB arrMem)
open PureVeir.Proof.RcBig (tagNB)
open PureVeir.Proof.RcMain.Live.Reu

/-! ## The signatures -/

/-- The added functions with a fixed name, and their numbers of parameters. -/
def addT : List (Name × Nat) := strFns.map (fun e => (e.1, e.2.1)) ++ uszFns.map fun d => (d.name, d.params.size)

/-- **The signature of a name that the passes or the emitter supply**: the number of parameters, and whether the result is the
    machine word of a comparison. -/
def sgN (g : Name) : Option (Nat × Bool) :=
  match addT.find? (·.1 == g) with
  | some e => some (e.2, false)
  | none =>
    match arrMem.find? (·.name == g) with
    | some e => some (e.ps.length, false)
    | none =>
      if natPrimsC.contains g && specPrims.contains g then
        match builtinSig g with
        | some (ps, rt) =>
          if decide (ps = List.replicate ps.length .obj) && decide (0 < ps.length) then
            (match rt with
            | .obj => some (ps.length, false)
            | .u 8 => some (ps.length, true)
            | _ => none)
          else none
        | none => none
      else none

/-- The program has the names of `sgN`. -/
def TgS (P : IProg) : Prop := ∀ g n b, sgN g = some (n, b) → Tgt P g n (if b then .u 8 else .obj)

/-! ## The language of the added functions -/

def tmOK (l : Nat) : Tm → Bool
  | .v i => decide (i < l)
  | .n k => decide (k < 2 ^ 63)
  | .o1 f a => decide (sgN (uszRen f) = some (1, false)) && tmOK l a
  | .o2 f a b => decide (sgN (uszRen f) = some (2, false)) && (tmOK l a && tmOK l b)
  | .o3 f a b c => decide (sgN (uszRen f) = some (3, false)) && (tmOK l a && (tmOK l b && tmOK l c))

def bdOK (l : Nat) : Bd → Bool
  | .ret t => tmOK l t
  | .ifb f a b yes no => decide (sgN (uszRen f) = some (2, true)) && (tmOK l a && (tmOK l b && (bdOK l yes && bdOK l no)))
  | .lt t b => tmOK l t && bdOK (l + 1) b
  | .lst t no co => tmOK l t && (bdOK l no && bdOK (l + 2) co)

/-- The two last passes on code. -/
def cF (c : Code .impure) : Code .impure := apC (uszK c)

theorem cF_ret (x : FVarId) : cF (.return x) = .return x := by
  unfold cF; rw [show uszK (.return x) = .return x by rw [uszK] <;> simp, apC] <;> simp

theorem cF_let {k : Nat} {v : LetValue .impure} {ty : Expr} {c : Code .impure} (h : ∀ f as, uszLV v ≠ .fvar f as) :
    cF (.let (svLet k v ty) c) = .let { svLet k v ty with type := uszT ty, value := uszLV v } (cF c) := by
  unfold cF
  rw [uszK, apC]
  unfold apL
  split
  · rename_i f as e; exact absurd e (h f as)
  · rfl

theorem cF_cases (tn : Name) (t : Expr) (x : FVarId) (alts : Array (Alt .impure)) : ∃ as : Array (Alt .impure),
    cF (.cases (.mk tn t x alts)) = .cases (.mk tn t x as) ∧
      as.toList = alts.toList.map fun a => RC.altWith a (cF a.getCode) := by
  unfold cF
  rw [uszK]
  unfold Cases.updateAlts
  dsimp only
  rw [apC]
  refine ⟨_, rfl, ?_⟩
  have key : ∀ A : Array (Alt .impure), (A.toList = alts.toList.map fun a => RC.altWith a (uszK a.getCode)) →
      (apAs A).toList = alts.toList.map fun a => RC.altWith a (apC (uszK a.getCode)) := by
    rintro ⟨l⟩ h
    rw [apAs, apAl_map]
    dsimp only at h ⊢
    rw [h, List.map_map]
    exact List.map_congr_left fun a _ => apA_altWith a _
  refine key _ ?_
  have h1 : ∀ A : Array (Alt .impure), (Cases.mk tn t x A).alts = A := fun _ => rfl
  simp only [Array.toList_map, Array.toList_attach]
  exact List.attachWith_map_val (f := fun a : Alt .impure => RC.altWith a (uszK a.getCode)) _

theorem uszT_tobj : uszT strTy = strTy := by unfold uszT strTy; rw [isConstOf_const, if_neg (by simp)]

/-! ## Terms -/

variable {P : IProg} {Pp : Name → Prop}

theorem svV_ne {i j : Nat} (h : i ≠ j) : svV i ≠ svV j := fun e => h (by simpa [svV] using e)

/-- The levels are objects in the variables `T` below `k`. -/
def InvT (T : List Nat) (k : Nat) (Γ : TEnv) : Prop := ∀ i, i < T.length → T.getD i 0 < k ∧ Γ.find (svV (T.getD i 0)) = some .obj

/-- `Γ'` has the variables of `Γ` below `k`. -/
def SameT (k : Nat) (Γ Γ' : TEnv) : Prop := ∀ y, y < k → Γ'.find (svV y) = Γ.find (svV y)

theorem SameT.trans {k k' : Nat} {Γ Γ' Γ'' : TEnv} (h : SameT k Γ Γ') (h' : SameT k' Γ' Γ'') (hk : k ≤ k') : SameT k Γ Γ'' :=
  fun y hy => (h' y (Nat.lt_of_lt_of_le hy hk)).trans (h y hy)
theorem sameT_cons (Γ : TEnv) (k : Nat) (t : RTy) : SameT k Γ ((svV k, t) :: Γ) := fun y hy => by
  rw [TEnv.find_cons, beq_false_of_ne (svV_ne (Nat.ne_of_gt hy))]; rfl
theorem findT_hd (Γ : TEnv) (k : Nat) (t : RTy) : TEnv.find ((svV k, t) :: Γ) (svV k) = some t := by
  rw [TEnv.find_cons, beq_self_eq_true]; rfl

theorem InvT.mono {T : List Nat} {k k' : Nat} {Γ Γ' : TEnv} (h : InvT T k Γ) (hs : SameT k Γ Γ') (hk : k ≤ k') : InvT T k' Γ' :=
  fun i hi => ⟨Nat.lt_of_lt_of_le (h i hi).1 hk, (hs _ (h i hi).1).trans (h i hi).2⟩

theorem InvT.snoc {T : List Nat} {k x : Nat} {Γ : TEnv} (h : InvT T k Γ) (hx : x < k) (hf : Γ.find (svV x) = some .obj) :
    InvT (T ++ [x]) k Γ := fun i hi => by
  rw [List.length_append] at hi
  simp only [List.length_cons, List.length_nil] at hi
  by_cases h1 : i < T.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left h1, ← List.getD_eq_getElem?_getD]; exact h i h1
  · have : i = T.length := by omega
    subst this
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    exact ⟨hx, hf⟩

/-- A call in the code of a term. -/
theorem gd_op (hP : TgS P) {f : Name} {xs : List Nat} {k n : Nat} {b : Bool} {ty : Expr} {Γ : TEnv} {L : List FVarId} {K : JAr}
    {c : Code .impure} (hf : sgN (uszRen f) = some (xs.length, b))
    (hx : ∀ x ∈ xs, Γ.find (svV x) = some .obj) (ht : rtyOf (uszT ty) = .ok (if b then .u 8 else .obj))
    (hc : Gd P Pp ((svV k, if b then .u 8 else .obj) :: Γ) L (K.off [svV k]) n (cF c)) :
    Gd P Pp Γ L K (1 + n) (cF (.let (svLet k (.fap f (xs.map fun x => .fvar (svV x)).toArray) ty) c)) := by
  rw [cF_let fun _ _ h => by cases h]
  refine .let ((hP _ _ _ hf).val (h := by rfl) (allObj_iff.2 fun a ha => ?_) (by simp)) ht (fun _ _ _ h => by cases h) rfl
    (Nat.le_refl _) hc
  simp only [List.mem_map] at ha
  obtain ⟨x, hx', rfl⟩ := ha
  exact hx x hx'

theorem ty_tobj : rtyOf (uszT strTy) = .ok .obj := by rw [uszT_tobj]; rfl

/-- **The code of a term**, before code `C` that meets the conditions. -/
theorem gd_tm (hP : TgS P) {L : List FVarId} : ∀ (t : Tm) {T : List Nat} {k n : Nat} {Γ : TEnv} {K : JAr}
    {C : Nat → Nat → Code .impure}, tmOK T.length t = true → InvT T k Γ →
    (∀ Γ' K' k' x, k ≤ k' → SameT k Γ Γ' → x < k' → Γ'.find (svV x) = some .obj → Gd P Pp Γ' L K' n (cF (C x k'))) →
    Gd P Pp Γ L K (t.cnt + n) (cF (t.code T k C))
  | .v i, T, k, n, Γ, K, C, h, hI, hC => by
    obtain ⟨h1, h2⟩ := hI i (of_decide_eq_true h)
    rw [Tm.cnt, Nat.zero_add]
    exact hC Γ K k _ (Nat.le_refl _) (fun _ _ => rfl) h1 h2
  | .n m, T, k, n, Γ, K, C, h, hI, hC => by
    have hm : m < 2 ^ 63 := of_decide_eq_true h
    rw [Tm.code, cF_let (v := .lit (.nat m)) (fun _ _ h => by cases h), Tm.cnt]
    refine .let (t := .obj) (by simp only [uszLV, valTy, if_pos hm]) ty_tobj (fun _ _ _ h => by cases h) rfl (Nat.zero_le _) ?_
    exact hC _ _ _ _ (Nat.le_succ _) (sameT_cons _ _ _) (Nat.lt_succ_self _) (findT_hd _ _ _)
  | .o1 f a, T, k, n, Γ, K, C, h, hI, hC => by
    simp only [tmOK, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [Tm.code, Tm.cnt, Nat.add_assoc]
    refine gd_tm hP a h.2 hI fun Γ1 K1 k1 x h1 s1 hx1 hx => ?_
    refine gd_op hP (xs := [x]) h.1 (by simpa using hx) ty_tobj ?_
    exact hC _ _ _ _ (by omega) (s1.trans (sameT_cons _ _ _) h1) (Nat.lt_succ_self _) (findT_hd _ _ _)
  | .o2 f a b, T, k, n, Γ, K, C, h, hI, hC => by
    simp only [tmOK, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [Tm.code, Tm.cnt, Nat.add_assoc, Nat.add_assoc]
    refine gd_tm hP a h.2.1 hI fun Γ1 K1 k1 x h1 s1 hx1 hx => ?_
    refine gd_tm hP b h.2.2 (hI.mono s1 h1) fun Γ2 K2 k2 y h2 s2 hy1 hy => ?_
    refine gd_op hP (xs := [x, y]) h.1 (by simpa using ⟨(s2 _ hx1).trans hx, hy⟩) ty_tobj ?_
    exact hC _ _ _ _ (by omega) ((s1.trans s2 h1).trans (sameT_cons _ _ _) (by omega)) (Nat.lt_succ_self _) (findT_hd _ _ _)
  | .o3 f a b c, T, k, n, Γ, K, C, h, hI, hC => by
    simp only [tmOK, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [Tm.code, Tm.cnt, Nat.add_assoc, Nat.add_assoc, Nat.add_assoc]
    refine gd_tm hP a h.2.1 hI fun Γ1 K1 k1 x h1 s1 hx1 hx => ?_
    refine gd_tm hP b h.2.2.1 (hI.mono s1 h1) fun Γ2 K2 k2 y h2 s2 hy1 hy => ?_
    refine gd_tm hP c h.2.2.2 (hI.mono (s1.trans s2 h1) (by omega)) fun Γ3 K3 k3 z h3 s3 hz1 hz => ?_
    refine gd_op hP (xs := [x, y, z]) h.1
      (by simpa using ⟨(s3 _ (by omega)).trans ((s2 _ hx1).trans hx), (s3 _ hy1).trans hy, hz⟩) ty_tobj ?_
    exact hC _ _ _ _ (by omega) (((s1.trans s2 h1).trans s3 (by omega)).trans (sameT_cons _ _ _) (by omega))
      (Nat.lt_succ_self _) (findT_hd _ _ _)

/-! ## Bodies -/

/-- A `cases` with two alternatives. -/
theorem gd_two {tn : Name} {t : Expr} {x : FVarId} {a b : Alt .impure} {Γ : TEnv} {L : List FVarId} {K : JAr} {n m : Nat} {u : RTy}
    (hx : Γ.find x = some u) (hu : u = .obj ∨ u = .u 8) (ha : ctorTag? a = some 0) (hb : ctorTag? b = some 1)
    (h1 : Gd P Pp Γ L K n (cF a.getCode)) (h2 : Gd P Pp Γ L K m (cF b.getCode)) :
    Gd P Pp Γ L K (n + m) (cF (.cases (.mk tn t x #[a, b]))) := by
  obtain ⟨as, he, has⟩ := cF_cases tn t x #[a, b]
  simp only [List.map_cons, List.map_nil] at has
  rw [he]
  have hg : Gd P Pp Γ L K (as.toList.map fun a => (workC a.getCode).length).sum (.cases (.mk tn t x as)) := by
    refine .cases _ ?_ ?_ ?_ ?_
    · rw [hx, has]
      rcases hu with rfl | rfl <;> simp [tagsB, altWith_tag, ha, hb]
    · rw [has]; simp [altWith_tag, ha, hb]
    · rw [has]; simp [tagNB, altWith_tag, ha, hb]
    · rw [has]
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, altWith_code]
      exact ⟨⟨h1.ty, h1.pap, h1.dist, h1.lbl, h1.sq, h1.ar, Nat.le_refl _⟩, ⟨h2.ty, h2.pap, h2.dist, h2.lbl, h2.sq, h2.ar, Nat.le_refl _⟩⟩
  refine hg.mono ?_
  rw [has]
  simp only [List.map_cons, List.map_nil, altWith_code, List.sum_cons, List.sum_nil, Nat.add_zero]
  exact Nat.add_le_add h1.work h2.work

/-- **The code of a body** meets the conditions. -/
theorem gd_bd (hP : TgS P) {L : List FVarId} : ∀ (b : Bd) {T : List Nat} {k : Nat} {Γ : TEnv} {K : JAr},
    bdOK T.length b = true → InvT T k Γ → Gd P Pp Γ L K b.cnt (cF (b.code T k))
  | .ret t, T, k, Γ, K, h, hI => by
    rw [Bd.code, Bd.cnt]
    refine gd_tm hP t (n := 0) h hI fun Γ' K' k' x _ _ _ hx => ?_
    rw [cF_ret]; exact .ret hx
  | .ifb f a b yes no, T, k, Γ, K, h, hI => by
    simp only [bdOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hf, ha, hb, hy, hn⟩ := h
    rw [Bd.code, Bd.cnt, show a.cnt + b.cnt + 1 + yes.cnt + no.cnt = a.cnt + (b.cnt + (1 + (no.cnt + yes.cnt))) by omega]
    refine gd_tm hP a ha hI fun Γ1 K1 k1 x h1 s1 hx1 hx => ?_
    refine gd_tm hP b hb (hI.mono s1 h1) fun Γ2 K2 k2 y h2 s2 hy1 hy' => ?_
    refine gd_op hP (xs := [x, y]) hf (by simpa using ⟨(s2 _ hx1).trans hx, hy'⟩) ty_u8 ?_
    have hI' := fun m (hm : k2 < m) => hI.mono (k' := m) ((s1.trans s2 h1).trans (sameT_cons Γ2 k2 (.u 8)) (by omega)) (by omega)
    exact gd_two (findT_hd _ _ _) (.inr rfl) rfl rfl (gd_bd hP no hn (hI' _ (by omega))) (gd_bd hP yes hy (hI' _ (by omega)))
  | .lt t b, T, k, Γ, K, h, hI => by
    simp only [bdOK, Bool.and_eq_true] at h
    rw [Bd.code, Bd.cnt]
    refine gd_tm hP t h.1 hI fun Γ1 K1 k1 x h1 s1 hx1 hx => ?_
    exact gd_bd hP b (by simpa using h.2) ((hI.mono s1 h1).snoc hx1 hx)
  | .lst t no co, T, k, Γ, K, h, hI => by
    simp only [bdOK, Bool.and_eq_true] at h
    obtain ⟨ht, hn, hc⟩ := h
    rw [Bd.code, Bd.cnt, show t.cnt + 2 + no.cnt + co.cnt = t.cnt + (no.cnt + (1 + (1 + co.cnt))) by omega]
    refine gd_tm hP t ht hI fun Γ1 K1 k1 x h1 s1 hx1 hx => ?_
    refine gd_two hx (.inl rfl) rfl rfl (gd_bd hP no hn (hI.mono s1 (by omega))) ?_
    show Gd P Pp Γ1 L K1 _ (cF (.let (svLet k1 (.oproj 0 (svV x))) (.let (svLet (k1 + 1) (.oproj 1 (svV x))) _)))
    rw [cF_let (v := .oproj 0 (svV x)) (fun _ _ h => by cases h), cF_let (v := .oproj 1 (svV x)) (fun _ _ h => by cases h)]
    have s2 := (sameT_cons Γ1 k1 .obj).trans (sameT_cons _ (k1 + 1) .obj) (Nat.le_succ _)
    refine .let (t := .obj) ?_ ty_tobj (fun _ _ _ h => by cases h) rfl (Nat.zero_le _) ?_
    · show valTy P natPrimsC Γ1 (.oproj 0 (svV x)) = _
      unfold valTy; simp only [hx, if_true]
    refine .let (t := .obj) ?_ ty_tobj (fun _ _ _ h => by cases h) rfl (Nat.zero_le _) ?_
    · show valTy P natPrimsC ((svV k1, .obj) :: Γ1) (.oproj 1 (svV x)) = _
      unfold valTy; simp only [(sameT_cons Γ1 k1 .obj x hx1).trans hx, if_true]
    have hI2 := (hI.mono (k' := k1 + 2) (s1.trans s2 h1) (by omega)).snoc (x := k1) (by omega)
      ((sameT_cons _ (k1 + 1) .obj k1 (Nat.lt_succ_self _)).trans (findT_hd _ _ _))
    have hI3 := hI2.snoc (x := k1 + 1) (by omega) (findT_hd _ _ _)
    rw [List.append_assoc] at hI3
    exact gd_bd hP co (by simpa using hc) hI3

/-! ## The added functions satisfy the check -/

/-- The operations on numbers of the added functions. -/
theorem sgN_two : ∀ f ∈ [``Nat.add, ``Nat.sub, ``Nat.mul, ``Nat.div, ``Nat.mod, ``Nat.land, ``Nat.lor, ``Nat.xor, ``Nat.shiftLeft,
    ``Nat.shiftRight, ``ByteArray.push], sgN (uszRen f) = some (2, false) := by decide +kernel
theorem sgN_cmp : ∀ f ∈ [``Nat.decLt, ``Nat.decLe, ``Nat.decEq], sgN (uszRen f) = some (2, true) := by decide +kernel
theorem sgN_emp : sgN (uszRen ``ByteArray.emptyWithCapacity) = some (1, false) := by decide +kernel

theorem pow_lt {w : Nat} (h : w < 63) : 2 ^ w < 2 ^ 63 := Nat.pow_lt_pow_right (by decide) h

theorem pw_ok {w l : Nat} (h : w ≤ 64) : tmOK l (Bd.pw w) = true := by
  unfold Bd.pw
  split
  · exact decide_eq_true (pow_lt (by omega))
  · have h1 := pow_lt (w := w - 2) (by omega)
    simp only [Bd.mul, tmOK, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨sgN_two _ (by simp), h1, by decide⟩

theorem wrap_bdOK {w l : Nat} {t : Tm} (h : w ≤ 64) (ht : tmOK l t = true) : bdOK l (Bd.wrap w l t) = true := by
  unfold Bd.wrap
  have hm := sgN_two ``Nat.mod (by simp)
  split
  · simp only [Bd.mod, bdOK, tmOK, ht, pw_ok h, hm]; rfl
  · have h1 := pow_lt (w := w - 2) (by omega)
    simp only [bdOK, tmOK, ht, Bd.mod, pw_ok h, hm, sgN_cmp ``Nat.decLt (by simp), h1, Nat.lt_succ_self, decide_true, Bool.and_self]

theorem word_bdOK {w : Nat} (h : w ≤ 64) : ∀ e ∈ wordOps w, bdOK e.2.1 e.2.2 = true := by
  have hn : System.Platform.numBits ≤ 64 := by have := System.Platform.numBits_eq; omega
  have hw : w < 2 ^ 63 := Nat.lt_of_le_of_lt h (by decide)
  have h2 := fun f hf => sgN_two f hf
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at h2
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, -⟩ := h2
  simp only [wordOps, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  and_intros <;> refine wrap_bdOK (by omega) ?_ <;>
    simp only [Bd.add, Bd.sub, Bd.mul, Bd.div, Bd.mod, tmOK, pw_ok h, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, hw, decide_true,
      Bool.and_self, Nat.lt_succ_self, Nat.zero_lt_succ, Nat.succ_lt_succ_iff]

theorem str_bdOK : ∀ e ∈ strOps ++ loopFns, bdOK e.2.1 e.2.2 = true := by decide +kernel
theorem box_bdOK : ∀ f ∈ cmpNs, bdOK 2 (Bd.box f) = true := by decide +kernel

/-- **Each added function satisfies the check.** -/
theorem fns_bdOK : ∀ e ∈ strFns, bdOK e.2.1 e.2.2 = true := by
  intro e he
  simp only [strFns, List.mem_append, List.mem_map] at he
  rcases he with ((⟨e, he, rfl⟩ | he) | ⟨f, hf, rfl⟩) | ⟨e, he, rfl⟩
  · exact str_bdOK e (List.mem_append_left _ he)
  · exact str_bdOK e (List.mem_append_right _ he)
  · exact box_bdOK f hf
  · simp only [wordFns, List.mem_flatMap, List.mem_map] at he
    obtain ⟨⟨ty, w⟩, h1, ⟨op, ar, b⟩, h2, rfl⟩ := he
    refine word_bdOK ?_ _ h2
    have := System.Platform.numBits_eq
    simp only [wordTys, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h1
    omega

/-- The function of a string literal satisfies the check. -/
theorem lit_bdOK (bs : List Nat) (h : ∀ b ∈ bs, b < 256) (hl : bs.length < 2 ^ 63) : bdOK 0 (.ret (Bd.lit bs)) = true := by
  have key : ∀ (bs : List Nat) (t : Tm), (∀ b ∈ bs, b < 256) → tmOK 0 t = true →
      tmOK 0 (bs.foldl (fun t b => Bd.push t (Bd.n b)) t) = true := by
    intro bs
    induction bs with
    | nil => exact fun _ _ h => h
    | cons b bs ih =>
      intro t h ht
      rw [List.foldl_cons]
      refine ih _ (fun c hc => h c (List.mem_cons_of_mem _ hc)) ?_
      have hb : b < 2 ^ 63 := Nat.lt_trans (h b List.mem_cons_self) (by decide)
      simp only [Bd.push, Bd.n, tmOK, ht, hb, sgN_two ``ByteArray.push (by simp), decide_true, Bool.and_self]
  refine key bs _ h ?_
  simp only [Bd.n, tmOK, sgN_emp, hl, decide_true, Bool.and_self]

theorem lit_cnt (bs : List Nat) : (Bd.ret (Bd.lit bs)).cnt = 2 * bs.length + 2 := by
  have key : ∀ (bs : List Nat) (t : Tm), (bs.foldl (fun t b => Bd.push t (Bd.n b)) t).cnt = 2 * bs.length + t.cnt := by
    intro bs
    induction bs with
    | nil => intro t; simp
    | cons b bs ih => intro t; rw [List.foldl_cons, ih]; simp only [Bd.push, Bd.n, Tm.cnt, List.length_cons]; omega
  rw [Bd.cnt, Bd.lit, key]; rfl

/-! ## A declaration -/

/-- **What the class asks of a declaration** after the passes; `n`: a bound on its size. -/
structure DGd (P : IProg) (Pp : Name → Prop) (n : Nat) (d : Decl .impure) : Prop where
  par : d.params.toList.all (fun p => isObjTy p.type) = true
  res : isObjTy d.type = true
  code : ∃ b, d.value = .code b ∧ Gd P Pp (tParams [] (declParams d)) [] .nil n b

theorem isObj_tobj : isObjTy strTy = true := rfl

theorem gd_bdDecl (hP : TgS P) {f : Name} {ar : Nat} {b : Bd} (h : bdOK ar b = true) :
    DGd P Pp b.cnt (apD (uszD (bdDecl f ar b))) := by
  have hv : (uszD (bdDecl f ar b)).value = .code (uszK (b.code (List.range ar) ar)) := rfl
  have he : apD (uszD (bdDecl f ar b)) = { uszD (bdDecl f ar b) with value := .code (cF (b.code (List.range ar) ar)) } := by
    unfold apD; rw [hv]; rfl
  rw [he]
  refine ⟨?_, ?_, _, rfl, ?_⟩
  · rw [List.all_eq_true]
    intro p hp
    simp only [uszD, bdDecl, List.map_toArray, List.mem_map, List.map_map] at hp
    obtain ⟨i, -, rfl⟩ := hp
    show isObjTy (uszT strTy) = true
    rw [uszT_tobj]; rfl
  · show isObjTy (uszT strTy) = true
    rw [uszT_tobj]; rfl
  · refine gd_bd hP b (by rw [List.length_range]; exact h) fun i hi => ?_
    rw [List.length_range] at hi
    have e : (List.range ar).getD i 0 = i := by simp [List.getD_eq_getElem?_getD, hi]
    rw [e]
    refine ⟨hi, ?_⟩
    rw [tParams_find, if_pos]
    simp only [declParams, uszD, bdDecl, List.map_toArray, List.map_map, List.mem_map]
    exact ⟨i, List.mem_range.2 hi, rfl⟩

/-! ## The functions of the pass for `USize` -/

section
variable {Γ : TEnv} {L : List FVarId} {K : JAr} {n m : Nat} {c : Code .impure}

theorem u_lit {i k : Nat} (hk : k < 2 ^ 63) (h : Gd P Pp ((uszV i, .obj) :: Γ) L (K.off [uszV i]) n c) :
    Gd P Pp Γ L K (0 + n) (.let (uszLet i (.lit (.nat k))) c) :=
  .let (t := .obj) (by simp only [uszLet, valTy, if_pos hk]) rfl (fun _ _ _ h => by cases h) rfl (Nat.zero_le _) h

theorem u_op (hP : TgS P) {f : Name} {i j k : Nat} {b : Bool} {ty : Expr} (hf : sgN f = some (2, b))
    (ht : rtyOf ty = .ok (if b then .u 8 else .obj)) (hi : Γ.find (uszV i) = some .obj) (hj : Γ.find (uszV j) = some .obj)
    (h : Gd P Pp ((uszV k, if b then .u 8 else .obj) :: Γ) L (K.off [uszV k]) n c) :
    Gd P Pp Γ L K (1 + n) (.let (uszLet k (uszOp f i j) ty) c) :=
  .let ((hP _ _ _ hf).val (h := by rfl) (allObj_iff.2 (by simp [argTy, hi, hj])) rfl) ht (fun _ _ _ h => by cases h) rfl
    (Nat.le_refl _) h

theorem u_if {x : Nat} {no yes : Code .impure} (hx : Γ.find (uszV x) = some (.u 8)) (h1 : Gd P Pp Γ L K n no)
    (h2 : Gd P Pp Γ L K m yes) : Gd P Pp Γ L K (n + m) (uszIf x no yes) := by
  have hg : Gd P Pp Γ L K ((#[Alt.ctorAlt { name := ``Bool.false, cidx := 0, size := 0, usize := 0, ssize := 0 } no,
      .ctorAlt { name := ``Bool.true, cidx := 1, size := 0, usize := 0, ssize := 0 } yes] : Array (Alt .impure)).toList.map
        fun a => (workC a.getCode).length).sum (uszIf x no yes) := by
    refine .cases _ (by rw [hx]; rfl) (by simp [ctorTag?]) (by simp [tagNB, ctorTag?]) ?_
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨⟨h1.ty, h1.pap, h1.dist, h1.lbl, h1.sq, h1.ar, Nat.le_refl _⟩, ⟨h2.ty, h2.pap, h2.dist, h2.lbl, h2.sq, h2.ar, Nat.le_refl _⟩⟩
  refine hg.mono ?_
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  exact Nat.add_le_add h1.work h2.work

end

/-- The variables in scope. -/
local macro "fd" : tactic => `(tactic| simp [TEnv.find_cons, uszV, tParams, TEnv.find])

theorem uszQ_lt : uszQ < 2 ^ 63 := by
  have := System.Platform.numBits_eq
  exact pow_lt (by omega)

theorem sgN_ops : sgN ``Nat.add = some (2, false) ∧ sgN ``Nat.sub = some (2, false) ∧ sgN ``Nat.mul = some (2, false) ∧
    sgN ``Nat.mod = some (2, false) ∧ sgN ``Array.size = some (2, false) ∧ sgN ``Nat.decLt = some (2, true) ∧
    sgN ``Nat.decLe = some (2, true) := by decide +kernel

theorem gd_wrap (hP : TgS P) {x i : Nat} (hx : x < i) {Γ : TEnv} {L : List FVarId} {K : JAr} (h : Γ.find (uszV x) = some .obj) :
    Gd P Pp Γ L K 4 (uszWrap x i) := by
  obtain ⟨-, -, h3, h4, -, h6, -⟩ := sgN_ops
  have ne : ∀ {j : Nat} {t : RTy} {Γ : TEnv} {y : Nat}, y < j → Γ.find (uszV y) = some .obj →
      TEnv.find ((uszV j, t) :: Γ) (uszV y) = some .obj := fun hy h => by
    rw [TEnv.find_cons, beq_false_of_ne (by simp [uszV]; omega)]; exact h
  have hd : ∀ {j : Nat} {t : RTy} {Γ : TEnv}, TEnv.find ((uszV j, t) :: Γ) (uszV j) = some t := by
    intro j t Γ; rw [TEnv.find_cons, beq_self_eq_true]; rfl
  refine (u_lit uszQ_lt <| u_op hP h6 rfl (ne hx h) hd <| u_if hd (u_lit (by decide) <| u_op hP h3 rfl ?_ hd <|
    u_op hP h4 rfl ?_ hd <| .ret (n := 0) hd) (.ret (n := 0) ?_)).mono (by decide)
  · exact ne (by omega) (ne (by omega) hd)
  · exact ne (by omega) (ne (by omega) (ne (by omega) (ne (by omega) h)))
  · exact ne (by omega) (ne (by omega) h)

theorem gd_slow (hP : TgS P) {a b q i : Nat} (ha : a < i) (hb : b < i) (hq : q < i) {Γ : TEnv} {L : List FVarId} {K : JAr}
    (h1 : Γ.find (uszV a) = some .obj) (h2 : Γ.find (uszV b) = some .obj) (h3 : Γ.find (uszV q) = some .obj) :
    Gd P Pp Γ L K 4 (uszSubSlow a b q i) := by
  obtain ⟨t1, t2, t3, t4, -, -, -⟩ := sgN_ops
  have ne : ∀ {j : Nat} {t : RTy} {Γ : TEnv} {y : Nat}, y < j → Γ.find (uszV y) = some .obj →
      TEnv.find ((uszV j, t) :: Γ) (uszV y) = some .obj := fun hy h => by
    rw [TEnv.find_cons, beq_false_of_ne (by simp [uszV]; omega)]; exact h
  have hd : ∀ {j : Nat} {t : RTy} {Γ : TEnv}, TEnv.find ((uszV j, t) :: Γ) (uszV j) = some t := by
    intro j t Γ; rw [TEnv.find_cons, beq_self_eq_true]; rfl
  refine (u_lit (by decide) <| u_op hP t3 rfl (ne hq h3) hd <| u_op hP t2 rfl hd (ne (by omega) (ne hb h2)) <|
    u_op hP t1 rfl (ne (by omega) (ne (by omega) (ne ha h1))) hd <| u_op hP t4 rfl hd ?_ <| .ret (n := 0) hd).mono (by decide)
  exact ne (by omega) (ne (by omega) hd)

/-- **The functions of the pass for `USize`** meet the conditions. -/
theorem gd_usz (hP : TgS P) : ∀ d ∈ uszFns, DGd P Pp 20 (apD d) := by
  obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := sgN_ops
  have hap : ∀ (i : Nat) (qs : List Nat) (b : Code .impure), apC b = b → apD (uszDecl i qs b) = uszDecl i qs b := fun i qs b h => by
    unfold apD uszDecl; dsimp only; rw [h]
  have mk : ∀ (i : Nat) (qs : List Nat) (b : Code .impure), apC b = b →
      Gd P Pp (tParams [] (qs.map uszV)) [] .nil 20 b → DGd P Pp 20 (apD (uszDecl i qs b)) := fun i qs b h hg => by
    rw [hap i qs b h]
    refine ⟨?_, rfl, b, rfl, ?_⟩
    · rw [List.all_eq_true]
      intro p hp
      simp only [uszDecl, List.mem_map] at hp
      obtain ⟨_, -, rfl⟩ := hp; rfl
    · have : declParams (uszDecl i qs b) = qs.map uszV := by simp [declParams, uszDecl, uszPar, Function.comp_def]
      rw [this]; exact hg
  simp only [uszFns, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨mk _ _ _ rfl ?_, mk _ _ _ rfl ?_, mk _ _ _ rfl ?_, mk _ _ _ rfl ?_, mk _ _ _ rfl ?_⟩
  · exact (gd_wrap hP (by decide) (by fd)).mono (by decide)
  · exact (u_op hP t1 rfl (by fd) (by fd) (gd_wrap hP (by decide) (by fd))).mono (by decide)
  · exact (u_op hP t3 rfl (by fd) (by fd) (gd_wrap hP (by decide) (by fd))).mono (by decide)
  · refine (u_lit uszQ_lt <| u_op hP t6 rfl (by fd) (by fd) <| u_if (by fd) (gd_slow hP (by decide) (by decide) (by decide)
      (by fd) (by fd) (by fd)) <| u_op hP t7 rfl (by fd) (by fd) <| u_if (by fd) (gd_slow hP (by decide) (by decide) (by decide)
      (by fd) (by fd) (by fd)) <| u_op hP t2 rfl (by fd) (by fd) <| .ret (n := 0) (by fd)).mono (by decide)
  · exact (u_op hP t5 rfl (by fd) (by fd) (gd_wrap hP (by decide) (by fd))).mono (by decide)

end PureVeir.Proof.RcMain.Gate
