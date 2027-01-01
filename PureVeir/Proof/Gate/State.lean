module

public import PureVeir.Proof.Gate.Judg
import all PureVeir.Compiler.RC
import all PureVeir.Compiler.RCBorrow
import all Lean.Compiler.LCNF.Basic

/-!
# The state of the ownership check in step with the pass

`St tk Y Γ T Δ O W`: the pass holds one reference for each variable of `Δ` (no repetitions, objects, not
borrowed). The check has the variables of `Δ` that are no token variables in `O`, up to the order, and the
token variables of `Δ` in `W`.

`CtxOK`: the context of the pass (borrowed variables, join points) and that of the check agree, and the
budget has what a `return` of a borrowed variable and a jump need.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Gate

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler
open PureVeir.Proof.RcMain.Live.Bor (rdB pfT stepO lbC initK)
open PureVeir.Proof.RcMain.Live.Reu (Sp spOf rdV stepZ ownB JCtx ctxK crJ ownJ tokJ)

variable {Cs Bs : List Name} {Pg : IProg} {F : Name → List Bool} {io tk : FVarId → Bool}
  {Y Yp : List FVarId} {sp : Name → Option Sp} {K : JCtx} {JT : JTok} {Γ : TEnv} {T : List (FVarId × Nat)}

/-- The variables that are no token variables. -/
def nt (tk : FVarId → Bool) (l : List FVarId) : List FVarId := l.filter fun x => !tk x

theorem mem_nt {l : List FVarId} {x : FVarId} : x ∈ nt tk l ↔ x ∈ l ∧ tk x = false := by
  unfold nt; rw [List.mem_filter]; simp

theorem nt_append (a b : List FVarId) : nt tk (a ++ b) = nt tk a ++ nt tk b := List.filter_append ..

theorem nt_self {l : List FVarId} (h : ∀ x ∈ l, tk x = false) : nt tk l = l :=
  List.filter_eq_self.2 fun x hx => by rw [h x hx]; rfl

/-- The token variables in scope that are in `Δ`. -/
def tin (T : List (FVarId × Nat)) (Δ : List FVarId) : List (FVarId × Nat) := T.filter fun p => Δ.contains p.1

theorem mem_tin {Δ : List FVarId} {p : FVarId × Nat} : p ∈ tin T Δ ↔ p ∈ T ∧ p.1 ∈ Δ := by
  unfold tin; rw [List.mem_filter, List.contains_iff_mem]

structure St (tk : FVarId → Bool) (Y : List FVarId) (Γ : TEnv) (T : List (FVarId × Nat)) (Δ O : List FVarId)
    (W : List (FVarId × Nat)) : Prop where
  nd : Δ.Nodup
  obj : ∀ x ∈ Δ, Γ.find x = some .obj
  dis : ∀ x ∈ Δ, x ∉ Y
  tok : ∀ x ∈ Δ, tk x = true → x ∈ T.map Prod.fst
  tnd : (T.map Prod.fst).Nodup
  ttk : ∀ p ∈ T, tk p.1 = true
  tob : ∀ p ∈ T, Γ.find p.1 = some .obj
  own : O.Perm (nt tk Δ)
  wp : W.Perm (tin T Δ)

variable {Δ O : List FVarId} {W : List (FVarId × Nat)}

theorem nodup_of_keys : ∀ {T : List (FVarId × Nat)}, (T.map Prod.fst).Nodup → T.Nodup
  | [], _ => List.nodup_nil
  | p :: T, h => by
    rw [List.map_cons, List.nodup_cons] at h
    exact List.nodup_cons.2 ⟨fun hp => h.1 (List.mem_map.2 ⟨p, hp, rfl⟩), nodup_of_keys h.2⟩

theorem key_unique : ∀ {T : List (FVarId × Nat)}, (T.map Prod.fst).Nodup → ∀ {p q : FVarId × Nat}, p ∈ T → q ∈ T →
    p.1 = q.1 → p = q
  | [], _, _, _, h, _, _ => by cases h
  | r :: T, h, p, q, hp, hq, e => by
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.1 hp with hp' | hp' <;> rcases List.mem_cons.1 hq with hq' | hq'
    · rw [hp', hq']
    · exact absurd (List.mem_map.2 ⟨q, hq', by rw [← e, hp']⟩) h.1
    · exact absurd (List.mem_map.2 ⟨p, hp', by rw [e, hq']⟩) h.1
    · exact key_unique h.2 hp' hq' e

theorem tin_congr {Δ Δ' : List FVarId} (h : ∀ p ∈ T, p.1 ∈ Δ ↔ p.1 ∈ Δ') : tin T Δ = tin T Δ' :=
  List.filter_congr fun p hp => by
    rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem]; exact h p hp

/-- The tokens of `Δ` in `T` are those of `Δ'` in a part `Tb` of `T`. -/
theorem tin_sub {Tb : List (FVarId × Nat)} (hs : SubT Tb T) (hn : (T.map Prod.fst).Nodup) {Δ Δ' : List FVarId}
    (h : ∀ p ∈ T, p.1 ∈ Δ ↔ p.1 ∈ Δ' ∧ p.1 ∈ Tb.map Prod.fst) : (tin T Δ).Perm (tin Tb Δ') := by
  have hTb : Tb.Nodup := nodup_of_keys (hs.nodup hn)
  refine (List.perm_ext_iff_of_nodup ((nodup_of_keys hn).filter _) (hTb.filter _)).2 fun p => ?_
  change p ∈ tin T Δ ↔ p ∈ tin Tb Δ'
  rw [mem_tin, mem_tin]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨h3, h4⟩ := (h p h1).1 h2
    obtain ⟨q, hq, e⟩ := List.mem_map.1 h4
    exact ⟨key_unique hn (hs.subset q hq) h1 e ▸ hq, h3⟩
  · rintro ⟨h1, h2⟩
    exact ⟨hs.subset p h1, (h p (hs.subset p h1)).2 ⟨h2, List.mem_map.2 ⟨p, h1, rfl⟩⟩⟩

theorem St.perm {Δ' : List FVarId} (h : St tk Y Γ T Δ O W) (hp : Δ.Perm Δ') : St tk Y Γ T Δ' O W where
  nd := hp.nodup_iff.1 h.nd
  obj x hx := h.obj x (hp.symm.subset hx)
  dis x hx := h.dis x (hp.symm.subset hx)
  tok x hx := h.tok x (hp.symm.subset hx)
  tnd := h.tnd
  ttk := h.ttk
  tob := h.tob
  own := h.own.trans (hp.filter _)
  wp := by rw [← tin_congr fun p _ => hp.mem_iff]; exact h.wp

theorem St.memO (h : St tk Y Γ T Δ O W) {x : FVarId} (hx : x ∈ Δ) (ht : tk x = false) : x ∈ O :=
  h.own.symm.subset (mem_nt.2 ⟨hx, ht⟩)

theorem St.ofO (h : St tk Y Γ T Δ O W) {x : FVarId} (hx : x ∈ O) : x ∈ Δ ∧ tk x = false :=
  mem_nt.1 (h.own.subset hx)

theorem St.ofW (h : St tk Y Γ T Δ O W) {x : FVarId} (hx : x ∈ W.map Prod.fst) :
    x ∈ Δ ∧ x ∈ T.map Prod.fst ∧ tk x = true := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
  obtain ⟨h1, h2⟩ := mem_tin.1 (h.wp.subset hp)
  exact ⟨h2, List.mem_map.2 ⟨p, h1, rfl⟩, h.ttk p h1⟩

theorem St.wnd (h : St tk Y Γ T Δ O W) : (W.map Prod.fst).Nodup :=
  (h.wp.map _).nodup_iff.2 (h.tnd.sublist ((List.filter_sublist).map _))

/-- A variable not in scope is in no part of the state. -/
theorem St.fresh (h : St tk Y Γ T Δ O W) {y : FVarId} (hy : Γ.find y = none) :
    y ∉ Δ ∧ y ∉ O ∧ y ∉ W.map Prod.fst ∧ y ∉ T.map Prod.fst := by
  have h1 : y ∉ Δ := fun hx => by have := h.obj y hx; rw [hy] at this; cases this
  refine ⟨h1, fun hx => h1 (h.ofO hx).1, fun hx => h1 (h.ofW hx).1, fun hx => ?_⟩
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
  have := h.tob p hp; rw [hy] at this; cases this

/-! ## The decrements of the pass -/

theorem ownB_decs {k : Code .impure} {δ : Nat} : ∀ (l : List FVarId) {O V : List FVarId} {W : List (FVarId × Nat)}
    {Z : List (FVarId × FVarId × Nat)} {σ : Nat}, St tk Y Γ T (l ++ Δ) O W → (∀ x ∈ V, Γ.find x ≠ none) →
    (∀ O' V' W' Z' σ', σ ≤ σ' → (∀ x ∈ V', Γ.find x ≠ none) → St tk Y Γ T Δ O' W' →
      ownB Pg F Cs Bs sp Y K Γ O' V' W' Z' σ' δ k = true) →
    ownB Pg F Cs Bs sp Y K Γ O V W Z σ δ (RC.decs l k) = true
  | [], O, V, W, Z, σ, h, hV, hk => hk O V W Z σ (Nat.le_refl _) hV h
  | x :: l, O, V, W, Z, σ, h, hV, hk => by
    simp only [RC.decs]
    have hxl : x ∉ l ++ Δ := (List.nodup_cons.1 h.nd).1
    have hnd : (l ++ Δ).Nodup := (List.nodup_cons.1 h.nd).2
    have hx : Γ.find x = some .obj := h.obj x List.mem_cons_self
    cases ht : tk x with
    | false =>
      have hxT : x ∉ T.map Prod.fst := fun h1 => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h1
        rw [h.ttk p hp] at ht; cases ht
      have e : nt tk (x :: (l ++ Δ)) = x :: nt tk (l ++ Δ) := List.filter_cons_of_pos (by simp [ht])
      refine ownB_dec hx (fun h1 => hxT (h.ofW h1).2.1) (O' := nt tk (l ++ Δ)) (e ▸ h.own) fun O₁ hO₁ => ?_
      refine ownB_decs l ⟨hnd, fun z hz => h.obj z (List.mem_cons_of_mem _ hz),
        fun z hz => h.dis z (List.mem_cons_of_mem _ hz), fun z hz => h.tok z (List.mem_cons_of_mem _ hz),
        h.tnd, h.ttk, h.tob, hO₁, ?_⟩ (by simp) fun O' V' W' Z' σ' hσ => hk O' V' W' Z' σ' (by omega)
      refine h.wp.trans (.of_eq (tin_congr fun p hp => ?_))
      refine ⟨fun h1 => (List.mem_cons.1 h1).resolve_left fun e => hxT (e ▸ List.mem_map.2 ⟨p, hp, rfl⟩),
        List.mem_cons_of_mem _⟩
    | true =>
      obtain ⟨p, hp, hpx⟩ := List.mem_map.1 (h.tok x List.mem_cons_self ht)
      obtain ⟨x', n⟩ := p
      obtain rfl : x' = x := hpx
      have hw : (x', n) ∈ W := h.wp.symm.subset (mem_tin.2 ⟨hp, List.mem_cons_self⟩)
      have e : nt tk (x' :: (l ++ Δ)) = nt tk (l ++ Δ) := List.filter_cons_of_neg (by simp [ht])
      refine ownB_decTok hx h.wnd hw ?_
      refine ownB_decs l ⟨hnd, fun z hz => h.obj z (List.mem_cons_of_mem _ hz),
        fun z hz => h.dis z (List.mem_cons_of_mem _ hz), fun z hz => h.tok z (List.mem_cons_of_mem _ hz),
        h.tnd, h.ttk, h.tob, e ▸ h.own, ?_⟩ (by simp) hk
      have hTn := nodup_of_keys h.tnd
      have h1 : (tin T (x' :: (l ++ Δ))).Perm ((x', n) :: tin T (l ++ Δ)) := by
        refine (List.perm_ext_iff_of_nodup (hTn.filter _) (List.nodup_cons.2
          ⟨fun h1 => hxl (mem_tin.1 h1).2, hTn.filter _⟩)).2 fun q => ?_
        change q ∈ tin T (x' :: (l ++ Δ)) ↔ _
        rw [mem_tin, List.mem_cons, List.mem_cons, mem_tin]
        constructor
        · rintro ⟨h2, h3 | h3⟩
          · exact .inl (key_unique h.tnd h2 hp h3)
          · exact .inr ⟨h2, h3⟩
        · rintro (rfl | ⟨h2, h3⟩)
          · exact ⟨hp, .inl rfl⟩
          · exact ⟨h2, .inr h3⟩
      have := (h.wp.trans h1).erase (x', n)
      simpa using this

/-! ## The state after a `let` -/

theorem find_ext {y : FVarId} {t : RTy} (hy : Γ.find y = none) {x : FVarId} {u : RTy} (h : Γ.find x = some u) :
    TEnv.find ((y, t) :: Γ) x = some u := by
  rw [TEnv.find_cons]
  have : (y == x) = false := by
    simp only [beq_eq_false_iff_ne]; rintro rfl; rw [hy] at h; cases h
  rw [this]; exact h

theorem find_ne {y : FVarId} {t : RTy} {x : FVarId} (h : Γ.find x ≠ none) :
    TEnv.find ((y, t) :: Γ) x ≠ none := by
  rw [TEnv.find_cons]; split
  · simp
  · exact h

/-- The state with the scope extended. -/
theorem St.weaken (h : St tk Y Γ T Δ O W) {y : FVarId} {t : RTy} (hy : Γ.find y = none) :
    St tk Y ((y, t) :: Γ) T Δ O W :=
  ⟨h.nd, fun x hx => find_ext hy (h.obj x hx), h.dis, h.tok, h.tnd, h.ttk, fun p hp => find_ext hy (h.tob p hp),
    h.own, h.wp⟩

/-- The state after the consumed variables `cons`, no token variables, are gone. -/
theorem St.keep {Δ' O' : List FVarId} (h : St tk Y Γ T Δ O W) (hnd : Δ'.Nodup) (hs : ∀ x ∈ Δ', x ∈ Δ)
    (ht : ∀ x ∈ Δ, tk x = true → x ∈ Δ') (hO : O'.Perm (nt tk Δ')) : St tk Y Γ T Δ' O' W :=
  ⟨hnd, fun x hx => h.obj x (hs x hx), fun x hx => h.dis x (hs x hx), fun x hx => h.tok x (hs x hx),
    h.tnd, h.ttk, h.tob, hO, h.wp.trans (.of_eq (tin_congr fun p hp => ⟨fun h1 => ht _ h1 (h.ttk p hp), hs _⟩))⟩

/-- The state with a new owned variable, no token variable. -/
theorem St.push {O' : List FVarId} (h : St tk Y Γ T Δ O W) {y : FVarId} (hy : Γ.find y = none)
    (hty : tk y = false) (hyY : y ∉ Y) (hO : O'.Perm (y :: O)) : St tk Y ((y, .obj) :: Γ) T (y :: Δ) O' W := by
  obtain ⟨f1, f2, f3, f4⟩ := h.fresh hy
  have hw := h.weaken (t := .obj) hy
  refine ⟨List.nodup_cons.2 ⟨f1, h.nd⟩, fun x hx => ?_, fun x hx => ?_, fun x hx htx => ?_, h.tnd, h.ttk, hw.tob,
    ?_, ?_⟩
  · rcases List.mem_cons.1 hx with rfl | hx
    · rw [TEnv.find_cons]; simp
    · exact hw.obj x hx
  · rcases List.mem_cons.1 hx with rfl | hx
    · exact hyY
    · exact h.dis x hx
  · rcases List.mem_cons.1 hx with rfl | hx
    · rw [hty] at htx; cases htx
    · exact h.tok x hx htx
  · have e : nt tk (y :: Δ) = y :: nt tk Δ := List.filter_cons_of_pos (by simp [hty])
    rw [e]; exact hO.trans (h.own.cons y)
  · refine h.wp.trans (.of_eq (tin_congr fun p hp => ⟨List.mem_cons_of_mem _, fun h1 => ?_⟩))
    exact (List.mem_cons.1 h1).resolve_left fun e => f4 (e ▸ List.mem_map.2 ⟨p, hp, rfl⟩)

/-- The state with a new token variable. -/
theorem St.pushTok (h : St tk Y Γ T Δ O W) {y : FVarId} {n : Nat} (hy : Γ.find y = none) (hty : tk y = true)
    (hyY : y ∉ Y) : St tk Y ((y, .obj) :: Γ) ((y, n) :: T) (y :: Δ) O ((y, n) :: W) := by
  obtain ⟨f1, f2, f3, f4⟩ := h.fresh hy
  have hw := h.weaken (t := .obj) hy
  have h0 : TEnv.find ((y, .obj) :: Γ) y = some .obj := by rw [TEnv.find_cons]; simp
  refine ⟨List.nodup_cons.2 ⟨f1, h.nd⟩, fun x hx => ?_, fun x hx => ?_, fun x hx htx => ?_,
    List.nodup_cons.2 ⟨f4, h.tnd⟩, fun p hp => ?_, fun p hp => ?_, ?_, ?_⟩
  · rcases List.mem_cons.1 hx with rfl | hx
    · exact h0
    · exact hw.obj x hx
  · rcases List.mem_cons.1 hx with rfl | hx
    · exact hyY
    · exact h.dis x hx
  · rcases List.mem_cons.1 hx with rfl | hx
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (h.tok x hx htx)
  · rcases List.mem_cons.1 hp with rfl | hp
    · exact hty
    · exact h.ttk p hp
  · rcases List.mem_cons.1 hp with rfl | hp
    · exact h0
    · exact hw.tob p hp
  · have e : nt tk (y :: Δ) = nt tk Δ := List.filter_cons_of_neg (by simp [hty])
    rw [e]; exact h.own
  · have e : tin ((y, n) :: T) (y :: Δ) = (y, n) :: tin T (y :: Δ) :=
      List.filter_cons_of_pos (by simp)
    rw [e]
    refine List.Perm.cons _ (h.wp.trans (.of_eq (tin_congr fun p hp => ⟨List.mem_cons_of_mem _, fun h1 => ?_⟩)))
    exact (List.mem_cons.1 h1).resolve_left fun e => f4 (e ▸ List.mem_map.2 ⟨p, hp, rfl⟩)

/-- The state after the token variable `w` is used. -/
theorem St.useTok {T' : List (FVarId × Nat)} {Δ' O' : List FVarId} {w : FVarId} {n : Nat} (h : St tk Y Γ T Δ O W)
    (hT : T.Perm ((w, n) :: T')) (hw : w ∈ Δ) (hnd : Δ'.Nodup) (hs : ∀ x ∈ Δ', x ∈ Δ ∧ x ≠ w)
    (ht : ∀ x ∈ Δ, tk x = true → x ≠ w → x ∈ Δ') (hO : O'.Perm (nt tk Δ')) :
    (w, n) ∈ W ∧ St tk Y Γ T' Δ' O' (W.erase (w, n)) := by
  have hk := hT.map Prod.fst
  have hn := hk.nodup_iff.1 h.tnd
  rw [List.map_cons, List.nodup_cons] at hn
  have sub : ∀ p ∈ T', p ∈ T := fun p hp => hT.symm.subset (List.mem_cons_of_mem _ hp)
  have hwT : (w, n) ∈ T := hT.symm.subset List.mem_cons_self
  refine ⟨h.wp.symm.subset (mem_tin.2 ⟨hwT, hw⟩), hnd, fun x hx => h.obj x (hs x hx).1,
    fun x hx => h.dis x (hs x hx).1, fun x hx htx => ?_, hn.2, fun p hp => h.ttk p (sub p hp),
    fun p hp => h.tob p (sub p hp), hO, ?_⟩
  · have := hk.subset (h.tok x (hs x hx).1 htx)
    exact (List.mem_cons.1 this).resolve_left (hs x hx).2
  · have h1 : (tin T Δ).Perm ((w, n) :: tin T' Δ) := by
      have := hT.filter fun p => Δ.contains p.1
      rwa [List.filter_cons_of_pos (by simpa using hw)] at this
    have h2 := (h.wp.trans h1).erase (w, n)
    rw [List.erase_cons_head] at h2
    refine h2.trans (.of_eq (tin_congr fun p hp => ⟨fun h3 => ?_, fun h3 => (hs _ h3).1⟩))
    exact ht _ h3 (h.ttk p (sub p hp)) fun e => hn.1 (e ▸ List.mem_map.2 ⟨p, hp, rfl⟩)

/-! ## The contexts -/

/-- The context of the pass and that of the check agree. For the pass the owned variables of a join point are one
    list; the check has the token variables among them (all in `JT`) apart. -/
structure CtxOK (Pg : IProg) (F : Name → List Bool) (io tk : FVarId → Bool) (Y Yp : List FVarId) (C : RCB.CtxB)
    (K : JCtx) (JT : JTok) (Γ : TEnv) (σ δ : Nat) : Prop where
  isObj : C.isObj = io
  init : C.init = true
  projB : C.projB = true
  par : ∀ f fd, Pg.decl? f = some fd → C.params f = some (F f)
  par0 : ∀ f, Pg.decl? f = none → C.params f = none
  io : ∀ x, Γ.find x = some .obj → io x = true
  bor : ∀ x ∈ C.bor, x ∈ Y ∧ Γ.find x = some .obj
  jpFV : ∀ j, (nt tk (C.jpFV j)).Perm (ownJ K j)
  jpW : ∀ j, (tin (JT j) (C.jpFV j)).Perm (tokJ K j)
  jpNd : ∀ j, (C.jpFV j).Nodup
  jpObj : ∀ j, ∀ x ∈ C.jpFV j, ((tk x = true → x ∈ (JT j).map Prod.fst) ∧ x ∉ Y) ∧ Γ.find x = some .obj
  jpFl : ∀ j, ∀ b ∈ C.jpObj j, b = true
  cr1 : ∀ j, (crJ K j).length ≤ 1
  cr : ∀ j, (crJ K j).length + δ ≤ σ
  bud : ∀ x ∈ C.bor, x ∉ Yp → δ < σ

variable {C : RCB.CtxB} {σ δ : Nat}

/-- The free variables of the bodies of the join points are the same for the pass and the check. -/
theorem CtxOK.fv (h : CtxOK Pg F io tk Y Yp C K JT Γ σ δ) (j z : FVarId) :
    z ∈ (ctxK K).jpFV j ↔ z ∈ C.jpFV j := by
  rw [PureVeir.Proof.RcMain.Live.Reu.jpFV_ctxK, List.mem_append]
  constructor
  · rintro (h1 | h1)
    · exact (mem_nt.1 ((h.jpFV j).symm.subset h1)).1
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h1
      exact (mem_tin.1 ((h.jpW j).symm.subset hp)).2
  · intro h1
    cases ht : tk z with
    | false => exact .inl ((h.jpFV j).subset (mem_nt.2 ⟨h1, ht⟩))
    | true =>
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ((h.jpObj j z h1).1.1 ht)
      exact .inr (List.mem_map.2 ⟨p, (h.jpW j).subset (mem_tin.2 ⟨hp, h1⟩), rfl⟩)

theorem CtxOK.le (h : CtxOK Pg F io tk Y Yp C K JT Γ σ δ) : δ ≤ σ :=
  Nat.le_trans (Nat.le_add_left _ _) (h.cr ⟨.anonymous⟩)

theorem CtxOK.mono (h : CtxOK Pg F io tk Y Yp C K JT Γ σ δ) {σ' δ' : Nat} (hσ : σ + δ' ≤ σ' + δ) :
    CtxOK Pg F io tk Y Yp C K JT Γ σ' δ' :=
  { h with cr := fun j => by have := h.cr j; omega, bud := fun x hx hp => by have := h.bud x hx hp; omega }

theorem CtxOK.cons (h : CtxOK Pg F io tk Y Yp C K JT Γ σ δ) {y : FVarId} {t : RTy} (hy : Γ.find y = none)
    (hio : _root_.PureVeir.Proof.RcMain.Gate.CtxOK Pg F io tk Y Yp C K JT Γ σ δ → io y = (t == .obj)) :
    CtxOK Pg F io tk Y Yp C K JT ((y, t) :: Γ) σ δ :=
  { h with
    io := fun x hx => by
      rw [TEnv.find_cons] at hx
      split at hx
      · rename_i e
        obtain rfl : y = x := by simpa using e
        cases hx
        rw [hio h]; rfl
      · exact h.io x hx
    bor := fun x hx => ⟨(h.bor x hx).1, find_ext hy (h.bor x hx).2⟩
    jpObj := fun j x hx => ⟨(h.jpObj j x hx).1, find_ext hy (h.jpObj j x hx).2⟩ }

/-- A new borrowed variable. -/
theorem CtxOK.addBor (h : CtxOK Pg F io tk Y Yp C K JT Γ σ δ) {y : FVarId} (hyY : y ∈ Y)
    (hy : Γ.find y = some .obj) (hlt : δ < σ) : CtxOK Pg F io tk Y Yp { C with bor := y :: C.bor } K JT Γ σ δ :=
  { h with
    bor := fun x hx => by
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨hyY, hy⟩
      · exact h.bor x hx
    bud := fun _ _ _ => hlt }

end PureVeir.Proof.RcMain.Gate
