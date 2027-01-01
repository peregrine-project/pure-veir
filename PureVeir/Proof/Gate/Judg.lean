module

public import PureVeir.Proof.Gate.Step
public import PureVeir.Proof.RcFront.OwnPass
import all PureVeir.Compiler.RC
import all PureVeir.Compiler.RCBorrow
import all Lean.Compiler.LCNF.Basic

/-!
# Typed code with token variables

`DSynR` is the typing `DSynP` of the source with the two instructions that the reset/reuse pass inserts:

* `let w := reset x` binds the token variable `w` (`T` has the token variables in scope with the number of
  fields of their cells);
* `let y := reuse w ys` takes `w` out of `T`.

A token variable (`tk`) is used in no other instruction. The body of a join point may use token variables of the
code around it: `JT j` has those that the body of `j` is typed with. They are in scope at the declaration of `j`,
and a jump to `j` needs them. `Y` has the borrowed variables of the declaration, `Yp` those that are parameters: a
projection of a borrowed variable is borrowed, every other bound variable is not, and no borrowed parameter is
returned.

This file has the judgment and facts on the free variables of its code and of the output of `RCB.rcCodeB`.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Gate

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler
open PureVeir.Proof.RcMain.Live.Bor (pfT)
open PureVeir.Proof.RcMain.Live.Reu (Sp spOf)

/-- The token variable of `z` (`RCB.tryReset`). -/
def tokN (z : FVarId) : FVarId := ⟨.str z.name "rcbw"⟩

/-- What the borrowed variables `Y` have to satisfy at `let y := v`. -/
def YOK (Y : List FVarId) (y : FVarId) : LetValue .impure → Prop
  | .oproj _ x _ => y ∈ Y ↔ x ∈ Y
  | _ => y ∉ Y

/-- The token variables that the bodies of the join points in scope are typed with. -/
abbrev JTok := FVarId → List (FVarId × Nat)

/-- `JT` with the join point `i`, whose body has the token variables `Tb`. -/
def upJ (JT : JTok) (i : FVarId) (Tb : List (FVarId × Nat)) : JTok := fun j => if j == i then Tb else JT j

/-- `a` is a part of `b`, up to the order. -/
def SubT (a b : List (FVarId × Nat)) : Prop := ∃ U, b.Perm (a ++ U)

theorem SubT.refl (a : List (FVarId × Nat)) : SubT a a := ⟨[], by simp⟩

theorem SubT.nil (a : List (FVarId × Nat)) : SubT [] a := ⟨a, .refl _⟩

theorem SubT.trans {a b c : List (FVarId × Nat)} (h : SubT a b) (h' : SubT b c) : SubT a c := by
  obtain ⟨U, h⟩ := h
  obtain ⟨V, h'⟩ := h'
  exact ⟨U ++ V, h'.trans (by simpa using h.append_right V)⟩

theorem SubT.right {a b U : List (FVarId × Nat)} (h : b.Perm (U ++ a)) : SubT a b := ⟨U, h.trans List.perm_append_comm⟩

theorem SubT.cons {a b : List (FVarId × Nat)} (h : SubT a b) (p : FVarId × Nat) : SubT (p :: a) (p :: b) := by
  obtain ⟨U, h⟩ := h
  exact ⟨U, h.cons p⟩

theorem SubT.subset {a b : List (FVarId × Nat)} (h : SubT a b) : ∀ p ∈ a, p ∈ b := by
  obtain ⟨U, h⟩ := h
  exact fun p hp => h.symm.subset (List.mem_append_left _ hp)

theorem SubT.keys {a b : List (FVarId × Nat)} (h : SubT a b) : ∀ z ∈ a.map Prod.fst, z ∈ b.map Prod.fst := by
  intro z hz
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hz
  exact List.mem_map.2 ⟨p, h.subset p hp, rfl⟩

theorem SubT.nodup {a b : List (FVarId × Nat)} (h : SubT a b) (hb : (b.map Prod.fst).Nodup) : (a.map Prod.fst).Nodup := by
  obtain ⟨U, h⟩ := h
  have := (h.map Prod.fst).nodup_iff.1 hb
  rw [List.map_append] at this
  exact (List.nodup_append.1 this).1

/-- **Typed code with token variables.** -/
inductive DSynR (Pg : IProg) (io : FVarId → Bool) (Cs Bs : List Name) (sp : Name → Option Sp)
    (tk : FVarId → Bool) (Y Yp : List FVarId) : JTok → TEnv → List (FVarId × Nat) → Code .impure → Prop
  | ret {JT : JTok} (Γ : TEnv) (T : List (FVarId × Nat)) (x : FVarId) : Γ.find x = some .obj → tk x = false → x ∉ Yp →
      DSynR Pg io Cs Bs sp tk Y Yp JT Γ T (.return x)
  | «let» {JT : JTok} (Γ : TEnv) (T : List (FVarId × Nat)) (d : LetDecl .impure) (k : Code .impure) (t : RTy) :
      spOf sp d.value = none → LetOK Pg (pfT Pg) Cs Bs Γ d.value t → rtyOf d.type = .ok t →
      Γ.find d.fvarId = none → io d.fvarId = (t == .obj) → tk d.fvarId = false →
      (∀ x ∈ RC.letVars d.value, tk x = false) → YOK Y d.fvarId d.value →
      DSynR Pg io Cs Bs sp tk Y Yp JT ((d.fvarId, t) :: Γ) T k → DSynR Pg io Cs Bs sp tk Y Yp JT Γ T (.let d k)
  | reset {JT : JTok} (Γ : TEnv) (T : List (FVarId × Nat)) (d : LetDecl .impure) (k : Code .impure) (f : Name) (x : FVarId)
      (n : Nat) (fd : Decl .impure) : d.value = .fap f #[.fvar x] → sp f = some (.reset n 0) →
      SigT Pg f fd [.obj] .obj → rtyOf d.type = .ok .obj → Γ.find x = some .obj → tk x = false →
      Γ.find d.fvarId = none → io d.fvarId = true → tk d.fvarId = true → d.fvarId = tokN x →
      d.fvarId ∉ Y → 0 < n →
      DSynR Pg io Cs Bs sp tk Y Yp JT ((d.fvarId, .obj) :: Γ) ((d.fvarId, n) :: T) k →
      DSynR Pg io Cs Bs sp tk Y Yp JT Γ T (.let d k)
  | reuse {JT : JTok} (Γ : TEnv) (T T' : List (FVarId × Nat)) (d : LetDecl .impure) (k : Code .impure) (f : Name)
      (args : Array (Arg .impure)) (w : FVarId) (ys : List FVarId) (t : Nat) (fd : Decl .impure) (ps : List RTy) :
      d.value = .fap f args → sp f = some (.reuse t ys.length) → SigT Pg f fd ps .obj → (∀ t ∈ ps, t = .obj) →
      ys.length + 1 = ps.length → args.toList = (w :: ys).map Arg.fvar → rtyOf d.type = .ok .obj →
      (∀ x ∈ w :: ys, Γ.find x = some .obj) → (∀ x ∈ ys, tk x = false) → T.Perm ((w, ys.length) :: T') →
      Γ.find d.fvarId = none → io d.fvarId = true → tk d.fvarId = false → d.fvarId ∉ Y →
      DSynR Pg io Cs Bs sp tk Y Yp JT ((d.fvarId, .obj) :: Γ) T' k → DSynR Pg io Cs Bs sp tk Y Yp JT Γ T (.let d k)
  | casesO {JT : JTok} (Γ : TEnv) (T : List (FVarId × Nat)) (cs : Cases .impure) : Γ.find cs.discr = some .obj →
      tk cs.discr = false → (∀ (j k : Nat), (cs.alts[j]?.bind ctorTag?) = some k → k < 2 ^ 64) →
      (∀ a ∈ cs.alts.toList, DSynR Pg io Cs Bs sp tk Y Yp JT Γ T a.getCode) →
      DSynR Pg io Cs Bs sp tk Y Yp JT Γ T (.cases cs)
  | casesS {JT : JTok} (Γ : TEnv) (T : List (FVarId × Nat)) (cs : Cases .impure) (w : Nat) :
      Γ.find cs.discr = some (.u w) → tk cs.discr = false →
      (∀ (j k : Nat), (cs.alts[j]?.bind ctorTag?) = some k → k < 2 ^ w) →
      (∀ a ∈ cs.alts.toList, DSynR Pg io Cs Bs sp tk Y Yp JT Γ T a.getCode) →
      DSynR Pg io Cs Bs sp tk Y Yp JT Γ T (.cases cs)
  | jp {JT : JTok} (Γ : TEnv) (T : List (FVarId × Nat)) {Tb : List (FVarId × Nat)} (d : FunDecl .impure) (k : Code .impure) (ps : List RTy) :
      d.params.toList.mapM (fun p => rtyOf p.type) = .ok ps → (∀ t ∈ ps, t = .obj) →
      (jpParams d).Nodup → (∀ p ∈ jpParams d, io p = true) → (∀ p ∈ jpParams d, Γ.find p = none) →
      (∀ p ∈ jpParams d, tk p = false) → (∀ p ∈ jpParams d, p ∉ Y) →
      tk d.fvarId = false → Γ.find d.fvarId = none → usesJ d.fvarId k = true →
      SubT Tb T → DSynR Pg io Cs Bs sp tk Y Yp JT (tParams Γ (jpParams d)) Tb d.value →
      DSynR Pg io Cs Bs sp tk Y Yp (upJ JT d.fvarId Tb) Γ T k → DSynR Pg io Cs Bs sp tk Y Yp JT Γ T (.jp d k)
  | jmp {JT : JTok} (Γ : TEnv) (T : List (FVarId × Nat)) (j : FVarId) (args : Array (Arg .impure)) (xs : List FVarId) :
      args.toList = xs.map Arg.fvar → (∀ x ∈ xs, Γ.find x = some .obj) → (∀ x ∈ xs, tk x = false) →
      SubT (JT j) T → DSynR Pg io Cs Bs sp tk Y Yp JT Γ T (.jmp j args)

variable {Pg : IProg} {io : FVarId → Bool} {Cs Bs : List Name} {sp : Name → Option Sp}
  {tk : FVarId → Bool} {Y Yp : List FVarId} {JT : JTok}

/-! ## The free variables of typed code -/

theorem mem_fv_let {J : FVarId → List FVarId} {d : LetDecl .impure} {k : Code .impure} {z : FVarId} :
    z ∈ RC.fv J (.let d k) ↔ z ∈ RC.letVars d.value ∨ (z ∈ RC.fv J k ∧ z ≠ d.fvarId) := by
  rw [RC.fv, List.mem_append, List.mem_filter, bne_iff_ne]

theorem mem_fv_cases {J : FVarId → List FVarId} {cs : Cases .impure} {z : FVarId} :
    z ∈ RC.fv J (.cases cs) ↔ z = cs.discr ∨ ∃ a ∈ cs.alts.toList, z ∈ RC.fv J a.getCode := by
  rw [RC.fv, List.mem_cons]
  refine or_congr Iff.rfl ⟨fun h => ?_, fun ⟨a, ha, hz⟩ => ?_⟩
  · obtain ⟨⟨a, ha⟩, -, hz⟩ := List.mem_flatMap.1 h
    exact ⟨a, Array.mem_toList_iff.2 ha, hz⟩
  · exact List.mem_flatMap.2 ⟨⟨a, Array.mem_toList_iff.1 ha⟩,
      Array.mem_toList_iff.2 (Array.mem_attach _ _), hz⟩

/-- The free variables of a join point body without its parameters. -/
def bodyFV (J : FVarId → List FVarId) (d : FunDecl .impure) : List FVarId :=
  (RC.fv J d.value).filter fun x => !(d.params.toList.any (·.fvarId == x))

theorem mem_bodyFV {J : FVarId → List FVarId} {d : FunDecl .impure} {z : FVarId} :
    z ∈ bodyFV J d ↔ z ∈ RC.fv J d.value ∧ z ∉ jpParams d := by
  unfold bodyFV
  rw [List.mem_filter, ← any_fvarId_iff]
  simp

theorem fv_jp {J : FVarId → List FVarId} {d : FunDecl .impure} {k : Code .impure} :
    RC.fv J (.jp d k) = RC.fv (fun j => if j == d.fvarId then bodyFV J d else J j) k := by
  rw [RC.fv]; rfl

theorem letVars_reuse {f : Name} {args : Array (Arg .impure)} {xs : List FVarId}
    (h : args.toList = xs.map Arg.fvar) : RC.letVars (.fap f args) = xs := by
  simp only [RC.letVars]; exact argsVars_fvars h

/-- A token variable that is free in typed code is in `T`, if those in `J j` are in `JT j`. -/
theorem fv_tok {Γ : TEnv} {T : List (FVarId × Nat)} {c : Code .impure}
    (hd : DSynR Pg io Cs Bs sp tk Y Yp JT Γ T c) : ∀ (J : FVarId → List FVarId),
    (∀ j, ∀ z ∈ J j, tk z = true → z ∈ (JT j).map Prod.fst) → ∀ z ∈ RC.fv J c, tk z = true → z ∈ T.map Prod.fst := by
  induction hd with
  | ret Γ T x hx ht =>
    intro J _ z hz h
    rw [RC.fv, List.mem_singleton] at hz
    subst hz; rw [ht] at h; cases h
  | «let» Γ T d k t _ _ _ _ _ _ hu _ _ ih =>
    intro J hJ z hz h
    rcases mem_fv_let.1 hz with hz | ⟨hz, -⟩
    · rw [hu z hz] at h; cases h
    · exact ih J hJ z hz h
  | reset Γ T d k f x n fd hv _ _ _ _ hx _ _ _ _ _ _ _ ih =>
    intro J hJ z hz h
    rcases mem_fv_let.1 hz with hz | ⟨hz, hne⟩
    · have e : RC.letVars d.value = [x] := by rw [hv]; exact letVars_reuse (xs := [x]) rfl
      rw [e, List.mem_singleton] at hz
      subst hz; rw [hx] at h; cases h
    · rcases List.mem_cons.1 (ih J hJ z hz h) with h1 | h1
      · exact absurd h1 hne
      · exact h1
  | reuse Γ T T' d k f args w ys t fd ps hv _ _ _ _ ha _ _ hys hT _ _ _ _ _ ih =>
    intro J hJ z hz h
    have hp := hT.map Prod.fst
    rcases mem_fv_let.1 hz with hz | ⟨hz, -⟩
    · rw [hv, letVars_reuse ha] at hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact hp.symm.subset List.mem_cons_self
      · rw [hys z hz] at h; cases h
    · exact hp.symm.subset (List.mem_cons_of_mem _ (ih J hJ z hz h))
  | casesO Γ T cs _ ht _ _ ih | casesS Γ T cs w _ ht _ _ ih =>
    intro J hJ z hz h
    rcases mem_fv_cases.1 hz with rfl | ⟨a, ha, hz⟩
    · rw [ht] at h; cases h
    · exact ih a ha J hJ z hz h
  | jp Γ T d k ps _ _ _ _ _ _ _ _ _ _ _ _ _ ihb ihk =>
    intro J hJ z hz h
    rw [fv_jp] at hz
    refine ihk _ (fun j u hu hb => ?_) z hz h
    unfold upJ
    split at hu
    · rename_i hj
      rw [if_pos hj]; exact ihb J hJ u (mem_bodyFV.1 hu).1 hb
    · rename_i hj
      rw [if_neg hj]; exact hJ j u hu hb
  | jmp Γ T j args xs ha hx ht hs =>
    intro J hJ z hz h
    rw [RC.fv] at hz
    rcases List.mem_append.1 hz with hz | hz
    · rw [ht z (argsVars_fvar ha hz)] at h; cases h
    · exact hs.keys z (hJ j z hz h)

/-- The free variables of a join point the code jumps to are free in the code. -/
theorem fv_usesR {Γ : TEnv} {T : List (FVarId × Nat)} {c : Code .impure}
    (hd : DSynR Pg io Cs Bs sp tk Y Yp JT Γ T c) : ∀ (J : FVarId → List FVarId) (j z : FVarId),
    usesJ j c = true → z ∈ J j → Γ.find z ≠ none → z ∈ RC.fv J c := by
  have step : ∀ {Γ : TEnv} {d : LetDecl .impure} {k : Code .impure} {t : RTy}, Γ.find d.fvarId = none →
      (∀ (J : FVarId → List FVarId) (j z : FVarId), usesJ j k = true → z ∈ J j →
        TEnv.find ((d.fvarId, t) :: Γ) z ≠ none → z ∈ RC.fv J k) →
      ∀ (J : FVarId → List FVarId) (j z : FVarId), usesJ j (.let d k) = true → z ∈ J j →
        Γ.find z ≠ none → z ∈ RC.fv J (.let d k) := by
    intro Γ d k t hy ih J j z h hz hΓ
    rw [usesJ] at h
    have hne : d.fvarId ≠ z := fun e => hΓ (e ▸ hy)
    refine mem_fv_let.2 (.inr ⟨ih J j z h hz ?_, Ne.symm hne⟩)
    rw [TEnv.find_cons]; simp [hne, hΓ]
  induction hd with
  | ret Γ T x => intro J j z h; rw [usesJ] at h; cases h
  | «let» Γ T d k t _ _ _ hy _ _ _ _ _ ih => exact step hy ih
  | reset Γ T d k f x n fd _ _ _ _ _ _ hy _ _ _ _ _ _ ih => exact step hy ih
  | reuse Γ T T' d k f args w ys t fd ps _ _ _ _ _ _ _ _ _ _ hy _ _ _ _ ih => exact step hy ih
  | casesO Γ T cs _ _ _ _ ih | casesS Γ T cs w _ _ _ _ ih =>
    intro J j z h hz hΓ
    rw [usesJ] at h
    obtain ⟨⟨a, ha⟩, hm, h⟩ := List.any_eq_true.1 h
    exact mem_fv_cases.2 (.inr ⟨a, Array.mem_toList_iff.2 ha, ih a (Array.mem_toList_iff.2 ha) J j z h hz hΓ⟩)
  | jp Γ T d k ps _ _ _ _ hpn _ _ _ _ hu _ _ _ ihb ihk =>
    intro J j z h hz hΓ
    rw [usesJ] at h
    simp only [Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true] at h
    obtain ⟨hne, h | h⟩ := h
    · rw [fv_jp]
      refine ihk _ j z h ?_ hΓ
      rw [if_neg (by simpa using Ne.symm hne)]; exact hz
    · rw [fv_jp]
      refine ihk _ d.fvarId z hu ?_ hΓ
      have hzp : z ∉ jpParams d := fun e => hΓ (hpn z e)
      rw [if_pos (by simp)]
      refine mem_bodyFV.2 ⟨ihb J j z h hz ?_, hzp⟩
      rw [tParams_find]; simp [hzp, hΓ]
  | jmp Γ T j' args xs =>
    intro J j z h hz _
    rw [usesJ] at h
    simp only [beq_iff_eq] at h; subst h
    rw [RC.fv]; exact List.mem_append_right _ hz

/-! ## The free variables of the output of the pass -/

theorem mem_fv_incs {J : FVarId → List FVarId} {k : Code .impure} {z : FVarId} :
    ∀ {l : List (FVarId × Nat)}, z ∈ RC.fv J (RC.incs l k) → z ∈ l.map Prod.fst ∨ z ∈ RC.fv J k
  | [], h => .inr h
  | (x, n) :: l, h => by
    simp only [RC.incs] at h
    split at h
    · exact (mem_fv_incs h).imp (List.mem_cons_of_mem _) id
    · unfold RC.mkInc at h
      rw [RC.fv] at h
      rcases List.mem_cons.1 h with rfl | h
      · exact .inl List.mem_cons_self
      · exact (mem_fv_incs h).imp (List.mem_cons_of_mem _) id

theorem mem_fv_decs {J : FVarId → List FVarId} {k : Code .impure} {z : FVarId} :
    ∀ {l : List FVarId}, z ∈ RC.fv J (RC.decs l k) → z ∈ l ∨ z ∈ RC.fv J k
  | [], h => .inr h
  | x :: l, h => by
    simp only [RC.decs, RC.mkDec] at h
    rw [RC.fv] at h
    rcases List.mem_cons.1 h with rfl | h
    · exact .inl List.mem_cons_self
    · exact (mem_fv_decs h).imp (List.mem_cons_of_mem _) id

theorem mem_fv_initAfter {J : FVarId → List FVarId} {C : RC.Ctx} {y : FVarId} {v : LetValue .impure}
    {k : Code .impure} {z : FVarId} (h : z ∈ RC.fv J (RC.initAfter C y v k)) : z = y ∨ z ∈ RC.fv J k := by
  unfold RC.initAfter at h
  split at h
  · split at h
    · unfold RC.mkInit at h; rw [RC.fv] at h
      exact List.mem_cons.1 h
    · exact .inr h
  · exact .inr h

theorem ownedArgs_sub {C : RC.Ctx} {fl : List Bool} {args : Array (Arg .impure)} {z : FVarId}
    (h : z ∈ RC.ownedArgs C fl args) : z ∈ RC.argsVars args := by
  unfold RC.ownedArgs at h
  obtain ⟨⟨a, i⟩, ha, hz⟩ := List.mem_filterMap.1 h
  have ha' : a ∈ args.toList := List.fst_mem_of_mem_zipIdx ha
  dsimp only at hz
  split at hz
  · split at hz
    · cases hz
      exact List.mem_flatMap.2 ⟨_, ha', List.mem_singleton.2 rfl⟩
    · cases hz
  · cases hz

theorem consumed_sub {C : RC.Ctx} {v : LetValue .impure} {z : FVarId} (h : z ∈ RC.consumed C v) :
    z ∈ RC.letVars v := by
  unfold RC.consumed at h
  split at h
  · exact ownedArgs_sub h
  · exact ownedArgs_sub h
  · simp only [RC.letVars]
    rcases List.mem_append.1 h with h | h
    · split at h
      · rw [List.mem_singleton.1 h]; exact List.mem_cons_self
      · cases h
    · exact List.mem_cons_of_mem _ (ownedArgs_sub h)
  · split at h
    · exact ownedArgs_sub h
    · cases h
  · cases h

/-- `let y := v` binds the result of a projection. -/
def isProjV : LetValue .impure → Bool
  | .oproj .. => true
  | _ => false

/-- The pass makes `y` a borrowed variable. -/
def yBorV (C : RCB.CtxB) (y : FVarId) (v : LetValue .impure) : Bool :=
  C.projB && C.isObj y && match v with
    | .oproj _ x _ => C.bor.contains x
    | _ => false

/-- The variables that the pass releases after `let y := v`. -/
def deadV (C : RCB.CtxB) (Δ : List FVarId) (v : LetValue .impure) (k : Code .impure) : List FVarId :=
  Δ.filter fun x => !(RC.live C.toCtx k).contains x &&
    (!(RC.consumed C.toCtx v).eraseDups.contains x || (RCB.borUses C v).contains x)

/-- What the pass puts between `let y := v` and the rest `kk`. -/
def postV (C : RCB.CtxB) (dead : List FVarId) (y : FVarId) (v : LetValue .impure) (lv : Bool)
    (kk : Code .impure) : Code .impure :=
  if C.isObj y && !lv && !isProjV v then RC.mkDec y (RC.decs dead kk)
  else if isProjV v && (C.isObj y && lv && !yBorV C y v) then RC.mkInc y 1 (RC.decs dead kk)
  else RC.decs dead kk

/-- The context and the owned variables of the pass after `let y := v`. -/
def ctxV (C : RCB.CtxB) (y : FVarId) (v : LetValue .impure) : RCB.CtxB :=
  if yBorV C y v then { C with bor := y :: C.bor } else C

def ownV (C : RCB.CtxB) (Δ : List FVarId) (y : FVarId) (v : LetValue .impure) (k : Code .impure) : List FVarId :=
  (Δ.filter fun x => (RC.live C.toCtx k).contains x) ++
    if C.isObj y && (RC.live C.toCtx k).contains y && !yBorV C y v then [y] else []

/-- **The pass at a `let`.** -/
theorem rcCodeB_letV (C : RCB.CtxB) (Δ : List FVarId) (d : LetDecl .impure) (k : Code .impure) :
    RCB.rcCodeB C Δ (.let d k) =
      RC.incs (preB Δ C.bor (RC.consumed C.toCtx d.value) (RCB.borUses C d.value) (RC.live C.toCtx k))
        (.let d (RC.initAfter C.toCtx d.fvarId d.value
          (postV C (deadV C Δ d.value k) d.fvarId d.value ((RC.live C.toCtx k).contains d.fvarId)
            (RCB.rcCodeB (ctxV C d.fvarId d.value) (ownV C Δ d.fvarId d.value k) k)))) := by
  rw [RCB.rcCodeB] <;> rfl

theorem ctxV_toCtx (C : RCB.CtxB) (y : FVarId) (v : LetValue .impure) : (ctxV C y v).toCtx = C.toCtx := by
  unfold ctxV; split <;> rfl

theorem preB_sub {Δ Y xs bu L : List FVarId} {p : FVarId × Nat} (h : p ∈ preB Δ Y xs bu L) : p.1 ∈ xs := by
  unfold preB at h
  obtain ⟨x, hx, h⟩ := List.mem_filterMap.1 h
  rw [preB_fst _ _ h]
  exact List.mem_eraseDups.1 hx

theorem mem_postV {C : RCB.CtxB} {dead : List FVarId} {y : FVarId} {v : LetValue .impure} {lv : Bool}
    {kk : Code .impure} {J : FVarId → List FVarId} {z : FVarId} (h : z ∈ RC.fv J (postV C dead y v lv kk)) :
    z = y ∨ z ∈ dead ∨ z ∈ RC.fv J kk := by
  unfold postV at h
  split at h
  · unfold RC.mkDec at h; rw [RC.fv] at h
    exact (List.mem_cons.1 h).imp id mem_fv_decs
  · split at h
    · unfold RC.mkInc at h; rw [RC.fv] at h
      exact (List.mem_cons.1 h).imp id mem_fv_decs
    · exact .inr (mem_fv_decs h)

/-- **The free variables of the output of the pass** are those of the code and owned variables. -/
theorem fv_rcCodeB {Γ : TEnv} {T : List (FVarId × Nat)} {c : Code .impure}
    (hd : DSynR Pg io Cs Bs sp tk Y Yp JT Γ T c) : ∀ (C : RCB.CtxB) (Δ : List FVarId) (J J₀ : FVarId → List FVarId),
    (∀ j, ∀ z ∈ J j, z ∈ J₀ j) → (∀ j, ∀ z ∈ C.jpFV j, z ∈ J₀ j) →
    ∀ z ∈ RC.fv J (RCB.rcCodeB C Δ c), z ∈ RC.fv J₀ c ∨ z ∈ Δ := by
  have step : ∀ {d : LetDecl .impure} {k : Code .impure},
      (∀ (C : RCB.CtxB) (Δ : List FVarId) (J J₀ : FVarId → List FVarId),
        (∀ j, ∀ z ∈ J j, z ∈ J₀ j) → (∀ j, ∀ z ∈ C.jpFV j, z ∈ J₀ j) →
        ∀ z ∈ RC.fv J (RCB.rcCodeB C Δ k), z ∈ RC.fv J₀ k ∨ z ∈ Δ) →
      ∀ (C : RCB.CtxB) (Δ : List FVarId) (J J₀ : FVarId → List FVarId),
        (∀ j, ∀ z ∈ J j, z ∈ J₀ j) → (∀ j, ∀ z ∈ C.jpFV j, z ∈ J₀ j) →
        ∀ z ∈ RC.fv J (RCB.rcCodeB C Δ (.let d k)), z ∈ RC.fv J₀ (.let d k) ∨ z ∈ Δ := by
    intro d k ih C Δ J J₀ hJ hC z hz
    rw [rcCodeB_letV] at hz
    rcases mem_fv_incs hz with hz | hz
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hz
      exact .inl (mem_fv_let.2 (.inl (consumed_sub (preB_sub hp))))
    · rcases mem_fv_let.1 hz with hz | ⟨hz, hne⟩
      · exact .inl (mem_fv_let.2 (.inl hz))
      · rcases mem_fv_initAfter hz with h | hz
        · exact absurd h hne
        · rcases mem_postV hz with h | hz | hz
          · exact absurd h hne
          · exact .inr (List.mem_filter.1 hz).1
          · rcases ih _ _ J J₀ hJ (by rw [ctxV_toCtx]; exact hC) z hz with hz | hz
            · exact .inl (mem_fv_let.2 (.inr ⟨hz, hne⟩))
            · rcases List.mem_append.1 hz with hz | hz
              · exact .inr (List.mem_filter.1 hz).1
              · split at hz
                · exact absurd (List.mem_singleton.1 hz) hne
                · cases hz
  have settle : ∀ {C : RCB.CtxB} {Δ need : List FVarId} {k : Code .impure} {J : FVarId → List FVarId} {z : FVarId},
      z ∈ RC.fv J (RCB.settleB C Δ need k) → z ∈ Δ ∨ z ∈ need ∨ z ∈ RC.fv J k := by
    intro C Δ need k J z hz
    unfold RCB.settleB at hz
    rcases mem_fv_decs hz with hz | hz
    · exact .inl (List.mem_filter.1 hz).1
    · rcases mem_fv_incs hz with hz | hz
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hz
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
        exact .inl hx
      · rcases mem_fv_incs hz with hz | hz
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hz
          obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
          exact .inr (.inl (List.mem_eraseDups.1 (List.mem_filter.1 hx).1))
        · exact .inr (.inr hz)
  have cas : ∀ {cs : Cases .impure},
      (∀ a ∈ cs.alts.toList, ∀ (C : RCB.CtxB) (Δ : List FVarId) (J J₀ : FVarId → List FVarId),
        (∀ j, ∀ z ∈ J j, z ∈ J₀ j) → (∀ j, ∀ z ∈ C.jpFV j, z ∈ J₀ j) →
        ∀ z ∈ RC.fv J (RCB.rcCodeB C Δ a.getCode), z ∈ RC.fv J₀ a.getCode ∨ z ∈ Δ) →
      ∀ (C : RCB.CtxB) (Δ : List FVarId) (J J₀ : FVarId → List FVarId),
        (∀ j, ∀ z ∈ J j, z ∈ J₀ j) → (∀ j, ∀ z ∈ C.jpFV j, z ∈ J₀ j) →
        ∀ z ∈ RC.fv J (RCB.rcCodeB C Δ (.cases cs)), z ∈ RC.fv J₀ (.cases cs) ∨ z ∈ Δ := by
    intro cs ih C Δ J J₀ hJ hC z hz
    have ed : ∀ x, (cs.updateAlts x).discr = cs.discr := fun x => by cases cs; rfl
    rw [rcCodeB_cases] at hz
    rcases mem_fv_cases.1 hz with hz | ⟨a', ha', hz⟩
    · rw [ed] at hz; exact .inl (mem_fv_cases.2 (.inl hz))
    · rw [RCPass.updateAlts_alts] at ha'
      obtain ⟨a, ha, rfl⟩ := Array.mem_map.1 (Array.mem_toList_iff.1 ha')
      rw [RCPass.altWith_getCode] at hz
      have ha := Array.mem_toList_iff.2 ha
      rcases mem_fv_decs hz with hz | hz
      · exact .inr (List.mem_filter.1 hz).1
      · rcases ih a ha C _ J J₀ hJ hC z hz with hz | hz
        · exact .inl (mem_fv_cases.2 (.inr ⟨a, ha, hz⟩))
        · exact .inr (List.mem_filter.1 hz).1
  induction hd with
  | ret Γ T x =>
    intro C Δ J J₀ hJ hC z hz
    rw [RCB.rcCodeB] at hz
    rcases settle hz with hz | hz | hz
    · exact .inr hz
    · split at hz
      · rw [RC.fv]; exact .inl hz
      · cases hz
    · rw [RC.fv] at hz ⊢; exact .inl hz
  | jmp Γ T j args xs =>
    intro C Δ J J₀ hJ hC z hz
    rw [RCB.rcCodeB] at hz
    rw [RC.fv]
    rcases settle hz with hz | hz | hz
    · exact .inr hz
    · rcases List.mem_append.1 hz with hz | hz
      · exact .inl (List.mem_append_left _ (ownedArgs_sub hz))
      · exact .inl (List.mem_append_right _ (hC j z hz))
    · rw [RC.fv] at hz
      exact .inl ((List.mem_append.1 hz).elim (List.mem_append_left _) fun h => List.mem_append_right _ (hJ j z h))
  | «let» Γ T d k t _ _ _ _ _ _ _ _ _ ih => exact step ih
  | reset Γ T d k f x n fd _ _ _ _ _ _ _ _ _ _ _ _ _ ih => exact step ih
  | reuse Γ T T' d k f args w ys t fd ps _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih => exact step ih
  | casesO Γ T cs _ _ _ _ ih | casesS Γ T cs w _ _ _ _ ih => exact cas ih
  | jp Γ T d k ps _ _ _ _ _ _ _ _ _ _ _ _ _ ihb ihk =>
    intro C Δ J J₀ hJ hC z hz
    rw [RCB.rcCodeB] at hz
    dsimp only at hz
    rw [fv_jp] at hz
    rw [fv_jp]
    refine ihk _ _ _ (fun j => if j == d.fvarId then bodyFV J₀ d else J₀ j) (fun j u hu => ?_) (fun j u hu => ?_) z hz
    · have e1 : ∀ b, (RC.funWith d b).fvarId = d.fvarId := fun b => by cases d; rfl
      have e2 : ∀ b, jpParams (RC.funWith d b) = jpParams d := fun b => by cases d; rfl
      rw [e1] at hu
      split at hu
      · rename_i hj
        rw [if_pos hj]
        obtain ⟨h1, h2⟩ := mem_bodyFV.1 hu
        rw [e2] at h2
        rw [RCPass.funWith_value] at h1
        have hpar : ∀ {q : FVarId → Bool}, u ∉ (RC.objParams C.toCtx d.params).filter q := by
          intro q h
          obtain ⟨p, hp, h3⟩ := List.mem_filterMap.1 (List.mem_filter.1 h).1
          split at h3
          · cases h3; exact h2 (List.mem_map.2 ⟨p, hp, rfl⟩)
          · cases h3
        refine mem_bodyFV.2 ⟨?_, h2⟩
        rcases mem_fv_decs h1 with h1 | h1
        · exact absurd h1 hpar
        · rcases ihb _ _ J J₀ hJ hC u h1 with h1 | h1
          · exact h1
          · rcases List.mem_append.1 h1 with h1 | h1
            · have h3 := (List.mem_filter.1 h1).2
              exact fv_mono d.value _ _ hC u (List.mem_filter.1 (List.contains_iff_mem.1 h3)).1
            · exact absurd h1 hpar
      · rename_i hj; rw [if_neg hj]; exact hJ j u hu
    · rw [Free.Bor.jpFV_cons] at hu
      by_cases hj : d.fvarId = j
      · subst hj
        rw [if_pos (by simp)] at hu ⊢
        have h3 := List.mem_filter.1 (List.contains_iff_mem.1 (List.mem_filter.1 hu).2)
        exact List.mem_filter.2 ⟨fv_mono d.value _ _ hC u h3.1, h3.2⟩
      · rw [if_neg (by simpa using hj)] at hu
        rw [if_neg (by simpa using fun h => hj h.symm)]
        exact hC j u hu

end PureVeir.Proof.RcMain.Gate
