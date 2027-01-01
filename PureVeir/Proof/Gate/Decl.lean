module

public import PureVeir.Proof.Gate.Names
public import PureVeir.Proof.RcFront.OwnDecl
import all PureVeir.Compiler.RC
import all PureVeir.Compiler.RCBorrow
import all PureVeir.Compiler.RCReuse
import all Lean.Compiler.LCNF.Basic

/-!
# The ownership check accepts every declaration

`ownB_decl`: the body of a declaration of the source fragment, after the reset/reuse pass and the counting
pass with the flags of borrow inference, passes the ownership check. `ownB_decl_out`: the same after the
masked resets and the marked tail calls, in every program that has the called names.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Gate

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler
open PureVeir.Compiler.RCB (Sig)
open PureVeir.Proof.RcMain.Live.Bor (pfT)
open PureVeir.Proof.RcMain.Live.Reu (Sp spOf ownB)
open PureVeir.Proof.RcMain.Free.Bor (closeFwd_sub closeFwd_closed mem_selT_zipIdx)

variable {Cs Bs : List Name} {rrd : RCB.RMode}

/-! ## The borrowed variables -/

/-- A borrowed variable is a borrowed parameter or the projection of a borrowed variable. -/
theorem closeFwd_from {E : List (FVarId × FVarId)} : ∀ (n : Nat) (B : List FVarId) (y : FVarId),
    y ∈ RCB.closeFwd E n B → y ∈ B ∨ ∃ x, (y, x) ∈ E ∧ x ∈ RCB.closeFwd E n B
  | 0, _, _, h => .inl h
  | n + 1, B, y, h => by
    simp only [RCB.closeFwd] at h ⊢
    split at h
    · exact .inl h
    · rename_i hl
      rw [if_neg hl]
      rcases closeFwd_from n _ y h with h | h
      · rcases List.mem_append.1 h with h | h
        · exact .inl h
        · obtain ⟨⟨z, x⟩, he, rfl⟩ := List.mem_map.1 h
          obtain ⟨h1, h2⟩ := List.mem_filter.1 he
          simp only [Bool.and_eq_true, List.contains_iff_mem] at h2
          exact .inr ⟨x, h1, closeFwd_sub n _ x (List.mem_append_left _ h2.1)⟩
      · exact .inr h

theorem selT_sublist {α : Type} : ∀ (fl : List Bool) (xs : List α), (selT fl xs).Sublist xs
  | [], xs => by simp [selT]
  | _ :: _, [] => by simp [selT]
  | b :: fl, x :: xs => by
    rw [selT]
    split
    · exact (selT_sublist fl xs).cons_cons x
    · exact (selT_sublist fl xs).cons x

theorem selT_zipIdx_inv {g : Param .impure × Nat → Bool} : ∀ (l : List (Param .impure)) (n : Nat) (x : FVarId),
    x ∈ selT ((l.zipIdx n).map g) (l.map (·.fvarId)) → ∃ p i, (p, i) ∈ l.zipIdx n ∧ g (p, i) = true ∧ p.fvarId = x
  | [], _, _, h => by simp [selT] at h
  | q :: l, n, x, h => by
    simp only [List.zipIdx_cons, List.map_cons, selT] at h
    have next : x ∈ selT ((l.zipIdx (n + 1)).map g) (l.map (·.fvarId)) →
        ∃ p i, (p, i) ∈ (q :: l).zipIdx n ∧ g (p, i) = true ∧ p.fvarId = x := fun h => by
      obtain ⟨p, i, h1, h2, h3⟩ := selT_zipIdx_inv l (n + 1) x h
      exact ⟨p, i, by rw [List.zipIdx_cons]; exact List.mem_cons_of_mem _ h1, h2, h3⟩
    split at h
    · rename_i hg
      rcases List.mem_cons.1 h with rfl | h
      · exact ⟨q, n, by rw [List.zipIdx_cons]; exact List.mem_cons_self, hg, rfl⟩
      · exact next h
    · exact next h

theorem filterMap_ext {α β : Type} {f g : α → Option β} : ∀ {l : List α}, (∀ x ∈ l, f x = g x) →
    l.filterMap f = l.filterMap g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.filterMap_cons, List.filterMap_cons, h a List.mem_cons_self,
      filterMap_ext fun x hx => h x (List.mem_cons_of_mem _ hx)]

/-- The position of a parameter is determined by its variable. -/
theorem zipIdx_unique {l : List (Param .impure)} (hn : (l.map (·.fvarId)).Nodup) {p q : Param .impure} {i j : Nat}
    (hp : (p, i) ∈ l.zipIdx) (hq : (q, j) ∈ l.zipIdx) (e : p.fvarId = q.fvarId) : i = j := by
  have h1 := List.mk_mem_zipIdx_iff_getElem?.1 hp
  have h2 := List.mk_mem_zipIdx_iff_getElem?.1 hq
  obtain ⟨hi, h1⟩ := List.getElem?_eq_some_iff.1 h1
  obtain ⟨hj, h2⟩ := List.getElem?_eq_some_iff.1 h2
  have hm : ∀ (i j : Nat) (hi : i < (l.map (·.fvarId)).length) (hj : j < (l.map (·.fvarId)).length), i < j →
      (l.map (·.fvarId))[i] ≠ (l.map (·.fvarId))[j] := List.pairwise_iff_getElem.1 hn
  rcases Nat.lt_trichotomy i j with h | h | h
  · refine absurd ?_ (hm i j (by simpa using hi) (by simpa using hj) h)
    simp [h1, h2, e]
  · exact h
  · refine absurd ?_ (hm j i (by simpa using hj) (by simpa using hi) h)
    simp [h1, h2, e]

/-! ## The two programs -/

/-- The flags of the signature `S` in the program `P`. -/
def flS (P : IProg) (S : Sig) (f : Name) : List Bool := (RCB.paramFlagsB P S f).getD []

/-- **What the source program `P`, the program `P1` after the reset/reuse pass and the signature `S` satisfy.** -/
structure RrEnv (P P1 : IProg) (S : Sig) (Bs : List Name) : Prop where
  noRt : ∀ f, RtName f → P.decl? f = none
  bsRt : ∀ f ∈ Bs, ¬ RtName f
  sig : ∀ f fd ps, SigT P f fd ps .obj → ∃ fd', SigT P1 f fd' ps .obj
  none : ∀ f, P.decl? f = none → ¬ RtName f → P1.decl? f = none
  obj : ObjPar P1
  rtOwn : ∀ f, RtName f → ∀ i, S.owned f i = true
  noM : ∀ n M, P1.decl? (RCB.resetMName n M) = Option.none
  rtObj : ∀ f d, RtName f → P1.decl? f = some d → ∀ p ∈ d.params.toList, RCB.isObjParam p = true

variable {P P1 : IProg} {S : Sig}

theorem RrEnv.fok (E : RrEnv P P1 S Bs) : FOK P1 (flS P1 S) (spN rrd false) where
  obj := E.obj
  len f fd ps h := by
    have := mapM_rtyOf_length _ _ h.2.2.1
    unfold flS RCB.paramFlagsB
    rw [h.1]
    simpa using this.symm
  sp f s h b hb := by
    have hr := spN_name h
    unfold flS RCB.paramFlagsB at hb
    cases hd : P1.decl? f with
    | none => rw [hd] at hb; cases hb
    | some d =>
      rw [hd] at hb
      obtain ⟨⟨p, i⟩, hp, rfl⟩ := List.mem_map.1 hb
      have hp : p ∈ d.params.toList := List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.1 hp)
      simp only [E.rtObj f d hr hd p hp, E.rtOwn f hr i, Bool.and_self]

/-- **What the class demands of a declaration** `d` with the body `b`: object parameters, typed code of the
    fragment, distinct binders, and no variable with the name of a token variable. -/
structure DeclOK (P : IProg) (Cs Bs : List Name) (d : Decl .impure) (b : Code .impure) : Prop where
  val : d.value = .code b
  par : ∀ p ∈ d.params.toList, rtyOf p.type = .ok .obj
  res : rtyOf d.type = .ok .obj
  pnd : (declParams d).Nodup
  syn : DSynP P (RC.declCtx P d true).isObj (pfT P) Cs Bs (tParams [] (declParams d)) b
  bnd : (binds b).Nodup
  dis : ∀ x ∈ declParams d, x ∉ binds b
  tkp : ∀ x ∈ declParams d, tkB x = false
  tkv : ∀ x ∈ binds b, tkB x = false

/-- The body after the reset/reuse pass. -/
def rrB (P : IProg) (rrd : RCB.RMode) (d : Decl .impure) (b : Code .impure) : Code .impure :=
  RCB.rrCode false (RC.declCtx P d).isObj (fun _ => []) rrd b

/-- The declaration after the reset/reuse pass. -/
def rrDc (P : IProg) (rrd : RCB.RMode) (d : Decl .impure) (b : Code .impure) : Decl .impure :=
  { d with value := .code (rrB P rrd d b) }

theorem isObj_param {d : Decl .impure} (hp : ∀ p ∈ d.params.toList, rtyOf p.type = .ok .obj) {x : FVarId}
    (hx : x ∈ declParams d) : (RC.declCtx P d true).isObj x = true := by
  obtain ⟨p, hm, rfl⟩ := List.mem_map.1 hx
  show List.contains _ _ = true
  rw [List.contains_iff_mem]
  exact List.mem_append_left _ (List.mem_filterMap.2 ⟨p, hm, by rw [hp p hm]⟩)

theorem isObj_iff {d : Decl .impure} {b : Code .impure} (hv : d.value = .code b) {x : FVarId}
    (hx : x ∉ declParams d) : (RC.declCtx P d true).isObj x = true ↔ x ∈ RC.objVarsCode b := by
  show List.contains _ _ = true ↔ _
  rw [List.contains_iff_mem, List.mem_append, hv]
  refine or_iff_right fun h => hx ?_
  obtain ⟨p, hm, h⟩ := List.mem_filterMap.1 h
  split at h
  · cases h; exact List.mem_map.2 ⟨p, hm, rfl⟩
  · cases h

variable {d : Decl .impure} {b : Code .impure}

/-- The called names after the reset/reuse pass: declarations of the source, builtins, resets and reuses. -/
theorem DeclOK.called (E : RrEnv P P1 S Bs) (h : DeclOK P Cs Bs d b) : ∀ f ∈ RCB.callees (rrB P rrd d b),
    (f ∈ RCB.callees b ∧ ¬ RtName f) ∨ (∃ n, n < 256 ∧ f = RCB.resetName n) ∨
      ∃ t n, t < 245 ∧ 0 < n ∧ n < 256 ∧ f = RCB.reuseName t n := by
  intro f hf
  have key : ∀ g ∈ RCB.callees b, ¬ RtName g := fun g h1 hr => by
    rcases DSynP.called h.syn g h1 with ⟨fd, ps, hs⟩ | ⟨-, hB⟩
    · cases (E.noRt g hr).symm.trans hs.1
    · exact E.bsRt g hB hr
  rcases (rr_rrCode _ _ b).callees f hf with h1 | ⟨n, hs, h1⟩ | ⟨t, n, ht, hn, hs, h1⟩
  · exact .inl ⟨h1, key f h1⟩
  · refine .inr (.inl ⟨n, ?_, h1⟩)
    rcases hs with hs | ⟨t, hs⟩
    · exact szs_lt h.syn n hs
    · exact absurd (.inr (.inl ⟨t, n, rfl⟩)) (key _ hs)
  · exact .inr (.inr ⟨t, n, ht, hn, szs_lt h.syn n hs, h1⟩)

/-- The object flags of the source with the token variables. -/
def ioT (P : IProg) (d : Decl .impure) (x : FVarId) : Bool := (RC.declCtx P d true).isObj x || tkB x

/-- The body after the reset/reuse pass is typed, in the program with all functions of reset and reuse. -/
theorem DeclOK.rr (E : RrEnv P P1 S Bs) (h : DeclOK P Cs Bs d b) :
    DSynR (plusRt P) (ioT P d) Cs Bs (spN rrd false) tkB [] [] (fun _ => []) (tParams [] (declParams d)) []
      (rrB P rrd d b) := by
  have hin : ∀ x, TEnv.find (tParams [] (declParams d)) x ≠ none → x ∈ declParams d := fun x hx => by
    rw [tParams_find] at hx
    split at hx
    · assumption
    · simp [TEnv.find] at hx
  refine dsynR_rrCode (rrok_plusRt E.noRt) (io := ioT P d) (DSynP.trans h.syn (fun y hy => ?_) (fun f fd ps hs => ?_)
    fun f h1 h2 => ?_) _ (fun x hx => h.tkp x (hin x hx)) (fun x w hx => ?_) (fun y hy => ⟨h.tkv y hy, fun h1 => ?_⟩)
    fun f hf => ?_
  · unfold ioT; rw [h.tkv y (mem_vb h.syn y hy), Bool.or_false]
  · exact ⟨fd, plusRt_some hs.1, hs.2⟩
  · rw [plusRt_none h1]; exact rtDecl_none (E.bsRt f h2)
  · have h1 := hin x (by rw [hx]; simp)
    rw [tParams_find, if_pos h1] at hx; cases hx
  · unfold ioT at h1
    exact (Bool.or_eq_false_iff.1 h1).1
  · refine spN_none fun hr => ?_
    rcases DSynP.called h.syn f hf with ⟨fd, ps, hs⟩ | ⟨-, hB⟩
    · cases (E.noRt f hr).symm.trans hs.1
    · exact E.bsRt f hB hr

/-- The program of the functions of reset and reuse alone. -/
def rtP : IProg := { decl? := rtDecl, prim? := fun _ => none }

/-- The functions of reset and reuse that the body calls are declared in `P1`. -/
def RtIn (P1 : IProg) (c : Code .impure) : Prop :=
  ∀ f ∈ RCB.callees c, RtName f → ∀ fd ps, SigT rtP f fd ps .obj → ∃ fd', SigT P1 f fd' ps .obj

theorem DeclOK.rr1 (E : RrEnv P P1 S Bs) (h : DeclOK P Cs Bs d b) (hin : RtIn P1 (rrB P rrd d b)) :
    DSynR P1 (RC.declCtx P1 (rrDc P rrd d b) true).isObj Cs Bs (spN rrd false) tkB [] [] (fun _ => [])
      (tParams [] (declParams d)) [] (rrB P rrd d b) := by
  have hd := h.rr (rrd := rrd) E
  refine hd.trans (fun y hy => ?_) (fun f hf => ⟨rfl, fun fd ps hs => ?_, fun h1 h2 => ⟨?_, h2⟩⟩) fun f _ h => h
  · by_cases hp : y ∈ declParams d
    · have e1 := isObj_param (P := P1) (d := rrDc P rrd d b) h.par hp
      have e2 := isObj_param (P := P) h.par hp
      unfold ioT
      rw [e2, e1]; rfl
    · rw [Bool.eq_iff_iff, isObj_iff (d := rrDc P rrd d b) rfl hp]
      exact ⟨fun h => objVars_io hd y h, fun h => vb_obj hd y hy h⟩
  · cases h0 : P.decl? f with
    | some d0 =>
      obtain rfl := Option.some.inj (hs.1.symm.trans (plusRt_some h0))
      exact E.sig f fd ps ⟨h0, hs.2⟩
    | none =>
      have h1 : rtDecl f = some fd := (plusRt_none h0).symm.trans hs.1
      refine hin f hf ?_ fd ps ⟨h1, hs.2⟩
      by_cases hr : RtName f
      · exact hr
      · rw [rtDecl_none hr] at h1; cases h1
  · refine E.none f ?_ (E.bsRt f h2)
    cases h0 : P.decl? f with
    | none => rfl
    | some d0 => rw [plusRt_some h0] at h1; cases h1

/-- The borrowed variables of the declaration after the reset/reuse pass. -/
def yvD (P : IProg) (rrd : RCB.RMode) (S : Sig) (d : Decl .impure) (b : Code .impure) : List FVarId :=
  RCB.borVars true S d.name (rrDc P rrd d b) (rrB P rrd d b)

/-- The borrowed parameters. -/
def bpD (S : Sig) (d : Decl .impure) : List FVarId :=
  d.params.toList.zipIdx.filterMap fun (p, i) => if !S.owned d.name i then some p.fvarId else none

theorem mem_bpD {S : Sig} {x : FVarId} :
    x ∈ bpD S d ↔ ∃ p i, (p, i) ∈ d.params.toList.zipIdx ∧ S.owned d.name i = false ∧ p.fvarId = x := by
  unfold bpD
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨p, i⟩, h1, h2⟩
    dsimp only at h2
    split at h2
    · rename_i h; cases h2; exact ⟨p, i, h1, by simpa using h, rfl⟩
    · cases h2
  · rintro ⟨p, i, h1, h2, rfl⟩
    exact ⟨(p, i), h1, by simp [h2]⟩

theorem bpD_param {S : Sig} {x : FVarId} (h : x ∈ bpD S d) : x ∈ declParams d := by
  obtain ⟨p, i, h1, -, rfl⟩ := mem_bpD.1 h
  exact List.mem_map.2 ⟨p, List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.1 h1), rfl⟩

theorem mem_of_zipIdx {l : List (Param .impure)} {p : Param .impure} {i : Nat} (h : (p, i) ∈ l.zipIdx) : p ∈ l :=
  List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.1 h)

theorem yvD_eq (hp : ∀ p ∈ d.params.toList, rtyOf p.type = .ok .obj) :
    yvD P rrd S d b = RCB.closeFwd (RCB.projs (rrB P rrd d b)) ((RCB.projs (rrB P rrd d b)).length + 1) (bpD S d) := by
  unfold yvD RCB.borVars bpD
  simp only [ite_true]
  congr 1
  refine filterMap_ext fun ⟨p, i⟩ hm => ?_
  have : RCB.isObjParam p = true := by unfold RCB.isObjParam; rw [hp p (mem_of_zipIdx hm)]
  simp only [this, Bool.true_and, rrDc]

/-- What the borrowed variables of a declaration of the class satisfy. -/
structure YFacts (Y Yp : List FVarId) (d : Decl .impure) (c : Code .impure) : Prop where
  sub : ∀ x ∈ Yp, x ∈ Y
  prj : ∀ e ∈ RCB.projs c, e.1 ∈ Y ↔ e.2 ∈ Y
  npb : ∀ y ∈ npB c, y ∉ Y
  par : ∀ x ∈ Y, x ∈ declParams d → x ∈ Yp
  tok : ∀ x ∈ Y, tkB x = false

theorem DeclOK.yfacts (h : DeclOK P Cs Bs d b) : YFacts (yvD P rrd S d b) (bpD S d) d (rrB P rrd d b) := by
  rw [yvD_eq h.par]
  have hpr := (rr_rrCode (rrd := rrd) (RC.declCtx P d).isObj (fun _ => []) b).projs
  have hnp := (rr_rrCode (rrd := rrd) (RC.declCtx P d).isObj (fun _ => []) b).npB
  have hcnt := fun y => Nat.le_trans (count_binds y h.syn) (List.nodup_iff_count.1 h.bnd y)
  have hc1 : ∀ y, ((RCB.projs b).map Prod.fst).count y ≤ 1 := fun y => by
    have := hcnt y; rw [List.count_append] at this; omega
  have hb1 : ∀ e ∈ RCB.projs b, e.1 ∈ binds b := fun e he => by
    have h1 := List.count_pos_iff.2 (List.mem_map.2 ⟨e, he, rfl⟩ : e.1 ∈ (RCB.projs b).map Prod.fst)
    have h2 := count_binds e.1 h.syn
    rw [List.count_append] at h2
    exact List.count_pos_iff.1 (by omega)
  have hb2 : ∀ y ∈ npB b, y ∈ binds b := fun y hy => by
    have h1 := List.count_pos_iff.2 hy
    have h2 := count_binds y h.syn
    rw [List.count_append] at h2
    exact List.count_pos_iff.1 (by omega)
  have hfrom := closeFwd_from (E := RCB.projs (rrB P rrd d b)) ((RCB.projs (rrB P rrd d b)).length + 1) (bpD S d)
  refine ⟨closeFwd_sub _ _, fun e he => ⟨fun h1 => ?_,
    closeFwd_closed _ _ (Nat.lt_succ_of_le (List.length_filter_le _ _)) e he⟩, fun y hy h1 => ?_, fun x hx hxp => ?_,
    fun x hx => ?_⟩
  · rcases hfrom _ h1 with h1 | ⟨x, h1, h2⟩
    · exact absurd (hb1 e (hpr e he)) (h.dis _ (bpD_param h1))
    · rwa [← pair_unique hc1 (hpr _ h1) (hpr e he)]
  · rcases hnp y hy with hy | ⟨z, rfl⟩
    · rcases hfrom _ h1 with h1 | ⟨x, h1, h2⟩
      · exact h.dis _ (bpD_param h1) (hb2 y hy)
      · have h3 := hcnt y
        have h4 := List.count_pos_iff.2 hy
        have h5 := List.count_pos_iff.2 (List.mem_map.2 ⟨_, hpr _ h1, rfl⟩ : y ∈ (RCB.projs b).map Prod.fst)
        rw [List.count_append] at h3
        omega
    · rcases hfrom _ h1 with h1 | ⟨x, h1, h2⟩
      · have := h.tkp _ (bpD_param h1); rw [tkB_tokN] at this; cases this
      · have := h.tkv _ (hb1 _ (hpr _ h1)); rw [tkB_tokN] at this; cases this
  · rcases hfrom _ hx with h1 | ⟨z, h1, h2⟩
    · exact h1
    · exact absurd (hb1 _ (hpr _ h1)) (h.dis x hxp)
  · rcases hfrom _ hx with h1 | ⟨z, h1, h2⟩
    · exact h.tkp _ (bpD_param h1)
    · exact h.tkv _ (hb1 _ (hpr _ h1))

/-- The owned parameters, as the pass has them, are those that the flags select. -/
theorem DeclOK.owned (h : DeclOK P Cs Bs d b) (hP1 : P1.decl? d.name = some (rrDc P rrd d b)) :
    (selT (flS P1 S d.name) (declParams d)).Perm ((declParams d).filter fun x => !(bpD S d).contains x) := by
  have hfl : flS P1 S d.name = d.params.toList.zipIdx.map fun (p, i) => RCB.isObjParam p && S.owned d.name i := by
    unfold flS RCB.paramFlagsB; rw [hP1]; rfl
  rw [hfl]
  refine (List.perm_ext_iff_of_nodup (h.pnd.sublist (selT_sublist _ _)) (h.pnd.filter _)).2 fun x => ?_
  rw [List.mem_filter]
  have hobj : ∀ p ∈ d.params.toList, RCB.isObjParam p = true := fun p hp => by
    unfold RCB.isObjParam; rw [h.par p hp]
  constructor
  · intro hx
    obtain ⟨p, i, h1, h2, rfl⟩ := selT_zipIdx_inv _ _ _ hx
    refine ⟨List.mem_map.2 ⟨p, mem_of_zipIdx h1, rfl⟩, ?_⟩
    rw [Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem]
    intro hb
    obtain ⟨q, j, h3, h4, h5⟩ := mem_bpD.1 hb
    obtain rfl := zipIdx_unique h.pnd h1 h3 h5.symm
    simp only [Bool.and_eq_true] at h2
    rw [h4] at h2; cases h2.2
  · rintro ⟨hx, hb⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    obtain ⟨i, hi, he⟩ := List.getElem_of_mem hp
    have hz : (p, i) ∈ d.params.toList.zipIdx := by
      rw [List.mk_mem_zipIdx_iff_getElem?, List.getElem?_eq_getElem hi, he]
    refine mem_selT_zipIdx _ _ i p hz ?_
    show (RCB.isObjParam p && S.owned d.name i) = true
    rw [hobj p hp, Bool.true_and]
    cases ho : S.owned d.name i with
    | true => rfl
    | false =>
      rw [Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem] at hb
      exact absurd (mem_bpD.2 ⟨p, i, hz, ho, rfl⟩) hb

/-- The body after the counting pass. -/
def rcB (P1 : IProg) (S : Sig) (d1 : Decl .impure) (b1 : Code .impure) : Code .impure :=
  let C := RCB.declCtxB P1 S d1 true true
  let ps := (RC.objParams C.toCtx d1.params).filter fun x => !C.bor.contains x
  let lb := RC.live C.toCtx b1
  RC.decs (ps.filter fun x => !(lb.contains x)) (RCB.rcCodeB C (ps.filter fun x => lb.contains x) b1)

theorem rcB_erase (P1 : IProg) (S : Sig) (d1 : Decl .impure) (b1 : Code .impure) :
    RC.eraseRC (rcB P1 S d1 b1) = RC.eraseRC b1 := by
  unfold rcB; rw [RCPass.eraseRC_decs, RCBorrowPass.eraseRC_rcCodeB]

/-- **The ownership check accepts the body of a declaration after the counting pass**, and a reset of a borrowed
    variable comes directly after its increment. -/
theorem ownB_decl (E : RrEnv P P1 S Bs) (h : DeclOK P Cs Bs d b) (hin : RtIn P1 (rrB P rrd d b))
    (hP1 : P1.decl? d.name = some (rrDc P rrd d b)) (hret : RetOwned P1 S d.name) :
    RB (yvD P rrd S d b) none (rcB P1 S (rrDc P rrd d b) (rrB P rrd d b)) ∧
    ownB P1 (flS P1 S) Cs Bs (spN rrd false) (yvD P rrd S d b) [] (tParams [] (declParams d))
      (selT (flS P1 S d.name) (declParams d)) [] [] [] 0 0 (rcB P1 S (rrDc P rrd d b) (rrB P rrd d b)) = true := by
  have hY := h.yfacts (rrd := rrd) (S := S)
  have hF := E.fok (rrd := rrd)
  have hd := (h.rr1 E hin).addY [] hY.prj hY.npb (Yp := bpD S d) fun x hx hb => by
    obtain ⟨p, i, h1, h2, rfl⟩ := mem_bpD.1 hb
    have := hret (rrDc P rrd d b) (rrB P rrd d b) (by unfold RCB.bodyOf; rw [hP1]; rfl) i p
      (List.mk_mem_zipIdx_iff_getElem?.1 h1) hx
    rw [h2] at this; cases this
  let C := RCB.declCtxB P1 S (rrDc P rrd d b) true true
  have hio : ∀ x ∈ declParams d, C.isObj x = true := fun x hx =>
    isObj_param (P := P1) (d := rrDc P rrd d b) h.par hx
  have hfind : ∀ x t, TEnv.find (tParams [] (declParams d)) x = some t → x ∈ declParams d := fun x t hx => by
    rw [tParams_find] at hx
    split at hx
    · assumption
    · simp [TEnv.find] at hx
  have hobj : ∀ x ∈ declParams d, TEnv.find (tParams [] (declParams d)) x = some .obj := fun x hx => by
    rw [tParams_find, if_pos hx]
  have hbor : C.bor = bpD S d := by
    show (d.params.toList.zipIdx.filterMap fun (p, i) =>
      if C.isObj p.fvarId && !S.owned d.name i then some p.fvarId else none) = _
    unfold bpD
    refine filterMap_ext fun ⟨p, i⟩ hm => ?_
    simp only [hio p.fvarId (List.mem_map.2 ⟨p, mem_of_zipIdx hm, rfl⟩), Bool.true_and]
  have hps : RC.objParams C.toCtx (rrDc P rrd d b).params = declParams d := by
    unfold RC.objParams declParams
    show d.params.toList.filterMap _ = _
    rw [← List.filterMap_eq_map]
    refine filterMap_ext fun p hp => ?_
    rw [if_pos (hio p.fvarId (List.mem_map.2 ⟨p, hp, rfl⟩))]; rfl
  have hRB : RBC P1 (flS P1 S) C.isObj (yvD P rrd S d b) C (tParams [] (declParams d)) := by
    refine ⟨rfl, rfl, fun f fd hf => ?_, fun x hx => hio x (hfind x _ hx), fun x hx hx0 => ?_⟩
    · show RCB.paramFlagsB P1 S f = _
      unfold flS RCB.paramFlagsB; rw [hf]; rfl
    · rw [hbor]
      cases hx1 : TEnv.find (tParams [] (declParams d)) x with
      | none => exact absurd hx1 hx0
      | some t => exact hY.par x hx (hfind x t hx1)
  have hnY : ∀ x ∈ (declParams d).filter fun x => !(bpD S d).contains x, x ∉ yvD P rrd S d b := fun x hx h1 => by
    obtain ⟨h2, h3⟩ := List.mem_filter.1 hx
    rw [Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem] at h3
    exact h3 (hY.par x h1 h2)
  have hrc : rcB P1 S (rrDc P rrd d b) (rrB P rrd d b) =
      RC.decs (((declParams d).filter fun x => !(bpD S d).contains x).filter fun x =>
          !(RC.live C.toCtx (rrB P rrd d b)).contains x)
        (RCB.rcCodeB C (((declParams d).filter fun x => !(bpD S d).contains x).filter fun x =>
          (RC.live C.toCtx (rrB P rrd d b)).contains x) (rrB P rrd d b)) := by
    unfold rcB
    dsimp only
    rw [hps, hbor]
  rw [hrc]
  refine ⟨rb_decs (fun p => rb_pass hF (fun n => rfl) hd C _ p hRB fun x hx =>
    hnY x (List.mem_filter.1 hx).1) _ _, ?_⟩
  have hSt : ∀ (Δ O : List FVarId), Δ.Perm ((declParams d).filter fun x => !(bpD S d).contains x) → O.Perm Δ →
      St tkB (yvD P rrd S d b) (tParams [] (declParams d)) [] Δ O [] := by
    intro Δ O hΔ hO
    have hm : ∀ x ∈ Δ, x ∈ declParams d := fun x hx => (List.mem_filter.1 (hΔ.subset hx)).1
    refine ⟨hΔ.nodup_iff.2 (h.pnd.filter _), fun x hx => hobj x (hm x hx), fun x hx => hnY x (hΔ.subset hx),
      fun x hx ht => ?_, List.nodup_nil, fun p hp => (by cases hp), fun p hp => (by cases hp), ?_, .refl _⟩
    · rw [h.tkp x (hm x hx)] at ht; cases ht
    · rw [nt_self fun x hx => h.tkp x (hm x hx)]; exact hO
  have hsplit := List.filter_append_perm (fun x => !(RC.live C.toCtx (rrB P rrd d b)).contains x)
    ((declParams d).filter fun x => !(bpD S d).contains x)
  simp only [Bool.not_not] at hsplit
  refine ownB_decs _ (hSt _ _ hsplit ((h.owned hP1).trans hsplit.symm)) (fun x hx => by cases hx)
    fun O' V' W' Z' σ' hσ hV' hS' => ?_
  refine ownB_pass hF hY.tok hd C [] _ O' V' W' Z' σ' 0 ⟨rfl, rfl, rfl, hRB.par, fun f hf => ?_, hRB.io,
    fun x hx => ?_, fun j => ?_, fun j => .refl _, fun j => ?_, fun j x hx => ?_, fun j b hb => ?_, fun j => ?_, fun j => ?_,
    fun x hx hp => absurd (hbor ▸ hx) hp⟩ hS' (fun x hx hx1 => ?_) hV'
  · show RCB.paramFlagsB P1 S f = none
    unfold RCB.paramFlagsB; rw [hf]
  · rw [hbor] at hx
    exact ⟨hY.sub x hx, hobj x (bpD_param hx)⟩
  · exact .refl _
  · exact List.nodup_nil
  · cases hx
  · cases hb
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · by_cases hb : x ∈ bpD S d
    · exact .inr (hbor ▸ hb)
    · exact .inl (List.mem_filter.2 ⟨List.mem_filter.2 ⟨hfind x _ hx1, by simp [hb]⟩, List.contains_iff_mem.2 hx⟩)

/-! ## After the masked resets and the marked tail calls -/

/-- The body that the emitter gets; `mk`: with the masked resets. -/
def outB (mk : Bool) (P P1 : IProg) (rrd : RCB.RMode) (S : Sig) (d : Decl .impure) (b : Code .impure) : Code .impure :=
  let c := rcB P1 S (rrDc P rrd d b) (rrB P rrd d b)
  RCB.markTail d.name (if mk then RCB.rmCode [] c else c)

variable {mk : Bool}

theorem rm_outB (h : RB (yvD P rrd S d b) none (rcB P1 S (rrDc P rrd d b) (rrB P rrd d b))) :
    Rm (yvD P rrd S d b) (rcB P1 S (rrDc P rrd d b) (rrB P rrd d b)) (outB mk P P1 rrd S d b) := by
  unfold outB
  dsimp only
  refine Rm.trans ?_ (rm_markTail _ _)
  split
  · exact rm_rmCode _ [] h
  · exact .refl _

theorem DeclOK.erase (E : RrEnv P P1 S Bs) (h : DeclOK P Cs Bs d b) :
    RC.eraseRC (rcB P1 S (rrDc P rrd d b) (rrB P rrd d b)) = RC.eraseRC (rrB P rrd d b) := rcB_erase _ _ _ _

/-- **The called names of the output**: declarations of the source and builtins, resets, reuses, masked resets
    with a mask that is not zero. -/
theorem DeclOK.outCalled (E : RrEnv P P1 S Bs) (h : DeclOK P Cs Bs d b) (hin : RtIn P1 (rrB P rrd d b))
    (hP1 : P1.decl? d.name = some (rrDc P rrd d b)) (hret : RetOwned P1 S d.name) :
    ∀ f ∈ RCB.callees (outB mk P P1 rrd S d b), f ∈ RCB.callees (rrB P rrd d b) ∨
      ∃ n M, M ≠ 0 ∧ f = RCB.resetMName n M := by
  intro f hf
  have := (rm_outB (mk := mk) (ownB_decl E h hin hP1 hret).1).callees f hf
  rw [callees_congr (rcB_erase _ _ _ _)] at this
  exact this.imp id fun ⟨n, M, h0, h1, _⟩ => ⟨n, M, h0, h1⟩

/-- The names in closures of the output are those of the source. -/
theorem DeclOK.outPap (E : RrEnv P P1 S Bs) (h : DeclOK P Cs Bs d b) (hin : RtIn P1 (rrB P rrd d b))
    (hP1 : P1.decl? d.name = some (rrDc P rrd d b)) (hret : RetOwned P1 S d.name) :
    ∀ f ∈ RCB.papNames (outB mk P P1 rrd S d b), f ∈ RCB.papNames (rrB P rrd d b) := by
  intro f hf
  have := (rm_outB (mk := mk) (ownB_decl E h hin hP1 hret).1).papNames f hf
  rwa [papNames_congr (rcB_erase _ _ _ _)] at this

/-- The alternatives of the output have distinct tags. -/
theorem DeclOK.outDist (E : RrEnv P P1 S Bs) (h : DeclOK P Cs Bs d b) (hin : RtIn P1 (rrB P rrd d b))
    (hP1 : P1.decl? d.name = some (rrDc P rrd d b)) (hret : RetOwned P1 S d.name) (hdi : distC b = true) :
    distC (outB mk P P1 rrd S d b) = true := by
  refine (rm_outB (mk := mk) (ownB_decl E h hin hP1 hret).1).distC (distC_eraseRC _ ?_)
  rw [rcB_erase, eraseRC_dsynR (h.rr (rrd := rrd) E)]
  exact (rr_rrCode _ _ b).distC hdi

/-- **The ownership check accepts the output of all passes** for a declaration of the class, in every program `Q`
    that agrees with `P1` and the functions of reset and reuse on the called names. -/
theorem ownB_decl_out {Q : IProg} {F' : Name → List Bool} {Cs' Bs' : List Name} {sp' : Name → Option Sp}
    (E : RrEnv P P1 S Bs) (h : DeclOK P Cs Bs d b) (hin : RtIn P1 (rrB P rrd d b))
    (hP1 : P1.decl? d.name = some (rrDc P rrd d b)) (hret : RetOwned P1 S d.name)
    (hQ : ∀ f ∈ RCB.callees (outB mk P P1 rrd S d b),
      CallEq (plusRt P1) Q (spN rrd true) sp' (flS P1 S) F' Bs Bs' f)
    (hC : ∀ f ∈ RCB.papNames (outB mk P P1 rrd S d b), f ∈ Cs → f ∈ Cs') :
    ownB Q F' Cs' Bs' sp' (yvD P rrd S d b) [] (tParams [] (declParams d))
      (selT (flS P1 S d.name) (declParams d)) [] [] [] 0 0 (outB mk P P1 rrd S d b) = true := by
  obtain ⟨h1, h2⟩ := ownB_decl E h hin hP1 hret
  refine ownB_congr _ hQ hC (ownB_rm (sp := spN rrd true) ⟨fun n => rfl, fun n M => rfl, fun n M => ?_⟩ (rm_outB h1)
    (fun t ht => by cases ht) (ownB_congr (Bs' := Bs) _ (fun f hf => ?_) (fun _ _ h => h) h2))
  · have hn : RtName (RCB.resetMName n M) := .inr (.inr (.inl ⟨n, M, rfl⟩))
    cases hd : P1.decl? (RCB.resetMName n M) with
    | none =>
      have := sigT_rrDecl (P := plusRt P1) (f := RCB.resetMName n M) (g := RCB.resetMName n M) (k := 1) (plusRt_none hd)
      exact sigO_complete this fun t ht => List.eq_of_mem_replicate ht
    | some d1 => rw [E.noM n M] at hd; cases hd
  · rw [callees_congr (rcB_erase _ _ _ _)] at hf
    have hsp : spN rrd true f = spN rrd false f := by
      rcases h.called E f hf with ⟨-, hr⟩ | ⟨n, -, rfl⟩ | ⟨t, n, -, -, -, rfl⟩
      · rw [spN_none hr, spN_none hr]
      · rfl
      · rfl
    have hde : (plusRt P1).decl? f = P1.decl? f := by
      cases hd : P1.decl? f with
      | some d1 => exact plusRt_some hd
      | none =>
        rw [plusRt_none hd]
        refine rtDecl_none fun hr => ?_
        cases hd' : rtDecl f with
        | none =>
          rcases h.called E f hf with ⟨-, hr'⟩ | ⟨n, -, rfl⟩ | ⟨t, n, -, -, -, rfl⟩
          · exact hr' hr
          · cases hd'
          · cases hd'
        | some fd =>
          have : ∃ k, SigT rtP f fd (List.replicate k .obj) .obj := by
            unfold rtDecl at hd'
            split at hd'
            · cases hd'; exact ⟨1, sigT_rrDecl rfl⟩
            · cases hd'; exact ⟨_, sigT_rrDecl rfl⟩
            · cases hd'; exact ⟨1, sigT_rrDecl rfl⟩
            · cases hd'
          obtain ⟨k, hs⟩ := this
          obtain ⟨fd', hs'⟩ := hin f hf hr fd _ hs
          cases hd.symm.trans hs'.1
    exact ⟨hsp, by unfold sigO; rw [hde], by rw [hde], fun _ _ => rfl, fun _ h => h⟩

end PureVeir.Proof.RcMain.Gate
