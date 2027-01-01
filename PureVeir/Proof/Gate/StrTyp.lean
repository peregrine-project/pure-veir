module

public import PureVeir.Proof.Gate.ArrGate
public import PureVeir.Proof.Gate.Jumps
public import PureVeir.Proof.StrFront.Main
import all PureVeir.Compiler.RC
import all PureVeir.Compiler.RCReuse
import all PureVeir.Compiler.StrSrc
import all PureVeir.Compiler.ArrUSize
import all PureVeir.Compiler.Uniq
import all Lean.Compiler.LCNF.Basic
import all Lean.Expr

/-!
# The typing of a source with strings and words, and the passes on typed code

`tyT sg ps Γ c`: the code `c` of a program with strings, words, arrays and closures is typed. A variable is an object or a word;
only the result of a comparison is told apart, since its alternatives have tags below 256.

`Gd P Pp Γ L K n c`: all that the class `classA` asks of a piece of code of the program after the passes, in one structure.
**`gd_cK`**: the three passes (`strK`, `uszK`, `apC`) turn typed code into such code.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Gate

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Compiler.Uniq
open PureVeir.Proof.RcMain.ArrF (nmkV nmkB)
open PureVeir.Proof.RcMain.Free.Reu (altRB)
open PureVeir.Proof.RcBig (tagNB)
open PureVeir.Proof.RcMain.Live.Reu

/-! ## The typing -/

/-- The type of an object or of a word (`UInt8`, `UInt32`, `UInt64`, `USize`; a `Char` is a `UInt32`, a `Bool` a `UInt8`). -/
def wTy (t : Expr) : Bool := isObjTy (strT t)

/-- The type `UInt8` of λpure, which a comparison has. -/
def isU8 (t : Expr) : Bool :=
  match rtyOf t with
  | .ok (.u 8) => true
  | _ => false

def hasV (Γ : TEnv) (x : FVarId) : Bool := (Γ.find x).isSome
def hasA (Γ : TEnv) : Arg .impure → Bool
  | .fvar x => hasV Γ x
  | _ => true
/-- The arguments are in scope. -/
def allV (Γ : TEnv) (as : Array (Arg .impure)) : Bool := as.toList.all (hasA Γ)

/-- A number literal is below `2^63`. -/
def litOK : LitValue → Bool
  | .nat n => decide (n < 2 ^ 63)
  | .str _ => true
  | .uint8 n => decide (n.toNat < 2 ^ 63)
  | .uint16 n => decide (n.toNat < 2 ^ 63)
  | .uint32 n => decide (n.toNat < 2 ^ 63)
  | .uint64 n => decide (n.toNat < 2 ^ 63)
  | .usize n => decide (n.toNat < 2 ^ 63)

/-- The value of the variable `x` is typed. `sg`: the number of parameters of a function or a builtin; `ps`: of a function that a
    closure may have. -/
def valTT (sg ps : Name → Option Nat) (Γ : TEnv) (x : FVarId) : LetValue .impure → Bool
  | .lit l => litOK l
  | .erased => true
  | .oproj _ y _ => hasV Γ y
  | .ctor ci as _ => allV Γ as && as.size == ci.size && decide (ci.cidx < 245) && decide (ci.size < 256) && ci.usize == 0 &&
      ci.ssize == 0
  | .fap f as _ =>
    match sg f with
    | some n => allV Γ as && as.size == n
    | none => false
  | .pap f as _ =>
    match ps f with
    | some n => allV Γ as && decide (as.size < n)
    | none => false
  | .fvar h as => hasV Γ h && allV Γ as && decide (0 < as.size) && (decide (as.size = 1) || !as.toList.any (occA x))
  | _ => false

mutual
/-- **The typing of code with strings and words.** -/
def tyT (sg ps : Name → Option Nat) (Γ : TEnv) : Code .impure → Bool
  | .return x => hasV Γ x
  | .let d k => valTT sg ps Γ d.fvarId d.value && (if isCmp d.value then isU8 d.type else wTy d.type) &&
      tyT sg ps ((d.fvarId, if isCmp d.value then .u 8 else .obj) :: Γ) k
  | .cases (.mk _ _ x alts) =>
    (match Γ.find x with
      | some .obj => tagsB (2 ^ 64) alts.toList
      | some (.u w) => tagsB (2 ^ w) alts.toList
      | none => false) && tyTs sg ps Γ alts
  | .jp (.mk j _ qs _ v) k =>
    qs.toList.all (fun p => wTy p.type) && tyT sg ps (tParams Γ (qs.toList.map (·.fvarId))) v &&
      tyT sg ps (Γ.filter fun q => q.1 != j) k
  | .jmp _ as => allV Γ as
  | .unreach _ => true
  | _ => false

def tyTs (sg ps : Name → Option Nat) (Γ : TEnv) : Array (Alt .impure) → Bool
  | ⟨l⟩ => tyTl sg ps Γ l

def tyTl (sg ps : Name → Option Nat) (Γ : TEnv) : List (Alt .impure) → Bool
  | [] => true
  | a :: l => tyTa sg ps Γ a && tyTl sg ps Γ l

def tyTa (sg ps : Name → Option Nat) (Γ : TEnv) : Alt .impure → Bool
  | .ctorAlt _ c _ => tyT sg ps Γ c
  | .default c => tyT sg ps Γ c
  | .alt _ _ _ _ => false
end

/-! ## The checks on alternatives -/

theorem tyAl_iff {P : IProg} {Bs : List Name} {Γ : TEnv} : ∀ l : List (Alt .impure),
    tyAl P Bs Γ l = true ↔ ∀ a ∈ l, tyB P Bs Γ a.getCode = true
  | [] => by rw [tyAl]; simp
  | a :: l => by
    rw [tyAl, Bool.and_eq_true, tyAl_iff l, List.forall_mem_cons]
    refine and_congr_left fun _ => ?_
    cases a with
    | ctorAlt _ _ _ => rw [tyA]; rfl
    | default _ => rw [tyA]; rfl
    | alt _ _ _ h => cases h

theorem tyTl_iff {sg ps : Name → Option Nat} {Γ : TEnv} : ∀ l : List (Alt .impure),
    tyTl sg ps Γ l = true ↔ ∀ a ∈ l, tyT sg ps Γ a.getCode = true
  | [] => by rw [tyTl]; simp
  | a :: l => by
    rw [tyTl, Bool.and_eq_true, tyTl_iff l, List.forall_mem_cons]
    refine and_congr_left fun _ => ?_
    cases a with
    | ctorAlt _ _ _ => rw [tyTa]; rfl
    | default _ => rw [tyTa]; rfl
    | alt _ _ _ h => cases h

theorem lblAl_iff {L : List FVarId} : ∀ l : List (Alt .impure), lblAl L l = true ↔ ∀ a ∈ l, lblC L a.getCode = true
  | [] => by rw [lblAl]; simp
  | a :: l => by
    rw [lblAl, Bool.and_eq_true, lblAl_iff l, List.forall_mem_cons]
    refine and_congr_left fun _ => ?_
    cases a with
    | ctorAlt _ _ _ => rw [lblA]; rfl
    | default _ => rw [lblA]; rfl
    | alt _ _ _ h => cases h

/-! ## What the class asks of a piece of code -/

/-- `Pp`: the names that a closure may have; `L`, `K`: the join points in scope; `n`: a bound on the size. -/
structure Gd (P : IProg) (Pp : Name → Prop) (Γ : TEnv) (L : List FVarId) (K : JAr) (n : Nat) (c : Code .impure) : Prop where
  ty : tyB P natPrimsC Γ c = true
  pap : ∀ g ∈ RCB.papNames c, Pp g
  dist : distC c = true
  lbl : lblC L c = true
  sq : sqB true c = true
  ar : arC K c = true
  work : (workC c).length ≤ n

variable {P : IProg} {Pp : Name → Prop} {Γ : TEnv} {L : List FVarId} {K : JAr} {n m : Nat}

theorem Gd.mono {c : Code .impure} (h : Gd P Pp Γ L K n c) (hn : n ≤ m) : Gd P Pp Γ L K m c :=
  ⟨h.ty, h.pap, h.dist, h.lbl, h.sq, h.ar, Nat.le_trans h.work hn⟩

theorem Gd.let {d : LetDecl .impure} {k : Code .impure} {t : RTy} (hv : valTy P natPrimsC Γ d.value = some t)
    (ht : rtyOf d.type = .ok t) (hp : ∀ g as h, d.value = .pap g as h → Pp g) (hn : nmkV d.value = true)
    (hw : (workV d.value).length ≤ m) (hk : Gd P Pp ((d.fvarId, t) :: Γ) L (K.off [d.fvarId]) n k) :
    Gd P Pp Γ L K (m + n) (.let d k) := by
  refine ⟨?_, fun g hg => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [tyB, hv, ht]; simp [hk.ty]
  · rcases (papNames_let g).1 hg with ⟨as, h, e⟩ | hg
    · exact hp g as h e
    · exact hk.pap g hg
  · rw [distC]; exact hk.dist
  · rw [lblC]; exact hk.lbl
  · exact sqB_let.2 ⟨fun _ => hn, hk.sq⟩
  · rw [arC]; exact hk.ar
  · rw [workC, List.length_append]; exact Nat.add_le_add hw hk.work

theorem Gd.ret {x : FVarId} (h : Γ.find x = some .obj) : Gd P Pp Γ L K n (.return x) := by
  refine ⟨by rw [tyB]; simp [h], fun g hg => ?_, by simp [distC], by simp [lblC], by simp [sqB, nmkB, altRB], by simp [arC],
    by simp [workC]⟩
  rw [(leaf_ret x).pap] at hg; cases hg

theorem Gd.unreach {t : Expr} : Gd P Pp Γ L K n (.unreach t) :=
  ⟨by rw [tyB], fun g hg => (by simp [RCB.papNames] at hg), by simp [distC], by simp [lblC], by simp [sqB, nmkB, altRB],
    by simp [arC], by simp [workC]⟩

theorem Gd.jmp {j : FVarId} {as : Array (Arg .impure)} (h : allObj Γ as = true) (hl : L.contains j = true)
    (hk : K j = some as.size) : Gd P Pp Γ L K n (.jmp j as) := by
  refine ⟨by rw [tyB]; exact h, fun g hg => ?_, by simp [distC], by rw [lblC]; exact hl, by simp [sqB, nmkB, altRB],
    by rw [arC]; simp [hk], by simp [workC]⟩
  rw [(leaf_jmp j as).pap] at hg; cases hg

theorem Gd.jp {j : FVarId} {b : Name} {qs : Array (Param .impure)} {t : Expr} {v k : Code .impure}
    (hq : qs.toList.all (fun p => isObjTy p.type) = true)
    (hv : Gd P Pp (tParams Γ (qs.toList.map (·.fvarId))) L (K.off (qs.toList.map (·.fvarId))) m v)
    (hk : Gd P Pp (Γ.filter fun q => q.1 != j) (j :: L) (K.on j qs.size) n k) :
    Gd P Pp Γ L K (m + n) (.jp (.mk j b qs t v) k) := by
  refine ⟨?_, fun g hg => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [tyB, hq, hv.ty, hk.ty]; rfl
  · rw [RCB.papNames, List.mem_append] at hg
    exact hg.elim (hv.pap g) (hk.pap g)
  · rw [distC, hk.dist]; exact hv.dist
  · rw [lblC, hv.lbl, hk.lbl]; rfl
  · exact sqB_jp.2 ⟨hv.sq, hk.sq⟩
  · rw [arC, hv.ar, hk.ar]; rfl
  · rw [workC, List.length_append]; exact Nat.add_le_add hv.work hk.work

theorem flatMap_len_sum {α β : Type} {f : α → List β} {g : α → Nat} : ∀ {l : List α}, (∀ a ∈ l, (f a).length ≤ g a) →
    (l.flatMap f).length ≤ (l.map g).sum
  | [], _ => Nat.le_refl _
  | a :: l, h => by
    rw [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a List.mem_cons_self) (flatMap_len_sum fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem Gd.cases {tn : Name} {t : Expr} {x : FVarId} {alts : Array (Alt .impure)} (g : Alt .impure → Nat)
    (hx : (match Γ.find x with
      | some .obj => tagsB (2 ^ 64) alts.toList
      | some (.u w) => tagsB (2 ^ w) alts.toList
      | none => false) = true)
    (hd : (alts.toList.map ctorTag?).Nodup) (ht : ∀ a ∈ alts.toList, tagNB a = true)
    (h : ∀ a ∈ alts.toList, Gd P Pp Γ L K (g a) a.getCode) :
    Gd P Pp Γ L K (alts.toList.map g).sum (.cases (.mk tn t x alts)) := by
  refine ⟨?_, fun f hf => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [tyB, Bool.and_eq_true]
    refine ⟨hx, ?_⟩
    obtain ⟨l⟩ := alts
    rw [tyAs]; exact (tyAl_iff l).2 fun a ha => (h a ha).ty
  · rw [papNames_cases] at hf
    obtain ⟨a, ha, hf⟩ := List.mem_flatMap.1 hf
    exact (h a ha).pap f hf
  · rw [distC_cases_eq, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    exact ⟨hd, fun a ha => (h a ha).dist⟩
  · rw [lblC]
    obtain ⟨l⟩ := alts
    rw [lblAs]; exact (lblAl_iff l).2 fun a ha => (h a ha).lbl
  · exact sqB_cases.2 fun a ha => ⟨ht a ha, (h a ha).sq⟩
  · exact arC_cases.2 fun a ha => (h a ha).ar
  · rw [workC_cases]; exact flatMap_len_sum fun a ha => (h a ha).work

/-! ## The names after the passes -/

/-- The name `g` is in the program `P` a function on `n` objects with a result of type `t`. -/
def Tgt (P : IProg) (g : Name) (n : Nat) (t : RTy) : Prop :=
  (t = .obj ∧ sigO P g = some n) ∨
  (P.decl? g = none ∧ builtinSig g = some (List.replicate n .obj, t) ∧ 0 < n ∧ g ∈ natPrimsC ∧ g ∈ specPrims)

theorem allObj_iff {as : Array (Arg .impure)} : allObj Γ as = true ↔ ∀ a ∈ as.toList, argTy Γ a = some .obj := by
  unfold allObj; rw [List.all_eq_true]; exact forall₂_congr fun a _ => decide_eq_true_iff

theorem Tgt.val {g : Name} {t : RTy} {as : Array (Arg .impure)} {h} (hg : Tgt P g n t) (ha : allObj Γ as = true)
    (hs : as.size = n) : valTy P natPrimsC Γ (.fap g as h) = some t := by
  unfold valTy
  rcases hg with ⟨rfl, hg⟩ | ⟨h1, h2, h3, h4, h5⟩
  · cases hd : P.decl? g with
    | none => unfold sigO at hg; rw [hd] at hg; cases hg
    | some d => simp only [hg, ha, hs]; simp
  · have : as.toList.map (argTy Γ) = (List.replicate n RTy.obj).map some := by
      rw [List.map_replicate, ← hs, ← Array.length_toList]
      exact List.eq_replicate_iff.2 ⟨by rw [List.length_map], fun b hb => by
        obtain ⟨a, ha', rfl⟩ := List.mem_map.1 hb; exact allObj_iff.1 ha a ha'⟩
    simp only [h1, h2, this]
    simp [h4, h5, hs, h3]

/-- The name is a comparison. -/
def isCmpN (f : Name) : Bool := (cmpTab.find? (·.1 == f)).isSome

/-- **What the passes need of the names**: `sg`, `ps` are right for the names after the passes, `li` are the literals. -/
structure Tg (P : IProg) (Pp : Name → Prop) (sg ps : Name → Option Nat) (li : String → Prop) : Prop where
  call : ∀ f k, sg f = some k → ∀ box, Tgt P (uszRen (strRen box f)) k (if isCmpN f && !box then .u 8 else .obj)
  pap : ∀ f k, ps f = some k → sigO P (uszRen (strRen true f)) = some k ∧ Pp (uszRen (strRen true f))
  lit : ∀ s, li s → Tgt P (uszRen (litN s)) 0 .obj

/-! ## The passes on code -/

/-- The three passes on code. -/
def cK (c : Code .impure) : Code .impure := apC (uszK (strK litCall c))

/-- The definition after the passes for strings and words. -/
def cL (d : LetDecl .impure) (k : Code .impure) : LetDecl .impure :=
  { d with
    type := uszT (if isCmp d.value && !valUse d.fvarId k then d.type else strT d.type)
    value := uszLV (strLV litCall (valUse d.fvarId k) d.value) }

theorem cK_let (d : LetDecl .impure) (k : Code .impure) : cK (.let d k) = apL (cL d k) (cK k) := by
  unfold cK; rw [strK, uszK, apC]; rfl

theorem cK_jp (j : FVarId) (b : Name) (qs : Array (Param .impure)) (t : Expr) (v k : Code .impure) :
    cK (.jp (.mk j b qs t v) k) = .jp (.mk j b ((qs.map strP).map uszP) (uszT (strT t)) (cK v)) (cK k) := by
  unfold cK; rw [strK, uszK]; unfold uszF; rw [apC]; rfl

theorem apA_altWith (a : Alt .impure) (c : Code .impure) : apA (RC.altWith a c) = RC.altWith a (apC c) := by
  cases a with
  | ctorAlt _ _ _ => exact apA.eq_1 _ _ _
  | default _ => exact apA.eq_2 _
  | alt _ _ _ h => cases h

theorem apAl_map : ∀ l : List (Alt .impure), apAl l = l.map apA
  | [] => by rw [apAl]; rfl
  | a :: l => by rw [apAl, apAl_map l]; rfl

theorem cK_cases (tn : Name) (t : Expr) (x : FVarId) (alts : Array (Alt .impure)) : ∃ as : Array (Alt .impure),
    cK (.cases (.mk tn t x alts)) = .cases (.mk tn t x as) ∧
      as.toList = alts.toList.map fun a => RC.altWith a (cK a.getCode) := by
  unfold cK
  rw [strK, uszK]
  unfold Cases.updateAlts
  dsimp only
  rw [apC]
  refine ⟨_, rfl, ?_⟩
  have key : ∀ A : Array (Alt .impure), (A.toList = alts.toList.map fun a => RC.altWith a (uszK (strK litCall a.getCode))) →
      (apAs A).toList = alts.toList.map fun a => RC.altWith a (apC (uszK (strK litCall a.getCode))) := by
    rintro ⟨l⟩ h
    rw [apAs, apAl_map]
    dsimp only at h ⊢
    rw [h, List.map_map]
    exact List.map_congr_left fun a _ => apA_altWith a _
  refine key _ ?_
  have h1 : ∀ A : Array (Alt .impure), (Cases.mk tn t x A).alts = A := fun _ => rfl
  simp only [h1, Array.toList_map, Array.toList_attach, List.map_map, Function.comp_def]
  have h2 : ∀ (l : List (Alt .impure)) (F : Alt .impure → Alt .impure), l.attach.map (fun x => F x.1) = l.map F :=
    fun l F => List.attach_map_val
  simp [RCPass.altWith_getCode, RCPass.altWith_altWith, Function.comp_def,
    h2 _ fun x => RC.altWith x (uszK x.getCode)]

theorem cK_ret (x : FVarId) : cK (.return x) = .return x := by
  unfold cK; rw [show strK litCall (.return x) = .return x by rw [strK] <;> simp, show uszK (.return x) = .return x by rw [uszK] <;> simp]
  rw [apC] <;> simp
theorem cK_jmp (j : FVarId) (as : Array (Arg .impure)) : cK (.jmp j as) = .jmp j as := by
  unfold cK; rw [show strK litCall (.jmp j as) = .jmp j as by rw [strK] <;> simp, show uszK (.jmp j as) = .jmp j as by rw [uszK] <;> simp]
  rw [apC] <;> simp
theorem cK_unreach (t : Expr) : cK (.unreach t) = .unreach t := by
  unfold cK; rw [show strK litCall (.unreach t) = .unreach t by rw [strK] <;> simp, show uszK (.unreach t) = .unreach t by rw [uszK] <;> simp]
  rw [apC] <;> simp

/-! ## The types -/

theorem isConstOf_const (n m : Name) (us : List Level) : (Expr.const n us).isConstOf m = (n == m) := by
  unfold Expr.isConstOf; rfl

theorem ty_u8 : rtyOf (uszT (.const ``UInt8 [])) = .ok (.u 8) := by
  unfold uszT; rw [isConstOf_const, if_neg (by simp)]; rfl

theorem ty_u8b : rtyOf (uszT (strT (.const ``UInt8 []))) = .ok .obj := by
  unfold strT; rw [isConstOf_const, beq_self_eq_true]
  simp only [Bool.true_or, if_true]
  unfold uszT strTy; rw [isConstOf_const, if_neg (by simp)]; rfl

theorem uszT_strT (t : Expr) : uszT (strT t) = strT t := by
  unfold uszT strT
  split
  · unfold strTy; rw [isConstOf_const, if_neg (by simp)]
  · rename_i h
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at h
    rw [h.2]; rfl

theorem rty_word {t : Expr} (h : wTy t = true) : rtyOf (uszT (strT t)) = .ok .obj := by
  rw [uszT_strT]; exact isObjTy_sound h

theorem isU8_eq {t : Expr} (h : isU8 t = true) : t = .const ``UInt8 [] := by
  unfold isU8 rtyOf at h
  split at h
  · rename_i h1
    split at h1 <;> first | rfl | (cases h1; done) | skip
    all_goals (split at h1 <;> cases h1)
  · cases h

/-! ## The variables -/

/-- The variables of the source are objects in the new program, but the result of a comparison that only a `cases` reads. -/
def Rel (Γs Γ' : TEnv) (c : Code .impure) : Prop :=
  ∀ x t, Γs.find x = some t → Γ'.find x = some .obj ∨ (t = .u 8 ∧ Γ'.find x = some (.u 8) ∧ valUse x c = false)

theorem valUse_cases {x : FVarId} {cs : Cases .impure} (h : valUse x (.cases cs) = false) :
    ∀ a ∈ cs.alts.toList, valUse x a.getCode = false := by
  rw [valUse] at h
  intro a ha
  have := List.any_eq_false.1 h ⟨a, Array.mem_toList_iff.1 ha⟩ (Array.mem_toList_iff.2 (Array.mem_attach _ _))
  simpa using this

theorem allV_obj {Γs Γ' : TEnv} {as : Array (Arg .impure)} (h : allV Γs as = true)
    (hu : ∀ y ∈ RC.argsVars as, ∀ t, Γs.find y = some t → Γ'.find y = some .obj) : allObj Γ' as = true := by
  refine allObj_iff.2 fun a ha => ?_
  have h1 := List.all_eq_true.1 h a ha
  cases a with
  | fvar y =>
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 h1
    exact hu y (List.mem_flatMap.2 ⟨_, ha, List.mem_singleton.2 rfl⟩) t ht
  | _ => rfl

/-! ## A value -/

variable {sg ps : Name → Option Nat} {li : String → Prop} {Γs Γ' : TEnv}

/-- The string literal of a value. -/
def litsV : LetValue .impure → List String
  | .lit (.str s) => [s]
  | _ => []

theorem litsOf_let (d : LetDecl .impure) (k : Code .impure) : litsOf (.let d k) = litsV d.value ++ litsOf k := by
  rw [litsOf]; congr 1

/-- The size of a value after the passes: a string literal becomes a call. -/
def wV (v : LetValue .impure) : Nat := (workV v).length + (litsV v).length

/-- What the passes make of a value. -/
theorem val_ty (T : Tg P Pp sg ps li) {x : FVarId} {v : LetValue .impure} (h : valTT sg ps Γs x v = true)
    (hu : ∀ y ∈ RC.letVars v, ∀ t, Γs.find y = some t → Γ'.find y = some .obj) (box : Bool)
    (hl : ∀ s, v = .lit (.str s) → li s) (hf : ∀ f as, v = .fvar f as → as.size = 1) (hq : nmkV v = true) :
    valTy P natPrimsC Γ' (uszLV (strLV litCall box v)) = some (if isCmp v && !box then .u 8 else .obj) ∧
      (∀ g as h, uszLV (strLV litCall box v) = .pap g as h → Pp g) ∧ nmkV (uszLV (strLV litCall box v)) = true ∧
      (workV (uszLV (strLV litCall box v))).length ≤ wV v := by
  have one : ∀ y, y ∈ RC.letVars v → hasV Γs y = true → Γ'.find y = some .obj := fun y hy h1 => by
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 h1; exact hu y hy t ht
  cases v with
  | lit l =>
    have nat : ∀ k, k < 2 ^ 63 → valTy P natPrimsC Γ' (.lit (.nat k)) = some .obj := fun k hk => by
      unfold valTy; simp only [if_pos hk]
    simp only [valTT] at h
    cases l with
    | str s =>
      refine ⟨?_, fun _ _ _ h => (by cases h), rfl, by simp [strLV, litCall, uszLV, workV, wV, litsV]⟩
      exact (T.lit s (hl s rfl)).val (h := by rfl) (by rfl) rfl
    | nat k => exact ⟨nat k (of_decide_eq_true h), fun _ _ _ h => (by cases h), rfl, Nat.zero_le _⟩
    | uint8 k => exact ⟨nat _ (of_decide_eq_true h), fun _ _ _ h => (by cases h), rfl, Nat.zero_le _⟩
    | uint16 k => exact ⟨nat _ (of_decide_eq_true h), fun _ _ _ h => (by cases h), rfl, Nat.zero_le _⟩
    | uint32 k => exact ⟨nat _ (of_decide_eq_true h), fun _ _ _ h => (by cases h), rfl, Nat.zero_le _⟩
    | uint64 k => exact ⟨nat _ (of_decide_eq_true h), fun _ _ _ h => (by cases h), rfl, Nat.zero_le _⟩
    | usize k => exact ⟨nat _ (of_decide_eq_true h), fun _ _ _ h => (by cases h), rfl, Nat.zero_le _⟩
  | erased => exact ⟨rfl, fun _ _ _ h => (by cases h), rfl, Nat.zero_le _⟩
  | oproj i y _ =>
    refine ⟨?_, fun _ _ _ h => (by cases h), rfl, Nat.zero_le _⟩
    show valTy P natPrimsC Γ' (.oproj i y _) = _
    unfold valTy
    simp only [one y (List.mem_singleton.2 rfl) h, if_true]; rfl
  | ctor ci as _ =>
    refine ⟨?_, fun _ _ _ h => (by cases h), hq, Nat.le_add_right _ _⟩
    show valTy P natPrimsC Γ' (.ctor ci as _) = _
    simp only [valTT] at h
    simp only [Bool.and_eq_true] at h
    unfold valTy
    simp only [allV_obj h.1.1.1.1.1 hu, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2, Bool.and_self, if_true]; rfl
  | fap f as _ =>
    simp only [valTT] at h
    split at h
    · rename_i k hk
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact ⟨(T.call f k hk box).val (allV_obj h.1 hu) h.2, fun _ _ _ h => (by cases h), rfl, Nat.le_add_right _ _⟩
    · cases h
  | pap f as _ =>
    simp only [valTT] at h
    split at h
    · rename_i k hk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨h1, h2⟩ := T.pap f k hk
      refine ⟨?_, fun g as' h' e => ?_, rfl, Nat.le_add_right _ _⟩
      · show valTy P natPrimsC Γ' (.pap (uszRen (strRen true f)) as _) = _
        unfold valTy
        simp only [h1, allV_obj h.1 hu, h.2, decide_true, Bool.and_self, if_true]; rfl
      · cases e; exact h2
    · cases h
  | fvar f as =>
    refine ⟨?_, fun _ _ _ h => (by cases h), rfl, Nat.zero_le _⟩
    simp only [valTT] at h
    simp only [Bool.and_eq_true] at h
    show valTy P natPrimsC Γ' (.fvar f as) = _
    unfold valTy
    rw [if_pos ⟨one f List.mem_cons_self h.1.1.1, allV_obj h.1.1.2 fun y hy => hu y (List.mem_cons_of_mem _ hy), hf f as rfl⟩]; rfl
  | _ => cases h

/-! ## Closures applied to several arguments -/

theorem off_off (K : JAr) (x : FVarId) : (K.off [x]).off [x] = K.off [x] := by
  funext i; unfold JAr.off; split <;> rfl

theorem gd_chA {d : LetDecl .impure} {k : Code .impure} {Γ0 : TEnv} {K' : JAr} (hK' : K'.off [d.fvarId] = K')
    (ht : rtyOf d.type = .ok .obj)
    (hk : ∀ Γ, (∀ y, y ≠ d.fvarId → Γ.find y = Γ0.find y) → Γ.find d.fvarId = some .obj → Gd P Pp Γ L K' n k) :
    ∀ (as : List (Arg .impure)) (f : FVarId) (Γ : TEnv) (K : JAr), K.off [d.fvarId] = K' →
      (∀ y, y ≠ d.fvarId → Γ.find y = Γ0.find y) → Γ.find f = some .obj →
      (∀ a ∈ as, argTy Γ0 a = some .obj ∧ occA d.fvarId a = false) → as ≠ [] → Gd P Pp Γ L K n (chA d k f as)
  | [], _, _, _, _, _, _, _, h => absurd rfl h
  | a :: as, f, Γ, K, hK, hΓ, hf, ha, _ => by
    have hΓ' : ∀ y, y ≠ d.fvarId → TEnv.find ((d.fvarId, RTy.obj) :: Γ) y = Γ0.find y := fun y hy => by
      rw [TEnv.find_cons, beq_false_of_ne (Ne.symm hy)]; exact hΓ y hy
    have hx : TEnv.find ((d.fvarId, RTy.obj) :: Γ) d.fvarId = some .obj := by rw [TEnv.find_cons, beq_self_eq_true]; rfl
    have h1 : argTy Γ a = some .obj := by
      obtain ⟨h1, h2⟩ := ha a List.mem_cons_self
      cases a with
      | fvar y => exact (hΓ y (by simpa [occA] using h2)).trans h1
      | _ => rfl
    have hrest : Gd P Pp ((d.fvarId, .obj) :: Γ) L (K.off [d.fvarId]) n (chA d k d.fvarId as) := by
      rw [hK]
      cases as with
      | nil => rw [chA]; exact hk _ hΓ' hx
      | cons b as => exact gd_chA hK' ht hk (b :: as) d.fvarId _ K' hK' hΓ' hx (fun c hc => ha c (List.mem_cons_of_mem _ hc)) (by simp)
    rw [chA]
    have := Gd.let (m := 0) (K := K) (d := { d with value := .fvar f #[a] }) (t := .obj)
      (by unfold valTy; simp [hf, allObj, h1]) ht (fun _ _ _ h => by cases h) rfl (Nat.le_refl _) hrest
    rwa [Nat.zero_add] at this

/-! ## The code -/

/-- What the source satisfies at a piece of code. -/
structure Sc (sg ps : Name → Option Nat) (li : String → Prop) (Γs : TEnv) (L : List FVarId) (K : JAr) (c : Code .impure) : Prop where
  ty : tyT sg ps Γs c = true
  dist : distC c = true
  lbl : lblC L c = true
  sq : sqB true c = true
  ar : arC K c = true
  lits : ∀ s ∈ litsOf c, li s

/-- The size of code: its calls and closures, two for each constructor application, and one for each string literal. -/
def szC (c : Code .impure) : Nat := (workC c).length + (litsOf c).length

theorem litsOf_cases (cs : Cases .impure) : litsOf (.cases cs) = cs.alts.toList.flatMap fun a => litsOf a.getCode := by
  rw [litsOf]; exact flat_attach _ _

theorem sum_add_le {α β γ : Type} {f : α → List β} {g : α → List γ} : ∀ l : List α,
    (l.map fun a => (f a).length + (g a).length).sum = (l.flatMap f).length + (l.flatMap g).length
  | [] => rfl
  | a :: l => by
    rw [List.map_cons, List.sum_cons, sum_add_le l, List.flatMap_cons, List.flatMap_cons, List.length_append, List.length_append]
    omega

theorem Rel.let {d : LetDecl .impure} {k : Code .impure} {t : RTy} {Γ'' : TEnv} (h : Rel Γs Γ' (.let d k))
    (h1 : ∀ y, y ≠ d.fvarId → Γ''.find y = Γ'.find y)
    (h2 : Γ''.find d.fvarId = some .obj ∨ (t = .u 8 ∧ Γ''.find d.fvarId = some (.u 8) ∧ valUse d.fvarId k = false)) :
    Rel ((d.fvarId, t) :: Γs) Γ'' k := by
  intro x u hx
  rw [TEnv.find_cons] at hx
  by_cases he : d.fvarId = x
  · subst he
    rw [beq_self_eq_true] at hx
    obtain rfl := Option.some.inj hx
    exact h2
  · rw [beq_false_of_ne he] at hx
    rw [h1 x (Ne.symm he)]
    refine (h x u hx).imp id fun h => ⟨h.1, h.2.1, ?_⟩
    have := h.2.2
    rw [valUse, Bool.or_eq_false_iff] at this
    exact this.2

theorem filter_find (Γ : TEnv) (j x : FVarId) :
    TEnv.find (Γ.filter fun q => q.1 != j) x = if x = j then none else Γ.find x := by
  induction Γ with
  | nil => simp [TEnv.find]
  | cons q Γ ih =>
    obtain ⟨y, t⟩ := q
    rw [List.filter_cons]
    by_cases h : y = j
    · subst h
      simp only [bne_self_eq_false, Bool.false_eq_true, if_false, ih, TEnv.find_cons]
      by_cases h' : x = y
      · simp [h']
      · simp [h', Ne.symm h']
    · have : (y != j) = true := by simpa using h
      simp only [this, if_true, TEnv.find_cons, ih]
      by_cases h' : y = x
      · subst h'; simp [h]
      · simp [h']

theorem tag_altWith (F : Code .impure → Code .impure) (l : List (Alt .impure)) :
    (l.map fun a => RC.altWith a (F a.getCode)).map ctorTag? = l.map ctorTag? := by
  rw [List.map_map]; exact List.map_congr_left fun a _ => altWith_tag a _

theorem tagsB_altWith (F : Code .impure → Code .impure) (k : Nat) (l : List (Alt .impure)) :
    tagsB k (l.map fun a => RC.altWith a (F a.getCode)) = tagsB k l := by
  unfold tagsB; rw [List.all_map]
  congr 1; funext a
  simp only [Function.comp_apply, altWith_tag]

/-- **The passes turn typed code of the source into code of the class.** -/
theorem gd_cK (T : Tg P Pp sg ps li) : ∀ (c : Code .impure) (Γs Γ' : TEnv) (L : List FVarId) (K : JAr), Rel Γs Γ' c →
    Sc sg ps li Γs L K c → Gd P Pp Γ' L K (szC c) (cK c)
  | .return x, Γs, Γ', L, K, hR, h => by
    have h1 := h.ty
    rw [tyT] at h1
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 h1
    rw [cK_ret]
    refine .ret ((hR x t ht).resolve_right fun h => ?_)
    have := h.2.2
    simp [valUse] at this
  | .unreach t, Γs, Γ', L, K, hR, h => by rw [cK_unreach]; exact .unreach
  | .jmp j as, Γs, Γ', L, K, hR, h => by
    have h1 := h.ty
    have h2 := h.lbl
    have h3 := h.ar
    rw [tyT] at h1; rw [lblC] at h2; rw [arC, decide_eq_true_eq] at h3
    rw [cK_jmp]
    refine .jmp (allV_obj h1 fun y hy t ht => (hR y t ht).resolve_right fun h => ?_) h2 h3
    have := h.2.2
    simp [valUse, hy] at this
  | .let d k, Γs, Γ', L, K, hR, h => by
    have h1 := h.ty
    rw [tyT] at h1
    simp only [Bool.and_eq_true] at h1
    obtain ⟨⟨hv, ht⟩, hk⟩ := h1
    have hu : ∀ y ∈ RC.letVars d.value, ∀ t, Γs.find y = some t → Γ'.find y = some .obj := fun y hy t hyt =>
      (hR y t hyt).resolve_right fun h => by
        have := h.2.2
        rw [valUse, Bool.or_eq_false_iff] at this
        simp [hy] at this
    obtain ⟨hq, hsq⟩ := sqB_let.1 h.sq
    have hlt := h.lits
    rw [litsOf_let] at hlt
    have hSk: Sc sg ps li ((d.fvarId, if isCmp d.value then .u 8 else .obj) :: Γs) L (K.off [d.fvarId]) k :=
      ⟨hk, by have := h.dist; rwa [distC] at this, by have := h.lbl; rwa [lblC] at this, hsq,
        by have := h.ar; rwa [arC] at this, fun s hs => hlt s (List.mem_append_right _ hs)⟩
    have hsz : szC (.let d k) = wV d.value + szC k := by
      unfold szC wV
      rw [workC, litsOf_let, List.length_append, List.length_append]
      omega
    have hty: rtyOf (cL d k).type = .ok (if isCmp d.value && !valUse d.fvarId k then .u 8 else .obj) := by
      show rtyOf (uszT _) = _
      by_cases hc : isCmp d.value = true
      · rw [if_pos hc] at ht
        rw [isU8_eq ht, hc]
        cases hb : valUse d.fvarId k
        · exact ty_u8
        · exact ty_u8b
      · rw [if_neg hc] at ht
        simp only [hc, Bool.false_and, Bool.false_eq_true, if_false]
        exact rty_word ht
    rw [cK_let, hsz]
    have plain : (∀ f as, d.value = .fvar f as → as.size = 1) → Gd P Pp Γ' L K (wV d.value + szC k) (.let (cL d k) (cK k)) := fun hf => by
      obtain ⟨a1, a2, a3, a4⟩ := val_ty T hv hu (valUse d.fvarId k) (fun s hs => hlt s (List.mem_append_left _ (by rw [hs]; exact List.mem_singleton.2 rfl)))
        hf (hq rfl)
      refine .let a1 hty a2 a3 a4 (gd_cK T k _ _ L _ (hR.let (fun y hy => ?_) ?_) hSk)
      · rw [TEnv.find_cons]; show (if (d.fvarId == y) = true then _ else _) = _; rw [beq_false_of_ne (Ne.symm hy)]; rfl
      · rw [TEnv.find_cons]
        show (if (d.fvarId == d.fvarId) = true then _ else _) = _ ∨ _ ∧ (if (d.fvarId == d.fvarId) = true then _ else _) = _ ∧ _
        rw [beq_self_eq_true, if_pos rfl]
        cases isCmp d.value <;> cases valUse d.fvarId k <;> simp
    by_cases hf : ∃ f as, d.value = .fvar f as ∧ as.size ≠ 1
    · obtain ⟨f, as, he, hs⟩ := hf
      have hcv : (cL d k).value = .fvar f as := by unfold cL; rw [he]; rfl
      have hnc : isCmp d.value = false := by rw [he]; rfl
      have hv' := hv
      rw [he] at hv'
      simp only [valTT] at hv'
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hv'
      obtain ⟨⟨⟨v1, v2⟩, v3⟩, v4⟩ := hv'
      have v4 := v4.resolve_left hs
      rw [he] at hu
      unfold apL
      rw [hcv]
      dsimp only
      rw [if_pos ⟨by omega, v4⟩]
      rw [hnc] at hty hSk
      refine (gd_chA (d := cL d k) (Γ0 := Γ') (off_off K _) hty (fun Γ hΓ hx => ?_) as.toList f Γ' K rfl (fun _ _ => rfl) ?_
        (fun a ha => ⟨?_, ?_⟩) ?_).mono (Nat.le_add_left _ _)
      · exact gd_cK T k _ _ L _ (hR.let hΓ (.inl hx)) hSk
      · obtain ⟨t, h1⟩ := Option.isSome_iff_exists.1 v1; exact hu f List.mem_cons_self t h1
      · exact allObj_iff.1 (allV_obj v2 fun y hy => hu y (List.mem_cons_of_mem _ hy)) a ha
      · exact Bool.eq_false_iff.2 (List.any_eq_false.1 v4 a ha)
      · intro h0
        have h1 : as.toList.length = 0 := by rw [h0]; rfl
        rw [Array.length_toList] at h1
        omega
    · have hf' : ∀ f as, d.value = .fvar f as → as.size = 1 := fun f as he =>
        Decidable.byContradiction fun hs => hf ⟨f, as, he, hs⟩
      have hp := plain hf'
      have : apL (cL d k) (cK k) = .let (cL d k) (cK k) := by
        unfold apL
        split
        · rename_i f as he
          have he' : d.value = .fvar f as := by
            revert he; unfold cL; dsimp only
            cases d.value with
            | lit l => cases l <;> exact fun h => by cases h
            | fvar f as => exact fun h => h
            | _ => exact fun h => by cases h
          rw [if_neg]
          rw [hf' f as he']; exact fun h => absurd h.1 (by decide)
        · rfl
      rw [this]; exact hp
  | .jp (.mk j b qs t v) k, Γs, Γ', L, K, hR, h => by
    have h1 := h.ty
    rw [tyT] at h1
    simp only [Bool.and_eq_true] at h1
    obtain ⟨⟨hq, hv⟩, hk⟩ := h1
    have hd := h.dist
    rw [distC, Bool.and_eq_true] at hd
    have hl := h.lbl
    rw [lblC, Bool.and_eq_true] at hl
    obtain ⟨s1, s2⟩ := sqB_jp.1 h.sq
    have ha := h.ar
    rw [arC, Bool.and_eq_true] at ha
    have hlt := h.lits
    rw [litsOf] at hlt
    have hids : ((qs.map strP).map uszP).toList.map (·.fvarId) = qs.toList.map (·.fvarId) := by
      simp [Function.comp_def, strP, uszP]
    have hsz : szC (.jp (.mk j b qs t v) k) = szC v + szC k := by
      unfold szC
      rw [workC, litsOf, List.length_append, List.length_append]
      show (workC v).length + _ + ((litsOf v).length + _) = _
      omega
    have hu : ∀ x, valUse x (.jp (.mk j b qs t v) k) = false → valUse x v = false ∧ valUse x k = false := fun x hx => by
      rw [valUse, Bool.or_eq_false_iff] at hx; exact hx
    rw [cK_jp, hsz]
    refine .jp ?_ ?_ ?_
    · rw [List.all_eq_true] at hq ⊢
      intro p hp
      simp only [Array.toList_map, List.mem_map] at hp
      obtain ⟨_, ⟨p, hp, rfl⟩, rfl⟩ := hp
      show isObjTy (uszT (strT p.type)) = true
      rw [uszT_strT]; exact hq p hp
    · rw [hids]
      refine gd_cK T v _ _ L _ (fun x u hx => ?_) ⟨hv, hd.2, hl.1, s1, ha.1, fun s hs => hlt s (List.mem_append_left _ hs)⟩
      rw [tParams_find] at hx ⊢
      by_cases hm : x ∈ qs.toList.map (·.fvarId)
      · rw [if_pos hm]; exact .inl rfl
      · rw [if_neg hm] at hx ⊢
        exact (hR x u hx).imp id fun h => ⟨h.1, h.2.1, (hu x h.2.2).1⟩
    · have hs : ((qs.map strP).map uszP).size = qs.size := by simp
      rw [hs]
      refine gd_cK T k _ _ (j :: L) _ (fun x u hx => ?_) ⟨hk, hd.1, hl.2, s2, ha.2, fun s hs => hlt s (List.mem_append_right _ hs)⟩
      rw [filter_find] at hx ⊢
      by_cases hm : x = j
      · rw [if_pos hm] at hx; cases hx
      · rw [if_neg hm] at hx ⊢
        exact (hR x u hx).imp id fun h => ⟨h.1, h.2.1, (hu x h.2.2).2⟩
  | .cases (.mk tn t x alts), Γs, Γ', L, K, hR, h => by
    have h1 := h.ty
    rw [tyT, Bool.and_eq_true] at h1
    obtain ⟨hx, hts⟩ := h1
    have hts : ∀ a ∈ alts.toList, tyT sg ps Γs a.getCode = true := by
      obtain ⟨l⟩ := alts; rw [tyTs] at hts; exact (tyTl_iff l).1 hts
    have hd := h.dist
    rw [distC_cases_eq, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hd
    have hl := h.lbl
    have hl : ∀ a ∈ alts.toList, lblC L a.getCode = true := by
      obtain ⟨l⟩ := alts; rw [lblC, lblAs] at hl; exact (lblAl_iff l).1 hl
    have hs := sqB_cases.1 h.sq
    have ha := arC_cases.1 h.ar
    have hlt := h.lits
    rw [litsOf_cases] at hlt
    have hsz : szC (.cases (.mk tn t x alts)) = (alts.toList.map fun a => szC a.getCode).sum := by
      unfold szC; rw [workC_cases, litsOf_cases]; exact (sum_add_le _).symm
    obtain ⟨as, he, has⟩ := cK_cases tn t x alts
    have key : ∀ a ∈ alts.toList, Gd P Pp Γ' L K (szC a.getCode) (cK a.getCode) := fun a hm =>
      gd_cK T a.getCode _ _ L K (fun y u hy => (hR y u hy).imp id fun h => ⟨h.1, h.2.1, valUse_cases (cs := .mk tn t x alts) h.2.2 a hm⟩)
        ⟨hts a hm, hd.2 a hm, hl a hm, (hs a hm).2, ha a hm, fun s h1 => hlt s (List.mem_flatMap.2 ⟨a, hm, h1⟩)⟩
    rw [he]
    have hg : Gd P Pp Γ' L K (as.toList.map fun a => (workC a.getCode).length).sum (.cases (.mk tn t x as)) := by
      refine .cases _ ?_ (by rw [has, tag_altWith]; exact hd.1) (fun a hm => ?_) fun a hm => ?_
      · rw [has]
        simp only [tagsB_altWith]
        cases hf : Γs.find x with
        | none => rw [hf] at hx; cases hx
        | some u =>
          rw [hf] at hx
          have big : tagsB (2 ^ 64) alts.toList = true := by
            unfold tagsB
            refine List.all_eq_true.2 fun a ha => ?_
            have := (hs a ha).1
            unfold tagNB at this
            cases hk : ctorTag? a with
            | none => rfl
            | some k =>
              rw [hk] at this
              simp only [Bool.and_eq_true, decide_eq_true_eq] at this
              exact decide_eq_true (by omega)
          rcases hR x u hf with h1 | ⟨rfl, h1, -⟩
          · rw [h1]; exact big
          · rw [h1]; exact hx
      · rw [has] at hm
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hm
        have := (hs b hb).1
        unfold tagNB at this ⊢
        rwa [altWith_tag]
      · rw [has] at hm
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hm
        rw [altWith_code]
        have := key b hb
        exact ⟨this.ty, this.pap, this.dist, this.lbl, this.sq, this.ar, Nat.le_refl _⟩
    refine hg.mono ?_
    rw [hsz, has, List.map_map]
    refine sum_map_le fun a hm => ?_
    simp only [Function.comp_apply, altWith_code]
    exact (key a hm).work
  | .uset .., _, _, _, _, _, h => by have := h.ty; simp [tyT] at this
  | .sset .., _, _, _, _, _, h => by have := h.ty; simp [tyT] at this
  | .inc .., _, _, _, _, _, h => by have := h.ty; simp [tyT] at this
  | .dec .., _, _, _, _, _, h => by have := h.ty; simp [tyT] at this
  | .oset .., _, _, _, _, _, h => by have := h.ty; simp [tyT] at this
  | .setTag .., _, _, _, _, _, h => by have := h.ty; simp [tyT] at this
  | .del .., _, _, _, _, _, h => by have := h.ty; simp [tyT] at this
  | .fun _ _ hh, _, _, _, _, _, _ => by cases hh
termination_by c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := Array.sizeOf_lt_of_mem (Array.mem_toList_iff.1 hm); have := Alt.sizeOf_getCode_lt a; omega)

end PureVeir.Proof.RcMain.Gate
