module

public import PureVeir.Proof.Gate.Uniq
public import PureVeir.Proof.Gate.Class
import all PureVeir.Compiler.RC
import all PureVeir.Compiler.RCReuse
import all Lean.Compiler.LCNF.Basic

/-!
# Typed code is in the class after the pass that gives distinct names

`tyB Pg Bs Γ c`: the code `c` is typed. There is no condition on the names of the bound variables, on unused join points or on
unreachable code, and arguments may be erased. `tyB_dsyn`: after `uqC` and `subK` such code is in the fragment `DSynP`.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Gate

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Compiler.Uniq
open PureVeir.Proof.RcMain.Live.Bor (pfT)
open PureVeir.Proof.RcMain.Live.Reu

/-! ## The typing of the source -/

/-- The type of an argument. An erased one is an object. -/
def argTy (Γ : TEnv) : Arg .impure → Option RTy
  | .fvar x => Γ.find x
  | _ => some .obj

def allObj (Γ : TEnv) (as : Array (Arg .impure)) : Bool := as.toList.all fun a => decide (argTy Γ a = some .obj)

/-- The type of a value. `Bs`: the builtins. -/
def valTy (Pg : IProg) (Bs : List Name) (Γ : TEnv) : LetValue .impure → Option RTy
  | .oproj _ x _ => if Γ.find x = some .obj then some .obj else none
  | .ctor ci as _ =>
    if allObj Γ as && as.size == ci.size && decide (ci.cidx < 245) && decide (ci.size < 256) && ci.usize == 0 && ci.ssize == 0
    then some .obj else none
  | .erased => some .obj
  | .lit l =>
    match l with
    | .nat n => if n < 2 ^ 63 then some .obj else none
    | l => (litUInt l).map fun p => .u p.2
  | .fap f as _ =>
    match Pg.decl? f with
    | some _ =>
      match sigO Pg f with
      | some n => if allObj Γ as && as.size == n then some .obj else none
      | none => none
    | none =>
      match builtinSig f with
      | some (ps, rt) =>
        if decide (0 < as.size) && decide (as.toList.map (argTy Γ) = ps.map some) && decide (f ∈ Bs) && decide (f ∈ specPrims)
        then some rt else none
      | none => none
  | .pap g as _ =>
    match sigO Pg g with
    | some n => if allObj Γ as && decide (as.size < n) then some .obj else none
    | none => none
  | .fvar h as => if Γ.find h = some .obj ∧ allObj Γ as = true ∧ as.size = 1 then some .obj else none
  | _ => none

mutual
/-- **The typing of code.** -/
def tyB (Pg : IProg) (Bs : List Name) (Γ : TEnv) : Code .impure → Bool
  | .return x => decide (Γ.find x = some .obj)
  | .let d k =>
    match valTy Pg Bs Γ d.value, rtyOf d.type with
    | some t, .ok t' => decide (t = t') && tyB Pg Bs ((d.fvarId, t) :: Γ) k
    | _, _ => false
  | .cases (.mk _ _ x alts) =>
    (match Γ.find x with
      | some .obj => tagsB (2 ^ 64) alts.toList
      | some (.u w) => tagsB (2 ^ w) alts.toList
      | none => false) && tyAs Pg Bs Γ alts
  | .jp (.mk j _ ps _ v) k =>
    ps.toList.all (fun p => isObjTy p.type) && tyB Pg Bs (tParams Γ (ps.toList.map (·.fvarId))) v &&
      tyB Pg Bs (Γ.filter fun q => q.1 != j) k
  | .jmp _ as => allObj Γ as
  | .unreach _ => true
  | _ => false

def tyAs (Pg : IProg) (Bs : List Name) (Γ : TEnv) : Array (Alt .impure) → Bool
  | ⟨l⟩ => tyAl Pg Bs Γ l

def tyAl (Pg : IProg) (Bs : List Name) (Γ : TEnv) : List (Alt .impure) → Bool
  | [] => true
  | a :: l => tyA Pg Bs Γ a && tyAl Pg Bs Γ l

def tyA (Pg : IProg) (Bs : List Name) (Γ : TEnv) : Alt .impure → Bool
  | .ctorAlt _ c _ => tyB Pg Bs Γ c
  | .default c => tyB Pg Bs Γ c
  | .alt _ _ _ _ => false
end

/-! ## The bound variables after the pass -/

theorem binds_cases (cs : Cases .impure) : binds (.cases cs) = cs.alts.toList.flatMap fun a => binds a.getCode := by
  rw [binds]; exact flat_attach _ _

/-- The bound variables are numbers in the interval, and distinct. -/
def InB (n m : Nat) (l : List FVarId) : Prop := l.Nodup ∧ ∀ x ∈ l, ∃ i, n ≤ i ∧ i < m ∧ x = uN i

theorem InB.nil {n m : Nat} : InB n m [] := ⟨List.nodup_nil, fun _ h => by cases h⟩

theorem InB.append {a b c : Nat} {l l' : List FVarId} (h : InB a b l) (h' : InB b c l') (h1 : a ≤ b) (h2 : b ≤ c) :
    InB a c (l ++ l') := by
  refine ⟨List.nodup_append.2 ⟨h.1, h'.1, fun x hx y hy he => ?_⟩, fun x hx => ?_⟩
  · obtain ⟨i, -, h3, rfl⟩ := h.2 x hx
    obtain ⟨j, h4, -, h5⟩ := h'.2 y hy
    have := uN_inj (he.trans h5); omega
  · rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨i, h3, h4, h5⟩ := h.2 x hx; exact ⟨i, h3, by omega, h5⟩
    · obtain ⟨i, h3, h4, h5⟩ := h'.2 x hx; exact ⟨i, by omega, h4, h5⟩

theorem InB.one (n : Nat) : InB n (n + 1) [uN n] :=
  ⟨by simp, fun x hx => ⟨n, Nat.le_refl _, Nat.lt_succ_self _, List.mem_singleton.1 hx⟩⟩

theorem InB.uNs (k n : Nat) : InB n (n + k) (uNs k n) := ⟨uNs_nodup k n, fun _ h => mem_uNs.1 h⟩

theorem InB.wide {a b c : Nat} {l : List FVarId} (h : InB b c l) (h1 : a ≤ b) : InB a c l :=
  ⟨h.1, fun x hx => by obtain ⟨i, h3, h4, h5⟩ := h.2 x hx; exact ⟨i, by omega, h4, h5⟩⟩

theorem jpParams_uq (j : FVarId) (b : Name) (ps : Array (Param .impure)) (n : Nat) (t : Expr) (v : Code .impure) :
    jpParams (.mk j b (rnPl ps.toList n).toArray t v) = uNs ps.size n := by
  have := rnPl_ids ps.toList n
  rw [Array.length_toList] at this
  exact this

theorem binds_leaf {c : Code .impure} (h : ∀ d k, c ≠ .let d k) (h1 : ∀ d k, c ≠ .jp d k) (h2 : ∀ cs, c ≠ .cases cs)
    (h3 : ∀ x n cc pp k h, c ≠ .inc x n cc pp k h) (h4 : ∀ x n cc pp o k h, c ≠ .dec x n cc pp o k h) :
    binds c = [] := by rw [binds] <;> assumption

mutual
theorem binds_uqC (Pg : IProg) (Bs : List Name) (σ : Rn) (n : Nat) (Γ : TEnv) : ∀ c : Code .impure, tyB Pg Bs Γ c = true →
    InB n (uqC σ n c).2 (binds (uqC σ n c).1)
  | .let d k, h => by
    rw [tyB] at h
    split at h
    · simp only [Bool.and_eq_true] at h
      rw [uqC, binds]
      exact (InB.one n).append (binds_uqC Pg Bs _ (n + 1) _ k h.2) (Nat.le_succ n) (uqC_le _ _ k)
    · cases h
  | .jp (.mk j b ps t v) k, h => by
    rw [tyB] at h
    simp only [Bool.and_eq_true] at h
    have h1 := binds_uqC Pg Bs (rnB σ (ps.toList.map (·.fvarId)) (n + 1)) (n + 1 + ps.size) _ v h.1.2
    have h2 := binds_uqC Pg Bs ((j, uN n) :: σ) (uqC (rnB σ (ps.toList.map (·.fvarId)) (n + 1)) (n + 1 + ps.size) v).2 _ k h.2
    have l1 := uqC_le (rnB σ (ps.toList.map (·.fvarId)) (n + 1)) (n + 1 + ps.size) v
    have l2 := uqC_le ((j, uN n) :: σ) (uqC (rnB σ (ps.toList.map (·.fvarId)) (n + 1)) (n + 1 + ps.size) v).2 k
    rw [uqC]
    dsimp only
    split
    · rw [binds, jpParams_uq]
      exact (InB.one n).append ((InB.uNs ps.size (n + 1)).append (h1.append h2 l1 l2) (by omega) (by omega))
        (Nat.le_succ n) (by omega)
    · exact h2.wide (by omega)
  | .cases (.mk _ _ x alts), h => by
    rw [tyB] at h
    simp only [Bool.and_eq_true] at h
    rw [uqC, binds_cases]
    exact binds_uqAs Pg Bs σ n Γ alts h.2
  | .return x, _ => by rw [uqC, binds_leaf] <;> first | exact InB.nil | simp
  | .jmp _ _, _ => by rw [uqC, binds_leaf] <;> first | exact InB.nil | simp
  | .unreach _, _ => by
    rw [uqC, binds, binds_leaf]
    · exact InB.one n
    all_goals simp
  | .uset .., h => by simp [tyB] at h
  | .sset .., h => by simp [tyB] at h
  | .inc .., h => by simp [tyB] at h
  | .dec .., h => by simp [tyB] at h
  | .oset .., h => by simp [tyB] at h
  | .setTag .., h => by simp [tyB] at h
  | .del .., h => by simp [tyB] at h
  | .fun _ _ hh, _ => by cases hh

theorem binds_uqAs (Pg : IProg) (Bs : List Name) (σ : Rn) (n : Nat) (Γ : TEnv) : ∀ as : Array (Alt .impure),
    tyAs Pg Bs Γ as = true → InB n (uqAs σ n as).2 ((uqAs σ n as).1.toList.flatMap fun a => binds a.getCode)
  | ⟨l⟩, h => by rw [tyAs] at h; rw [uqAs]; exact binds_uqAl Pg Bs σ n Γ l h

theorem binds_uqAl (Pg : IProg) (Bs : List Name) (σ : Rn) (n : Nat) (Γ : TEnv) : ∀ l : List (Alt .impure),
    tyAl Pg Bs Γ l = true → InB n (uqAl σ n l).2 ((uqAl σ n l).1.flatMap fun a => binds a.getCode)
  | [], _ => by rw [uqAl]; exact InB.nil
  | a :: l, h => by
    rw [tyAl, Bool.and_eq_true] at h
    rw [uqAl, List.flatMap_cons]
    exact (binds_uqA Pg Bs σ n Γ a h.1).append (binds_uqAl Pg Bs σ _ Γ l h.2) (uqA_le σ n a) (uqAl_le σ _ l)

theorem binds_uqA (Pg : IProg) (Bs : List Name) (σ : Rn) (n : Nat) (Γ : TEnv) : ∀ a : Alt .impure,
    tyA Pg Bs Γ a = true → InB n (uqA σ n a).2 (binds (uqA σ n a).1.getCode)
  | .ctorAlt _ c _, h => by rw [tyA] at h; rw [uqA]; exact binds_uqC Pg Bs σ n Γ c h
  | .default c, h => by rw [tyA] at h; rw [uqA]; exact binds_uqC Pg Bs σ n Γ c h
  | .alt _ _ _ hh, _ => by cases hh
end

/-! ## The object variables are bound variables -/

theorem objVars_cases (cs : Cases .impure) :
    RC.objVarsCode (.cases cs) = cs.alts.toList.flatMap fun a => RC.objVarsCode a.getCode := by
  rw [RC.objVarsCode]; exact flat_attach _ _

theorem objVars_let (d : LetDecl .impure) (k : Code .impure) (x : FVarId) : x ∈ RC.objVarsCode (.let d k) ↔
    (x = d.fvarId ∧ rtyOf d.type = .ok .obj) ∨ x ∈ RC.objVarsCode k := by
  rw [RC.objVarsCode, List.mem_append]
  refine or_congr ?_ Iff.rfl
  split
  · rename_i h; simp [h]
  · rename_i h
    exact ⟨fun h => (by cases h), fun h1 => absurd h1.2 h⟩

theorem jpParams_obj {ps : List (Param .impure)} (h : ∀ p ∈ ps, rtyOf p.type = .ok .obj) :
    (ps.filterMap fun p => match rtyOf p.type with | .ok .obj => some p.fvarId | _ => none) = ps.map (·.fvarId) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.filterMap_cons_some (b := p.fvarId) (by rw [h p List.mem_cons_self]), List.map_cons,
      ih fun q hq => h q (List.mem_cons_of_mem _ hq)]

/-- Induction on the code of the fragment of `subK`. -/
theorem okC_ind {e : FVarId} {b : Bool} {m : Code .impure → Prop}
    (hl : ∀ d k, okL b d.value = true → okC e b k = true → m k → m (.let d k))
    (hj : ∀ d k, okC e b d.value = true → okC e b k = true → m d.value → m k → m (.jp d k))
    (hc : ∀ cs, (∀ a ∈ cs.alts.toList, okC e b a.getCode = true) → (∀ a ∈ cs.alts.toList, m a.getCode) → m (.cases cs))
    (hm : ∀ j as, argsOK b as = true → m (.jmp j as)) (hr : ∀ x, m (.return x)) :
    ∀ c, okC e b c = true → m c
  | .let d k, h => by
    rw [okC] at h
    simp only [Bool.and_eq_true] at h
    exact hl d k h.1.1 h.2 (okC_ind hl hj hc hm hr k h.2)
  | .jp d k, h => by
    rw [okC] at h
    simp only [Bool.and_eq_true] at h
    exact hj d k h.1.2 h.2 (okC_ind hl hj hc hm hr d.value h.1.2) (okC_ind hl hj hc hm hr k h.2)
  | .cases cs, h => by
    rw [okC] at h
    have h1 : ∀ a ∈ cs.alts.toList, okC e b a.getCode = true := fun a ha =>
      List.all_eq_true.1 h ⟨a, by simpa using ha⟩ (by simpa using ha)
    exact hc cs h1 fun a ha => okC_ind hl hj hc hm hr a.getCode (h1 a ha)
  | .jmp j as, h => by rw [okC] at h; exact hm j as h
  | .return x, _ => hr x
  | .unreach _, h => by simp [okC] at h
  | .uset .., h => by simp [okC] at h
  | .sset .., h => by simp [okC] at h
  | .inc .., h => by simp [okC] at h
  | .dec .., h => by simp [okC] at h
  | .oset .., h => by simp [okC] at h
  | .setTag .., h => by simp [okC] at h
  | .del .., h => by simp [okC] at h
  | .fun _ _ hh, _ => by cases hh
termination_by c => sizeOf c
decreasing_by
  all_goals first
    | (simp_wf <;> omega)
    | (have := sizeOf_value_lt d; simp_wf; omega)
    | (have := Array.sizeOf_lt_of_mem (Array.mem_toList_iff.1 ha); have := Alt.sizeOf_getCode_lt a
       have := Cases.sizeOf_alts_lt cs; simp_wf; omega)

theorem objVars_binds {e : FVarId} {b : Bool} (x : FVarId) : ∀ c : Code .impure, okC e b c = true →
    x ∈ RC.objVarsCode c → x ∈ binds c := by
  refine okC_ind (fun d k _ _ ih => ?_) (fun d k _ _ ih1 ih2 => ?_) (fun cs _ ih => ?_) (fun j as _ => ?_) fun y => ?_
  · rw [objVars_let, binds]
    rintro (⟨rfl, -⟩ | h)
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)
  · rw [RC.objVarsCode, binds]
    intro h
    refine List.mem_cons_of_mem _ (List.mem_append.2 ?_)
    rcases List.mem_append.1 h with h | h
    · rcases List.mem_append.1 h with h | h
      · obtain ⟨p, hp, h⟩ := List.mem_filterMap.1 h
        split at h
        · cases h; exact .inl (List.mem_map.2 ⟨p, hp, rfl⟩)
        · cases h
      · exact .inr (List.mem_append_left _ (ih1 h))
    · exact .inr (List.mem_append_right _ (ih2 h))
  · rw [objVars_cases, binds_cases, List.mem_flatMap, List.mem_flatMap]
    exact fun ⟨a, ha, h⟩ => ⟨a, ha, ih a ha h⟩
  · intro h; simp [RC.objVarsCode] at h
  · intro h; simp [RC.objVarsCode] at h

/-! ## The replacement of the erased arguments -/

theorem flatMap_eq {α β : Type} {f g : α → List β} : ∀ {l : List α}, (∀ a ∈ l, f a = g a) → l.flatMap f = l.flatMap g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.flatMap_cons, List.flatMap_cons, h a List.mem_cons_self, flatMap_eq fun b hb => h b (List.mem_cons_of_mem _ hb)]

theorem subK_cases (e : FVarId) (cs : Cases .impure) :
    subK e (.cases cs) = .cases (mapAlts (fun a => subK e a.getCode) cs) := by
  rw [subK, mapAlts_attach fun a => subK e a.getCode]

theorem subK_return (e x : FVarId) : subK e (.return x) = .return x := by rw [subK] <;> simp

theorem occC_cases (x : FVarId) (cs : Cases .impure) :
    occC x (.cases cs) = (cs.discr == x || cs.alts.toList.any fun a => occC x a.getCode) := by
  obtain ⟨tn, t, y, ⟨l⟩⟩ := cs
  rw [occC, occAs]
  show (y == x || occAl x l) = (y == x || l.any fun a => occC x a.getCode)
  congr 1
  induction l with
  | nil => rw [occAl]; rfl
  | cons a l ih =>
    rw [occAl, ih, List.any_cons]
    congr 1
    cases a with
    | ctorAlt i c h => rw [occAt]; rfl
    | default c => rw [occAt]; rfl
    | alt _ _ _ h => cases h

theorem occC_jp (x : FVarId) (d : FunDecl .impure) (k : Code .impure) :
    occC x (.jp d k) = (occC x d.value || occC x k) := by cases d; rw [occC]; rfl

theorem any_mapAlts (G : Alt .impure → Code .impure) (cs : Cases .impure) (p : Code .impure → Bool) :
    ((mapAlts G cs).alts.toList.any fun a => p a.getCode) = cs.alts.toList.any fun a => p (G a) := by
  unfold mapAlts
  rw [RCPass.updateAlts_alts, Array.toList_map, List.any_map]
  simp only [Function.comp_def, RCPass.altWith_getCode]

theorem occA_sub {e x : FVarId} (hx : e ≠ x) (as : Array (Arg .impure)) :
    (as.map (subA e)).toList.any (occA x) = as.toList.any (occA x) := by
  rw [Array.toList_map, List.any_map]
  congr 1
  funext a
  cases a with
  | erased => exact beq_eq_false_iff_ne.2 hx
  | _ => rfl

theorem occL_sub {e x : FVarId} (hx : e ≠ x) (v : LetValue .impure) : occL x (subL e v) = occL x v := by
  cases v with
  | fvar f as => simp only [subL, occL, occA_sub hx]
  | fap f as => simp only [subL, occL, occA_sub hx]
  | pap f as => simp only [subL, occL, occA_sub hx]
  | ctor f as => simp only [subL, occL, occA_sub hx]
  | _ => rfl

theorem occC_sub {e x : FVarId} (hx : e ≠ x) {b : Bool} : ∀ c : Code .impure, okC e b c = true →
    occC x (subK e c) = occC x c := by
  refine okC_ind (fun d k _ _ ih => ?_) (fun d k _ _ ih1 ih2 => ?_) (fun cs _ ih => ?_) (fun j as _ => ?_) fun y => ?_
  · rw [subK, occC, occC, ih, occL_sub hx]
  · rw [subK, occC_jp, occC_jp, RCPass.funWith_value, ih1, ih2]
  · rw [subK_cases, occC_cases, occC_cases, mapAlts_discr, any_mapAlts _ _ (occC x)]
    congr 1
    rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
    exact ⟨fun ⟨a, ha, h⟩ => ⟨a, ha, by rw [← ih a ha]; exact h⟩, fun ⟨a, ha, h⟩ => ⟨a, ha, by rw [ih a ha]; exact h⟩⟩
  · rw [subK, occC, occC, occA_sub hx]
  · rw [subK_return]

theorem binds_sub {e : FVarId} {b : Bool} : ∀ c : Code .impure, okC e b c = true → binds (subK e c) = binds c := by
  refine okC_ind (fun d k _ _ ih => ?_) (fun d k _ _ ih1 ih2 => ?_) (fun cs _ ih => ?_) (fun j as _ => ?_) fun y => ?_
  · rw [subK, binds, binds, ih]
  · rw [subK, binds, binds, RCPass.funWith_value, ih1, ih2]; rfl
  · rw [subK_cases, binds_cases, binds_cases, toList_mapAlts]
    exact flatMap_eq ih
  · rw [subK, binds_leaf, binds_leaf] <;> simp
  · rw [subK_return]

theorem objVars_sub {e : FVarId} {b : Bool} : ∀ c : Code .impure, okC e b c = true →
    RC.objVarsCode (subK e c) = RC.objVarsCode c := by
  refine okC_ind (fun d k _ _ ih => ?_) (fun d k _ _ ih1 ih2 => ?_) (fun cs _ ih => ?_) (fun j as _ => ?_) fun y => ?_
  · rw [subK, RC.objVarsCode, RC.objVarsCode, ih]
  · rw [subK, RC.objVarsCode, RC.objVarsCode, RCPass.funWith_value, ih1, ih2]; rfl
  · rw [subK_cases, objVars_cases, objVars_cases, toList_mapAlts]
    exact flatMap_eq ih
  · rw [subK]; simp [RC.objVarsCode]
  · rw [subK_return]

/-! ## The code after the pass is in the domain of `subK` -/

theorem okL_uq {Pg : IProg} {Bs : List Name} {Γ : TEnv} {σ : Rn} {v : LetValue .impure} {t : RTy}
    (h : valTy Pg Bs Γ v = some t) : okL true (rnL σ v) = true := by
  cases v <;> first | rfl | simp [valTy] at h

mutual
theorem okC_uqC (Pg : IProg) (Bs : List Name) {e : FVarId} (he : ∀ i, e ≠ uN i) (σ : Rn) (n : Nat) (Γ : TEnv) :
    ∀ c : Code .impure, tyB Pg Bs Γ c = true → okC e true (uqC σ n c).1 = true
  | .let d k, h => by
    rw [tyB] at h
    split at h
    · rename_i hv _
      simp only [Bool.and_eq_true] at h
      rw [uqC, okC]
      simp only [Bool.and_eq_true, Bool.not_eq_true']
      exact ⟨⟨okL_uq hv, beq_eq_false_iff_ne.2 (he n).symm⟩, okC_uqC Pg Bs he _ (n + 1) _ k h.2⟩
    · cases h
  | .jp (.mk j b ps t v) k, h => by
    rw [tyB] at h
    simp only [Bool.and_eq_true] at h
    have h1 := okC_uqC Pg Bs he (rnB σ (ps.toList.map (·.fvarId)) (n + 1)) (n + 1 + ps.size) _ v h.1.2
    have h2 := okC_uqC Pg Bs he ((j, uN n) :: σ) (uqC (rnB σ (ps.toList.map (·.fvarId)) (n + 1)) (n + 1 + ps.size) v).2 _ k h.2
    rw [uqC]
    dsimp only
    split
    · rw [okC, jpParams_uq]
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]
      refine ⟨⟨⟨beq_eq_false_iff_ne.2 (he n).symm, fun hm => ?_⟩, h1⟩, h2⟩
      obtain ⟨i, -, -, h3⟩ := mem_uNs.1 hm
      exact he i h3
    · exact h2
  | .cases (.mk _ _ x alts), h => by
    rw [tyB] at h
    simp only [Bool.and_eq_true] at h
    rw [uqC, okC]
    refine List.all_eq_true.2 fun ⟨a, ha⟩ _ => ?_
    exact okC_uqAs Pg Bs he σ n Γ alts h.2 a (Array.mem_toList_iff.2 ha)
  | .return x, _ => by rw [uqC]; simp [okC]
  | .jmp _ _, _ => by rw [uqC, okC]; rfl
  | .unreach _, _ => by
    rw [uqC, okC, okC]
    simp only [Bool.and_eq_true, Bool.not_eq_true']
    exact ⟨⟨rfl, beq_eq_false_iff_ne.2 (he n).symm⟩, trivial⟩
  | .uset .., h => by simp [tyB] at h
  | .sset .., h => by simp [tyB] at h
  | .inc .., h => by simp [tyB] at h
  | .dec .., h => by simp [tyB] at h
  | .oset .., h => by simp [tyB] at h
  | .setTag .., h => by simp [tyB] at h
  | .del .., h => by simp [tyB] at h
  | .fun _ _ hh, _ => by cases hh

theorem okC_uqAs (Pg : IProg) (Bs : List Name) {e : FVarId} (he : ∀ i, e ≠ uN i) (σ : Rn) (n : Nat) (Γ : TEnv) :
    ∀ as : Array (Alt .impure), tyAs Pg Bs Γ as = true → ∀ a ∈ (uqAs σ n as).1.toList, okC e true a.getCode = true
  | ⟨l⟩, h => by rw [tyAs] at h; rw [uqAs]; exact okC_uqAl Pg Bs he σ n Γ l h

theorem okC_uqAl (Pg : IProg) (Bs : List Name) {e : FVarId} (he : ∀ i, e ≠ uN i) (σ : Rn) (n : Nat) (Γ : TEnv) :
    ∀ l : List (Alt .impure), tyAl Pg Bs Γ l = true → ∀ a ∈ (uqAl σ n l).1, okC e true a.getCode = true
  | [], _ => by rw [uqAl]; exact fun _ h => by cases h
  | a :: l, h => by
    rw [tyAl, Bool.and_eq_true] at h
    rw [uqAl]
    intro a' ha'
    rcases List.mem_cons.1 ha' with rfl | ha'
    · exact okC_uqA Pg Bs he σ n Γ a h.1
    · exact okC_uqAl Pg Bs he σ _ Γ l h.2 a' ha'

theorem okC_uqA (Pg : IProg) (Bs : List Name) {e : FVarId} (he : ∀ i, e ≠ uN i) (σ : Rn) (n : Nat) (Γ : TEnv) :
    ∀ a : Alt .impure, tyA Pg Bs Γ a = true → okC e true (uqA σ n a).1.getCode = true
  | .ctorAlt _ c _, h => by rw [tyA] at h; rw [uqA]; exact okC_uqC Pg Bs he σ n Γ c h
  | .default c, h => by rw [tyA] at h; rw [uqA]; exact okC_uqC Pg Bs he σ n Γ c h
  | .alt _ _ _ hh, _ => by cases hh
end

/-! ## A join point that occurs in typed code has a jump -/

theorem occL_vars {x : FVarId} {v : LetValue .impure} (h : occL x v = true) : x ∈ RC.letVars v := by
  have key : ∀ as : Array (Arg .impure), as.toList.any (occA x) = true → x ∈ RC.argsVars as := fun as h => by
    obtain ⟨a, ha, h⟩ := List.any_eq_true.1 h
    refine List.mem_flatMap.2 ⟨a, ha, ?_⟩
    cases a with
    | fvar y => rw [← beq_iff_eq.1 h]; exact List.mem_singleton.2 rfl
    | _ => cases h
  cases v with
  | fvar f as =>
    simp only [occL, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (key as h)
  | fap f as => exact key as h
  | pap f as => exact key as h
  | ctor f as => exact key as h
  | oproj i y => rw [← beq_iff_eq.1 h]; exact List.mem_singleton.2 rfl
  | uproj i y => rw [← beq_iff_eq.1 h]; exact List.mem_singleton.2 rfl
  | sproj i o y => rw [← beq_iff_eq.1 h]; exact List.mem_singleton.2 rfl
  | _ => cases h

theorem usesJ_occ {Pg : IProg} {io : FVarId → Bool} {pf : Name → Option (List Bool)} {Cs Bs : List Name} {j : FVarId}
    {Γ : TEnv} {c : Code .impure} (hd : DSynP Pg io pf Cs Bs Γ c) : Γ.find j = none → j ∉ binds c → occC j c = true →
    usesJ j c = true := by
  induction hd with
  | ret Γ x hx => intro h _ ho; rw [occC, beq_iff_eq] at ho; rw [ho, h] at hx; cases hx
  | «let» Γ d k t hv _ _ _ _ ih =>
    intro h hb ho
    rw [binds, List.mem_cons, not_or] at hb
    rw [occC, Bool.or_eq_true] at ho
    rw [usesJ]
    refine ih ?_ hb.2 (ho.resolve_left fun h1 => hv.vars j (occL_vars h1) h)
    rw [TEnv.find_cons, beq_false_of_ne (Ne.symm hb.1)]; exact h
  | casesO Γ cs hx _ _ ih | casesS Γ cs w hx _ _ ih =>
    intro h hb ho
    rw [binds_cases] at hb
    rw [occC_cases, Bool.or_eq_true] at ho
    rw [usesJ_cases]
    obtain ⟨a, ha, h1⟩ := List.any_eq_true.1 (ho.resolve_left fun h1 => by
      rw [beq_iff_eq.1 h1, h] at hx; cases hx)
    exact List.any_eq_true.2 ⟨a, ha, ih a ha h (fun h2 => hb (List.mem_flatMap.2 ⟨a, ha, h2⟩)) h1⟩
  | jp Γ d k ps _ _ _ _ _ _ _ _ _ ihb ihk =>
    intro h hb ho
    rw [binds] at hb
    simp only [List.mem_cons, List.mem_append, not_or] at hb
    rw [occC_jp, Bool.or_eq_true] at ho
    rw [usesJ, Bool.and_eq_true, Bool.or_eq_true]
    refine ⟨by simpa using Ne.symm hb.1, ho.symm.imp (ihk h hb.2.2.2) (ihb ?_ hb.2.2.1)⟩
    rw [tParams_find, if_neg hb.2.1]; exact h
  | jmp Γ i args xs ha hx =>
    intro h _ ho
    rw [occC, Bool.or_eq_true] at ho
    rw [usesJ]
    refine ho.resolve_right fun h1 => ?_
    obtain ⟨a, h2, h3⟩ := List.any_eq_true.1 h1
    rw [ha] at h2
    obtain ⟨x, h4, rfl⟩ := List.mem_map.1 h2
    have := hx x h4
    rw [beq_iff_eq.1 h3, h] at this; cases this

/-! ## The values -/

theorem refV_rn (σ : Rn) (v : LetValue .impure) : refV (rnL σ v) = refV v := by cases v <;> rfl
theorem refV_sub (e : FVarId) (v : LetValue .impure) : refV (subL e v) = refV v := by cases v <;> rfl

theorem args_uq {e : FVarId} {b : Bool} {σ : Rn} {Γ Γ' : TEnv}
    (R : ∀ x t, Γ.find x = some t → Γ'.find (σ.ap x) = some t) (E : b = true → Γ'.find e = some .obj) :
    ∀ (l : List (Arg .impure)) (ts : List RTy), l.map (argTy Γ) = ts.map some →
      (b || (l.map (rnA σ)).all fun | .erased => false | _ => true) = true →
      ∃ xs : List FVarId, (l.map (rnA σ)).map (subA e) = xs.map Arg.fvar ∧ xs.map Γ'.find = ts.map some
  | [], [], _, _ => ⟨[], rfl, rfl⟩
  | [], _ :: _, h, _ => by cases h
  | _ :: _, [], h, _ => by cases h
  | a :: l, t :: ts, h, hb => by
    simp only [List.map_cons, List.cons.injEq] at h
    have hb' : (b || (l.map (rnA σ)).all fun | .erased => false | _ => true) = true := by
      cases b with
      | true => rfl
      | false => simp only [Bool.false_or, List.map_cons, List.all_cons, Bool.and_eq_true] at hb ⊢; exact hb.2
    obtain ⟨xs, h1, h2⟩ := args_uq R E l ts h.2 hb'
    have key : rnA σ a = .erased → argTy Γ a = some .obj → ∃ x, subA e (rnA σ a) = .fvar x ∧ Γ'.find x = some t := fun ha ho => by
      have hbt : b = true := by
        cases b with
        | true => rfl
        | false => simp [ha] at hb
      rw [ho] at h
      cases h.1
      exact ⟨e, by rw [ha]; rfl, E hbt⟩
    have : ∃ x, subA e (rnA σ a) = .fvar x ∧ Γ'.find x = some t := by
      cases a with
      | fvar x => exact ⟨σ.ap x, rfl, R x t h.1⟩
      | erased => exact key rfl rfl
      | type t => exact key rfl rfl
    obtain ⟨x, h3, h4⟩ := this
    exact ⟨x :: xs, by rw [List.map_cons, List.map_cons, h3, h1]; rfl, by rw [List.map_cons, List.map_cons, h4, h2]⟩

theorem allObj_map {Γ : TEnv} {as : Array (Arg .impure)} (h : allObj Γ as = true) :
    as.toList.map (argTy Γ) = (List.replicate as.size RTy.obj).map some := by
  unfold allObj at h
  rw [← Array.length_toList]
  generalize as.toList = l at h
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [List.map_cons, h.1, ih h.2]; rfl

theorem objs_find {Γ : TEnv} : ∀ {xs : List FVarId} {k : Nat}, xs.map Γ.find = (List.replicate k RTy.obj).map some →
    (∀ x ∈ xs, Γ.find x = some .obj) ∧ xs.length = k := by
  intro xs k h
  have hl := congrArg List.length h
  simp only [List.length_map, List.length_replicate] at hl
  refine ⟨fun x hx => ?_, hl⟩
  have : Γ.find x ∈ (List.replicate k RTy.obj).map some := by rw [← h]; exact List.mem_map.2 ⟨x, hx, rfl⟩
  obtain ⟨t, h1, h2⟩ := List.mem_map.1 this
  rw [← h2, List.eq_of_mem_replicate h1]

/-- The arguments of a call after both passes, if all are objects. -/
theorem objs_uq {e : FVarId} {b : Bool} {σ : Rn} {Γ Γ' : TEnv} (R : ∀ x t, Γ.find x = some t → Γ'.find (σ.ap x) = some t)
    (E : b = true → Γ'.find e = some .obj) {as : Array (Arg .impure)} (h : allObj Γ as = true)
    (hb : argsOK b (as.map (rnA σ)) = true) : ∃ xs : List FVarId,
      ((as.map (rnA σ)).map (subA e)).toList = xs.map Arg.fvar ∧ (∀ x ∈ xs, Γ'.find x = some .obj) ∧ xs.length = as.size := by
  unfold argsOK at hb
  rw [Array.toList_map] at hb
  obtain ⟨xs, h1, h2⟩ := args_uq R E as.toList _ (allObj_map h) hb
  exact ⟨xs, by rw [Array.toList_map, Array.toList_map]; exact h1, objs_find h2⟩

/-- What the program after the passes has for a called name. -/
def CalOK (P P' : IProg) (Bs' : List Name) (f : Name) : Prop :=
  sigO P' f = sigO P f ∧ (P'.decl? f = none ↔ P.decl? f = none) ∧ (P'.decl? f = none → f ∈ Bs')

theorem letOK_uq {P P' : IProg} {Bs Bs' Cs : List Name} {e : FVarId} {b : Bool} {σ : Rn} {Γ Γ' : TEnv}
    (R : ∀ x t, Γ.find x = some t → Γ'.find (σ.ap x) = some t) (E : b = true → Γ'.find e = some .obj)
    {v : LetValue .impure} {t : RTy} (hv : valTy P Bs Γ v = some t) (hb : okL b (rnL σ v) = true)
    (hs : ∀ f ∈ refV v, CalOK P P' Bs' f) (hC : ∀ g as h, v = .pap g as h → g ∈ Cs) :
    LetOK P' (pfT P') Cs Bs' Γ' (subL e (rnL σ v)) t := by
  cases v with
  | oproj i x =>
    simp only [valTy] at hv
    split at hv
    · cases hv; exact .oproj i _ (R x _ ‹_›)
    · cases hv
  | erased => simp only [valTy] at hv; cases hv; exact .erased
  | lit l =>
    simp only [valTy] at hv
    split at hv
    · split at hv
      · cases hv; exact .lit _ ‹_›
      · cases hv
    · obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 hv
      exact .slit _ p.1 p.2 hp
  | ctor ci as =>
    simp only [valTy] at hv
    split at hv
    · rename_i hc
      cases hv
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hc
      obtain ⟨xs, ha, hx, hl⟩ := objs_uq R E h1 hb
      by_cases h0 : ci.size = 0
      · have : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst this
        exact .ctor0 ci _ ha h0 h5 h6 h3
      · exact .ctor ci _ xs ha hx (by omega) h3 h4 (by omega) h5 h6
    · cases hv
  | fap f as =>
    obtain ⟨c1, c2, c3⟩ := hs f (List.mem_singleton.2 rfl)
    simp only [valTy] at hv
    split at hv
    · rename_i d0 hd0
      split at hv
      · rename_i n hn
        split at hv
        · rename_i hc
          cases hv
          simp only [Bool.and_eq_true, beq_iff_eq] at hc
          obtain ⟨xs, ha, hx, hl⟩ := objs_uq R E hc.1 hb
          obtain ⟨fd, ps, hsig, hps, hn'⟩ := sigO_sound (c1.trans hn)
          exact .call f _ xs fd ps [] ha hx hsig hps (by omega) (by unfold pfT; rw [hsig.1]; rfl) (fun _ h => by cases h)
        · cases hv
      · cases hv
    · rename_i hd0
      split at hv
      · rename_i ps rt hbs
        split at hv
        · rename_i hc
          cases hv
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          have hb' : argsOK b (as.map (rnA σ)) = true := hb
          unfold argsOK at hb'
          rw [Array.toList_map] at hb'
          obtain ⟨xs, h1, h2⟩ := args_uq R E as.toList _ hc.1.1.2 hb'
          have hn := c2.2 hd0
          exact .prim f _ xs ps _ (by rw [Array.toList_map, Array.toList_map]; exact h1) (by simpa using hc.1.1.1) h2 (c3 hn)
            ⟨hn, hc.2, hbs⟩ (by unfold pfT; rw [hn]; rfl)
        · cases hv
      · cases hv
  | pap g as =>
    obtain ⟨c1, -, -⟩ := hs g (List.mem_singleton.2 rfl)
    simp only [valTy] at hv
    split at hv
    · rename_i n hn
      split at hv
      · rename_i hc
        cases hv
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨xs, ha, hx, hl⟩ := objs_uq R E hc.1 hb
        obtain ⟨fd, ps, hsig, hps, hn'⟩ := sigO_sound (c1.trans hn)
        exact .pap g _ xs fd ps ha hx (hC g as _ rfl) hsig (by omega)
      · cases hv
    · cases hv
  | fvar f as =>
    simp only [valTy] at hv
    split at hv
    · rename_i hc
      cases hv
      obtain ⟨h1, h2, h3⟩ := hc
      obtain ⟨xs, ha, hx, hl⟩ := objs_uq R E h2 hb
      obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 (hl.trans h3)
      have : (as.map (rnA σ)).map (subA e) = #[.fvar x] := by apply Array.toList_inj.1; rw [ha]; rfl
      show LetOK _ _ _ _ _ (.fvar (σ.ap f) ((as.map (rnA σ)).map (subA e))) _
      rw [this]
      exact .app _ x (R f _ h1) (hx x List.mem_cons_self)
    · cases hv
  | _ => simp [valTy] at hv

/-! ## The code -/

/-- The relation of the types: `σ` has the new names, `n` is the next number. -/
structure TU (σ : Rn) (n : Nat) (Γ Γ' : TEnv) : Prop where
  rel : ∀ x t, Γ.find x = some t → Γ'.find (σ.ap x) = some t
  new : ∀ i, n ≤ i → Γ'.find (uN i) = none

theorem TU.mono {σ : Rn} {n m : Nat} {Γ Γ' : TEnv} (h : TU σ n Γ Γ') (hm : n ≤ m) : TU σ m Γ Γ' :=
  ⟨h.rel, fun i hi => h.new i (Nat.le_trans hm hi)⟩

theorem TU.insert {σ : Rn} {n : Nat} {Γ Γ' : TEnv} (h : TU σ n Γ Γ') (x : FVarId) (t : RTy) :
    TU ((x, uN n) :: σ) (n + 1) ((x, t) :: Γ) ((uN n, t) :: Γ') := by
  refine ⟨fun y u hy => ?_, fun i hi => ?_⟩
  · rw [TEnv.find_cons] at hy
    rw [ap_cons, TEnv.find_cons]
    cases hxy : x == y with
    | true => rw [hxy] at hy; simpa using hy
    | false =>
      rw [hxy] at hy
      have h1 := h.rel y u hy
      have : uN n ≠ σ.ap y := fun he => by rw [← he, h.new n (Nat.le_refl _)] at h1; cases h1
      simpa [this] using h1
  · rw [TEnv.find_cons, beq_false_of_ne fun he => by have := uN_inj he; omega]
    exact h.new i (by omega)

theorem TU.params : ∀ {xs : List FVarId} {σ : Rn} {n : Nat} {Γ Γ' : TEnv}, TU σ n Γ Γ' →
    TU (rnB σ xs n) (n + xs.length) (tParams Γ xs) (tParams Γ' (uNs xs.length n))
  | [], _, _, _, _, h => h
  | x :: xs, σ, n, Γ, Γ', h => by
    rw [List.length_cons, uNs, tParams_cons, tParams_cons, rnB]
    have := TU.params (xs := xs) (h.insert x .obj)
    rwa [show n + 1 + xs.length = n + (xs.length + 1) by omega] at this

theorem find_filter (Γ : TEnv) (j x : FVarId) :
    TEnv.find (Γ.filter fun q => q.1 != j) x = if x == j then none else Γ.find x := by
  induction Γ with
  | nil => simp [TEnv.find]
  | cons q Γ ih =>
    obtain ⟨y, t⟩ := q
    rw [List.filter_cons]
    by_cases hy : y = j
    · subst hy
      rw [if_neg (by simp), ih, TEnv.find_cons]
      by_cases h : x = y
      · subst h; simp
      · rw [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]; rfl
    · rw [if_pos (by simpa using hy), TEnv.find_cons, TEnv.find_cons, ih]
      by_cases h : x = j
      · subst h; rw [beq_false_of_ne hy]; simp
      · rw [beq_false_of_ne h]; rfl

theorem TU.jp {σ : Rn} {n m : Nat} {Γ Γ' : TEnv} (h : TU σ n Γ Γ') (j : FVarId) (hm : n ≤ m) :
    TU ((j, uN n) :: σ) m (Γ.filter fun q => q.1 != j) Γ' := by
  refine ⟨fun x t hx => ?_, fun i hi => h.new i (Nat.le_trans hm hi)⟩
  rw [find_filter] at hx
  split at hx
  · cases hx
  · rename_i hne
    rw [ap_cons, beq_false_of_ne fun h1 => hne (beq_iff_eq.2 h1.symm)]; exact h.rel x t hx

theorem uqAl_tags (σ : Rn) : ∀ (l : List (Alt .impure)) (n : Nat), (uqAl σ n l).1.map ctorTag? = l.map ctorTag?
  | [], n => by rw [uqAl]
  | a :: l, n => by
    rw [uqAl, List.map_cons, List.map_cons, uqAl_tags σ l]
    congr 1
    cases a with
    | ctorAlt i c h => rw [uqA]; rfl
    | default c => rw [uqA]; rfl
    | alt _ _ _ h => cases h

theorem mapAlts_tags (G : Alt .impure → Code .impure) (cs : Cases .impure) :
    (mapAlts G cs).alts.toList.map ctorTag? = cs.alts.toList.map ctorTag? := by
  unfold mapAlts
  rw [RCPass.updateAlts_alts, Array.toList_map, List.map_map]
  refine List.map_congr_left fun a _ => ?_
  cases a <;> rfl

theorem tagsB_tags {m : Nat} {l l' : List (Alt .impure)} (h : l.map ctorTag? = l'.map ctorTag?) : tagsB m l = tagsB m l' := by
  have key : ∀ l, tagsB m l = (l.map ctorTag?).all fun o => match o with | some k => decide (k < m) | none => true := fun l => by
    unfold tagsB; rw [List.all_map]; rfl
  rw [key, key, h]

theorem papNames_cases (cs : Cases .impure) :
    RCB.papNames (.cases cs) = cs.alts.toList.flatMap fun a => RCB.papNames a.getCode := by
  rw [RCB.papNames]; exact flat_attach _ _

theorem rnPl_types : ∀ (ps : List (Param .impure)) (n : Nat), (rnPl ps n).map (·.type) = ps.map (·.type)
  | [], _ => rfl
  | p :: ps, n => by rw [rnPl, List.map_cons, List.map_cons, rnPl_types ps]

theorem rnPl_obj {ps : List (Param .impure)} (h : ps.all (fun p => isObjTy p.type) = true) (n : Nat) :
    ∀ p ∈ rnPl ps n, rtyOf p.type = .ok .obj := fun p hp => by
  have : p.type ∈ ps.map (·.type) := by rw [← rnPl_types ps n]; exact List.mem_map.2 ⟨p, hp, rfl⟩
  obtain ⟨q, hq, he⟩ := List.mem_map.1 this
  rw [← he]; exact isObjTy_sound (List.all_eq_true.1 h q hq)

section
variable {P P' : IProg} {Bs Bs' Cs : List Name} {e : FVarId} {b : Bool} {io : FVarId → Bool} (he : ∀ i, e ≠ uN i)
include he

mutual
theorem dsyn_uqC (σ : Rn) (n : Nat) (Γ Γ' : TEnv) (hT : TU σ n Γ Γ') (E : b = true → Γ'.find e = some .obj) :
    ∀ c : Code .impure, tyB P Bs Γ c = true → okC e b (uqC σ n c).1 = true →
      (∀ y ∈ binds (uqC σ n c).1, (io y = true ↔ y ∈ RC.objVarsCode (uqC σ n c).1)) →
      (∀ f ∈ RCB.callees (uqC σ n c).1, CalOK P P' Bs' f) → (∀ g ∈ RCB.papNames (uqC σ n c).1, g ∈ Cs) →
      DSynP P' io (pfT P') Cs Bs' Γ' (subK e (uqC σ n c).1)
  | .let d k, h, hb, hi, hs, hC => by
    rw [tyB] at h
    split at h
    · rename_i t t' hv ht'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨rfl, h⟩ := h
      have hB := binds_uqC P Bs ((d.fvarId, uN n) :: σ) (n + 1) _ k h
      have hO := okC_uqC P Bs he ((d.fvarId, uN n) :: σ) (n + 1) _ k h
      rw [uqC] at hb hi hs hC ⊢
      rw [okC] at hb
      simp only [Bool.and_eq_true] at hb
      rw [binds] at hi
      rw [callees_let, refV_rn] at hs
      have hnb : uN n ∉ binds (uqC ((d.fvarId, uN n) :: σ) (n + 1) k).1 := fun hm => by
        obtain ⟨i, h1, -, h2⟩ := hB.2 _ hm
        have := uN_inj h2; omega
      rw [subK]
      refine .let _ _ _ t (letOK_uq hT.rel E hv hb.1.1 (fun f hf => hs f (List.mem_append_left _ hf)) fun g as hh hg => ?_)
        ht' (hT.new n (Nat.le_refl _)) ?_
        (dsyn_uqC _ (n + 1) _ _ (hT.insert d.fvarId t) (fun hbt => ?_) k h hb.2 (fun y hy => ?_)
          (fun f hf => hs f (List.mem_append_right _ hf)) fun g hg => hC g ((papNames_let g).2 (.inr hg)))
      · refine hC g ((papNames_let g).2 (.inl ?_))
        rw [hg]; exact ⟨_, _, rfl⟩
      · have h1 := hi (uN n) List.mem_cons_self
        rw [objVars_let] at h1
        show io (uN n) = (t == .obj)
        have h3 : io (uN n) = true ↔ t = .obj := by
          refine h1.trans ⟨?_, fun h => .inl ⟨rfl, h ▸ ht'⟩⟩
          rintro (⟨-, h2⟩ | h2)
          · exact Except.ok.inj (ht'.symm.trans h2)
          · exact absurd (objVars_binds _ _ hO h2) hnb
        cases t with
        | obj => exact h3.2 rfl
        | u w => exact Bool.eq_false_iff.2 fun h => by cases h3.1 h
      · rw [TEnv.find_cons, beq_false_of_ne (he n).symm]; exact E hbt
      · rw [hi y (List.mem_cons_of_mem _ hy), objVars_let]
        exact or_iff_right fun h2 => hnb (by have h3 : y = uN n := h2.1; subst h3; exact hy)
    · cases h
  | .jp (.mk j bn ps ty v) k, h, hb, hi, hs, hC => by
    rw [tyB] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨hp, hv⟩, hk⟩ := h
    have l1 := uqC_le (rnB σ (ps.toList.map (·.fvarId)) (n + 1)) (n + 1 + ps.size) v
    have B1 := binds_uqC P Bs (rnB σ (ps.toList.map (·.fvarId)) (n + 1)) (n + 1 + ps.size) _ v hv
    have B2 := binds_uqC P Bs ((j, uN n) :: σ) (uqC (rnB σ (ps.toList.map (·.fvarId)) (n + 1)) (n + 1 + ps.size) v).2 _ k hk
    have O1 := okC_uqC P Bs he (rnB σ (ps.toList.map (·.fvarId)) (n + 1)) (n + 1 + ps.size) _ v hv
    have O2 := okC_uqC P Bs he ((j, uN n) :: σ) (uqC (rnB σ (ps.toList.map (·.fvarId)) (n + 1)) (n + 1 + ps.size) v).2 _ k hk
    have T2 := hT.jp j (m := (uqC (rnB σ (ps.toList.map (·.fvarId)) (n + 1)) (n + 1 + ps.size) v).2) (by omega)
    rw [uqC] at hb hi hs hC ⊢
    dsimp only at hb hi hs hC ⊢
    split at hb
    case isFalse ho =>
      rw [if_neg ho] at hi hs hC ⊢
      exact dsyn_uqC _ _ _ _ T2 E k hk hb hi hs hC
    rename_i ho
    rw [if_pos ho] at hi hs hC ⊢
    rw [okC] at hb
    simp only [Bool.and_eq_true] at hb
    rw [binds, jpParams_uq] at hi
    rw [RCB.callees] at hs
    rw [RCB.papNames] at hC
    have hobj := rnPl_obj hp (n + 1)
    have hids : (rnPl ps.toList (n + 1)).map (·.fvarId) = uNs ps.size (n + 1) := by
      have := rnPl_ids ps.toList (n + 1)
      rwa [Array.length_toList] at this
    have hO : ∀ y, y ∈ RC.objVarsCode (.jp (.mk (uN n) bn (rnPl ps.toList (n + 1)).toArray ty
        (uqC (rnB σ (ps.toList.map (·.fvarId)) (n + 1)) (n + 1 + ps.size) v).1)
        (uqC ((j, uN n) :: σ) (uqC (rnB σ (ps.toList.map (·.fvarId)) (n + 1)) (n + 1 + ps.size) v).2 k).1) ↔
        y ∈ uNs ps.size (n + 1) ∨ y ∈ RC.objVarsCode (uqC (rnB σ (ps.toList.map (·.fvarId)) (n + 1)) (n + 1 + ps.size) v).1 ∨
          y ∈ RC.objVarsCode
            (uqC ((j, uN n) :: σ) (uqC (rnB σ (ps.toList.map (·.fvarId)) (n + 1)) (n + 1 + ps.size) v).2 k).1 := fun y => by
      rw [RC.objVarsCode, List.mem_append, List.mem_append, or_assoc]
      refine or_congr ?_ Iff.rfl
      have h1 := jpParams_obj hobj
      rw [hids] at h1
      rw [← h1]; rfl
    have hparT : TU (rnB σ (ps.toList.map (·.fvarId)) (n + 1)) (n + 1 + ps.size) (tParams Γ (ps.toList.map (·.fvarId)))
        (tParams Γ' (uNs ps.size (n + 1))) := by
      have := (hT.mono (Nat.le_succ n)).params (xs := ps.toList.map (·.fvarId))
      rwa [List.length_map, Array.length_toList] at this
    have D1 := dsyn_uqC _ _ _ _ hparT (fun hbt => by rw [tParams_find]; split <;> first | rfl | exact E hbt) v hv hb.1.2
      (fun y hy => by
        rw [hi y (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _ hy))), hO]
        obtain ⟨i, h1, h2, h3⟩ := B1.2 y hy
        refine ⟨fun h => ?_, fun h => .inr (.inl h)⟩
        rcases h with h | h | h
        · obtain ⟨i', h4, h5, h6⟩ := mem_uNs.1 h
          have := uN_inj (h3.symm.trans h6); omega
        · exact h
        · obtain ⟨i', h4, h5, h6⟩ := B2.2 y (objVars_binds _ _ O2 h)
          have := uN_inj (h3.symm.trans h6); omega)
      (fun f hf => hs f (List.mem_append_left _ hf)) fun g hg => hC g (List.mem_append_left _ hg)
    have D2 := dsyn_uqC _ _ _ _ T2 E k hk hb.2
      (fun y hy => by
        rw [hi y (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _ hy))), hO]
        obtain ⟨i, h1, h2, h3⟩ := B2.2 y hy
        refine ⟨fun h => ?_, fun h => .inr (.inr h)⟩
        rcases h with h | h | h
        · obtain ⟨i', h4, h5, h6⟩ := mem_uNs.1 h
          have := uN_inj (h3.symm.trans h6); omega
        · obtain ⟨i', h4, h5, h6⟩ := B1.2 y (objVars_binds _ _ O1 h)
          have := uN_inj (h3.symm.trans h6); omega
        · exact h)
      (fun f hf => hs f (List.mem_append_right _ hf)) fun g hg => hC g (List.mem_append_right _ hg)
    rw [subK]
    refine .jp Γ' _ _ (List.replicate (rnPl ps.toList (n + 1)).length .obj) (mapM_objs hobj)
      (fun t ht => List.eq_of_mem_replicate ht) ?_ (fun p hp' => ?_) (fun p hp' => ?_) (hT.new n (Nat.le_refl _)) ?_ ?_ D2
    · show (jpParams (.mk (uN n) bn (rnPl ps.toList (n + 1)).toArray ty _)).Nodup
      rw [jpParams_uq]; exact uNs_nodup _ _
    · replace hp' : p ∈ jpParams (.mk (uN n) bn (rnPl ps.toList (n + 1)).toArray ty _) := hp'
      rw [jpParams_uq] at hp'
      exact (hi p (List.mem_cons_of_mem _ (List.mem_append_left _ hp'))).2 ((hO p).2 (.inl hp'))
    · replace hp' : p ∈ jpParams (.mk (uN n) bn (rnPl ps.toList (n + 1)).toArray ty _) := hp'
      rw [jpParams_uq] at hp'
      obtain ⟨i, h1, h2, rfl⟩ := mem_uNs.1 hp'
      exact hT.new i (by omega)
    · show usesJ (uN n) _ = true
      refine usesJ_occ D2 (hT.new n (Nat.le_refl _)) ?_ ?_
      · rw [binds_sub _ O2]
        intro hm
        obtain ⟨i, h1, -, h2⟩ := B2.2 _ hm
        have := uN_inj h2; omega
      · rw [occC_sub (he n) _ O2]; exact ho
    · rw [RCPass.funWith_value]
      show DSynP _ _ _ _ _ (tParams Γ' (jpParams (.mk (uN n) bn (rnPl ps.toList (n + 1)).toArray ty _))) _
      rw [jpParams_uq]; exact D1
  | .cases (.mk tn ty x alts), h, hb, hi, hs, hC => by
    rw [tyB] at h
    simp only [Bool.and_eq_true] at h
    rw [uqC] at hb hi hs hC ⊢
    rw [binds_cases, objVars_cases] at hi
    rw [callees_cases] at hs
    rw [papNames_cases] at hC
    have hb' : ∀ a ∈ (uqAs σ n alts).1.toList, okC e b a.getCode = true := fun a ha => by
      rw [okC] at hb
      exact List.all_eq_true.1 hb ⟨a, Array.mem_toList_iff.1 ha⟩ (Array.mem_toList_iff.2 (Array.mem_attach _ _))
    have hA := dsyn_uqAs σ n Γ Γ' hT E alts h.2 hb' hi hs hC
    rw [subK_cases]
    have hA' : ∀ a ∈ (mapAlts (fun a => subK e a.getCode) (.mk tn ty (σ.ap x) (uqAs σ n alts).1)).alts.toList,
        DSynP P' io (pfT P') Cs Bs' Γ' a.getCode := fun a ha => by
      unfold mapAlts at ha
      rw [RCPass.updateAlts_alts, Array.toList_map] at ha
      obtain ⟨a0, h0, rfl⟩ := List.mem_map.1 ha
      rw [RCPass.altWith_getCode]
      exact hA a0 h0
    have ht : ∀ m, tagsB m (mapAlts (fun a => subK e a.getCode) (.mk tn ty (σ.ap x) (uqAs σ n alts).1)).alts.toList =
        tagsB m alts.toList := fun m => by
      refine tagsB_tags ((mapAlts_tags _ _).trans ?_)
      obtain ⟨l⟩ := alts
      show (uqAs σ n ⟨l⟩).1.toList.map ctorTag? = l.map ctorTag?
      rw [uqAs]; exact uqAl_tags σ l n
    have h1 := h.1
    split at h1
    · rename_i hx
      exact .casesO _ _ (by rw [mapAlts_discr]; exact hT.rel x _ hx) (tagsB_sound (by rw [ht]; exact h1)) hA'
    · rename_i w hx
      exact .casesS _ _ w (by rw [mapAlts_discr]; exact hT.rel x _ hx) (tagsB_sound (by rw [ht]; exact h1)) hA'
    · cases h1
  | .return x, h, _, _, _, _ => by
    rw [tyB, decide_eq_true_eq] at h
    rw [uqC, subK_return]
    exact .ret _ _ (hT.rel x _ h)
  | .jmp j as, h, hb, _, _, _ => by
    rw [tyB] at h
    rw [uqC] at hb ⊢
    rw [okC] at hb
    obtain ⟨xs, ha, hx, -⟩ := objs_uq hT.rel E h hb
    rw [subK]
    exact .jmp _ _ _ xs ha hx
  | .unreach _, _, _, hi, _, _ => by
    rw [uqC] at hi ⊢
    rw [subK, subK_return]
    refine .let _ _ _ .obj .erased rfl (hT.new n (Nat.le_refl _)) ?_ (.ret _ _ ?_)
    · have := (hi (uN n) (by rw [binds]; exact List.mem_cons_self)).2 ((objVars_let _ _ _).2 (.inl ⟨rfl, rfl⟩))
      exact this
    · rw [TEnv.find_cons]
      have : ((erasedU n).fvarId == uN n) = true := beq_iff_eq.2 rfl
      exact if_pos this
  | .uset .., h, _, _, _, _ => by simp [tyB] at h
  | .sset .., h, _, _, _, _ => by simp [tyB] at h
  | .inc .., h, _, _, _, _ => by simp [tyB] at h
  | .dec .., h, _, _, _, _ => by simp [tyB] at h
  | .oset .., h, _, _, _, _ => by simp [tyB] at h
  | .setTag .., h, _, _, _, _ => by simp [tyB] at h
  | .del .., h, _, _, _, _ => by simp [tyB] at h
  | .fun _ _ hh, _, _, _, _, _ => by cases hh

theorem dsyn_uqAs (σ : Rn) (n : Nat) (Γ Γ' : TEnv) (hT : TU σ n Γ Γ') (E : b = true → Γ'.find e = some .obj) :
    ∀ as : Array (Alt .impure), tyAs P Bs Γ as = true → (∀ a ∈ (uqAs σ n as).1.toList, okC e b a.getCode = true) →
      (∀ y ∈ (uqAs σ n as).1.toList.flatMap fun a => binds a.getCode,
        (io y = true ↔ y ∈ (uqAs σ n as).1.toList.flatMap fun a => RC.objVarsCode a.getCode)) →
      (∀ f ∈ (uqAs σ n as).1.toList.flatMap fun a => RCB.callees a.getCode, CalOK P P' Bs' f) →
      (∀ g ∈ (uqAs σ n as).1.toList.flatMap fun a => RCB.papNames a.getCode, g ∈ Cs) →
      ∀ a ∈ (uqAs σ n as).1.toList, DSynP P' io (pfT P') Cs Bs' Γ' (subK e a.getCode)
  | ⟨l⟩, h, hb, hi, hs, hC => by
    rw [tyAs] at h
    rw [uqAs] at hb hi hs hC ⊢
    exact dsyn_uqAl σ n Γ Γ' hT E l h hb hi hs hC

theorem dsyn_uqAl (σ : Rn) (n : Nat) (Γ Γ' : TEnv) (hT : TU σ n Γ Γ') (E : b = true → Γ'.find e = some .obj) :
    ∀ l : List (Alt .impure), tyAl P Bs Γ l = true → (∀ a ∈ (uqAl σ n l).1, okC e b a.getCode = true) →
      (∀ y ∈ (uqAl σ n l).1.flatMap fun a => binds a.getCode,
        (io y = true ↔ y ∈ (uqAl σ n l).1.flatMap fun a => RC.objVarsCode a.getCode)) →
      (∀ f ∈ (uqAl σ n l).1.flatMap fun a => RCB.callees a.getCode, CalOK P P' Bs' f) →
      (∀ g ∈ (uqAl σ n l).1.flatMap fun a => RCB.papNames a.getCode, g ∈ Cs) →
      ∀ a ∈ (uqAl σ n l).1, DSynP P' io (pfT P') Cs Bs' Γ' (subK e a.getCode)
  | [], _, _, _, _, _ => by rw [uqAl]; exact fun _ h => by cases h
  | a :: l, h, hb, hi, hs, hC => by
    rw [tyAl, Bool.and_eq_true] at h
    have B1 := binds_uqA P Bs σ n Γ a h.1
    have B2 := binds_uqAl P Bs σ (uqA σ n a).2 Γ l h.2
    have O1 := okC_uqA P Bs he σ n Γ a h.1
    have O2 := okC_uqAl P Bs he σ (uqA σ n a).2 Γ l h.2
    rw [uqAl] at hb hi hs hC ⊢
    dsimp only at hb hi hs hC ⊢
    simp only [List.flatMap_cons] at hi hs hC
    have D1 := dsyn_uqA σ n Γ Γ' hT E a h.1 (hb _ List.mem_cons_self) (fun y hy => by
        rw [hi y (List.mem_append_left _ hy), List.mem_append]
        refine or_iff_left fun h2 => ?_
        obtain ⟨a2, h3, h4⟩ := List.mem_flatMap.1 h2
        obtain ⟨i, h5, h6, h7⟩ := B1.2 y hy
        obtain ⟨i', h8, h9, h10⟩ := B2.2 y (List.mem_flatMap.2 ⟨a2, h3, objVars_binds _ _ (O2 a2 h3) h4⟩)
        have := uN_inj (h7.symm.trans h10); omega)
      (fun f hf => hs f (List.mem_append_left _ hf)) fun g hg => hC g (List.mem_append_left _ hg)
    have D2 := dsyn_uqAl σ (uqA σ n a).2 Γ Γ' (hT.mono (uqA_le σ n a)) E l h.2 (fun a2 h2 => hb a2 (List.mem_cons_of_mem _ h2))
      (fun y hy => by
        rw [hi y (List.mem_append_right _ hy), List.mem_append]
        refine or_iff_right fun h2 => ?_
        obtain ⟨i, h5, h6, h7⟩ := B1.2 y (objVars_binds _ _ O1 h2)
        obtain ⟨i', h8, h9, h10⟩ := B2.2 y hy
        have := uN_inj (h7.symm.trans h10); omega)
      (fun f hf => hs f (List.mem_append_right _ hf)) fun g hg => hC g (List.mem_append_right _ hg)
    intro a2 h2
    rcases List.mem_cons.1 h2 with rfl | h2
    · exact D1
    · exact D2 a2 h2

theorem dsyn_uqA (σ : Rn) (n : Nat) (Γ Γ' : TEnv) (hT : TU σ n Γ Γ') (E : b = true → Γ'.find e = some .obj) :
    ∀ a : Alt .impure, tyA P Bs Γ a = true → okC e b (uqA σ n a).1.getCode = true →
      (∀ y ∈ binds (uqA σ n a).1.getCode, (io y = true ↔ y ∈ RC.objVarsCode (uqA σ n a).1.getCode)) →
      (∀ f ∈ RCB.callees (uqA σ n a).1.getCode, CalOK P P' Bs' f) →
      (∀ g ∈ RCB.papNames (uqA σ n a).1.getCode, g ∈ Cs) →
      DSynP P' io (pfT P') Cs Bs' Γ' (subK e (uqA σ n a).1.getCode)
  | .ctorAlt i c hh, h, hb, hi, hs, hC => by
    rw [tyA] at h
    rw [uqA] at hb hi hs hC ⊢
    exact dsyn_uqC σ n Γ Γ' hT E c h hb hi hs hC
  | .default c, h, hb, hi, hs, hC => by
    rw [tyA] at h
    rw [uqA] at hb hi hs hC ⊢
    exact dsyn_uqC σ n Γ Γ' hT E c h hb hi hs hC
  | .alt _ _ _ hh, _, _, _, _, _ => by cases hh
end

end

end PureVeir.Proof.RcMain.Gate
