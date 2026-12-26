module

public import PureVeir.Proof.SimCfg
public import PureVeir.Proof.SimChain
public import PureVeir.Proof.SimClo
public import PureVeir.Proof.Apply
public import PureVeir.Proof.Fragment
import all Lean.Compiler.LCNF.Basic

/-!
# `SrcOK` from a static check of the program

The control-flow simulation `SrcOK` is a property of the λpure run of a function body, and the knot's model asks it
of every callee for every λpure argument list related to the machine arguments. This file
replaces that semantic premise by a `Bool` check of the program, `srcB`, with the soundness
theorem `srcOK_of_check`: if every declaration body passes the check, then `SrcOK` holds for
every argument list of deep values (`DeepOK`: no join point inside, and every partial
application has fewer arguments than its arity), at every fuel. `Rv` implies `DeepOK`
(`rv_deepOK`), so the semantic conjunct of the model's guard holds for all memories and all
arguments (`guard_srcOK`).

The check (`srcB J c`, `J` the join-point variables in scope):

* the variables that a `let` value, a `return` and the arguments of a jump read are not
  join-point variables, and the binder of a `let` and the parameters of a join point are not
  join-point variables in scope;
* no `uproj` or `sproj` (their layout premises, `UprojLayout` and `SprojLayout`, depend on the
  constructor information of the related value, which the memory does not fix).

Everything else that `SrcOK` asks follows from the semantics: a `cases` whose discriminant has a
tag reads a constructor or a number (`SrcOK`'s clause admits both since `RObj` relates a number
only to its box), and the chain condition of a closure application holds for deep values
because an application that returns starts from a partial application (`chainOK_of_deep`).
The results of evaluation are deep when the arguments are (`evalCode_deepOK`, `callDeep_all`).
-/

@[expose] public section

namespace PureVeir.Proof.SrcCheck

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof Lean Lean.Compiler.LCNF

/-! ## Deep values -/

/-- No join point inside, and every partial application has fewer arguments than its arity. -/
def DeepOK (Pg : IProg) : IVal → Prop
  | .jp .. => False
  | .ctor _ os _ => ∀ o ∈ os, DeepOK Pg o
  | .pap g us => (∀ u ∈ us, DeepOK Pg u) ∧ ∀ ar, Pg.arity? g = some ar → us.length < ar
  | _ => True

theorem DeepOK.fc {Pg : IProg} {v : IVal} (h : DeepOK Pg v) : IVal.FirstClass v := by
  cases v <;> simp_all [DeepOK, IVal.FirstClass]

/-- The runtime context agrees with the program on arities. -/
def ArOK (R : RtCtx) (Pg : IProg) : Prop := ∀ g ar, Pg.arity? g = some ar → R.arity g = ar

mutual
theorem rObj_deepOK {R : RtCtx} [NoKinds R] {Pg : IProg} {m : MemoryState} (hR : ArOK R Pg) :
    ∀ (v : IVal) (a : Nat), RObj R m v a → DeepOK Pg v
  | .erased, _, _ => by simp [DeepOK]
  | .num _, _, _ => by simp [DeepOK]
  | .str _, _, h => by simp [RObj] at h
  | .ctor i os sc, a, h => by
    rw [RObj_ctorN] at h
    rcases h with ⟨-, -, -, rfl, -⟩ | ⟨-, -, -, hf, -⟩
    · simp [DeepOK]
    · rw [DeepOK]; exact rFields_deepOK hR os _ hf
  | .pap f us, a, h => by
    rw [RObj] at h
    rw [DeepOK]
    refine ⟨rFields_deepOK hR us _ h.2.1, fun ar har => ?_⟩
    rw [← hR f ar har]; exact h.2.2
  | .jp .., _, h => by simp [RObj] at h

theorem rFields_deepOK {R : RtCtx} [NoKinds R] {Pg : IProg} {m : MemoryState} (hR : ArOK R Pg) :
    ∀ (vs : List IVal) (a : Nat), RFields R m vs a → ∀ v ∈ vs, DeepOK Pg v
  | [], _, _ => by simp
  | v :: vs, a, h => by
    rw [RFields] at h
    obtain ⟨⟨q, -, hr⟩, hs⟩ := h
    have h1 := rObj_deepOK hR v q hr
    have h2 := rFields_deepOK hR vs _ hs
    intro u hu
    rcases List.mem_cons.mp hu with h | hu
    · rw [h]; exact h1
    · exact h2 u hu
end

theorem rv_deepOK {R : RtCtx} [NoKinds R] {Pg : IProg} {m : MemoryState} (hR : ArOK R Pg) {t : RTy} {v : IVal}
    {rv : RuntimeValue} (h : Rv R m t v rv) : DeepOK Pg v := by
  cases v
  case ctor i os sc =>
    cases t <;> cases rv <;> try simp [Rv] at h
    rename_i p; cases p <;> simp at h ⊢; exact rObj_deepOK hR _ _ h
  case pap f us =>
    cases t <;> cases rv <;> try simp [Rv] at h
    rename_i p; cases p <;> simp at h ⊢; exact rObj_deepOK hR _ _ h
  case jp =>
    cases t <;> cases rv <;> try simp [Rv] at h
    rename_i p; cases p <;> simp at h ⊢; exact rObj_deepOK hR _ _ h
  all_goals simp [DeepOK]

theorem rvListT_deepOK {R : RtCtx} [NoKinds R] {Pg : IProg} {m : MemoryState} (hR : ArOK R Pg) {ts : List RTy}
    {vs : List IVal} {rvs : List RuntimeValue} (h : RvListT R m ts vs rvs) : ∀ v ∈ vs, DeepOK Pg v := by
  intro v hv
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
  exact rv_deepOK hR (h.2.2 j hj (by rw [← h.1]; exact hj) (by rw [h.2.1]; exact hj))

/-! ## The check -/

/-- The argument does not read a join-point variable. -/
def argB (J : List FVarId) : Arg .impure → Bool
  | .fvar x => !J.contains x
  | _ => true

def argsB (J : List FVarId) (args : Array (Arg .impure)) : Bool := args.toList.all (argB J)

/-- A `let` value: no join-point variable read, no `uproj`/`sproj`. -/
def letB (J : List FVarId) : LetValue .impure → Bool
  | .ctor _ args _ => argsB J args
  | .fap _ args _ => argsB J args
  | .pap _ args _ => argsB J args
  | .oproj _ x _ => !J.contains x
  | .fvar f args => !J.contains f && argsB J args
  | .uproj .. => false
  | .sproj .. => false
  | _ => true

/-- The check of code with the join-point variables `J` in scope. -/
def srcB (J : List FVarId) : Code .impure → Bool
  | .let d k => letB J d.value && !J.contains d.fvarId && srcB J k
  | .jp d k => (jpParams d).all (fun p => !J.contains p) && srcB J d.value &&
      srcB (d.fvarId :: J) k
  | .jmp _ args => argsB J args
  | .cases cs => (List.finRange cs.alts.size).all fun j => srcB J cs.alts[j].getCode
  | .return x => !J.contains x
  | .sset _ _ _ _ _ k _ => srcB J k
  | .uset _ _ _ k _ => srcB J k
  | .unreach _ => true
  | _ => false
termination_by c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := sizeOf_jp_value d k; simp at this; omega)
    | (apply sizeOf_alt_lt)

theorem altForTag_mem' {alts : List (Alt .impure)} {t : Nat} {code : Code .impure}
    (h : altForTag alts t = some code) : ∃ a ∈ alts, a.getCode = code := by
  unfold altForTag Option.orElse at h
  split at h
  · rename_i c hc
    cases h
    obtain ⟨a, ha, hfa⟩ := List.exists_of_findSome?_eq_some hc
    refine ⟨a, ha, ?_⟩
    cases a with
    | ctorAlt i c' _ => simp at hfa; obtain ⟨-, rfl⟩ := hfa; rfl
    | default c' => simp at hfa
    | alt _ _ _ h' => cases h'
  · obtain ⟨a, ha, hfa⟩ := List.exists_of_findSome?_eq_some h
    refine ⟨a, ha, ?_⟩
    cases a with
    | ctorAlt i c' _ => simp at hfa
    | default c' => simp at hfa; exact hfa
    | alt _ _ _ h' => cases h'

theorem srcB_alt {J : List FVarId} {cs : Cases .impure} (h : srcB J (.cases cs) = true) {t : Nat}
    {code : Code .impure} (hc : altForTag cs.alts.toList t = some code) : srcB J code = true := by
  obtain ⟨a, ha, rfl⟩ := altForTag_mem' hc
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
  rw [srcB] at h
  have hj' : j < cs.alts.size := by simpa using hj
  have := List.all_eq_true.mp h ⟨j, hj'⟩ (List.mem_finRange _)
  simpa using this

/-- Every declaration body passes the check (with no join point in scope). -/
def ProgOK (Pg : IProg) : Prop :=
  ∀ g d body, Pg.decl? g = some d → d.value = .code body → srcB [] body = true

/-! ## Environments -/

theorem find_cons_eq' {ρ : IEnv} {x : FVarId} {v : IVal} : IEnv.find? ((x, v) :: ρ) x = some v := by
  simp [IEnv.find?, List.find?]

theorem find_cons_ne' {ρ : IEnv} {x y : FVarId} {v : IVal} (h : x ≠ y) :
    IEnv.find? ((x, v) :: ρ) y = ρ.find? y := by
  have hb : (x == y) = false := beq_false_of_ne h
  simp only [IEnv.find?, List.find?, hb]

/-- The join-point values: a join point whose body passes the check for a scope `J` and whose
    environment satisfies the invariant for `J`. -/
inductive GoodJp (Pg : IProg) : IVal → Prop
  | mk (J : List FVarId) (ρ' : IEnv) (ps : List FVarId) (body : Code .impure) :
      srcB J body = true → (∀ p ∈ ps, p ∉ J) →
      (∀ x v, ρ'.find? x = some v → x ∈ J → GoodJp Pg v) →
      (∀ x v, ρ'.find? x = some v → x ∉ J → DeepOK Pg v) → GoodJp Pg (.jp ρ' ps body)

/-- The invariant of an environment for the scope `J`: join-point variables hold good join
    points, the others deep values. -/
def EnvJ (Pg : IProg) (J : List FVarId) (ρ : IEnv) : Prop :=
  ∀ x v, ρ.find? x = some v → (x ∈ J → GoodJp Pg v) ∧ (x ∉ J → DeepOK Pg v)

theorem envJ_cons_val {Pg : IProg} {J : List FVarId} {ρ : IEnv} (h : EnvJ Pg J ρ) {x : FVarId}
    {v : IVal} (hx : x ∉ J) (hv : DeepOK Pg v) : EnvJ Pg J ((x, v) :: ρ) := by
  intro y u hu
  by_cases hxy : x = y
  · subst hxy; rw [find_cons_eq'] at hu; cases hu
    exact ⟨fun h => absurd h hx, fun _ => hv⟩
  · rw [find_cons_ne' hxy] at hu; exact h y u hu

theorem envJ_cons_jp {Pg : IProg} {J : List FVarId} {ρ : IEnv} (h : EnvJ Pg J ρ) {x : FVarId}
    {v : IVal} (hv : GoodJp Pg v) : EnvJ Pg (x :: J) ((x, v) :: ρ) := by
  intro y u hu
  by_cases hxy : x = y
  · subst hxy; rw [find_cons_eq'] at hu; cases hu
    exact ⟨fun _ => hv, fun h => absurd (List.mem_cons_self ..) h⟩
  · rw [find_cons_ne' hxy] at hu
    have hm : y ∈ x :: J ↔ y ∈ J := by
      simp only [List.mem_cons]; constructor
      · rintro (h | h); exact absurd h.symm hxy; exact h
      · exact Or.inr
    rw [hm]; exact h y u hu

theorem goodJp_not_deep {Pg : IProg} {v : IVal} (h : GoodJp Pg v) : ¬ DeepOK Pg v := by
  cases h; simp [DeepOK]

theorem find_zip_mem : ∀ (ps : List FVarId) (vs : List IVal) (x : FVarId) (v : IVal),
    ((ps.zip vs).reverse.find? (fun p => p.1 == x)).map (·.2) = some v → x ∈ ps ∧ v ∈ vs := by
  intro ps vs x v h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨p, hp, rfl⟩ := h
  have hm := List.mem_of_find?_eq_some hp
  have hx := List.find?_some hp
  rw [List.mem_reverse] at hm
  have h1 := List.of_mem_zip hm
  simp only [beq_iff_eq] at hx
  exact ⟨hx ▸ h1.1, h1.2⟩

theorem find_bindParams {ρ : IEnv} {ps : List FVarId} {vs : List IVal} {x : FVarId} {v : IVal}
    (h : (bindParams ρ ps vs).find? x = some v) : (x ∈ ps ∧ v ∈ vs) ∨ ρ.find? x = some v := by
  simp only [IEnv.find?, bindParams, List.find?_append] at h
  cases hz : (ps.zip vs).reverse.find? (fun p => p.1 == x) with
  | some p =>
    rw [hz] at h
    simp only [Option.some_or] at h
    exact .inl (find_zip_mem ps vs x v (by rw [hz]; exact h))
  | none =>
    rw [hz] at h; simp only [Option.none_or] at h
    exact .inr h

theorem envJ_bindParams {Pg : IProg} {J : List FVarId} {ρ : IEnv} (h : EnvJ Pg J ρ)
    {ps : List FVarId} (hps : ∀ p ∈ ps, p ∉ J) {vs : List IVal} (hvs : ∀ v ∈ vs, DeepOK Pg v) :
    EnvJ Pg J (bindParams ρ ps vs) := by
  intro x v hx
  rcases find_bindParams hx with ⟨hxp, hv⟩ | hx
  · exact ⟨fun hj => absurd hj (hps x hxp), fun _ => hvs v hv⟩
  · exact h x v hx

theorem envJ_nil_bindParams {Pg : IProg} {ps : List FVarId} {vs : List IVal}
    (hvs : ∀ v ∈ vs, DeepOK Pg v) : EnvJ Pg [] (bindParams [] ps vs) :=
  envJ_bindParams (J := []) (fun x v h => by simp [IEnv.find?] at h) (fun _ _ h => by simp at h) hvs

theorem envJ_find_not {Pg : IProg} {J : List FVarId} {ρ : IEnv} (h : EnvJ Pg J ρ) {x : FVarId}
    (hx : J.contains x = false) {v : IVal} (hv : ρ.find? x = some v) : DeepOK Pg v :=
  (h x v hv).2 (by simpa using hx)

/-! ## Evaluation keeps deep values -/

def CallDeepOK (Pg : IProg) (n : Nat) : Prop :=
  ∀ g vs w, callDecl Pg n g vs = .ok w → (∀ u ∈ vs, DeepOK Pg u) → DeepOK Pg w

theorem res_bind_ok' {α β : Type} {x : PureVeir.Res α} {f : α → PureVeir.Res β} {b : β}
    (h : x.bind f = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | ok a => exact ⟨a, rfl, h⟩
  | stuck => cases h
  | timeout => cases h

theorem applyVal_deepOK {Pg : IProg} : ∀ n, (∀ m < n, CallDeepOK Pg m) →
    ∀ v vs w, applyVal Pg n v vs = .ok w → DeepOK Pg v → (∀ u ∈ vs, DeepOK Pg u) → DeepOK Pg w
  | 0, _, v, vs, w, h, _, _ => by simp [applyVal] at h
  | n + 1, IH, v, [], w, h, hv, _ => by
    have := applyVal_nil_ok h; subst this; exact hv
  | n + 1, IH, v, x :: xs, w, h, hv, hvs => by
    cases v with
    | pap f us =>
      simp only [applyVal] at h
      split at h
      · rename_i ar har
        have hall : ∀ u ∈ us ++ x :: xs, DeepOK Pg u := by
          intro u hu
          rcases List.mem_append.mp hu with hu | hu
          · rw [DeepOK] at hv; exact hv.1 u hu
          · exact hvs u hu
        split at h
        · rename_i hlt
          cases h; rw [DeepOK]
          refine ⟨hall, fun ar' har' => ?_⟩
          rw [har] at har'; cases har'; exact hlt
        · obtain ⟨r, hr, h⟩ := res_bind_ok' h
          have hrd := IH n (Nat.lt_succ_self n) f _ r hr
            (fun u hu => hall u (List.mem_of_mem_take hu))
          exact applyVal_deepOK n (fun m hm => IH m (by omega)) r _ w h hrd
            (fun u hu => hall u (List.mem_of_mem_drop hu))
      · cases h
    | _ => simp [applyVal] at h

theorem argVal_deepOK {Pg : IProg} {J : List FVarId} {ρ : IEnv} (henv : EnvJ Pg J ρ) {a : Arg .impure}
    (ha : argB J a = true) {u : IVal} (h : argVal ρ a = .ok u) : DeepOK Pg u := by
  cases a with
  | fvar x =>
    simp only [argVal] at h
    simp only [argB, Bool.not_eq_eq_eq_not, Bool.not_true] at ha
    cases hx : IEnv.find? ρ x with
    | none => rw [hx] at h; simp [PureVeir.Res.ofOption] at h
    | some u' =>
      rw [hx] at h; simp [PureVeir.Res.ofOption] at h
      rw [← h]; exact envJ_find_not henv ha hx
  | erased => simp [argVal] at h; rw [← h]; simp [DeepOK]
  | type _ => simp [argVal] at h; rw [← h]; simp [DeepOK]

theorem argVals_deepOK {Pg : IProg} {J : List FVarId} {ρ : IEnv} (henv : EnvJ Pg J ρ)
    {args : Array (Arg .impure)} (hb : argsB J args = true) {vs : List IVal}
    (h : argVals ρ args = .ok vs) : ∀ u ∈ vs, DeepOK Pg u := by
  intro u hu
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hu
  obtain ⟨hl, hg⟩ := argVals_get h
  have hk' : k < args.size := by rw [← hl]; exact hk
  have ha := hg k hk' hk
  have hbk : argB J args[k] = true := List.all_eq_true.mp hb _ (by simp)
  exact argVal_deepOK henv hbk ha

theorem argsFC_of {Pg : IProg} {J : List FVarId} {ρ : IEnv} (henv : EnvJ Pg J ρ)
    {args : Array (Arg .impure)} (hb : argsB J args = true) : ArgsFC ρ args := by
  intro a ha
  have hba : argB J a = true := List.all_eq_true.mp hb a ha
  cases a with
  | fvar x =>
    intro v hv
    simp only [argB, Bool.not_eq_eq_eq_not, Bool.not_true] at hba
    exact (envJ_find_not henv hba hv).fc
  | erased => trivial
  | type _ => trivial

theorem evalLet_deepOK {Pg : IProg} {n : Nat} (IH : ∀ m < n, CallDeepOK Pg m) {J : List FVarId}
    {ρ : IEnv} (henv : EnvJ Pg J ρ) {lv : LetValue .impure} (hb : letB J lv = true) {w : IVal}
    (h : evalLet Pg n ρ lv = .ok w) : DeepOK Pg w := by
  match n, lv, h with
  | 0, _, h => simp [evalLet] at h
  | n + 1, .lit l, h => simp [evalLet] at h; subst h; cases l <;> simp [litVal, DeepOK]
  | n + 1, .erased, h => simp [evalLet] at h; subst h; simp [DeepOK]
  | n + 1, .ctor i args _, h =>
    simp only [evalLet] at h
    obtain ⟨vs, hvs, h⟩ := res_bind_ok' h
    split at h
    · cases h; rw [DeepOK]; exact argVals_deepOK henv hb hvs
    · cases h
  | n + 1, .oproj i x _, h =>
    simp only [evalLet] at h
    simp only [letB, Bool.not_eq_eq_eq_not, Bool.not_true] at hb
    split at h
    · rename_i ci os sc hx
      have hd := envJ_find_not henv hb hx
      rw [DeepOK] at hd
      cases ho : os[i]? with
      | none => rw [ho] at h; simp [PureVeir.Res.ofOption] at h
      | some u =>
        rw [ho] at h; simp [PureVeir.Res.ofOption] at h
        rw [← h]; exact hd u (List.mem_of_getElem? ho)
    · cases h
  | n + 1, .uproj .., _ => simp [letB] at hb
  | n + 1, .sproj .., _ => simp [letB] at hb
  | n + 1, .fap f args _, h =>
    simp only [evalLet] at h
    obtain ⟨vs, hvs, h⟩ := res_bind_ok' h
    exact IH n (Nat.lt_succ_self n) f vs w h (argVals_deepOK henv hb hvs)
  | n + 1, .pap f args _, h =>
    simp only [evalLet] at h
    obtain ⟨vs, hvs, h⟩ := res_bind_ok' h
    split at h
    · rename_i ar har
      split at h
      · rename_i hlt
        cases h; rw [DeepOK]
        refine ⟨argVals_deepOK henv hb hvs, fun ar' har' => ?_⟩
        rw [har] at har'; cases har'; exact hlt
      · cases h
    · cases h
  | n + 1, .fvar f args, h =>
    simp only [evalLet] at h
    simp only [letB, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hb
    obtain ⟨vs, hvs, h⟩ := res_bind_ok' h
    split at h
    · rename_i v hv
      exact applyVal_deepOK n (fun m hm => IH m (by omega)) v vs w h (envJ_find_not henv hb.1 hv)
        (argVals_deepOK henv hb.2 hvs)
    · cases h
  | n + 1, .const .., h => simp [evalLet] at h
  | n + 1, .proj .., h => simp [evalLet] at h

/-- A scalar store keeps the invariant: the object is a constructor, so not a join point. -/
theorem envJ_setScalar {Pg : IProg} {J : List FVarId} {ρ ρ' : IEnv} (henv : EnvJ Pg J ρ)
    {x y : FVarId} {key : Nat} (h : setScalar ρ x y key = .ok ρ') : EnvJ Pg J ρ' := by
  unfold setScalar at h
  split at h
  · rename_i i objs sc mm hx hy
    cases h
    have hxJ : x ∉ J := fun hj => by
      have := (henv x _ hx).1 hj
      cases this
    have hd := (henv x _ hx).2 hxJ
    refine envJ_cons_val henv hxJ ?_
    rw [DeepOK] at hd ⊢; exact hd
  · cases h

theorem evalCode_ret' {Pg : IProg} {n : Nat} {ρ : IEnv} {x : FVarId} {w : IVal}
    (h : evalCode Pg n ρ (.return x) = .ok w) : ρ.find? x = some w := by
  match n, h with
  | 0, h => simp [evalCode] at h
  | n + 1, h =>
    rw [evalCode_return] at h
    cases hx : ρ.find? x with
    | none => rw [hx] at h; simp [PureVeir.Res.ofOption] at h
    | some u => rw [hx] at h; simp [PureVeir.Res.ofOption] at h; rw [h]

theorem evalCode_deepOK {Pg : IProg} : ∀ n, (∀ m < n, CallDeepOK Pg m) →
    ∀ (J : List FVarId) (ρ : IEnv) (c : Code .impure) (w : IVal), EnvJ Pg J ρ → srcB J c = true →
      evalCode Pg n ρ c = .ok w → DeepOK Pg w
  | 0, _, J, ρ, c, w, _, _, h => by simp [evalCode] at h
  | n + 1, IH, J, ρ, .let d k, w, henv, hb, h => by
    obtain ⟨n', v, hn, hl, hk⟩ := evalCode_let_inv h
    cases hn
    rw [srcB] at hb
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hb
    obtain ⟨⟨hlb, hx⟩, hkb⟩ := hb
    exact evalCode_deepOK n (fun m hm => IH m (by omega)) J _ k w
      (envJ_cons_val henv (by simpa using hx) (evalLet_deepOK (fun m hm => IH m (by omega)) henv hlb hl))
      hkb hk
  | n + 1, IH, J, ρ, .jp d k, w, henv, hb, h => by
    rw [srcB] at hb
    simp only [Bool.and_eq_true] at hb
    obtain ⟨⟨hps, hbody⟩, hkb⟩ := hb
    simp only [evalCode] at h
    refine evalCode_deepOK n (fun m hm => IH m (by omega)) _ _ k w (envJ_cons_jp henv ?_) hkb h
    refine GoodJp.mk J ρ _ _ hbody (fun p hp => ?_) (fun x v hx hj => (henv x v hx).1 hj)
      (fun x v hx hj => (henv x v hx).2 hj)
    have := List.all_eq_true.mp hps p hp
    simpa using this
  | n + 1, IH, J, ρ, .jmp j args, w, henv, hb, h => by
    rw [srcB] at hb
    simp only [evalCode] at h
    obtain ⟨vs, hvs, h⟩ := res_bind_ok' h
    split at h
    · rename_i ρ' ps body hj
      split at h
      · have hg : GoodJp Pg (.jp ρ' ps body) := by
          by_cases hjJ : j ∈ J
          · exact (henv j _ hj).1 hjJ
          · exact absurd ((henv j _ hj).2 hjJ) (by simp [DeepOK])
        cases hg with
        | mk J' _ _ _ hbody hps h1 h2 =>
          exact evalCode_deepOK n (fun m hm => IH m (by omega)) J' _ body w
            (envJ_bindParams (fun x v hx => ⟨h1 x v hx, h2 x v hx⟩) hps (argVals_deepOK henv hb hvs))
            hbody h
      · cases h
    · cases h
  | n + 1, IH, J, ρ, .cases cs, w, henv, hb, h => by
    obtain ⟨kf, v, t, code, hn, -, -, halt, hc⟩ := evalCode_cases_inv h
    cases hn
    exact evalCode_deepOK n (fun m hm => IH m (by omega)) J ρ code w henv (srcB_alt hb halt) hc
  | n + 1, IH, J, ρ, .return x, w, henv, hb, h => by
    rw [srcB] at hb
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at hb
    exact envJ_find_not henv hb (evalCode_ret' h)
  | n + 1, IH, J, ρ, .unreach _, w, _, _, h => by simp [evalCode] at h
  | n + 1, IH, J, ρ, .sset x i off y ty k hh, w, henv, hb, h => by
    rw [srcB] at hb
    simp only [evalCode] at h
    obtain ⟨ρ', hs, h⟩ := res_bind_ok' h
    exact evalCode_deepOK n (fun m hm => IH m (by omega)) J ρ' k w (envJ_setScalar henv hs) hb h
  | n + 1, IH, J, ρ, .uset x i y k hh, w, henv, hb, h => by
    rw [srcB] at hb
    simp only [evalCode] at h
    obtain ⟨ρ', hs, h⟩ := res_bind_ok' h
    exact evalCode_deepOK n (fun m hm => IH m (by omega)) J ρ' k w (envJ_setScalar henv hs) hb h
  | n + 1, _, _, _, .fun _ _ h, _, _, _, _ => nomatch h
  | n + 1, _, _, _, .oset .., _, _, hb, _ => by simp [srcB] at hb
  | n + 1, _, _, _, .setTag .., _, _, hb, _ => by simp [srcB] at hb
  | n + 1, _, _, _, .inc .., _, _, hb, _ => by simp [srcB] at hb
  | n + 1, _, _, _, .dec .., _, _, hb, _ => by simp [srcB] at hb
  | n + 1, _, _, _, .del .., _, _, hb, _ => by simp [srcB] at hb

/-- In a program without builtins whose declarations pass the check, calls return deep values on
    deep arguments, at every fuel. -/
theorem callDeep_all {Pg : IProg} (hP : ProgOK Pg) (hprim : ∀ g, Pg.prim? g = none) :
    ∀ n, CallDeepOK Pg n
  | 0 => fun g vs w h _ => by simp [callDecl] at h
  | n + 1 => fun g vs w h hvs => by
    simp only [callDecl] at h
    split at h
    · rename_i d hd
      split at h
      · rename_i body hbody
        split at h
        · exact evalCode_deepOK n (fun m hm => callDeep_all hP hprim m) [] _ body w
            (envJ_nil_bindParams hvs) (hP g d body hd hbody) h
        · cases h
      · cases h
    · rw [hprim g] at h; cases h
termination_by n => n

/-! ## The chain condition and `SrcOK` -/

theorem chainOK_of_deep {Pg : IProg} (hcd : ∀ n, CallDeepOK Pg n) :
    ∀ (xs : List IVal) (v : IVal), DeepOK Pg v → (∀ x ∈ xs, DeepOK Pg x) → ChainOK Pg v xs
  | [], _, _, _ => by simp [ChainOK]
  | x :: xs, v, hv, hxs => by
    rw [ChainOK]
    refine ⟨fun k w h => ?_, fun k w₁ h1 => ?_⟩
    · match k, v, h with
      | 0, _, h => simp [applyVal] at h
      | k + 1, .pap g us, h =>
        simp only [applyVal] at h
        split at h
        · rename_i ar har
          rw [DeepOK] at hv
          exact ⟨g, us, ar, rfl, har, hv.2 ar har⟩
        · cases h
      | k + 1, .erased, h => simp [applyVal] at h
      | k + 1, .num _, h => simp [applyVal] at h
      | k + 1, .str _, h => simp [applyVal] at h
      | k + 1, .ctor .., h => simp [applyVal] at h
      | k + 1, .jp .., h => simp [applyVal] at h
    · have hw := applyVal_deepOK k (fun m _ => hcd m) v [x] w₁ h1 hv
        (fun u hu => hxs u (by simp at hu; simp [hu]))
      exact chainOK_of_deep hcd xs w₁ hw (fun u hu => hxs u (by simp [hu]))

/-- The soundness of the check: `SrcOK` at every fuel, for every environment with the
    invariant, in a program whose declarations pass the check. -/
theorem srcOK_of_check {R : RtCtx} [NoKinds R] {Pg : IProg} {self : Name} (hP : ProgOK Pg)
    (hcd : ∀ n, CallDeepOK Pg n) :
    ∀ (n : Nat) (J : List FVarId) (ρ : IEnv) (c : Code .impure), EnvJ Pg J ρ → srcB J c = true →
      SrcOK R Pg self n ρ c
  | 0, _, _, _, _, _ => by simp [SrcOK]
  | n + 1, J, ρ, .let d k, henv, hb => by
    rw [srcB] at hb
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hb
    obtain ⟨⟨hlb, hx⟩, hkb⟩ := hb
    rw [SrcOK]
    refine ⟨?_, ?_, ?_, fun v hv => ?_⟩
    · -- the variables read are first-class
      generalize d.value = lv at hlb ⊢
      cases lv
      all_goals simp only [letB, LetFC, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
        Bool.false_eq_true] at hlb ⊢
      all_goals first
        | trivial
        | exact argsFC_of henv hlb
        | exact fun v hv => (envJ_find_not henv hlb hv).fc
        | exact ⟨fun v hv => (envJ_find_not henv hlb.1 hv).fc, argsFC_of henv hlb.2⟩
    · generalize d.value = lv at hlb ⊢
      cases lv
      all_goals simp only [letB, FvarOK, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
        Bool.false_eq_true] at hlb ⊢
      all_goals first
        | trivial
        | exact NoKinds.varPlain _ _
        | exact NoKinds.plain _
        | exact fun v vs hv hvs => chainOK_of_deep hcd vs v (envJ_find_not henv hlb.1 hv)
            (argVals_deepOK henv hlb.2 hvs)
    · intro args hval _ vs hvs dd body hd hbody
      rw [hval] at hlb
      exact srcOK_of_check hP hcd n [] _ body (envJ_nil_bindParams (argVals_deepOK henv hlb hvs))
        (hP _ dd body hd hbody)
    · exact srcOK_of_check hP hcd n J _ k
        (envJ_cons_val henv (by simpa using hx) (evalLet_deepOK (fun m _ => hcd m) henv hlb hv)) hkb
  | n + 1, J, ρ, .jp d k, henv, hb => by
    rw [srcB] at hb
    simp only [Bool.and_eq_true] at hb
    obtain ⟨⟨hps, hbody⟩, hkb⟩ := hb
    rw [SrcOK]
    refine srcOK_of_check hP hcd n _ _ k (envJ_cons_jp henv ?_) hkb
    refine GoodJp.mk J ρ _ _ hbody (fun p hp => ?_) (fun x v hx hj => (henv x v hx).1 hj)
      (fun x v hx hj => (henv x v hx).2 hj)
    have := List.all_eq_true.mp hps p hp
    simpa using this
  | n + 1, J, ρ, .jmp j args, henv, hb => by
    rw [srcB] at hb
    rw [SrcOK]
    refine ⟨argsFC_of henv hb, fun vs ρ' ps body hvs hj => ?_⟩
    have hg : GoodJp Pg (.jp ρ' ps body) := by
      by_cases hjJ : j ∈ J
      · exact (henv j _ hj).1 hjJ
      · exact absurd ((henv j _ hj).2 hjJ) (by simp [DeepOK])
    cases hg with
    | mk J' _ _ _ hbody hps h1 h2 =>
      exact srcOK_of_check hP hcd n J' _ body
        (envJ_bindParams (fun x v hx => ⟨h1 x v hx, h2 x v hx⟩) hps (argVals_deepOK henv hb hvs)) hbody
  | n + 1, J, ρ, .cases cs, henv, hb => by
    rw [SrcOK]
    refine ⟨NoKinds.noBit, fun v _ => ?_, fun t code _ hc => srcOK_of_check hP hcd n J ρ code henv (srcB_alt hb hc)⟩
    cases v with
    | ctor i os sc => exact .inl ⟨i, os, sc, rfl, NoKinds.plain i⟩
    | num k => exact .inr (.inr (.inl ⟨k, rfl⟩))
    | _ => exact .inr (.inr (.inr rfl))
  | n + 1, J, ρ, .return x, henv, hb => by
    rw [srcB] at hb
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at hb
    rw [SrcOK]
    exact fun v hv => (envJ_find_not henv hb hv).fc
  | n + 1, J, ρ, .sset x i off y ty k hh, henv, hb => by
    rw [srcB] at hb
    rw [SrcOK]
    exact fun ρ' hs => srcOK_of_check hP hcd n J ρ' k (envJ_setScalar henv hs) hb
  | n + 1, J, ρ, .uset x i y k hh, henv, hb => by
    rw [srcB] at hb
    rw [SrcOK]
    exact fun ρ' hs => srcOK_of_check hP hcd n J ρ' k (envJ_setScalar henv hs) hb
  | n + 1, J, ρ, .unreach _, henv, hb => by simp [SrcOK]
  | n + 1, _, _, .fun _ _ h, _, _ => nomatch h
  | n + 1, _, _, .oset .., _, hb => by simp [srcB] at hb
  | n + 1, _, _, .setTag .., _, hb => by simp [srcB] at hb
  | n + 1, _, _, .inc .., _, hb => by simp [srcB] at hb
  | n + 1, _, _, .dec .., _, hb => by simp [srcB] at hb
  | n + 1, _, _, .del .., _, hb => by simp [srcB] at hb

/-- `SrcOK` of every declaration body, at every fuel, for every argument list of deep values. -/
theorem srcOK_decl {R : RtCtx} [NoKinds R] {Pg : IProg} (hP : ProgOK Pg) (hprim : ∀ g, Pg.prim? g = none)
    {g : Name} {d : Decl .impure} {body : Code .impure} (hd : Pg.decl? g = some d)
    (hb : d.value = .code body) {vs : List IVal} (hvs : ∀ v ∈ vs, DeepOK Pg v) (n : Nat) :
    SrcOK R Pg g n (bindParams [] (declParams d) vs) body :=
  srcOK_of_check hP (callDeep_all hP hprim) n [] _ body (envJ_nil_bindParams hvs) (hP g d body hd hb)

end PureVeir.Proof.SrcCheck
