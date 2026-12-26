module

public import PureVeir.Compiler.RC
public import PureVeir.Theory.Mono
public import PureVeir.Theory.Frame
import all Lean.Compiler.LCNF.Basic

/-!
# The RC pass changes no value

`inc` and `dec` are no-ops of `evalCode` (`evalCode_inc`, `evalCode_dec`). This file proves that
the pass only inserts them:

* `eraseRC_rcCode`: erasing the `inc` and `dec` instructions from the output of the pass gives the
  erasure of its input, for every context and owned set; `eraseRC_rcDecl` for declarations;
* `eraseProg_rcProg`: the program of the pass and the input program have the same erasure.
-/

@[expose] public section

namespace PureVeir.Proof.RCPass

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Compiler.RC

/-! ## Erasure of the inserted instructions -/

theorem eraseRC_mkInc (x : FVarId) (n : Nat) (k : Code .impure) :
    eraseRC (mkInc x n k) = eraseRC k := by
  unfold mkInc; rw [eraseRC]

theorem eraseRC_mkDec (x : FVarId) (k : Code .impure) : eraseRC (mkDec x k) = eraseRC k := by
  unfold mkDec; rw [eraseRC]

theorem eraseRC_initAfter (C : Ctx) (y : FVarId) (v : LetValue .impure) (k : Code .impure) :
    eraseRC (initAfter C y v k) = eraseRC k := by
  unfold initAfter
  split
  · split
    · unfold mkInit; rw [eraseRC]
    · rfl
  · rfl

theorem eraseRC_incs (l : List (FVarId × Nat)) (k : Code .impure) :
    eraseRC (incs l k) = eraseRC k := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨x, n⟩ := p
    simp only [incs]
    split
    · exact ih
    · rw [eraseRC_mkInc, ih]

theorem eraseRC_decs (l : List FVarId) (k : Code .impure) : eraseRC (decs l k) = eraseRC k := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [decs]; rw [eraseRC_mkDec, ih]

theorem eraseRC_settle (Δ need : List FVarId) (k : Code .impure) :
    eraseRC (settle Δ need k) = eraseRC k := by
  unfold settle; rw [eraseRC_decs, eraseRC_incs]

theorem altWith_getCode (a : Alt .impure) (c : Code .impure) : (altWith a c).getCode = c := by
  cases a <;> rfl

theorem altWith_altWith (a : Alt .impure) (c c' : Code .impure) :
    altWith (altWith a c) c' = altWith a c' := by
  cases a <;> rfl

theorem funWith_value (d : FunDecl .impure) (c : Code .impure) : (funWith d c).value = c := by
  cases d; rfl

theorem funWith_funWith (d : FunDecl .impure) (c c' : Code .impure) :
    funWith (funWith d c) c' = funWith d c' := by
  cases d; rfl

theorem updateAlts_updateAlts (cs : Cases .impure) (a b : Array (Alt .impure)) :
    (cs.updateAlts a).updateAlts b = cs.updateAlts b := by
  cases cs; rfl

theorem updateAlts_alts (cs : Cases .impure) (a : Array (Alt .impure)) :
    (cs.updateAlts a).alts = a := by
  cases cs; rfl

/-- `eraseRC` of a `cases`: the alternatives `F x` erased. -/
theorem eraseRC_cases_attach (cs : Cases .impure) (F : {a // a ∈ cs.alts} → Alt .impure)
    (H : {a // a ∈ cs.alts} → Alt .impure)
    (hF : ∀ x, altWith (F x) (eraseRC (F x).getCode) = H x) :
    eraseRC (.cases (cs.updateAlts (cs.alts.attach.map F))) =
      .cases (cs.updateAlts (cs.alts.attach.map H)) := by
  rw [eraseRC, updateAlts_updateAlts]
  congr 2
  apply Array.ext
  · simp [updateAlts_alts]
  · intro i h1 h2
    simp only [Array.getElem_map, Array.getElem_attach]
    have e : ∀ (X : Array (Alt .impure)) (hX : X = cs.alts.attach.map F) (j : Nat) (hj : j < X.size),
        X[j] = F ⟨cs.alts[j]'(by subst hX; simpa using hj), by simp⟩ := by
      intro X hX j hj; subst hX; simp
    rw [← hF]
    congr 1
    · exact e _ (updateAlts_alts _ _) i _
    · rw [e _ (updateAlts_alts _ _) i _]

/-- The pass only inserts `inc` and `dec`: erasing them from its output gives the erasure of
    its input. -/
theorem eraseRC_rcCode (C : Ctx) (Δ : List FVarId) : (c : Code .impure) →
    eraseRC (rcCode C Δ c) = eraseRC c
  | .let d k => by
    rw [rcCode, eraseRC_incs, eraseRC, eraseRC]
    congr 1
    dsimp only
    rw [eraseRC_initAfter]
    repeat' split
    all_goals first
      | rw [eraseRC_mkDec, eraseRC_decs, eraseRC_rcCode]
      | rw [eraseRC_mkInc, eraseRC_decs, eraseRC_rcCode]
      | rw [eraseRC_decs, eraseRC_rcCode]
  | .jp d k => by
    rw [rcCode, eraseRC, eraseRC, funWith_funWith, eraseRC_rcCode, funWith_value, eraseRC_decs,
      eraseRC_rcCode]
  | .jmp j args => by rw [rcCode, eraseRC_settle]
  | .cases cs => by
    rw [rcCode]
    conv => rhs; rw [eraseRC]
    apply eraseRC_cases_attach
    intro ⟨a, h⟩
    dsimp only
    rw [altWith_getCode, altWith_altWith, eraseRC_decs, eraseRC_rcCode]
  | .return x => by rw [rcCode, eraseRC_settle]
  | .unreach ty => by rw [rcCode] <;> simp
  | .uset x i y k h => by rw [rcCode, eraseRC, eraseRC, eraseRC_decs, eraseRC_rcCode]
  | .sset x i off y ty k h => by rw [rcCode, eraseRC, eraseRC, eraseRC_decs, eraseRC_rcCode]
  | .fun d k h => by cases h
  | .oset x i y k h => by rw [rcCode] <;> simp
  | .setTag x i k h => by rw [rcCode] <;> simp
  | .inc x n c p k h => by rw [rcCode] <;> simp
  | .dec x n c p o k h => by rw [rcCode] <;> simp
  | .del x k h => by rw [rcCode] <;> simp
termination_by c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (cases d; simp [FunDecl.value]; omega)
    | (have := Array.sizeOf_lt_of_mem h; have := Alt.sizeOf_getCode_lt a
       have := Cases.sizeOf_alts_lt cs; omega)

/-! ## Declarations and programs -/

/-- A declaration without its `inc` and `dec` instructions. -/
def eraseDecl (d : Decl .impure) : Decl .impure :=
  match d.value with
  | .code b => { d with value := .code (eraseRC b) }
  | .extern _ => d

/-- A program without `inc` and `dec` instructions. -/
def eraseProg (P : IProg) : IProg := { P with decl? := fun f => (P.decl? f).map eraseDecl }

theorem eraseDecl_rcDecl (P : IProg) (d : Decl .impure) : eraseDecl (rcDecl P d) = eraseDecl d := by
  unfold rcDecl eraseDecl
  cases hv : d.value with
  | code b => simp only [eraseRC_decs, eraseRC_rcCode]
  | extern e => simp only [hv]

/-- The program of the pass and its input have the same erasure. -/
theorem eraseProg_rcProg (P : IProg) : eraseProg (rcProg P) = eraseProg P := by
  unfold eraseProg rcProg
  congr 1
  funext f
  cases h : P.decl? f <;> simp [h, eraseDecl_rcDecl]

/-! ## Values without `inc` and `dec` in their join points -/

mutual
  /-- A value with `eraseRC` applied to the bodies of its join points. -/
  def eraseVal : IVal → IVal
    | .ctor i os sc => .ctor i (eraseVals os) sc
    | .pap f us => .pap f (eraseVals us)
    | .jp ρ ps b => .jp (eraseEnv ρ) ps (eraseRC b)
    | .erased => .erased
    | .num n => .num n
    | .str s => .str s
  def eraseVals : List IVal → List IVal
    | [] => []
    | v :: vs => eraseVal v :: eraseVals vs
  def eraseEnv : List (FVarId × IVal) → List (FVarId × IVal)
    | [] => []
    | (x, v) :: ρ => (x, eraseVal v) :: eraseEnv ρ
end

theorem eraseVals_eq (l : List IVal) : eraseVals l = l.map eraseVal := by
  induction l with
  | nil => rfl
  | cons v l ih => simp [eraseVals, ih]

theorem eraseEnv_eq (ρ : IEnv) : eraseEnv ρ = ρ.map fun p => (p.1, eraseVal p.2) := by
  induction ρ with
  | nil => rfl
  | cons p ρ ih => obtain ⟨x, v⟩ := p; simp [eraseEnv, ih]

theorem find?_eraseEnv (ρ : IEnv) (x : FVarId) :
    IEnv.find? (eraseEnv ρ) x = (IEnv.find? ρ x).map eraseVal := by
  induction ρ with
  | nil => rfl
  | cons p ρ ih =>
    obtain ⟨y, v⟩ := p
    simp only [eraseEnv, IEnv.find?, List.find?_cons] at ih ⊢
    split <;> simp_all

/-- `Res` mapped. -/
def rmap {α β} (f : α → β) : Res α → Res β
  | .ok a => .ok (f a)
  | .stuck => .stuck
  | .timeout => .timeout

theorem argVal_eraseEnv (ρ : IEnv) (a : Arg .impure) :
    argVal (eraseEnv ρ) a = rmap eraseVal (argVal ρ a) := by
  cases a with
  | fvar x =>
    simp only [argVal, find?_eraseEnv]
    cases IEnv.find? ρ x <;> rfl
  | _ => rfl

theorem argVals_eraseEnv (ρ : IEnv) (args : Array (Arg .impure)) :
    argVals (eraseEnv ρ) args = rmap eraseVals (argVals ρ args) := by
  unfold argVals
  generalize args.toList = l
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.mapM_cons, List.mapM_cons, argVal_eraseEnv]
    cases argVal ρ a with
    | ok v =>
      simp only [rmap, bind_pure_comp]
      show Res.bind _ _ = rmap eraseVals (Res.bind _ _)
      rw [ih]
      cases List.mapM (argVal ρ) l <;> rfl
    | stuck => rfl
    | timeout => rfl

theorem eraseVals_length (l : List IVal) : (eraseVals l).length = l.length := by
  simp [eraseVals_eq]

theorem eraseVals_append (a b : List IVal) : eraseVals (a ++ b) = eraseVals a ++ eraseVals b := by
  simp [eraseVals_eq]

theorem eraseVals_take (l : List IVal) (k : Nat) : eraseVals (l.take k) = (eraseVals l).take k := by
  simp [eraseVals_eq, List.map_take]

theorem eraseVals_drop (l : List IVal) (k : Nat) : eraseVals (l.drop k) = (eraseVals l).drop k := by
  simp [eraseVals_eq, List.map_drop]

theorem eraseVals_getElem? (l : List IVal) (i : Nat) : (eraseVals l)[i]? = l[i]?.map eraseVal := by
  simp [eraseVals_eq]

theorem bindParams_erase (ρ : IEnv) (ps : List FVarId) (vs : List IVal) :
    bindParams (eraseEnv ρ) ps (eraseVals vs) = eraseEnv (bindParams ρ ps vs) := by
  simp only [bindParams, eraseEnv_eq, eraseVals_eq, List.map_append, List.map_reverse]
  congr 2
  induction ps generalizing vs with
  | nil => simp
  | cons p ps ih => cases vs <;> simp [ih]

theorem tagOf_eraseVal (v : IVal) : tagOf (eraseVal v) = tagOf v := by
  cases v <;> rfl

theorem litVal_erase (l : LitValue) : eraseVal (litVal l) = litVal l := by
  cases l <;> rfl

theorem Res.bind_eq_ok' {α β} {x : Res α} {f : α → Res β} {b : β} (h : (x >>= f) = .ok b) :
    ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | ok a => exact ⟨a, rfl, h⟩
  | stuck => cases h
  | timeout => cases h

theorem rmap_bind {α β γ} (x : Res α) (f : α → Res β) (g : β → γ) :
    rmap g (x >>= f) = (x >>= fun a => rmap g (f a)) := by
  cases x <;> rfl

theorem setScalar_erase (ρ : IEnv) (x y : FVarId) (key : Nat) :
    setScalar (eraseEnv ρ) x y key = rmap eraseEnv (setScalar ρ x y key) := by
  unfold setScalar
  rw [find?_eraseEnv, find?_eraseEnv]
  cases hx : IEnv.find? ρ x with
  | none => rfl
  | some vx =>
    cases hy : IEnv.find? ρ y with
    | none => cases vx <;> rfl
    | some vy =>
      cases vx <;> cases vy <;> first | rfl | simp [eraseVal, eraseEnv, rmap]

theorem scalarAt_erase (v : Option IVal) (key : Nat) :
    scalarAt (v.map eraseVal) key = rmap eraseVal (scalarAt v key) := by
  cases v with
  | none => rfl
  | some v =>
    cases v with
    | ctor i os sc =>
      simp only [Option.map, eraseVal, scalarAt]
      cases sc.find? (·.1 == key) <;> rfl
    | _ => rfl

theorem arity_erase (P : IProg) (f : Name) : (eraseProg P).arity? f = P.arity? f := by
  unfold IProg.arity? eraseProg
  cases h : P.decl? f with
  | none => simp [h]
  | some d =>
    simp only [h, Option.map_some]
    unfold eraseDecl; split <;> rfl

theorem findSome?_map_map {α β : Type} (l : List α) (G : α → α) (F : α → Option β) (g : β → β)
    (hF : ∀ a, F (G a) = (F a).map g) : (l.map G).findSome? F = (l.findSome? F).map g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.findSome?_cons, hF]
    cases F a <;> simp [ih]

theorem orElse_findSome_map {α β : Type} (l : List α) (G : α → α) (F D : α → Option β) (g : β → β)
    (hF : ∀ a, F (G a) = (F a).map g) (hD : ∀ a, D (G a) = (D a).map g) :
    ((l.map G).findSome? F).orElse (fun _ => (l.map G).findSome? D) =
      ((l.findSome? F).orElse (fun _ => l.findSome? D)).map g := by
  rw [findSome?_map_map l G F g hF, findSome?_map_map l G D g hD]
  cases l.findSome? F <;> rfl

/-- The alternatives of an erased `cases`. -/
theorem altForTag_erase (alts : List (Alt .impure)) (t : Nat) :
    altForTag (alts.map fun a => altWith a (eraseRC a.getCode)) t = (altForTag alts t).map eraseRC := by
  unfold altForTag
  refine orElse_findSome_map _ _ _ _ _ ?_ ?_
  · intro a; cases a with
    | ctorAlt i c h =>
      simp only [altWith, Alt.getCode]
      split <;> rfl
    | _ => rfl
  · intro a; cases a <;> rfl

theorem eraseRC_cases_eq (cs : Cases .impure) :
    eraseRC (.cases cs) =
      .cases (cs.updateAlts (cs.alts.attach.map fun ⟨a, _⟩ => altWith a (eraseRC a.getCode))) := by
  rw [eraseRC]

theorem updateAlts_discr (cs : Cases .impure) (a : Array (Alt .impure)) :
    (cs.updateAlts a).discr = cs.discr := by
  cases cs; rfl

theorem attach_map_toList (cs : Cases .impure) :
    (cs.alts.attach.map fun (x : {a // a ∈ cs.alts}) => altWith x.1 (eraseRC x.1.getCode)).toList =
      cs.alts.toList.map fun a => altWith a (eraseRC a.getCode) := by
  simp

theorem eraseRC_jmp (j : FVarId) (args : Array (Arg .impure)) :
    eraseRC (.jmp j args) = .jmp j args := by rw [eraseRC] <;> simp
theorem eraseRC_return (x : FVarId) : eraseRC (.return x) = .return x := by rw [eraseRC] <;> simp
theorem eraseRC_inc (x : FVarId) (m : Nat) (c p : Bool) (k : Code .impure) :
    eraseRC (.inc x m c p k) = eraseRC k := by rw [eraseRC]
theorem eraseRC_dec (x : FVarId) (m : Nat) (c p : Bool) (o : Option Nat) (k : Code .impure) :
    eraseRC (.dec x m c p o k) = eraseRC k := by rw [eraseRC]
theorem eraseRC_let (d : LetDecl .impure) (k : Code .impure) :
    eraseRC (.let d k) = .let d (eraseRC k) := by rw [eraseRC]
theorem eraseRC_jp (d : FunDecl .impure) (k : Code .impure) :
    eraseRC (.jp d k) = .jp (funWith d (eraseRC d.value)) (eraseRC k) := by rw [eraseRC]
theorem eraseRC_uset (x : FVarId) (i : Nat) (y : FVarId) (k : Code .impure) :
    eraseRC (.uset x i y k) = .uset x i y (eraseRC k) := by rw [eraseRC]
theorem eraseRC_sset (x : FVarId) (i off : Nat) (y : FVarId) (ty : Expr) (k : Code .impure) :
    eraseRC (.sset x i off y ty k) = .sset x i off y ty (eraseRC k) := by rw [eraseRC]

/-! ## The simulation -/

/-- What the theorem needs of the builtins: a builtin applied to arguments whose join points are
    erased returns the erasure of its result. (Every builtin of `PureVeir.Impure` reads numbers
    and constructors only; a program without builtins satisfies it trivially.) -/
structure PrimErase (P : IProg) : Prop where
  prims : ∀ f ar g, P.prim? f = some (ar, g) → ∀ vs w, g vs = some w →
    g (eraseVals vs) = some (eraseVal w)

theorem erase_aux (Q : IProg) (hQ : PrimErase Q) : ∀ n,
    (∀ ρ c v, evalCode Q n ρ c = .ok v →
      evalCode (eraseProg Q) n (eraseEnv ρ) (eraseRC c) = .ok (eraseVal v)) ∧
    (∀ ρ e v, evalLet Q n ρ e = .ok v →
      evalLet (eraseProg Q) n (eraseEnv ρ) e = .ok (eraseVal v)) ∧
    (∀ f vs v, callDecl Q n f vs = .ok v →
      callDecl (eraseProg Q) n f (eraseVals vs) = .ok (eraseVal v)) ∧
    (∀ u vs v, applyVal Q n u vs = .ok v →
      applyVal (eraseProg Q) n (eraseVal u) (eraseVals vs) = .ok (eraseVal v)) := by
  intro n
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro _ _ _ h <;> simp [evalCode, evalLet, callDecl, applyVal] at h
  | succ n ih =>
    obtain ⟨ihC, ihL, ihD, ihA⟩ := ih
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro ρ c v h
      cases c with
      | «let» d k =>
        rw [evalCode_let] at h
        obtain ⟨a, ha, hk⟩ := Res.bind_eq_ok' h
        rw [eraseRC_let, evalCode_let, ihL _ _ _ ha, Res.bind_ok]
        exact ihC _ _ _ hk
      | jp d k =>
        rw [evalCode_jp] at h
        rw [eraseRC_jp, evalCode_jp]
        exact ihC _ _ _ h
      | jmp j args =>
        rw [evalCode_jmp] at h
        obtain ⟨vs, hvs, hb⟩ := Res.bind_eq_ok' h
        rw [eraseRC_jmp, evalCode_jmp, argVals_eraseEnv, hvs]
        simp only [rmap, Res.bind_ok, find?_eraseEnv]
        revert hb
        cases IEnv.find? ρ j with
        | none => intro hb; cases hb
        | some w =>
          cases w with
          | jp ρ' ps body =>
            intro hb
            simp only [Option.map_some, eraseVal, eraseVals_length] at hb ⊢
            split at hb
            · rw [if_pos ‹_›, bindParams_erase]
              exact ihC _ _ _ hb
            · cases hb
          | _ => intro hb; cases hb
      | cases cs =>
        rw [evalCode_cases] at h
        rw [eraseRC_cases_eq, evalCode_cases, updateAlts_discr, updateAlts_alts, attach_map_toList,
          find?_eraseEnv]
        revert h
        cases hd : IEnv.find? ρ cs.discr with
        | none => intro h; cases h
        | some w =>
          intro h
          simp only [Option.map_some, Option.bind_some, tagOf_eraseVal] at h ⊢
          revert h
          cases tagOf w with
          | none => intro h; cases h
          | some t =>
            intro h
            simp only [altForTag_erase] at h ⊢
            revert h
            cases altForTag cs.alts.toList t with
            | none => intro h; cases h
            | some code => intro h; exact ihC _ _ _ h
      | «return» x =>
        rw [evalCode_return] at h
        rw [eraseRC_return, evalCode_return, find?_eraseEnv]
        revert h
        cases IEnv.find? ρ x with
        | none => intro h; cases h
        | some w => intro h; cases h; rfl
      | unreach ty => rw [evalCode_unreach] at h; cases h
      | uset x i y k =>
        rw [evalCode_uset] at h
        obtain ⟨ρ', h1, h2⟩ := Res.bind_eq_ok' h
        rw [eraseRC_uset, evalCode_uset, setScalar_erase, h1]
        exact ihC _ _ _ h2
      | sset x i off y ty k =>
        rw [evalCode_sset] at h
        obtain ⟨ρ', h1, h2⟩ := Res.bind_eq_ok' h
        rw [eraseRC_sset, evalCode_sset, setScalar_erase, h1]
        exact ihC _ _ _ h2
      | inc x m c p k =>
        rw [evalCode_inc] at h
        rw [eraseRC_inc]
        exact evalCode_mono _ (ihC _ _ _ h) (by intro h'; cases h') (by omega)
      | dec x m c p o k =>
        rw [evalCode_dec] at h
        rw [eraseRC_dec]
        exact evalCode_mono _ (ihC _ _ _ h) (by intro h'; cases h') (by omega)
      | _ => simp [evalCode] at h
    · intro ρ e v h
      cases e with
      | lit l => rw [evalLet_lit] at h; cases h; rw [evalLet_lit, litVal_erase]
      | erased => rw [evalLet_erased] at h; cases h; rw [evalLet_erased]; rfl
      | ctor i args =>
        rw [evalLet_ctor] at h
        obtain ⟨vs, hvs, hb⟩ := Res.bind_eq_ok' h
        rw [evalLet_ctor, argVals_eraseEnv, hvs]
        simp only [rmap, Res.bind_ok, eraseVals_length] at hb ⊢
        split at hb
        · cases hb; rw [if_pos ‹_›]; rfl
        · cases hb
      | oproj i x =>
        rw [evalLet_oproj] at h
        rw [evalLet_oproj, find?_eraseEnv]
        revert h
        cases IEnv.find? ρ x with
        | none => intro h; cases h
        | some w =>
          cases w with
          | ctor ci os sc =>
            intro h
            simp only [Option.map_some, eraseVal, eraseVals_getElem?]
            cases ho : os[i]? with
            | none => simp [ho, Res.ofOption] at h
            | some u => simp only [ho, Res.ofOption, Option.map_some, Res.ok.injEq] at h ⊢; rw [h]
          | _ => intro h; cases h
      | uproj i x =>
        rw [evalLet_uproj] at h
        rw [evalLet_uproj, find?_eraseEnv, scalarAt_erase, h]; rfl
      | sproj m off x =>
        rw [evalLet_sproj] at h
        rw [evalLet_sproj, find?_eraseEnv, scalarAt_erase, h]; rfl
      | fap f args =>
        rw [evalLet_fap] at h
        obtain ⟨vs, hvs, hb⟩ := Res.bind_eq_ok' h
        rw [evalLet_fap, argVals_eraseEnv, hvs]
        simp only [rmap, Res.bind_ok]
        exact ihD _ _ _ hb
      | pap f args =>
        rw [evalLet_pap] at h
        obtain ⟨vs, hvs, hb⟩ := Res.bind_eq_ok' h
        rw [evalLet_pap, argVals_eraseEnv, hvs, arity_erase]
        simp only [rmap, Res.bind_ok, eraseVals_length] at hb ⊢
        revert hb
        cases Q.arity? f with
        | none => intro hb; cases hb
        | some ar =>
          intro hb
          simp only at hb ⊢
          split at hb
          · cases hb; rw [if_pos ‹_›]; rfl
          · cases hb
      | fvar f args =>
        rw [evalLet_fvar] at h
        obtain ⟨vs, hvs, hb⟩ := Res.bind_eq_ok' h
        rw [evalLet_fvar, argVals_eraseEnv, hvs]
        simp only [rmap, Res.bind_ok, find?_eraseEnv]
        revert hb
        cases IEnv.find? ρ f with
        | none => intro hb; cases hb
        | some u => intro hb; exact ihA _ _ _ hb
      | _ => simp [evalLet] at h
    · intro f vs v h
      rw [callDecl_succ] at h
      rw [callDecl_succ]
      have hdecl : (eraseProg Q).decl? f = (Q.decl? f).map eraseDecl := rfl
      have hprim : (eraseProg Q).prim? f = Q.prim? f := rfl
      rw [hdecl, hprim]
      revert h
      cases hd : Q.decl? f with
      | some d =>
        simp only [Option.map_some]
        unfold eraseDecl
        cases hv : d.value with
        | code body =>
          intro h
          simp only at h ⊢
          split at h
          next hc =>
            rw [if_pos (by rw [eraseVals_length]; exact hc)]
            have := ihC _ _ _ h
            rw [← bindParams_erase] at this
            exact this
          next => cases h
        | extern e => intro h; simp only at h; cases h
      | none =>
        simp only [Option.map_none]
        cases hp : Q.prim? f with
        | none => intro h; cases h
        | some p =>
          obtain ⟨ar, g⟩ := p
          intro h
          simp only [eraseVals_length] at h ⊢
          split at h
          · rw [if_pos ‹_›]
            revert h
            cases hg : g vs with
            | none => intro h; cases h
            | some w =>
              intro h
              simp only [Res.ofOption, Res.ok.injEq] at h
              subst h
              rw [hQ.prims f ar g hp vs _ hg]; rfl
          · cases h
    · intro u vs v h
      match u, vs with
      | u, [] =>
        rw [applyVal_nil] at h; cases h
        exact applyVal_nil _ _ _
      | .pap f us, w :: ws =>
        rw [applyVal_cons] at h
        show applyVal (eraseProg Q) (n + 1) (.pap f (eraseVals us)) (eraseVal w :: eraseVals ws) = _
        rw [applyVal_cons, arity_erase]
        revert h
        cases Q.arity? f with
        | none => intro h; cases h
        | some ar =>
          intro h
          simp only at h ⊢
          have e1 : eraseVals us ++ eraseVal w :: eraseVals ws = eraseVals (us ++ w :: ws) := by
            simp [eraseVals_eq]
          rw [e1, eraseVals_length]
          split at h
          · cases h; rw [if_pos ‹_›]; rfl
          · rw [if_neg ‹_›]
            obtain ⟨r, hr, hk⟩ := Res.bind_eq_ok' h
            rw [← eraseVals_take, ihD _ _ _ hr, Res.bind_ok, ← eraseVals_drop]
            exact ihA _ _ _ hk
      | .erased, _ :: _ | .num _, _ :: _ | .str _, _ :: _ | .ctor .., _ :: _ | .jp .., _ :: _ =>
        simp [applyVal] at h

/-! ## Programs -/

/-- The declarations of `P` have no `inc` or `dec` (as `toImpure` produces them). -/
def NoRC (P : IProg) : Prop := ∀ f d, P.decl? f = some d → eraseDecl d = d

theorem eraseProg_of_noRC {P : IProg} (h : NoRC P) : eraseProg P = P := by
  cases P with
  | mk decl? prim? =>
    unfold eraseProg
    congr 1
    funext f
    show Option.map eraseDecl (decl? f) = decl? f
    cases hd : decl? f with
    | none => rfl
    | some d => exact congrArg some (h f d hd)

theorem primErase_rcProg {P : IProg} (h : PrimErase P) : PrimErase (rcProg P) := ⟨h.prims⟩

/-- The value of a program after the RC pass is the value of the program before it (up to the
    erasure of `inc`/`dec` in the bodies of join points inside the value): the inserted `inc` and
    `dec` instructions are no-ops of `evalCode`, and the pass inserts nothing else. -/
theorem evalDecl_rcProg {P : IProg} (hP : PrimErase P) (hno : NoRC P) {n : Nat} {main : Name}
    {v : IVal} (h : evalDecl (rcProg P) n main = .ok v) : evalDecl P n main = .ok (eraseVal v) := by
  have hE := (erase_aux (rcProg P) (primErase_rcProg hP) n).1
  rw [eraseProg_rcProg, eraseProg_of_noRC hno] at hE
  unfold evalDecl at h ⊢
  have hd : (rcProg P).decl? main = (P.decl? main).map (rcDecl P) := rfl
  rw [hd] at h
  revert h
  cases hpm : P.decl? main with
  | none => intro h; cases h
  | some d =>
    intro h
    simp only [Option.map_some] at h
    have hed := hno main d hpm
    unfold rcDecl at h
    unfold eraseDecl at hed
    cases hv : d.value with
    | extern e => simp only [hv] at h; cases h
    | code b =>
      simp only [hv] at h hed
      have hb : eraseRC b = b := by
        have := congrArg Decl.value hed
        simp only [hv, DeclValue.code.injEq] at this
        exact this
      simp only [hv] at h ⊢
      split at h
      next hp =>
        have := hE _ _ _ h
        rw [eraseRC_decs, eraseRC_rcCode, hb] at this
        rw [if_pos hp]
        exact this
      next hp => cases h; rw [if_neg hp]; rfl

end PureVeir.Proof.RCPass
