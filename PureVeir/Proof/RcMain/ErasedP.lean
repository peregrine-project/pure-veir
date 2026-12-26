module

public import PureVeir.Proof.RcMain.RunP
import all PureVeir.Compiler.RC
import all Lean.Compiler.LCNF.Basic

/-!
# Erased arguments

The counted fragment has variables as arguments only; the programs of the route pass the erased
argument `◾` in almost every specialised call. `subD e` is a λpure pass that binds one variable
`e := ◾` at the start of every declaration that has an erased argument and replaces `◾` by `e` in
the arguments. `callDecl_subD`: **the pass changes no result** (a simulation: join-point values
carry the changed code). `rcMainE_num`: the run theorem `rcMain_num` for the program before the
pass, with the check on the program after it.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler

/-! ## The pass -/

def subA (e : FVarId) : Arg .impure → Arg .impure
  | .erased => .fvar e
  | a => a

def subL (e : FVarId) : LetValue .impure → LetValue .impure
  | .fap f args h => .fap f (args.map (subA e)) h
  | .pap f args h => .pap f (args.map (subA e)) h
  | .ctor c args h => .ctor c (args.map (subA e)) h
  | .fvar f args => .fvar f (args.map (subA e))
  | v => v

/-- Replace the erased arguments by the variable `e`. -/
def subK (e : FVarId) : Code .impure → Code .impure
  | .let d k => .let { d with value := subL e d.value } (subK e k)
  | .jp d k => .jp (RC.funWith d (subK e d.value)) (subK e k)
  | .jmp j args => .jmp j (args.map (subA e))
  | .cases cs => .cases (cs.updateAlts (cs.alts.attach.map fun ⟨a, _⟩ => RC.altWith a (subK e a.getCode)))
  | c => c
termination_by c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (cases d; simp [FunDecl.value]; omega)
    | (rename_i h; have := Array.sizeOf_lt_of_mem h; have := Alt.sizeOf_getCode_lt a
       have := Cases.sizeOf_alts_lt cs; omega)

/-- With `b = false` the arguments have no erased argument. -/
def argsOK (b : Bool) (args : Array (Arg .impure)) : Bool :=
  b || args.toList.all fun | .erased => false | _ => true

def okL (b : Bool) : LetValue .impure → Bool
  | .fap _ args _ | .pap _ args _ | .ctor _ args _ | .fvar _ args => argsOK b args
  | .lit _ | .erased | .oproj .. => true
  | _ => false

/-- Code in which `e` is not bound; with `b = false`, without erased arguments. -/
def okC (e : FVarId) (b : Bool) : Code .impure → Bool
  | .let d k => okL b d.value && !(d.fvarId == e) && okC e b k
  | .jp d k => !(d.fvarId == e) && !((jpParams d).contains e) && okC e b d.value && okC e b k
  | .jmp _ args => argsOK b args
  | .cases cs => cs.alts.attach.toList.all fun ⟨a, _⟩ => okC e b a.getCode
  | .return _ => true
  | _ => false
termination_by c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (cases d; simp [FunDecl.value]; omega)
    | (rename_i h; have := Array.sizeOf_lt_of_mem h; have := Alt.sizeOf_getCode_lt a
       have := Cases.sizeOf_alts_lt cs; omega)

/-- `let e := ◾`. -/
def erasedLet (e : FVarId) : LetDecl .impure :=
  { fvarId := e, binderName := `e, type := .const `tobj [], value := .erased }

/-- The pass on a body. -/
def subB (e : FVarId) (b : Code .impure) : Code .impure :=
  if okC e false b then subK e b else .let (erasedLet e) (subK e b)

/-- **The pass on a declaration.** -/
def subD (e : FVarId) (d : Decl .impure) : Decl .impure :=
  match d.value with
  | .code b => { d with value := .code (subB e b) }
  | .extern _ => d

/-- The variable `e` is fresh for the declaration, which is in the pass's domain. -/
def okD (e : FVarId) (d : Decl .impure) : Bool :=
  match d.value with
  | .code b => !((declParams d).contains e) && (okC e false b || okC e true b)
  | .extern _ => true

/-! ## The relation of values -/

/-- `v'` is `v` with the pass applied to the code of its join points, whose environments have `e`
    when the code needs it. -/
inductive VR (e : FVarId) : IVal → IVal → Prop
  | num (n : Nat) : VR e (.num n) (.num n)
  | str (s : String) : VR e (.str s) (.str s)
  | erased : VR e .erased .erased
  | ctor (ci : CtorInfo) (os os' : List IVal) (sc : List (Nat × Nat)) :
      ListRel (VR e) os os' → VR e (.ctor ci os sc) (.ctor ci os' sc)
  | pap (f : Name) (us us' : List IVal) : ListRel (VR e) us us' → VR e (.pap f us) (.pap f us')
  | jp (b : Bool) (ρ ρ' : List (FVarId × IVal)) (ps : List FVarId) (c : Code .impure)
      (g : FVarId → IVal) : okC e b c = true → e ∉ ps →
      (b = true → IEnv.find? ρ' e = some .erased) → IEnv.find? ρ e = none →
      (∀ x v, IEnv.find? ρ x = some v → IEnv.find? ρ' x = some (g x)) →
      (∀ x v, IEnv.find? ρ x = some v → VR e v (g x)) →
      VR e (.jp ρ ps c) (.jp ρ' ps (subK e c))

/-- The relation of environments. -/
structure ER (e : FVarId) (b : Bool) (ρ ρ' : IEnv) : Prop where
  ctx : b = true → ρ'.find? e = some .erased
  fresh : ρ.find? e = none
  rel : ∀ x v, ρ.find? x = some v → ∃ v', ρ'.find? x = some v' ∧ VR e v v'

variable {e : FVarId} {b : Bool} {ρ ρ' : IEnv}

theorem ER.insert (h : ER e b ρ ρ') {x : FVarId} {v v' : IVal} (hx : (x == e) = false)
    (hv : VR e v v') : ER e b ((x, v) :: ρ) ((x, v') :: ρ') := by
  refine ⟨fun hb => ?_, ?_, fun y u hu => ?_⟩
  · rw [IEnv.find?_cons, hx]; exact h.ctx hb
  · rw [IEnv.find?_cons, hx]; exact h.fresh
  · rw [IEnv.find?_cons] at hu ⊢
    cases hxy : x == y with
    | true => rw [hxy] at hu; cases hu; exact ⟨v', rfl, hv⟩
    | false => rw [hxy] at hu; exact h.rel y u hu

theorem bindParams_cons (ρ : IEnv) (p : FVarId) (ps : List FVarId) (v : IVal) (vs : List IVal) :
    bindParams ρ (p :: ps) (v :: vs) = bindParams ((p, v) :: ρ) ps vs := by
  simp [bindParams]

theorem ER.params : ∀ {ps : List FVarId} {vs vs' : List IVal} {ρ ρ' : IEnv}, ER e b ρ ρ' → e ∉ ps →
    ListRel (VR e) vs vs' → ER e b (bindParams ρ ps vs) (bindParams ρ' ps vs')
  | [], _, _, _, _, h, _, _ => by simpa [bindParams] using h
  | _ :: _, _, _, _, _, h, _, .nil => by simpa [bindParams] using h
  | p :: ps, _, _, _, _, h, hp, .cons hv hvs => by
    rw [bindParams_cons, bindParams_cons]
    simp only [List.mem_cons, not_or] at hp
    exact ER.params (h.insert (beq_eq_false_iff_ne.2 fun h => hp.1 h.symm) hv) hp.2 hvs

/-- The value of a join point. -/
theorem ER.jp (h : ER e b ρ ρ') {ps : List FVarId} {c : Code .impure} (hc : okC e b c = true)
    (hp : e ∉ ps) : VR e (.jp ρ ps c) (.jp ρ' ps (subK e c)) := by
  refine .jp b ρ ρ' ps c (fun x => (IEnv.find? ρ' x).getD .erased) hc hp h.ctx h.fresh
    (fun x v hv => ?_) (fun x v hv => ?_)
  · obtain ⟨v', h1, -⟩ := h.rel x v hv
    rw [h1]; rfl
  · obtain ⟨v', h1, h2⟩ := h.rel x v hv
    rw [h1]; exact h2

theorem listRel_len {l l' : List IVal} (h : ListRel (VR e) l l') : l'.length = l.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem listRel_app {l l' m m' : List IVal} (h : ListRel (VR e) l l') (hm : ListRel (VR e) m m') :
    ListRel (VR e) (l ++ m) (l' ++ m') := by
  induction h with
  | nil => exact hm
  | cons hv _ ih => exact .cons hv ih

theorem listRel_take {l l' : List IVal} (h : ListRel (VR e) l l') :
    ∀ k, ListRel (VR e) (l.take k) (l'.take k) := by
  induction h with
  | nil => intro k; simp; exact .nil
  | cons hv _ ih => intro k; cases k with
    | zero => exact .nil
    | succ k => exact .cons hv (ih k)

theorem listRel_drop {l l' : List IVal} (h : ListRel (VR e) l l') :
    ∀ k, ListRel (VR e) (l.drop k) (l'.drop k) := by
  induction h with
  | nil => intro k; simp; exact .nil
  | cons hv hl ih => intro k; cases k with
    | zero => exact .cons hv hl
    | succ k => exact ih k

theorem listRel_at {l l' : List IVal} (h : ListRel (VR e) l l') :
    ∀ {i : Nat} {v : IVal}, l[i]? = some v → ∃ v', l'[i]? = some v' ∧ VR e v v' := by
  induction h with
  | nil => intro i v hi; simp at hi
  | cons hv _ ih => intro i v hi; cases i with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi; exact ⟨_, rfl, hv⟩
    | succ i => simpa using ih (by simpa using hi)

/-- Numbers are related to themselves only. -/
theorem listRel_nums {l l' : List IVal} (h : ListRel (VR e) l l') :
    (∀ v ∈ l, ∃ n, v = .num n) → l' = l := by
  induction h with
  | nil => intro _; rfl
  | cons hv _ ih =>
    intro hn
    obtain ⟨n, rfl⟩ := hn _ List.mem_cons_self
    cases hv
    rw [ih fun v hv => hn v (List.mem_cons_of_mem _ hv)]

/-! ## Arguments -/

theorem argVals_sub (h : ER e b ρ ρ') {args : Array (Arg .impure)} (ha : argsOK b args = true)
    {vs : List IVal} (hv : argVals ρ args = .ok vs) :
    ∃ vs', argVals ρ' (args.map (subA e)) = .ok vs' ∧ ListRel (VR e) vs vs' := by
  unfold argVals at hv ⊢
  unfold argsOK at ha
  rw [Array.toList_map]
  generalize args.toList = l at hv ha
  induction l generalizing vs with
  | nil => rw [List.mapM_nil] at hv; cases hv; exact ⟨[], by rw [List.map_nil, List.mapM_nil]; rfl, .nil⟩
  | cons a l ih =>
    rw [List.mapM_cons] at hv
    obtain ⟨v, hv1, hv2⟩ := RCPass.Res.bind_eq_ok' hv
    obtain ⟨vs1, hv3, hv4⟩ := RCPass.Res.bind_eq_ok' hv2
    cases hv4
    have hal : (b || l.all fun | .erased => false | _ => true) = true := by
      cases b with
      | true => rfl
      | false => simp only [Bool.false_or, List.all_cons, Bool.and_eq_true] at ha ⊢; exact ha.2
    obtain ⟨vs', h1, h2⟩ := ih hv3 hal
    have key : ∃ v', argVal ρ' (subA e a) = .ok v' ∧ VR e v v' := by
      cases a with
      | fvar x =>
        simp only [argVal] at hv1
        cases hx : IEnv.find? ρ x with
        | none => rw [hx] at hv1; cases hv1
        | some u =>
          rw [hx] at hv1; cases hv1
          obtain ⟨v', h1, h2⟩ := h.rel x _ hx
          exact ⟨v', by simp only [subA, argVal, h1]; rfl, h2⟩
      | erased =>
        cases hv1
        cases b with
        | true => exact ⟨.erased, by simp only [subA, argVal, h.ctx rfl]; rfl, .erased⟩
        | false => simp at ha
      | type t => cases hv1; exact ⟨.erased, rfl, .erased⟩
    obtain ⟨v', h3, h4⟩ := key
    refine ⟨v' :: vs', ?_, .cons h4 h2⟩
    rw [List.map_cons, List.mapM_cons, h3, Res.bind_ok, h1, Res.bind_ok]; rfl

theorem tagOf_VR {v v' : IVal} (h : VR e v v') : tagOf v' = tagOf v := by cases h <;> rfl

theorem altForTag_sub (alts : List (Alt .impure)) (t : Nat) :
    altForTag (alts.map fun a => RC.altWith a (subK e a.getCode)) t = (altForTag alts t).map (subK e) := by
  unfold altForTag
  refine RCPass.orElse_findSome_map _ _ _ _ _ ?_ ?_
  · intro a; cases a with
    | ctorAlt i c h =>
      simp only [RC.altWith, Alt.getCode]
      split <;> rfl
    | _ => rfl
  · intro a; cases a <;> rfl

theorem altForTag_mem {alts : List (Alt .impure)} {t : Nat} {c : Code .impure}
    (h : altForTag alts t = some c) : ∃ a ∈ alts, a.getCode = c := by
  unfold altForTag at h
  generalize hs : List.findSome? _ alts = s at h
  cases s with
  | some c1 =>
    cases h
    obtain ⟨a, ha, h⟩ := List.exists_of_findSome?_eq_some hs
    refine ⟨a, ha, ?_⟩
    cases a with
    | ctorAlt i c' _ =>
      simp only at h
      split at h
      · cases h; rfl
      · cases h
    | _ => simp at h
  | none =>
    obtain ⟨a, ha, h⟩ := List.exists_of_findSome?_eq_some (show List.findSome? _ alts = some c from h)
    refine ⟨a, ha, ?_⟩
    cases a with
    | default c' => cases h; rfl
    | _ => simp at h

/-! ## The simulation -/

/-- The builtins of a program take and return numbers. -/
def PrimNum (P : IProg) : Prop := ∀ f ar g, P.prim? f = some (ar, g) → ∀ vs w, g vs = some w →
  (∀ v ∈ vs, ∃ n, v = .num n) ∧ ∃ m, w = .num m

theorem arity_sub {Q Q' : IProg} (hd : ∀ f, Q'.decl? f = (Q.decl? f).map (subD e))
    (hp : Q'.prim? = Q.prim?) (f : Name) : Q'.arity? f = Q.arity? f := by
  unfold IProg.arity?
  rw [hd, hp]
  cases h : Q.decl? f with
  | none => rfl
  | some d => simp only [Option.map_some]; unfold subD; split <;> rfl

theorem sub_aux {Q Q' : IProg} (hd : ∀ f, Q'.decl? f = (Q.decl? f).map (subD e))
    (hp : Q'.prim? = Q.prim?) (hnum : PrimNum Q) (hok : ∀ f d, Q.decl? f = some d → okD e d = true) :
    ∀ n,
    (∀ b ρ ρ' c v, ER e b ρ ρ' → okC e b c = true → evalCode Q n ρ c = .ok v →
      ∃ v', evalCode Q' (2 * n) ρ' (subK e c) = .ok v' ∧ VR e v v') ∧
    (∀ b ρ ρ' l v, ER e b ρ ρ' → okL b l = true → evalLet Q n ρ l = .ok v →
      ∃ v', evalLet Q' (2 * n) ρ' (subL e l) = .ok v' ∧ VR e v v') ∧
    (∀ f vs vs' v, ListRel (VR e) vs vs' → callDecl Q n f vs = .ok v →
      ∃ v', callDecl Q' (2 * n) f vs' = .ok v' ∧ VR e v v') ∧
    (∀ u u' vs vs' v, VR e u u' → ListRel (VR e) vs vs' → applyVal Q n u vs = .ok v →
      ∃ v', applyVal Q' (2 * n) u' vs' = .ok v' ∧ VR e v v') := by
  intro n
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro _ _ _ _ _ _ _ h; simp [evalCode] at h
    · intro _ _ _ _ _ _ _ h; simp [evalLet] at h
    · intro _ _ _ _ _ h; simp [callDecl] at h
    · intro _ _ _ _ _ _ _ h; simp [applyVal] at h
  | succ n ih =>
    obtain ⟨ihC, ihL, ihD, ihA⟩ := ih
    have upC : ∀ {ρ c v}, evalCode Q' (2 * n) ρ c = .ok v → evalCode Q' (2 * n + 1) ρ c = .ok v :=
      fun h => evalCode_mono _ h (by simp) (by omega)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro b ρ ρ' c v hE hc h
      show ∃ v', evalCode Q' (2 * n + 1 + 1) ρ' (subK e c) = .ok v' ∧ VR e v v'
      cases c with
      | «let» d k =>
        rw [okC] at hc
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
        rw [evalCode_let] at h
        obtain ⟨a, ha, hk⟩ := RCPass.Res.bind_eq_ok' h
        obtain ⟨a', h1, h2⟩ := ihL b ρ ρ' _ _ hE hc.1.1 ha
        obtain ⟨v', h3, h4⟩ := ihC b _ _ k v (hE.insert hc.1.2 h2) hc.2 hk
        refine ⟨v', ?_, h4⟩
        rw [subK, evalCode_let, evalLet_mono _ h1 (by simp) (Nat.le_succ _), Res.bind_ok]
        exact upC h3
      | jp d k =>
        rw [okC] at hc
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
        rw [evalCode_jp] at h
        obtain ⟨v', h3, h4⟩ := ihC b _ _ k v (hE.insert hc.1.1.1
          (hE.jp hc.1.2 (by simpa using hc.1.1.2))) hc.2 h
        refine ⟨v', ?_, h4⟩
        rw [subK, evalCode_jp, RCPass.funWith_value]
        exact upC h3
      | jmp j args =>
        rw [okC] at hc
        rw [evalCode_jmp] at h
        obtain ⟨vs, hvs, hb⟩ := RCPass.Res.bind_eq_ok' h
        obtain ⟨vs', h1, h2⟩ := argVals_sub hE hc hvs
        rw [subK, evalCode_jmp, h1, Res.bind_ok]
        cases hj : IEnv.find? ρ j with
        | none => rw [hj] at hb; cases hb
        | some w =>
          obtain ⟨w', hw1, hw2⟩ := hE.rel j w hj
          rw [hj] at hb
          rw [hw1]
          cases hw2 with
          | jp b' ρ1 ρ1' ps c g hc' hps hctx hfr hg1 hg2 =>
            simp only at hb ⊢
            split at hb
            · rename_i hl
              rw [if_pos (by rw [listRel_len h2]; exact hl)]
              have hE' : ER e b' ρ1 ρ1' := ⟨hctx, hfr, fun x v hx => ⟨g x, hg1 x v hx, hg2 x v hx⟩⟩
              obtain ⟨v', h3, h4⟩ := ihC b' _ _ c v (hE'.params hps h2) hc' hb
              exact ⟨v', upC h3, h4⟩
            · cases hb
          | _ => cases hb
      | cases cs =>
        rw [okC] at hc
        rw [evalCode_cases] at h
        have e1 : (cs.alts.attach.map fun (x : {a // a ∈ cs.alts}) =>
            RC.altWith x.1 (subK e x.1.getCode)).toList =
            cs.alts.toList.map fun a => RC.altWith a (subK e a.getCode) := by simp
        rw [subK, evalCode_cases, RCPass.updateAlts_discr, RCPass.updateAlts_alts, e1]
        cases hx : IEnv.find? ρ cs.discr with
        | none => rw [hx] at h; cases h
        | some w =>
          obtain ⟨w', hw1, hw2⟩ := hE.rel _ w hx
          rw [hx] at h
          rw [hw1]
          simp only [Option.bind_some, tagOf_VR hw2] at h ⊢
          cases ht : tagOf w with
          | none => rw [ht] at h; cases h
          | some t =>
            rw [ht] at h
            simp only [altForTag_sub] at h ⊢
            cases ha : altForTag cs.alts.toList t with
            | none => rw [ha] at h; cases h
            | some code =>
              rw [ha] at h
              simp only [Option.map_some] at h ⊢
              obtain ⟨a, ham, hac⟩ := altForTag_mem ha
              have hcode : okC e b code = true := by
                have := List.all_eq_true.1 hc ⟨a, by simpa using ham⟩ (by simpa using ham)
                rw [← hac]; exact this
              obtain ⟨v', h3, h4⟩ := ihC b _ _ code v hE hcode h
              exact ⟨v', upC h3, h4⟩
      | «return» x =>
        rw [evalCode_return] at h
        have e1 : subK e (.return x) = .return x := by rw [subK] <;> simp
        rw [e1, evalCode_return]
        cases hx : IEnv.find? ρ x with
        | none => rw [hx] at h; cases h
        | some w =>
          rw [hx] at h; cases h
          obtain ⟨w', hw1, hw2⟩ := hE.rel _ _ hx
          exact ⟨w', by rw [hw1]; rfl, hw2⟩
      | _ => simp [okC] at hc
    · intro b ρ ρ' l v hE hl h
      show ∃ v', evalLet Q' (2 * n + 1 + 1) ρ' (subL e l) = .ok v' ∧ VR e v v'
      cases l with
      | lit l =>
        rw [Impure.evalLet_lit] at h; cases h
        refine ⟨_, by rw [subL, Impure.evalLet_lit] <;> simp, ?_⟩
        cases l <;> constructor
      | erased =>
        rw [Impure.evalLet_erased] at h; cases h
        exact ⟨_, by rw [subL, Impure.evalLet_erased] <;> simp, .erased⟩
      | ctor i args =>
        rw [Impure.evalLet_ctor] at h
        obtain ⟨vs, hvs, hb⟩ := RCPass.Res.bind_eq_ok' h
        obtain ⟨vs', h1, h2⟩ := argVals_sub hE hl hvs
        rw [subL, Impure.evalLet_ctor, h1, Res.bind_ok, listRel_len h2]
        split at hb
        · cases hb; rw [if_pos ‹_›]; exact ⟨_, rfl, .ctor i vs vs' [] h2⟩
        · cases hb
      | oproj i x =>
        rw [Impure.evalLet_oproj] at h
        have e1 : subL e (.oproj i x) = .oproj i x := rfl
        rw [e1, Impure.evalLet_oproj]
        cases hx : IEnv.find? ρ x with
        | none => rw [hx] at h; cases h
        | some w =>
          obtain ⟨w', hw1, hw2⟩ := hE.rel _ _ hx
          rw [hx] at h
          rw [hw1]
          cases hw2 with
          | ctor ci os os' sc hos =>
            simp only at h ⊢
            cases ho : os[i]? with
            | none => rw [ho] at h; cases h
            | some u =>
              rw [ho] at h; cases h
              obtain ⟨u', hu1, hu2⟩ := listRel_at hos ho
              exact ⟨u', by rw [hu1]; rfl, hu2⟩
          | _ => cases h
      | fap f args =>
        rw [Impure.evalLet_fap] at h
        obtain ⟨vs, hvs, hb⟩ := RCPass.Res.bind_eq_ok' h
        obtain ⟨vs', h1, h2⟩ := argVals_sub hE hl hvs
        obtain ⟨v', h3, h4⟩ := ihD f vs vs' v h2 hb
        refine ⟨v', ?_, h4⟩
        rw [subL, Impure.evalLet_fap, h1, Res.bind_ok]
        exact callDecl_mono _ h3 (by simp) (Nat.le_succ _)
      | pap f args =>
        rw [Impure.evalLet_pap] at h
        obtain ⟨vs, hvs, hb⟩ := RCPass.Res.bind_eq_ok' h
        obtain ⟨vs', h1, h2⟩ := argVals_sub hE hl hvs
        rw [subL, Impure.evalLet_pap, h1, Res.bind_ok, arity_sub hd hp, listRel_len h2]
        cases ha : Q.arity? f with
        | none => rw [ha] at hb; cases hb
        | some ar =>
          rw [ha] at hb
          simp only at hb ⊢
          split at hb
          · cases hb; rw [if_pos ‹_›]; exact ⟨_, rfl, .pap f vs vs' h2⟩
          · cases hb
      | fvar f args =>
        rw [Impure.evalLet_fvar] at h
        obtain ⟨vs, hvs, hb⟩ := RCPass.Res.bind_eq_ok' h
        obtain ⟨vs', h1, h2⟩ := argVals_sub hE hl hvs
        rw [subL, Impure.evalLet_fvar, h1, Res.bind_ok]
        cases hx : IEnv.find? ρ f with
        | none => rw [hx] at hb; cases hb
        | some u =>
          obtain ⟨u', hu1, hu2⟩ := hE.rel _ _ hx
          rw [hx] at hb
          rw [hu1]
          obtain ⟨v', h3, h4⟩ := ihA u u' vs vs' v hu2 h2 hb
          exact ⟨v', applyVal_mono _ h3 (by simp) (Nat.le_succ _), h4⟩
      | _ => simp [okL] at hl
    · intro f vs vs' v hvs h
      show ∃ v', callDecl Q' (2 * n + 1 + 1) f vs' = .ok v' ∧ VR e v v'
      rw [callDecl_succ] at h
      rw [callDecl_succ, hd, hp]
      cases hdf : Q.decl? f with
      | some d =>
        rw [hdf] at h
        have hokd := hok f d hdf
        simp only [Option.map_some] at h ⊢
        unfold subD
        cases hv : d.value with
        | extern _ => simp only [hv] at h; cases h
        | code body =>
          simp only [hv] at h ⊢
          simp only [okD, hv, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true] at hokd
          split at h
          next hl =>
            rw [if_pos (by rw [listRel_len hvs]; exact hl)]
            have hne : e ∉ declParams d := by simpa using hokd.1
            show ∃ v', evalCode Q' (2 * n + 1) (bindParams [] (declParams d) vs') (subB e body) = .ok v' ∧ _
            unfold subB
            by_cases hb : okC e false body = true
            · rw [if_pos hb]
              have hE0 : ER e false ([] : IEnv) [] :=
                ⟨fun h => (by cases h), rfl, fun x v hx => (by cases hx)⟩
              obtain ⟨v', h3, h4⟩ := ihC false _ _ body v (hE0.params hne hvs) hb h
              exact ⟨v', upC h3, h4⟩
            · rw [if_neg hb]
              have hb' := hokd.2.resolve_left hb
              have hE0 : ER e false ([] : IEnv) [] :=
                ⟨fun h => (by cases h), rfl, fun x v hx => (by cases hx)⟩
              have hE1 := hE0.params hne hvs
              have hE2 : ER e true (bindParams [] (declParams d) vs)
                  ((e, .erased) :: bindParams [] (declParams d) vs') := by
                refine ⟨fun _ => by rw [IEnv.find?_cons]; simp, hE1.fresh, fun x v hx => ?_⟩
                obtain ⟨v', h1, h2⟩ := hE1.rel x v hx
                refine ⟨v', ?_, h2⟩
                rw [IEnv.find?_cons]
                cases hex : e == x with
                | true => rw [← beq_iff_eq.1 hex, hE1.fresh] at hx; cases hx
                | false => exact h1
              obtain ⟨v', h3, h4⟩ := ihC true _ _ body v hE2 hb' h
              refine ⟨v', ?_, h4⟩
              rw [evalCode_let]
              cases n with
              | zero => simp [evalCode] at h
              | succ m =>
                show (evalLet Q' (2 * m + 1 + 1) _ .erased >>= _) = _
                rw [Impure.evalLet_erased, Res.bind_ok]
                exact h3
          next => cases h
      | none =>
        rw [hdf] at h
        simp only [Option.map_none] at h ⊢
        cases hpf : Q.prim? f with
        | none => rw [hpf] at h; cases h
        | some p =>
          obtain ⟨ar, g⟩ := p
          rw [hpf] at h
          simp only at h ⊢
          split at h
          · cases hg : g vs with
            | none => rw [hg] at h; cases h
            | some w =>
              rw [hg] at h; cases h
              obtain ⟨h1, m, rfl⟩ := hnum f ar g hpf vs _ hg
              rw [listRel_nums hvs h1, if_pos ‹_›, hg]
              exact ⟨_, rfl, .num m⟩
          · cases h
    · intro u u' vs vs' v hu hvs h
      show ∃ v', applyVal Q' (2 * n + 1 + 1) u' vs' = .ok v' ∧ VR e v v'
      cases hvs with
      | nil => rw [applyVal_nil] at h; cases h; exact ⟨u', applyVal_nil _ _ _, hu⟩
      | cons hw hws =>
        cases hu with
        | pap f us us' hus =>
          rw [applyVal_cons] at h
          rw [applyVal_cons, arity_sub hd hp]
          have hall := listRel_app hus (.cons hw hws)
          cases ha : Q.arity? f with
          | none => rw [ha] at h; cases h
          | some ar =>
            rw [ha] at h
            simp only [listRel_len hall] at h ⊢
            split at h
            · cases h; rw [if_pos ‹_›]; exact ⟨_, rfl, .pap f _ _ hall⟩
            · rw [if_neg ‹_›]
              obtain ⟨r, hr, hk⟩ := RCPass.Res.bind_eq_ok' h
              obtain ⟨r', h1, h2⟩ := ihD f _ _ r (listRel_take hall ar) hr
              obtain ⟨v', h3, h4⟩ := ihA r r' _ _ v h2 (listRel_drop hall ar) hk
              refine ⟨v', ?_, h4⟩
              rw [callDecl_mono _ h1 (by simp) (Nat.le_succ _), Res.bind_ok]
              exact applyVal_mono _ h3 (by simp) (Nat.le_succ _)
        | _ => simp [applyVal] at h

/-! ## Programs -/

theorem primNum_progC (ds : List (Decl .impure)) : PrimNum (progC ds) := by
  intro f ar g h vs w hw
  simp only [progC] at h
  split at h
  · rename_i hf
    have key : ∀ {f' : Nat → Nat → Val}, impurePrims false f = (Mono.monoNatPrims false f).map ofMono →
        natPrims false f = some (nat2 f') → (∀ v ∈ vs, ∃ n, v = .num n) ∧ ∃ m, w = .num m := by
      intro f' h0 h1
      have h' := h
      simp only [h0, Mono.monoNatPrims, h1, Option.map_some, ofMono, nat2, Option.some.injEq,
        Prod.mk.injEq] at h'
      obtain ⟨har, hg⟩ := h'
      have hw' := hw
      rw [← hg] at hw'
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hw'
      obtain ⟨ms, hms, hw'⟩ := hw'
      match ms, hw' with
      | [.nat a, .nat b], _ =>
        obtain rfl := mapM_toMono_nat2 hms
        have hr : primRes f [.num a, .num b] = some w := by
          simp only [primRes, h, ← har, List.length_cons, List.length_nil, Nat.zero_add, ite_true]
          exact hw
        refine ⟨fun v hv => ?_, primRes_num hf hr⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl <;> exact ⟨_, rfl⟩
    have key1 : ∀ {f' : Nat → Val}, impurePrims false f = (Mono.monoNatPrims false f).map ofMono →
        natPrims false f = some (nat1 f') → (∀ v ∈ vs, ∃ n, v = .num n) ∧ ∃ m, w = .num m := by
      intro f' h0 h1
      have h' := h
      simp only [h0, Mono.monoNatPrims, h1, Option.map_some, ofMono, nat1, Option.some.injEq,
        Prod.mk.injEq] at h'
      obtain ⟨har, hg⟩ := h'
      have hw' := hw
      rw [← hg] at hw'
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hw'
      obtain ⟨ms, hms, hw'⟩ := hw'
      match ms, hw' with
      | [.nat a], _ =>
        obtain rfl := mapM_toMono_nat1 hms
        have hr : primRes f [.num a] = some w := by
          simp only [primRes, h, ← har, List.length_cons, List.length_nil, Nat.zero_add, ite_true]
          exact hw
        refine ⟨fun v hv => ?_, primRes_num hf hr⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        exact ⟨_, hv⟩
    clear hw
    simp only [natPrimsC, List.mem_cons, List.not_mem_nil, or_false] at hf
    -- one goal per entry of the list, whatever its length
    repeat' first | (rcases hf with rfl | hf) | subst hf
    all_goals first | exact key rfl rfl | exact key1 rfl rfl
  · cases h

theorem subD_name (e : FVarId) (d : Decl .impure) : (subD e d).name = d.name := by
  unfold subD; split <;> rfl

/-- **The pass changes no numeric result.** -/
theorem callDecl_subD {ds : List (Decl .impure)} (hok : ds.all (okD e) = true) {n : Nat} {f : Name}
    {k : Nat} (h : callDecl (progC ds) n f [] = .ok (.num k)) :
    callDecl (progC (ds.map (subD e))) (2 * n) f [] = .ok (.num k) := by
  have hd : ∀ f, (progC (ds.map (subD e))).decl? f = ((progC ds).decl? f).map (subD e) := by
    intro f
    show (ds.map (subD e)).find? _ = (ds.find? _).map _
    rw [List.find?_map]
    congr 2
    funext d
    simp [subD_name]
  obtain ⟨v', h1, h2⟩ := (sub_aux hd rfl (primNum_progC ds)
    (fun f d hf => List.all_eq_true.1 hok d (IProg.ofDecls_decl hf).1) n).2.2.1 f [] [] _ .nil h
  cases h2
  exact h1

open Veir Veir.Data in
/-- **The run theorem for programs with erased arguments**: `ds` is the program, the check and
    the emitter are on `ds.map (subD e)`. Every successful run of the emitted `root` in the
    counted knot returns the box of the number `root` returns in λpure. -/
theorem rcMainE_num [OvfRt] {sg8 sg : IntegerType.Signedness} {T : MTy → Veir.TypeAttr}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi fuel : Nat)
    {ds : List (Decl .impure)} {Cs Bs : List Name} (hok : ds.all (okD e) = true)
    (h : rcFragB (ds.map (subD e)) Cs Bs = true) (hcomp : compB (ds.map (subD e)) = true)
    {root : Name} (hroot : root ∈ (ds.map (subD e)).map (·.name))
    (har : arC (ds.map (subD e)) root = 0)
    {n₀ k : Nat} (hrun : callDecl (progC ds) n₀ root [] = .ok (.num k))
    (hcost : costF (progC (ds.map (subD e))) root [] < 2 ^ 32) {m : MemoryState} (hinv : HeapInv m)
    (hgl : GlobalsOK m) (n : Nat) :
    OkOrFail (knotRC T fi (fueled fuel (tableC (ds.map (subD e)) Cs Bs)) n
      (sym (mangle (nameStr root))) #[] m) (RunNum k) :=
  rcMain_num hT8 hT hT16 hT64 hTp fi fuel h hcomp hroot har (callDecl_subD hok hrun) hcost hinv hgl n

end PureVeir.Proof.RcMain
