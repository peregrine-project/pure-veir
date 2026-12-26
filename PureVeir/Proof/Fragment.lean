module

public import PureVeir.Proof.Knot
import all Lean.Compiler.LCNF.Basic

/-!
# The fragment as a decidable predicate

`chk R Pg sl Δ rt Γ c : Bool` decides a sufficient condition for `CodeOK R Pg sl Δ rt Γ c`
(`chk_sound`), for typings `Γ` and `Δ` computed from the declaration (`declCtx`, `jpCtx`: the
representations of the binders, which are distinct in a declaration of `toImpure`'s output).
`declB R Pg d` decides `DeclOK R Pg d` (`declB_sound`), and `InFragment R Pg ds` is `declB` for
every declaration of the list `ds`. The checker is sound, not complete: it chooses one
constructor of `CodeOK` per construct (calls by `letFapT`, constructors with fields by `init`
with the maximal chain of stores into the fresh object, self tail calls by `letSelf`).
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

/-! ## Helpers -/

def fvEq (a b : FVarId) : Bool := decide (a.name = b.name)

theorem fvEq_eq {a b : FVarId} (h : fvEq a b = true) : a = b := by
  cases a; cases b; simp only [fvEq, decide_eq_true_eq] at h; subst h; rfl

def argTyB (Γ : Ctx) (a : Arg .impure) (t : RTy) : Bool :=
  match a with
  | .fvar x => decide (Γ x = some t)
  | _ => decide (t = .obj)

theorem argTyB_sound {Γ : Ctx} {a : Arg .impure} {t : RTy} (h : argTyB Γ a t = true) :
    ArgTyΓ Γ a t := by
  cases a with
  | fvar x =>
    simp only [argTyB, decide_eq_true_eq] at h
    exact ⟨fun y hy => (by cases hy; exact h), fun hn => absurd rfl (hn x)⟩
  | erased =>
    simp only [argTyB, decide_eq_true_eq] at h
    exact ⟨fun y hy => (by cases hy), fun _ => h⟩
  | type e hp =>
    simp only [argTyB, decide_eq_true_eq] at h
    exact ⟨fun y hy => (by cases hy), fun _ => h⟩

def argObjB (Γ : Ctx) (a : Arg .impure) : Bool :=
  match a with
  | .fvar x => decide (Γ x = some .obj)
  | _ => true

theorem argObjB_sound {Γ : Ctx} {a : Arg .impure} (h : argObjB Γ a = true) : ArgObjΓ Γ a := by
  intro x hx; subst hx; simpa [argObjB] using h

theorem argsObjB_sound {Γ : Ctx} {args : Array (Arg .impure)}
    (h : args.toList.all (argObjB Γ) = true) : ∀ a ∈ args.toList, ArgObjΓ Γ a := by
  rw [List.all_eq_true] at h
  exact fun a ha => argObjB_sound (h a ha)

def argsTyB (Γ : Ctx) (args : Array (Arg .impure)) (ps : List RTy) : Bool :=
  decide (args.size = ps.length) && (args.toList.zip ps).all fun p => argTyB Γ p.1 p.2

theorem argsTyB_sound {Γ : Ctx} {args : Array (Arg .impure)} {ps : List RTy}
    (h : argsTyB Γ args ps = true) :
    args.size = ps.length ∧ ∀ p ∈ args.toList.zip ps, ArgTyΓ Γ p.1 p.2 := by
  simp only [argsTyB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨h.1, fun p hp => argTyB_sound (h.2 p hp)⟩

def rtyIs (e : Expr) (t : RTy) : Bool :=
  match rtyOf e with
  | .ok t' => decide (t' = t)
  | .error _ => false

theorem rtyIs_sound {e : Expr} {t : RTy} (h : rtyIs e t = true) : rtyOf e = .ok t := by
  unfold rtyIs at h
  split at h
  · rename_i t' ht; simp only [decide_eq_true_eq] at h; rw [ht, h]
  · cases h

/-- The signature of a declaration with code. -/
def sigB (Pg : IProg) (f : Name) : Option (Decl .impure × List RTy × RTy) :=
  match Pg.decl? f with
  | some dd =>
    match dd.value with
    | .code _ =>
      match dd.params.toList.mapM (fun p => rtyOf p.type), rtyOf dd.type with
      | .ok ps, .ok rt => some (dd, ps, rt)
      | _, _ => none
    | .extern _ => none
  | none => none

theorem sigB_sound {Pg : IProg} {f : Name} {dd : Decl .impure} {ps : List RTy} {rt : RTy}
    (h : sigB Pg f = some (dd, ps, rt)) : SigT Pg f dd ps rt := by
  unfold sigB at h
  split at h
  · rename_i d0 hd
    split at h
    · rename_i b hb
      split at h
      · rename_i ps0 rt0 hps hrt
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨hd, ⟨b, hb⟩, hps, hrt⟩
      · cases h
    · cases h
  · cases h

/-- The signature of a callee: a declaration with code, or a builtin with a specification
   . -/
def fsigB (Pg : IProg) (f : Name) : Option (Decl .impure × List RTy × RTy) :=
  match sigB Pg f with
  | some x => some x
  | none =>
    if (Pg.decl? f).isNone && specPrims.contains f then
      (builtinSig f).map fun (ps, rt) => (default, ps, rt)
    else none

theorem fsigB_sound {Pg : IProg} {f : Name} {dd : Decl .impure} {ps : List RTy} {rt : RTy}
    (h : fsigB Pg f = some (dd, ps, rt)) : FSig Pg f dd ps rt := by
  unfold fsigB at h
  split at h
  · rename_i x hx
    cases h; exact .inl (sigB_sound hx)
  · split at h
    · rename_i hc
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, List.contains_iff_mem] at hc
      cases hb : builtinSig f with
      | none => rw [hb] at h; cases h
      | some s =>
        rw [hb] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, rfl⟩ := h
        exact .inr ⟨hc.1, hc.2, hb⟩
    · cases h

/-- An object signature. -/
def objSigB (Pg : IProg) (f : Name) : Option (Decl .impure) :=
  match sigB Pg f with
  | some (dd, ps, rt) => if ps.all (fun t => decide (t = .obj)) && decide (rt = .obj) then some dd else none
  | none => none

theorem mapM_rtyOf_mem : ∀ (l : List (Param .impure)) (ps : List RTy),
    l.mapM (fun p => rtyOf p.type) = .ok ps → ∀ p ∈ l, ∃ t ∈ ps, rtyOf p.type = .ok t
  | [], _, _, p, hp => by cases hp
  | q :: l, ps, h, p, hp => by
    rw [List.mapM_cons] at h
    cases hq : rtyOf q.type with
    | error e => rw [hq] at h; cases h
    | ok t =>
      rw [hq] at h
      cases hl : l.mapM (fun p => rtyOf p.type) with
      | error e => rw [hl] at h; cases h
      | ok ts =>
        rw [hl] at h
        simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
        subst h
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨t, by simp, hq⟩
        · obtain ⟨t', ht', h'⟩ := mapM_rtyOf_mem l ts hl p hp
          exact ⟨t', by simp [ht'], h'⟩

theorem objSigB_sound {Pg : IProg} {f : Name} {dd : Decl .impure} (h : objSigB Pg f = some dd) :
    ObjSig Pg f dd := by
  unfold objSigB at h
  split at h
  · rename_i dd0 ps rt hs
    split at h
    · rename_i hc
      simp only [Option.some.injEq] at h; subst h
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
      obtain ⟨hd, hb, hps, hrt⟩ := sigB_sound hs
      refine ⟨hd, hb, fun p hp => ?_, by rw [hrt, hc.2]⟩
      obtain ⟨t, ht, hpt⟩ := mapM_rtyOf_mem _ _ hps p hp
      rw [hpt, hc.1 t ht]
    · cases h
  · cases h

/-- The binder of a `let` at an object representation. -/
def objBinderB (Γ : Ctx) (d : LetDecl .impure) : Bool :=
  rtyIs d.type .obj && decide (Γ d.fvarId = some .obj)

/-- `∀ j, Γ params[j] = some ps[j]`, as a `zip`. -/
def paramsB (Γ : Ctx) (params : Array (Param .impure)) (ps : List RTy) : Bool :=
  (params.toList.zip ps).all fun p => decide (Γ p.1.fvarId = some p.2)

theorem paramsB_sound {Γ : Ctx} {params : Array (Param .impure)} {ps : List RTy}
    (h : paramsB Γ params ps = true) :
    ∀ j (h1 : j < params.size) (h2 : j < ps.length), Γ params[j].fvarId = some ps[j] := by
  intro j h1 h2
  simp only [paramsB, List.all_eq_true, decide_eq_true_eq] at h
  have hm : (params.toList[j], ps[j]) ∈ params.toList.zip ps := by
    have hj : j < (params.toList.zip ps).length := by simp; omega
    have := List.getElem_mem hj
    simpa [List.getElem_zip] using this
  have := h _ hm
  simpa using this

/-- The tags of the constructor alternatives fit in `w` bits. -/
def tagsB (alts : Array (Alt .impure)) (w : Nat) : Bool :=
  alts.toList.all fun a => match ctorTag? a with
    | some k => decide (k < 2 ^ w)
    | none => true

/-- The tags of the constructor alternatives are below `n` (`250`, `cases`, `250`). -/
def tagsBelow (alts : Array (Alt .impure)) (n : Nat) : Bool :=
  alts.toList.all fun a => match ctorTag? a with
    | some k => decide (k < n)
    | none => true

theorem tagsBelow_sound {alts : Array (Alt .impure)} {n : Nat} (h : tagsBelow alts n = true) :
    ∀ (j k : Nat), (alts[j]?.bind ctorTag?) = some k → k < n := by
  intro j k hk
  simp only [tagsBelow, List.all_eq_true] at h
  cases ha : alts[j]? with
  | none => rw [ha] at hk; cases hk
  | some a =>
    rw [ha] at hk
    simp only [Option.bind_some] at hk
    have hm : a ∈ alts.toList := by
      rw [Array.mem_toList_iff]; exact Array.mem_of_getElem? ha
    have := h a hm
    rw [hk] at this
    simpa using this

theorem tagsB_sound {alts : Array (Alt .impure)} {w : Nat} (h : tagsB alts w = true) :
    ∀ (j k : Nat), (alts[j]?.bind ctorTag?) = some k → k < 2 ^ w := by
  intro j k hk
  simp only [tagsB, List.all_eq_true] at h
  cases ha : alts[j]? with
  | none => rw [ha] at hk; cases hk
  | some a =>
    rw [ha] at hk
    simp only [Option.bind_some] at hk
    have hm : a ∈ alts.toList := by
      rw [Array.mem_toList_iff]; exact Array.mem_of_getElem? ha
    have := h a hm
    rw [hk] at this
    simpa using this

/-! ## Initialisation chains -/

/-- The maximal chain of stores into the fresh object `x` (constructor `i`), with its layout
    conditions; the code after it. -/
def chainB (R : RtCtx) (Γ : Ctx) (x : FVarId) (i : CtorInfo) :
    List Nat → Code .impure → Option (Code .impure)
  | keys, .sset y n off z ty rest h =>
    if fvEq y x then
      match rtyOf ty with
      | .ok (.u w) =>
        if decide (w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64) && decide (Γ z = some (.u w)) &&
            decide (n = ctorWords i) && decide (scalarWidth R i (n + off) = w / 8) &&
            decide (off + w / 8 ≤ i.ssize) &&
            decide (∀ k' ∈ keys, k' ≠ n + off →
              scalarOff i k' + scalarWidth R i k' ≤ scalarOff i (n + off) ∨
              scalarOff i (n + off) + w / 8 ≤ scalarOff i k') then
          chainB R Γ x i ((n + off) :: keys) rest
        else none
      | _ => none
    else some (.sset y n off z ty rest h)
  | keys, .uset y j z rest h =>
    if fvEq y x then
      if decide (Γ z = some (.u 64)) && decide (i.size ≤ j) && decide (j < ctorWords i) &&
          decide (∀ k' ∈ keys, k' ≠ j → scalarOff i k' + scalarWidth R i k' ≤ scalarOff i j ∨
            scalarOff i j + 8 ≤ scalarOff i k') then
        chainB R Γ x i (j :: keys) rest
      else none
    else some (.uset y j z rest h)
  | _, c => some c

theorem chainB_sound {R : RtCtx} {Γ : Ctx} {x : FVarId} {i : CtorInfo} :
    ∀ (N : Nat) (c : Code .impure), sizeOf c < N → ∀ (keys : List Nat) (k : Code .impure),
      chainB R Γ x i keys c = some k → InitChain R Γ x i keys c k ∧ sizeOf k ≤ sizeOf c := by
  intro N
  induction N with
  | zero => intro c hc; omega
  | succ N ih =>
  intro c hcN
  cases c with
  | sset y n off z ty rest h =>
    intro keys k hc
    simp only [chainB] at hc
    split at hc
    · rename_i hy
      have hy := fvEq_eq hy; subst hy
      split at hc
      · rename_i w hw
        split at hc
        · rename_i hcond
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          obtain ⟨⟨⟨⟨⟨hw4, hz⟩, hn⟩, hsw⟩, hoff⟩, hdis⟩ := hcond
          have hlt : sizeOf rest < N := by simp only [Code.sset.sizeOf_spec] at hcN; omega
          obtain ⟨hch, hsz⟩ := ih rest hlt ((n + off) :: keys) k hc
          have hkk : 8 * (w / 8) = w := by omega
          refine ⟨.sset keys n off z ty (w / 8) rest k h (by rw [hkk]; exact hw)
            (by omega) (by rw [hkk]; exact hz) hn hsw hoff hdis hch, ?_⟩
          simp only [Code.sset.sizeOf_spec]; omega
        · cases hc
      · cases hc
    · cases hc
      exact ⟨.nil _ _, Nat.le_refl _⟩
  | uset y j z rest h =>
    intro keys k hc
    simp only [chainB] at hc
    split at hc
    · rename_i hy
      have hy := fvEq_eq hy; subst hy
      split at hc
      · rename_i hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        obtain ⟨⟨⟨hz, hj1⟩, hj2⟩, hdis⟩ := hcond
        have hlt : sizeOf rest < N := by simp only [Code.uset.sizeOf_spec] at hcN; omega
        obtain ⟨hch, hsz⟩ := ih rest hlt (j :: keys) k hc
        refine ⟨.uset keys j z rest k h hz hj1 hj2 hdis hch, ?_⟩
        simp only [Code.uset.sizeOf_spec]; omega
      · cases hc
    · cases hc
      exact ⟨.nil _ _, Nat.le_refl _⟩
  | _ =>
    intro keys k hc
    simp only [chainB] at hc
    cases hc
    exact ⟨.nil _ _, Nat.le_refl _⟩

/-! ## The checker of `CodeOK` -/

/-- A call `let x := fap f args` (not a self tail call) at the callee's signature. -/
def fapB (Pg : IProg) (Γ : Ctx) (d : LetDecl .impure) (f : Name) (args : Array (Arg .impure)) :
    Bool :=
  match fsigB Pg f with
  | some (_, ps, rt') => argsTyB Γ args ps && rtyIs d.type rt' && decide (Γ d.fvarId = some rt')
  | none => false

/-- The conditions of `CodeOK.init` on the constructor. -/
def initB (Γ : Ctx) (d : LetDecl .impure) (i : CtorInfo) (args : Array (Arg .impure)) : Bool :=
  decide (i.cidx < 256) && decide (i.size < 256) && decide (ctorBytes i.size i.usize i.ssize < 2 ^ 64) &&
    objBinderB Γ d && args.toList.all (argObjB Γ)

theorem sizeOf_alt_lt (cs : Cases .impure) (j : Fin cs.alts.size) :
    sizeOf cs.alts[j].getCode < 1 + sizeOf cs := by
  have h1 := Array.sizeOf_getElem cs.alts j.1 j.2
  have h2 := Alt.sizeOf_getCode_lt cs.alts[j.1]
  have h3 := Cases.sizeOf_alts_lt cs
  simp only [Fin.getElem_fin] at *
  omega

def chkB (rcOn : Bool) (R : RtCtx) (Pg : IProg) (sl : Option (Name × List RTy)) (Δ : FVarId → Option (List RTy))
    (rt : RTy) (Γ : Ctx) : Code .impure → Bool
  | .return x => decide (Γ x = some rt)
  | .let d k =>
    match d.value with
    | .fap f args _ =>
      match sl with
      | some (s, ps) =>
        if f = s then
          (match k with
           | .return x => fvEq x d.fvarId
           | _ => false) && argsTyB Γ args ps
        else fapB Pg Γ d f args && chkB rcOn R Pg sl Δ rt Γ k
      | none => fapB Pg Γ d f args && chkB rcOn R Pg sl Δ rt Γ k
    | .ctor i args _ =>
      if (i.size == 0 && i.usize == 0 && i.ssize == 0) then
        decide (i.cidx < 2 ^ 63) && objBinderB Γ d && args.toList.all (argObjB Γ) &&
          chkB rcOn R Pg sl Δ rt Γ k
      else
        initB Γ d i args &&
          match h : chainB R Γ d.fvarId i [] k with
          | some k' => chkB rcOn R Pg sl Δ rt Γ k'
          | none => false
    | .lit l =>
      match litUInt l with
      | some (_, w) => rtyIs d.type (.u w) && decide (Γ d.fvarId = some (.u w)) && chkB rcOn R Pg sl Δ rt Γ k
      | none =>
        match l with
        | .nat n => decide (n < 2 ^ 63) && objBinderB Γ d && chkB rcOn R Pg sl Δ rt Γ k
        | _ => false
    | .erased => objBinderB Γ d && chkB rcOn R Pg sl Δ rt Γ k
    | .oproj _ _ _ => objBinderB Γ d && chkB rcOn R Pg sl Δ rt Γ k
    | .uproj _ _ _ => rtyIs d.type (.u 64) && decide (Γ d.fvarId = some (.u 64)) && chkB rcOn R Pg sl Δ rt Γ k
    | .sproj _ _ _ _ =>
      match rtyOf d.type with
      | .ok (.u w) => decide (w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64) && decide (Γ d.fvarId = some (.u w)) &&
          chkB rcOn R Pg sl Δ rt Γ k
      | _ => false
    | .fvar f args => objBinderB Γ d && decide (Γ f = some .obj) && args.toList.all (argObjB Γ) &&
        chkB rcOn R Pg sl Δ rt Γ k
    | .pap f args _ =>
      match objSigB Pg f with
      | some dd => decide (args.size < dd.params.size) && objBinderB Γ d &&
          args.toList.all (argObjB Γ) && chkB rcOn R Pg sl Δ rt Γ k
      | none => false
    | _ => false
  | .cases cs =>
    match Γ cs.discr with
    | some .obj => decide (cs.typeName ∉ scalarTypeNames) && tagsBelow cs.alts 250 &&
        (List.finRange cs.alts.size).all fun j => chkB rcOn R Pg sl Δ rt Γ cs.alts[j].getCode
    | some (.u w) => decide (cs.typeName ∈ scalarTypeNames) && tagsB cs.alts w &&
        (List.finRange cs.alts.size).all fun j => chkB rcOn R Pg sl Δ rt Γ cs.alts[j].getCode
    | none => false
  | .jp d k =>
    match d.params.toList.mapM (fun p => rtyOf p.type) with
    | .ok ps => decide (Δ d.fvarId = some ps) && paramsB Γ d.params ps &&
        chkB rcOn R Pg sl Δ rt Γ d.value && chkB rcOn R Pg sl Δ rt Γ k
    | .error _ => false
  | .jmp j args =>
    match Δ j with
    | some ps => (args.toList.zip ps).all fun p => argTyB Γ p.1 p.2
    | none => true
  | .unreach _ => true
  -- `inc`/`dec` on an object variable, when `rcOn`
  | .inc x _ c p k _ => rcOn && decide (Γ x = some .obj) && !(!c && p) && chkB rcOn R Pg sl Δ rt Γ k
  | .dec x _ _ _ _ k _ => rcOn && decide (Γ x = some .obj) && chkB rcOn R Pg sl Δ rt Γ k
  | _ => false
termination_by c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := (chainB_sound _ k (Nat.lt_succ_self _) [] _ h).2; omega)
    | (cases d; simp [FunDecl.value]; omega)
    | (apply sizeOf_alt_lt)

/-- The checker of the whole-program development … the n-ary application development (no `inc`/`dec`). -/
abbrev chk (R : RtCtx) (Pg : IProg) (sl : Option (Name × List RTy)) (Δ : FVarId → Option (List RTy))
    (rt : RTy) (Γ : Ctx) : Code .impure → Bool :=
  chkB false R Pg sl Δ rt Γ

theorem objBinderB_sound {Γ : Ctx} {d : LetDecl .impure} (h : objBinderB Γ d = true) :
    rtyOf d.type = .ok .obj ∧ Γ d.fvarId = some .obj := by
  simp only [objBinderB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨rtyIs_sound h.1, h.2⟩

theorem sizeOf_jp_value (d : FunDecl .impure) (k : Code .impure) :
    sizeOf d.value < sizeOf (Code.jp d k) := by
  cases d; simp [FunDecl.value]; omega

theorem chkB_sound {rcOn : Bool} {R : RtCtx} {Pg : IProg} {sl : Option (Name × List RTy)}
    {Δ : FVarId → Option (List RTy)} {rt : RTy} {Γ : Ctx} :
    ∀ (N : Nat) (c : Code .impure), sizeOf c < N → chkB rcOn R Pg sl Δ rt Γ c = true →
      CodeOKB rcOn R Pg sl Δ rt Γ c := by
  intro N
  induction N with
  | zero => intro c hc; omega
  | succ N ih =>
  intro c hcN h
  cases c with
  | «return» x =>
    simp only [chkB, decide_eq_true_eq] at h
    exact .ret x h
  | «let» d k =>
    have hk : sizeOf k < N := by simp only [Code.let.sizeOf_spec] at hcN; omega
    unfold chkB at h
    split at h
    · -- fap
      rename_i f args hf hv
      cases sl with
      | some sp =>
        obtain ⟨s, ps⟩ := sp
        simp only at h
        split at h
        · rename_i hfs
          subst hfs
          simp only [Bool.and_eq_true] at h
          obtain ⟨hk', hargs⟩ := h
          split at hk'
          · rename_i x
            have hx := fvEq_eq hk'; subst hx
            obtain ⟨hs, hz⟩ := argsTyB_sound hargs
            exact .letSelf d f ps args rfl hv hs hz
          · cases hk'
        · rename_i hfs
          simp only [Bool.and_eq_true] at h
          obtain ⟨hfap, hk'⟩ := h
          unfold fapB at hfap
          split at hfap
          · rename_i dd ps' rt' hsig
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hfap
            obtain ⟨⟨ha, hr⟩, hg⟩ := hfap
            obtain ⟨hs, hz⟩ := argsTyB_sound ha
            exact .letFapT d k f args dd ps' rt' hv (fsigB_sound hsig) hs hz (rtyIs_sound hr) hg
              (fun s' pps h' => by cases h'; exact hfs) (ih k hk hk')
          · cases hfap
      | none =>
        simp only [Bool.and_eq_true] at h
        obtain ⟨hfap, hk'⟩ := h
        unfold fapB at hfap
        split at hfap
        · rename_i dd ps' rt' hsig
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hfap
          obtain ⟨⟨ha, hr⟩, hg⟩ := hfap
          obtain ⟨hs, hz⟩ := argsTyB_sound ha
          exact .letFapT d k f args dd ps' rt' hv (fsigB_sound hsig) hs hz (rtyIs_sound hr) hg
            (fun s' pps h' => by cases h') (ih k hk hk')
        · cases hfap
    · -- ctor
      rename_i i args hi hv
      split at h
      · rename_i h0
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨⟨hc, hb⟩, ha⟩, hk'⟩ := h
        obtain ⟨hty, hg⟩ := objBinderB_sound hb
        refine .let d k ?_ ?_ hty hg (ih k hk hk')
        · rw [hv]; exact .base _ (.ctor0 i args h0 hc)
        · rw [hv]; exact argsObjB_sound ha
      · rename_i h0
        simp only [Bool.and_eq_true] at h
        obtain ⟨hini, hrest⟩ := h
        simp only [initB, Bool.and_eq_true, decide_eq_true_eq] at hini
        obtain ⟨⟨⟨⟨hc, hs⟩, hbytes⟩, hb⟩, ha⟩ := hini
        obtain ⟨hty, hg⟩ := objBinderB_sound hb
        split at hrest
        · rename_i k' hch
          obtain ⟨hchain, hsz⟩ := chainB_sound _ k (Nat.lt_succ_self _) [] k' hch
          exact .init d k k' i args hv hc hs hbytes (by simpa using h0) hty hg (argsObjB_sound ha)
            hchain (ih k' (by omega) hrest)
        · cases hrest
    · -- lit
      rename_i l hv
      split at h
      · rename_i kk w hl
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨hr, hg⟩, hk'⟩ := h
        exact .letLit d k l kk w hv hl (rtyIs_sound hr) hg (ih k hk hk')
      · rename_i hl
        split at h
        · rename_i n
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨⟨hn, hb⟩, hk'⟩ := h
          obtain ⟨hty, hg⟩ := objBinderB_sound hb
          refine .let d k ?_ ?_ hty hg (ih k hk hk')
          · rw [hv]; exact .base _ (.lit n hn)
          · rw [hv]; trivial
        · cases h
    · -- erased
      rename_i hv
      simp only [Bool.and_eq_true] at h
      obtain ⟨hb, hk'⟩ := h
      obtain ⟨hty, hg⟩ := objBinderB_sound hb
      refine .let d k ?_ ?_ hty hg (ih k hk hk')
      · rw [hv]; exact .base _ .erased
      · rw [hv]; trivial
    · -- oproj
      rename_i i x hi hv
      simp only [Bool.and_eq_true] at h
      obtain ⟨hb, hk'⟩ := h
      obtain ⟨hty, hg⟩ := objBinderB_sound hb
      refine .let d k ?_ ?_ hty hg (ih k hk hk')
      · rw [hv]; exact .base _ (.oproj i x)
      · rw [hv]; trivial
    · -- uproj
      rename_i i x hi hv
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hr, hg⟩, hk'⟩ := h
      exact .letUproj d k i x hv (rtyIs_sound hr) hg (ih k hk hk')
    · -- sproj
      rename_i n off x hi hv
      split at h
      · rename_i w hw
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨hw4, hg⟩, hk'⟩ := h
        exact .letSproj d k n off x w hv hw hw4 hg (ih k hk hk')
      · cases h
    · -- fvar
      rename_i f args hv
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨hb, hf⟩, ha⟩, hk'⟩ := h
      obtain ⟨hty, hg⟩ := objBinderB_sound hb
      refine .let d k ?_ ?_ hty hg (ih k hk hk')
      · rw [hv]; exact .fvar f args
      · rw [hv]; exact ⟨hf, argsObjB_sound ha⟩
    · -- pap
      rename_i f args hi hv
      split at h
      · rename_i dd hdd
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨⟨hlt, hb⟩, ha⟩, hk'⟩ := h
        obtain ⟨hty, hg⟩ := objBinderB_sound hb
        refine .let d k ?_ ?_ hty hg (ih k hk hk')
        · rw [hv]; exact .pap f args dd (objSigB_sound hdd) hlt
        · rw [hv]; exact argsObjB_sound ha
      · cases h
    · cases h
  | cases cs =>
    have hcs : ∀ (j : Nat) (hj : j < cs.alts.size), sizeOf cs.alts[j].getCode < N := by
      intro j hj
      have := sizeOf_alt_lt cs ⟨j, hj⟩
      simp only [Code.cases.sizeOf_spec] at hcN
      simp only [Fin.getElem_fin] at this
      omega
    simp only [chkB] at h
    split at h
    · rename_i hd
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
      obtain ⟨⟨hn, ht⟩, ha⟩ := h
      exact .cases cs hd hn (tagsBelow_sound ht) fun j hj =>
        ih _ (hcs j hj) (by simpa using ha ⟨j, hj⟩ (List.mem_finRange _))
    · rename_i w hd
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
      obtain ⟨⟨hn, ht⟩, ha⟩ := h
      exact .casesU cs w hd hn (tagsB_sound ht) fun j hj =>
        ih _ (hcs j hj) (by simpa using ha ⟨j, hj⟩ (List.mem_finRange _))
    · cases h
  | jp d k =>
    have hk : sizeOf k < N := by simp only [Code.jp.sizeOf_spec] at hcN; omega
    have hv : sizeOf d.value < N := by have := sizeOf_jp_value d k; omega
    simp only [chkB] at h
    split at h
    · rename_i ps hps
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨hΔ, hp⟩, hb⟩, hk'⟩ := h
      exact .jp d k ps hps hΔ (paramsB_sound hp) (ih _ hv hb) (ih k hk hk')
    · cases h
  | jmp j args =>
    simp only [chkB] at h
    refine .jmp j args fun ps hps p hp => ?_
    rw [hps] at h
    simp only [List.all_eq_true] at h
    exact argTyB_sound (h p hp)
  | unreach e => exact .unreach e
  | inc x n c p k hh =>
    have hk : sizeOf k < N := by simp only [Code.inc.sizeOf_spec] at hcN; omega
    simp only [chkB, Bool.and_eq_true, decide_eq_true_eq] at h
    exact .inc x n c p k hh h.1.1.1 h.1.1.2 (by have h2 := h.1.2; cases c <;> cases p <;> simp_all)
      (ih k hk h.2)
  | dec x n c p o k hh =>
    have hk : sizeOf k < N := by simp only [Code.dec.sizeOf_spec] at hcN; omega
    simp only [chkB, Bool.and_eq_true, decide_eq_true_eq] at h
    exact .dec x n c p o k hh h.1.1 h.1.2 (ih k hk h.2)
  | _ => simp [chkB] at h

theorem chk_sound {R : RtCtx} {Pg : IProg} {sl : Option (Name × List RTy)}
    {Δ : FVarId → Option (List RTy)} {rt : RTy} {Γ : Ctx} (N : Nat) (c : Code .impure)
    (hN : sizeOf c < N) (h : chk R Pg sl Δ rt Γ c = true) : CodeOK R Pg sl Δ rt Γ c :=
  chkB_sound N c hN h

/-! ## The typings of a declaration, and `InFragment` -/

/-- The representations of the binders of `c` (`let`s and join-point parameters). -/
def ctxList : Code .impure → List (FVarId × RTy)
  | .let d k =>
    (match rtyOf d.type with
     | .ok t => [(d.fvarId, t)]
     | .error _ => []) ++ ctxList k
  | .jp d k =>
    (d.params.toList.filterMap fun p => match rtyOf p.type with
      | .ok t => some (p.fvarId, t)
      | .error _ => none) ++ ctxList d.value ++ ctxList k
  | .cases cs => (List.finRange cs.alts.size).flatMap fun j => ctxList cs.alts[j].getCode
  | .sset _ _ _ _ _ k _ => ctxList k
  | .uset _ _ _ k _ => ctxList k
  | .inc _ _ _ _ k _ => ctxList k
  | .dec _ _ _ _ _ k _ => ctxList k
  | _ => []
termination_by c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (cases d; simp [FunDecl.value]; omega)
    | (apply sizeOf_alt_lt)

/-- The parameter representations of the join points of `c`. -/
def jpList : Code .impure → List (FVarId × List RTy)
  | .let _ k => jpList k
  | .jp d k =>
    (match d.params.toList.mapM (fun p => rtyOf p.type) with
     | .ok ps => [(d.fvarId, ps)]
     | .error _ => []) ++ jpList d.value ++ jpList k
  | .cases cs => (List.finRange cs.alts.size).flatMap fun j => jpList cs.alts[j].getCode
  | .sset _ _ _ _ _ k _ => jpList k
  | .uset _ _ _ k _ => jpList k
  | .inc _ _ _ _ k _ => jpList k
  | .dec _ _ _ _ _ k _ => jpList k
  | _ => []
termination_by c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (cases d; simp [FunDecl.value]; omega)
    | (apply sizeOf_alt_lt)

/-- The typing of the variables of a declaration with parameter representations `tys`. -/
def declCtx (d : Decl .impure) (tys : List RTy) (body : Code .impure) : Ctx :=
  fun x => (((d.params.toList.map (·.fvarId)).zip tys) ++ ctxList body).lookup x

/-- The typing of the join points of a body. -/
def jpCtx (body : Code .impure) : FVarId → Option (List RTy) :=
  fun x => (jpList body).lookup x

/-- The declaration `d` is in the covered fragment (decides a sufficient condition for
    `DeclOK`, `declB_sound`). -/
def declB (R : RtCtx) (Pg : IProg) (d : Decl .impure) : Bool :=
  match d.value with
  | .code body =>
    match d.params.toList.mapM (fun p => rtyOf p.type), rtyOf d.type with
    | .ok tys, .ok rt =>
      paramsB (declCtx d tys body) d.params tys &&
        (if hasSelfTail d.name body then
          chk R Pg (some (d.name, tys)) (jpCtx body) rt (declCtx d tys body) body
        else chk R Pg none (jpCtx body) rt (declCtx d tys body) body)
    | _, _ => false
  | .extern _ => false

theorem declB_sound {R : RtCtx} {Pg : IProg} {d : Decl .impure} (h : declB R Pg d = true) :
    DeclOK R Pg d := by
  unfold declB at h
  split at h
  · rename_i body hb
    split at h
    · rename_i tys rt htys hrt
      simp only [Bool.and_eq_true] at h
      obtain ⟨hp, hc⟩ := h
      refine ⟨body, tys, rt, hb, htys, hrt, declCtx d tys body, jpCtx body, paramsB_sound hp, ?_⟩
      cases hs : hasSelfTail d.name body
      · rw [hs] at hc
        exact .inr ⟨rfl, chk_sound _ _ (Nat.lt_succ_self _) hc⟩
      · rw [hs] at hc
        exact .inl ⟨rfl, chk_sound _ _ (Nat.lt_succ_self _) hc⟩
    · cases h
  · cases h

/-- `declB` with `inc`/`dec` admitted when `rcOn` (`chkB`). -/
def declBB (rcOn : Bool) (R : RtCtx) (Pg : IProg) (d : Decl .impure) : Bool :=
  match d.value with
  | .code body =>
    match d.params.toList.mapM (fun p => rtyOf p.type), rtyOf d.type with
    | .ok tys, .ok rt =>
      paramsB (declCtx d tys body) d.params tys &&
        (if hasSelfTail d.name body then
          chkB rcOn R Pg (some (d.name, tys)) (jpCtx body) rt (declCtx d tys body) body
        else chkB rcOn R Pg none (jpCtx body) rt (declCtx d tys body) body)
    | _, _ => false
  | .extern _ => false

/-- What `declBB` decides: the premises of `compileDecl_cfg_correctT` and
    `compileDecl_loop_correctT` at `rcOn` (`DeclOK` with `CodeOKB rcOn`). -/
theorem declBB_sound {rcOn : Bool} {R : RtCtx} {Pg : IProg} {d : Decl .impure}
    (h : declBB rcOn R Pg d = true) :
    ∃ body tys rt, d.value = .code body ∧ d.params.toList.mapM (fun p => rtyOf p.type) = .ok tys ∧
      rtyOf d.type = .ok rt ∧ ∃ (Γ : Ctx) (Δ : FVarId → Option (List RTy)),
        (∀ j (h1 : j < d.params.size) (h2 : j < tys.length), Γ d.params[j].fvarId = some tys[j]) ∧
        ((hasSelfTail d.name body = true ∧ CodeOKB rcOn R Pg (some (d.name, tys)) Δ rt Γ body) ∨
         (hasSelfTail d.name body = false ∧ CodeOKB rcOn R Pg none Δ rt Γ body)) := by
  unfold declBB at h
  split at h
  · rename_i body hb
    split at h
    · rename_i tys rt htys hrt
      simp only [Bool.and_eq_true] at h
      obtain ⟨hp, hc⟩ := h
      refine ⟨body, tys, rt, hb, htys, hrt, declCtx d tys body, jpCtx body, paramsB_sound hp, ?_⟩
      cases hs : hasSelfTail d.name body
      · rw [hs] at hc
        exact .inr ⟨rfl, chkB_sound _ _ (Nat.lt_succ_self _) hc⟩
      · rw [hs] at hc
        exact .inl ⟨rfl, chkB_sound _ _ (Nat.lt_succ_self _) hc⟩
    · cases h
  · cases h

/-- **`InFragment`**: every declaration of the list `ds` is in the covered fragment. A decidable
    predicate (a `Bool`) on λpure programs given by their declarations. -/
def InFragment (R : RtCtx) (Pg : IProg) (ds : List (Decl .impure)) : Bool :=
  ds.all (declB R Pg)

theorem InFragment.sound {R : RtCtx} {Pg : IProg} {ds : List (Decl .impure)}
    (h : InFragment R Pg ds = true) : ∀ d ∈ ds, DeclOK R Pg d := by
  intro d hd
  simp only [InFragment, List.all_eq_true] at h
  exact declB_sound (h d hd)

end PureVeir.Proof
