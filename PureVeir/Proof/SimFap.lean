module

public import PureVeir.Proof.SimCtorFields
import all Veir.Interpreter.Memory

/-!
# Simulation of `let x := fap f ys`

For a callee `f` with a declaration of object parameters and result (`ObjSig`), the emitter
evaluates the arguments (`argAs` at `obj`), emits `llvm.call @f(ys)`, and binds the result. The
callee is specified by `CallSpec R P call f n`: on arguments related to λpure values for which
`callDecl P n f vs` returns `w`, the call oracle at the symbol of `f` fails or returns one value
related to `w` in an extended memory. This is the induction hypothesis of the knot of the whole-program development (by
induction on the fuel of `callDecl`, `compileDecl_correct` with `FuncLink` gives `CallSpec` at
fuel `n + 1` from `CallSpec` at the fuels below), and `sim_fap` takes it for the fuels below the
fuel of the `let`.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {ctx : FnCtx} {T : MTy → TypeAttr} {call : CallOracle}

/-- Lists of related values. -/
def RvList (R : RtCtx) (m : MemoryState) (vs : List IVal) (rvs : List RuntimeValue) : Prop :=
  vs.length = rvs.length ∧ ∀ j (h1 : j < vs.length) (h2 : j < rvs.length), Rv R m .obj vs[j] rvs[j]

theorem run_bind_ok {α β : Type} {g : GenM α} {k : α → GenM β} {fs fs' : FnState}
    {ms ms' : ModState} {a : α} (h : g ctx fs ms = .ok ((a, fs'), ms')) :
    (g >>= k) ctx fs ms = k a ctx fs' ms' := by
  change (do let ((a, fs'), ms') ← g ctx fs ms; k a ctx fs' ms') = _
  rw [h]; rfl

/-- The specification of the compiled function of `f` at fuel `n` (induction hypothesis of the
    knot). -/
def CallSpec (R : RtCtx) (Pg : IProg) (call : CallOracle) (f : Name) (n : Nat) : Prop :=
  ∀ (m : MemoryState) (vs : List IVal) (args : List RuntimeValue) (w : IVal),
    HeapInv m → RvList R m vs args → callDecl Pg n f vs = .ok w →
    OkOrFail (call (sym (mangle (nameStr f))) args.toArray m)
      fun r => Extends m r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv R r.1 .obj w rv

/-- `f` has a declaration with code, object parameters and an object result. -/
def ObjSig (Pg : IProg) (f : Name) (d : Decl .impure) : Prop :=
  Pg.decl? f = some d ∧ (∃ b, d.value = .code b) ∧
    (∀ p ∈ d.params.toList, rtyOf p.type = .ok .obj) ∧ rtyOf d.type = .ok .obj

theorem mapM_liftExcept (fs : FnState) (ms : ModState) :
    ∀ (l : List (Param .impure)), (∀ p ∈ l, rtyOf p.type = .ok .obj) →
      (l.mapM fun p => sigOf.liftExcept (rtyOf p.type)) ctx fs ms =
        .ok ((l.map fun _ => RTy.obj, fs), ms)
  | [], _ => rfl
  | p :: l, h => by
    rw [List.mapM_cons]
    have hp := h p (by simp)
    have ih := mapM_liftExcept fs ms l (fun q hq => h q (by simp [hq]))
    have h1 : sigOf.liftExcept (rtyOf p.type) ctx fs ms = .ok ((RTy.obj, fs), ms) := by
      simp only [sigOf.liftExcept, hp]; rfl
    rw [run_bind_ok h1, run_bind_ok ih]; rfl

theorem sigOf_run {Pg : IProg} {f : Name} {d : Decl .impure} (hctx : ctx.prog = Pg)
    (hs : ObjSig Pg f d) (fs : FnState) (ms : ModState) :
    sigOf f ctx fs ms = .ok (((d.params.toList.map fun _ => RTy.obj, RTy.obj), fs), ms) := by
  obtain ⟨hd, ⟨b, hb⟩, hps, hr⟩ := hs
  unfold sigOf
  rw [run_bind_ok (g := (MonadReader.read : GenM FnCtx)) (a := ctx) rfl]
  simp only [hctx, hd, hb]
  rw [run_bind_ok (mapM_liftExcept fs ms _ hps)]
  have h1 : sigOf.liftExcept (rtyOf d.type) ctx fs ms = .ok ((RTy.obj, fs), ms) := by
    simp only [sigOf.liftExcept, hr]; rfl
  rw [run_bind_ok h1]; rfl

/-- A generator whose run is determined by the context. -/
theorem Triple.bind_det {α β : Type} {g : GenM α} {k : α → GenM β} {a : α}
    {P : Nat → Regs → MemoryState → Prop} {Q : β → Nat → Regs → MemoryState → Prop}
    (hg : ∀ fs ms, g ctx fs ms = .ok ((a, fs), ms)) (h : Triple ctx T call (k a) P Q) :
    Triple ctx T call (g >>= k) P Q := by
  intro fs ms b fs' ms' hr
  rw [run_bind_ok (hg fs ms)] at hr
  exact h fs ms b fs' ms' hr


/-- The postcondition of the argument list: names `names`, registers extended, each name
    holding a value related to the argument value. -/
def ArgsPost (R : RtCtx) (m₀ : MemoryState) (vs : List IVal) (n₁ : Nat) (regs₁ : Regs)
    (len : Nat) : List MArg → Nat → Regs → MemoryState → Prop :=
  fun names n regs m => m = m₀ ∧ n₁ ≤ n ∧ AgreeBelow n₁ regs₁ regs ∧ names.length = len ∧
    ∀ j (h1 : j < names.length) (h2 : j < vs.length), names[j].2 = .ptr ∧
      OldName n names[j].1 ∧ ∃ rv, regs names[j].1 = some rv ∧ Rv R m₀ .obj vs[j] rv

theorem argsList_spec {R : RtCtx} {env : Compiler.Env} {ρ : IEnv} {n₀ : Nat} {regs₀ : Regs}
    {m₀ : MemoryState} (hvs : VarState R m₀ env ρ regs₀)
    (hnb : NamesBelow env n₀) (hfc : RhoFC ρ) :
    ∀ (l : List (Arg .impure × RTy)) (vs : List IVal) (n₁ : Nat) (regs₁ : Regs),
      (∀ p ∈ l, p.2 = .obj) → (l.map (·.1)).mapM (argVal ρ) = .ok vs →
      (∀ p ∈ l, ObjArg env p.1) →
      Triple ctx T call (l.mapM fun x => do return (← argAs env x.1 x.2, x.2.mty))
        (fun n regs m => n = n₁ ∧ regs = regs₁ ∧ m = m₀ ∧ n₀ ≤ n₁ ∧ AgreeBelow n₀ regs₀ regs₁)
        (ArgsPost R m₀ vs n₁ regs₁ l.length)
  | [], vs, n₁, regs₁, _, hv, _ => by
    simp only [List.map_nil, List.mapM_nil] at hv
    cases hv
    simp only [List.mapM_nil]
    refine Triple.conseq (Triple.pure [] _) ?_ (fun _ _ _ _ h => h)
    rintro n regs m ⟨rfl, rfl, rfl, -, -⟩
    exact ⟨rfl, Nat.le_refl _, AgreeBelow.refl _ _, rfl, fun j h1 => absurd h1 (by simp)⟩
  | (a, t) :: l, vs, n₁, regs₁, ht, hv, hobj => by
    have ht0 : t = .obj := ht (a, t) (by simp)
    subst ht0
    obtain ⟨hvl, hget⟩ := mapM_res_get (argVal ρ) _ vs hv
    obtain ⟨v, vs', rfl⟩ : ∃ v vs', vs = v :: vs' := by
      cases vs with
      | nil => simp at hvl
      | cons v vs' => exact ⟨v, vs', rfl⟩
    have hv0 : argVal ρ a = .ok v := by
      have h0 := hget 0 (by simp) (by simp)
      simp only [List.map_cons, List.getElem_cons_zero] at h0
      exact h0
    have hv' : (l.map (·.1)).mapM (argVal ρ) = .ok vs' := by
      simp only [List.map_cons, List.mapM_cons, hv0] at hv
      cases hl : (l.map (·.1)).mapM (argVal ρ) with
      | ok vs'' => rw [hl] at hv; cases hv; rfl
      | stuck => rw [hl] at hv; cases hv
      | timeout => rw [hl] at hv; cases hv
    have ih := fun n₂ regs₂ => argsList_spec hvs hnb hfc l vs' n₂ regs₂
      (fun p hp => ht p (by simp [hp])) hv' (fun p hp => hobj p (by simp [hp]))
    -- the middle assertion after the first argument
    let Mid : String → Nat → Regs → MemoryState → Prop := fun s n regs m =>
      m = m₀ ∧ n₁ ≤ n ∧ n₀ ≤ n ∧ AgreeBelow n₁ regs₁ regs ∧ AgreeBelow n₀ regs₀ regs ∧
        OldName n s ∧ ∃ rv, regs s = some rv ∧ Rv R m₀ .obj v rv
    rw [List.mapM_cons]
    refine Triple.conseq (Triple.bind (Triple.bind
        (argAs_spec (hobj (a, .obj) (by simp)) (fun s n r m => Mid s n r m ∧ MTy.ptr = MTy.ptr)) fun s =>
        Triple.pure (s, MTy.ptr) (fun x n r m => Mid x.1 n r m ∧ x.2 = MTy.ptr)) fun x =>
      Triple.bind (Triple.conseq (Triple.exists (ι := Nat × Regs) fun i =>
          Triple.frame (Mid x.1 i.1 i.2 m₀ ∧ x.2 = MTy.ptr) (ih i.1 i.2))
        (fun n regs m h => by
          obtain ⟨⟨hm, h2⟩, hx⟩ := h
          subst hm
          exact ⟨(n, regs), ⟨rfl, rfl, rfl, h2.2.1, h2.2.2.2.1⟩, ⟨rfl, h2⟩, hx⟩)
        (fun _ _ _ _ h => h)) fun xs =>
      Triple.conseq (Triple.pure (x :: xs) (fun names n regs m => ∃ x' xs', names = x' :: xs' ∧
        ∃ i : Nat × Regs, ArgsPost R m₀ vs' i.1 i.2 l.length xs' n regs m ∧
          (Mid x'.1 i.1 i.2 m₀ ∧ x'.2 = MTy.ptr)))
        (fun n r m h => ⟨x, xs, rfl, h⟩) (fun _ _ _ _ h => h)) ?_ ?_
    · rintro n regs m ⟨rfl, rfl, rfl, hn0, hag0⟩
      refine ⟨fun x hx s hs => ?_, fun hnf => ?_⟩
      · subst hx
        have hfind := argVal_fvar hv0
        obtain ⟨s', t, rv, hs', hrv, hrel⟩ := hvs x _ hfind (hfc x _ hfind)
        rw [hs] at hs'; cases hs'
        have hold : OldName n₀ s := hnb x s .obj hs
        exact ⟨⟨rfl, Nat.le_refl _, hn0, AgreeBelow.refl _ _, hag0, hold.mono hn0, rv,
          by rw [hag0 s hold]; exact hrv, hrel⟩, rfl⟩
      · have hve : v = .erased := by
          cases a with
          | fvar x => exact absurd rfl (hnf x)
          | erased => simp only [argVal] at hv0; injection hv0 with h; exact h.symm
          | type e h => cases h
        subst hve
        refine ⟨⟨rfl, by omega, by omega,
          (AgreeBelow.set digitFree_c (Nat.le_refl _) _).trans (AgreeBelow.set digitFree_v (by omega) _),
          hag0.trans ((AgreeBelow.set digitFree_c (by omega) _).trans
            (AgreeBelow.set digitFree_v (by omega) _)),
          oldName_new digitFree_v, _, Regs.set_same _ _ _, ?_⟩, rfl⟩
        show RObj R m .erased (ptrAt (boxWord 0)).address.toNat
        rw [ptrAt_address (by decide), RObj]
    · rintro names n regs m ⟨x', xs', rfl, ⟨n₂, regs₂⟩, ⟨hm, hn2, hag2, hlen, hxs⟩,
        ⟨-, hn12, -, hag12, -, hold, rv, hrv, hrel⟩, hx2⟩
      refine ⟨hm, by omega, hag12.trans (hag2.mono hn12), by simp [hlen], fun j h1 h2 => ?_⟩
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero]
        exact ⟨hx2, hold.mono hn2, rv, by rw [hag2 _ hold]; exact hrv, hrel⟩
      | succ j =>
        simp only [List.getElem_cons_succ]
        exact hxs j (by simpa using h1) (by simpa using h2)


/-- A case split on a pure fact of the precondition; the shape of the run comes from a triple
    with the precondition `False`. -/
theorem Triple.by_cases {α : Type} {g : GenM α} {P : Nat → Regs → MemoryState → Prop}
    {Q : α → Nat → Regs → MemoryState → Prop} (φ : Prop)
    (h : φ → Triple ctx T call g P Q) (hs : Triple ctx T call g (fun _ _ _ => False) Q) :
    Triple ctx T call g (fun n r m => P n r m ∧ φ) Q := by
  by_cases hφ : φ
  · exact Triple.conseq (h hφ) (fun _ _ _ hp => hp.1) (fun _ _ _ _ h => h)
  · exact Triple.conseq hs (fun _ _ _ hp => hφ hp.2) (fun _ _ _ _ h => h)

/-- The shape of the argument list. -/
theorem argsList_shape {env : Compiler.Env} :
    ∀ (l : List (Arg .impure × RTy)) (Q : List MArg → Nat → Regs → MemoryState → Prop),
      (∀ p ∈ l, p.2 = .obj) → (∀ p ∈ l, ObjArg env p.1) →
      Triple ctx T call (l.mapM fun x => do return (← argAs env x.1 x.2, x.2.mty))
        (fun _ _ _ => False) Q
  | [], Q, _, _ => by
    simp only [List.mapM_nil]
    exact Triple.conseq (Triple.pure [] Q) (fun _ _ _ h => h.elim) (fun _ _ _ _ h => h)
  | (a, t) :: l, Q, ht, hobj => by
    have ht0 : t = .obj := ht (a, t) (by simp)
    subst ht0
    rw [List.mapM_cons]
    exact Triple.conseq (Triple.bind (Triple.bind
        (argAs_spec (hobj (a, .obj) (by simp)) (fun _ _ _ _ => False)) fun s =>
        Triple.pure (s, MTy.ptr) (fun _ _ _ _ => False)) fun x =>
      Triple.bind (argsList_shape l (fun _ _ _ _ => False) (fun p hp => ht p (by simp [hp]))
        (fun p hp => hobj p (by simp [hp])))
        fun xs => Triple.conseq (Triple.pure (x :: xs) Q) (fun _ _ _ h => h.elim)
          (fun _ _ _ _ h => h)) (fun _ _ _ h => h.elim) (fun _ _ _ _ h => h)

theorem regs_mapM {R : RtCtx} {m : MemoryState} {regs : Regs} :
    ∀ (names : List MArg) (vs : List IVal), names.length = vs.length →
      (∀ j (h1 : j < names.length) (h2 : j < vs.length), ∃ rv, regs names[j].1 = some rv ∧
        Rv R m .obj vs[j] rv) →
      ∃ rvs, names.mapM (fun a => regs a.1) = some rvs ∧ RvList R m vs rvs
  | [], [], _, _ => ⟨[], rfl, rfl, fun j h1 => absurd h1 (by simp)⟩
  | a :: names, v :: vs, hl, h => by
    obtain ⟨rv, hrv, hrel⟩ := h 0 (by simp) (by simp)
    obtain ⟨rvs, hm, hlen, hr⟩ := regs_mapM names vs (by simpa using hl)
      (fun j h1 h2 => h (j + 1) (by simpa using h1) (by simpa using h2))
    refine ⟨rv :: rvs, ?_, by simp [hlen], fun j h1 h2 => ?_⟩
    · have hrv' : regs a.1 = some rv := hrv
      simp only [List.mapM_cons, hrv', hm]; rfl
    · cases j with
      | zero => exact hrel
      | succ j => exact hr j (by simpa using h1) (by simpa using h2)

theorem evalLet_fap {Pg : IProg} {kf : Nat} {ρ : IEnv} {f : Name}
    {args : Array (Arg .impure)} {w : IVal} (h : evalLet Pg kf ρ (.fap f args) = .ok w) :
    ∃ kf' vs, kf = kf' + 1 ∧ argVals ρ args = .ok vs ∧ callDecl Pg kf' f vs = .ok w := by
  match kf, h with
  | 0, h => simp [evalLet] at h
  | kf + 1, h =>
    simp only [evalLet] at h
    cases ha : argVals ρ args with
    | stuck => rw [ha] at h; cases h
    | timeout => rw [ha] at h; cases h
    | ok vs => rw [ha] at h; exact ⟨kf, vs, rfl, rfl, h⟩


/-- `let x := fap f ys` at an object binder, for a callee with object signature, under
    the specification of the callee at the fuels below the fuel of the `let` (`CallSpec`, the
    induction hypothesis of the whole-program knot). -/
theorem sim_fap {R : RtCtx} {Pg : IProg} {kf : Nat} {ρ : IEnv} {env : Compiler.Env}
    {w : IVal} {n₀ : Nat} {regs₀ : Regs} {m₀ : MemoryState} {f : Name}
    {args : Array (Arg .impure)} {d : Decl .impure}
    (hobj : ∀ a ∈ args.toList, ObjArg env a) (hctx : ctx.prog = Pg) (hsig : ObjSig Pg f d)
    (hlen : args.size = d.params.size) (hcs : ∀ k, k < kf → CallSpec R Pg call f k) :
    Triple ctx T call (genLet env (.fap f args) .obj)
      (fun n regs m => SemPre R Pg kf ρ env (.fap f args) w n₀ regs₀ m₀ n regs m ∧
        NamesBelow env n₀ ∧ RhoFC ρ)
      (LetPost R n₀ regs₀ m₀ .obj w) := by
  simp only [genLet]
  refine Triple.bind_det (sigOf_run hctx hsig) ?_
  have hlen' : ((d.params.toList.map fun _ => RTy.obj).length != args.size) = false := by
    simp [hlen]
  simp only [hlen', Bool.false_eq_true, ite_false, coerce]
  have hl : ∀ p ∈ args.toList.zip (d.params.toList.map fun _ => RTy.obj), p.2 = .obj :=
    fun p hp => by
      have := (List.of_mem_zip hp).2
      simp only [List.mem_map] at this
      obtain ⟨_, -, h⟩ := this; exact h.symm
  have hlo : ∀ p ∈ args.toList.zip (d.params.toList.map fun _ => RTy.obj), ObjArg env p.1 :=
    fun p hp => hobj _ (List.of_mem_zip hp).1
  have hlmap : (args.toList.zip (d.params.toList.map fun _ => RTy.obj)).map (·.1) = args.toList :=
    List.map_fst_zip (by simp [hlen])
  let Fr : List IVal × Nat → Prop := fun X =>
    callDecl Pg X.2 f X.1 = .ok w ∧ kf = X.2 + 1 ∧ HeapInv m₀ ∧ X.1.length = args.size
  refine Triple.bind (Triple.conseq (Triple.exists (ι := List IVal × Nat) fun X =>
      Triple.by_cases (P := fun n r m => n = n₀ ∧ r = regs₀ ∧ m = m₀ ∧ n₀ ≤ n₀ ∧
          AgreeBelow n₀ regs₀ regs₀)
        (Q := fun names n r m => ArgsPost R m₀ X.1 n₀ regs₀
          (args.toList.zip (d.params.toList.map fun _ => RTy.obj)).length names n r m ∧ Fr X)
        ((VarState R m₀ env ρ regs₀ ∧ NamesBelow env n₀ ∧ RhoFC ρ ∧
          ((args.toList.zip (d.params.toList.map fun _ => RTy.obj)).map (·.1)).mapM (argVal ρ) =
            .ok X.1) ∧ Fr X)
        (fun hS => Triple.conseq (Triple.frame (Fr X) (argsList_spec hS.1.1 hS.1.2.1
            hS.1.2.2.1 _ X.1 n₀ regs₀ hl hS.1.2.2.2 hlo)) (fun n r m h => ⟨h, hS.2⟩)
          (fun _ _ _ _ h => h))
        (argsList_shape _ _ hl hlo)) ?_ (fun _ _ _ _ h => h)) fun names => ?_
  · rintro n regs m ⟨⟨rfl, rfl, rfl, hvs, hinv, hsrc⟩, hnb, hfc⟩
    obtain ⟨kf', vs, rfl, hargs, hcd⟩ := evalLet_fap hsrc
    refine ⟨(vs, kf'), ⟨rfl, rfl, rfl, Nat.le_refl _, AgreeBelow.refl _ _⟩,
      ⟨hvs, hnb, hfc, ?_⟩, hcd, rfl, hinv, (argVals_get hargs).1⟩
    rw [hlmap]; exact hargs
  · have hadd : ∀ Q : Unit → Nat → Regs → MemoryState → Prop,
        Triple ctx T call (addRef f) (Q ()) Q := fun Q => by
      unfold addRef; exact Triple.modifyMod _ Q
    refine Triple.conseq (Triple.bind (hadd _) fun _ => Triple.bind (Triple.fresh _) fun x =>
      Triple.bind (Triple.emit _ _) fun _ => Triple.pure x (LetPost R n₀ regs₀ m₀ .obj w)) ?_
      (fun _ _ _ _ h => h)
    rintro n regs m ⟨⟨vs, kf'⟩, ⟨hmeq, hn0, hag, hnl, hnames⟩, hcd, hkf, hinv, hvsl⟩
    rw [hmeq]
    have hvl : vs.length = names.length := by
      rw [hnl, hvsl]; simp [hlen]
    obtain ⟨rvs, hm, hrl⟩ := regs_mapM (regs := regs) (R := R) (m := m₀) names vs hvl.symm
      (fun j h1 h2 => (hnames j h1 h2).2.2)
    simp only [execOp, hm]
    refine (hcs kf' (by omega) m₀ vs rvs w hinv hrl hcd).bind fun r ⟨hext, hinv', rv, hr, hrel⟩ => ?_
    rw [hr]
    refine OkOrFail.ok ⟨by omega, oldName_new digitFree_v, ?_, hext, hinv', rv, Regs.set_same _ _ _,
      hrel⟩
    exact hag.trans (AgreeBelow.set digitFree_v hn0 _)

end PureVeir.Proof
