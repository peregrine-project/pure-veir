module

public import PureVeir.Proof.RCAppN
public import PureVeir.Proof.GenStruct
public import PureVeir.Proof.SimFapT
public import PureVeir.Proof.RcMul.View
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory
import all Veir.Data.LLVM.Int.Basic
import all Lean.Compiler.LCNF.Basic

/-!
# Builtin calls under the counted heap

The counted fragment of the owned-only development (`RCFragJ`) has no rule for `let y := fap g xs` with `g` a builtin
(`Nat.add`, `Nat.beq`, ...). The pass treats the arguments of a builtin as borrowed
(`RC.Ctx.params g = none`), and an emitted `Nat` builtin on boxes changes no heap object: it only
enters and leaves a frame. This file states that as a specification of the oracle (`PrimSpecC`) and
proves the two rules of the counted simulation: an object result (`sim_primO_cntJ`: a boxed number,
owned by `y`) and a scalar result (`sim_primS_cntJ`).

It also has the object `cases` rule for any value whose tag is known (`sim_casesG_cntJ`; the rule of
the owned-only development is the constructor case), used for a `cases` on a boxed number.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {ctx : FnCtx} {T : MTy → TypeAttr} {call : CallOracle} {Φ : List MBlock → Prop}

/-- The result of a builtin at the representation `rt`: a boxed number, or a scalar. -/
def ImmRv (R : RtCtx) (m₀ : MemoryState) (rt : RTy) (w : IVal) (rv : RuntimeValue) : Prop :=
  match rt with
  | .obj => ∃ n, n < 2 ^ 63 ∧ w = .num n ∧ rv = .addr (.val (ptrAt (boxWord n)))
  | .u k => (∃ n, w = .num n) ∧ Rv R m₀ (.u k) w rv

/-- **The specification of a builtin under the counted heap**: on arguments related (on some view
    `m₀`) to the values `vs`, when λpure's call returns `w`, the oracle fails or returns the
    immediate value of `w`; a frame is entered and left, and between the two the memory gets only
    new heap objects that are dead (`DeadOnly`; `Nat.mul` can call `lean_nat_overflow_mul`, whose work
    array stays in the memory). -/
def PrimSpecC (R : RtCtx) (Pg : IProg) (call : CallOracle) (f : Name) (ps : List RTy) (rt : RTy) :
    Prop :=
  ∀ (m m₀ : MemoryState) (vs : List IVal) (args : List RuntimeValue) (w : IVal),
    RvListT R m₀ ps vs args → (∃ n, callDecl Pg n f vs = .ok w) →
    OkOrFail (call (sym (mangle (nameStr f))) args.toArray m)
      fun r => (∃ m', r.1 = m'.popFrame m.depth ∧ DeadOnly (enterM m) m') ∧
        ∃ rv, r.2 = #[rv] ∧ ImmRv R m₀ rt w rv

/-- The generator's argument list of variables at the representations `ps`: their registers, no
    code. -/
theorem argsVar_spec {env : Compiler.Env} {n₀ : Nat} {regs₀ : Regs} {m₁ : MemoryState} :
    ∀ (xs : List FVarId) (ps : List RTy),
      ListRel (fun x t => ∃ q, env.vars[x]? = some (q, t)) xs ps →
      Triple ctx T call
        (((xs.map Arg.fvar).zip ps).mapM fun x => do return (← argAs env x.1 x.2, x.2.mty))
        (fun n r m => n = n₀ ∧ r = regs₀ ∧ m = m₁)
        (fun names n r m => n = n₀ ∧ r = regs₀ ∧ m = m₁ ∧
          ListRel (fun (z : FVarId × RTy) (a : MArg) => env.vars[z.1]? = some (a.1, z.2))
            (xs.zip ps) names)
  | [], [], .nil => by
    simp only [List.map_nil, List.zip_nil_left, List.mapM_nil]
    exact Triple.conseq (Triple.pure [] _) (fun n r m h => ⟨h.1, h.2.1, h.2.2, .nil⟩)
      (fun _ _ _ _ h => h)
  | x :: xs, t :: ps, .cons hx hxs => by
    obtain ⟨q, hq⟩ := hx
    have ih := argsVar_spec (env := env) (n₀ := n₀) (regs₀ := regs₀) (m₁ := m₁) xs ps hxs
    have hty : ArgTy env (.fvar x) t :=
      ⟨fun x' hx' s t' hs => by cases hx'; rw [hq] at hs; cases hs; rfl, fun h => absurd rfl (h x)⟩
    simp only [List.map_cons, List.zip_cons_cons, List.mapM_cons]
    refine Triple.conseq (Triple.bind (Triple.bind (argAs_specT hty _) fun s =>
        Triple.pure (s, t.mty) _) fun b =>
      Triple.bind (Triple.frame (b = (q, t.mty)) ih) fun bs =>
        Triple.conseq (Triple.pure (b :: bs) _) ?_ (fun _ _ _ _ h => h)) ?_ (fun _ _ _ _ h => h)
    · rintro n r m ⟨⟨h1, h2, h3, hqs⟩, rfl⟩
      exact ⟨h1, h2, h3, .cons hq hqs⟩
    · rintro n r m ⟨h1, h2, h3⟩
      refine ⟨fun x' hx' s hs => ?_, fun h => absurd rfl (h x)⟩
      cases hx'
      rw [hq] at hs; cases hs
      exact ⟨⟨h1, h2, h3⟩, rfl⟩

/-- The registers of the argument list hold values related to the arguments' values. -/
theorem regs_mapM_var {R : RtCtx} {m₀ : MemoryState} {env : Compiler.Env} {ρ : IEnv} {regs : Regs}
    (hvs : VarState R m₀ env ρ regs) :
    ∀ {xs : List FVarId} {ps : List RTy} {names : List MArg} {vs : List IVal},
      xs.length = ps.length →
      ListRel (fun (z : FVarId × RTy) (a : MArg) => env.vars[z.1]? = some (a.1, z.2)) (xs.zip ps) names →
      ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) xs vs →
      ∃ rvs, names.mapM (fun a => regs a.1) = some rvs ∧ RvListT R m₀ ps vs rvs
  | [], [], [], [], _, .nil, .nil => ⟨[], rfl, rfl, rfl, fun j h1 => absurd h1 (by simp)⟩
  | x :: xs, t :: ps, a :: names, v :: vs, hl, .cons hq hqs, .cons hv hvs' => by
    obtain ⟨rvs, hm, hlen, htl, hr⟩ := regs_mapM_var hvs (by simpa using hl) hqs hvs'
    obtain ⟨s, t', rv, hs, hrv, hrel⟩ := hvs x v hv.1 hv.2
    have hq' : env.vars[x]? = some (a.1, t) := hq
    rw [hq'] at hs; cases hs
    refine ⟨rv :: rvs, ?_, by simp [hlen], by simp [htl], fun j h1 h2 h3 => ?_⟩
    · simp only [List.mapM_cons, hrv, hm]; rfl
    · cases j with
      | zero => exact hrel
      | succ j => exact hr j (by simpa using h1) (by simpa using h2) (by simpa using h3)

/-- The frame of a builtin's call: a frame entered and left. -/
theorem dframe_prim (G : List CEnt) (m : MemoryState) :
    DFrame G m (({ m with depth := m.depth + 1 } : MemoryState).popFrame m.depth) :=
  (DFrame.depth G m _).trans (DFrame.popFrame [] _ _) (by simp)

/-- The state after the code of a builtin call: the invariant on a view that extends the one before
    (with the registers `regs₀` of before), and the result register `r` holds the immediate value. -/
def PrimMid (R : RtCtx) (M : MemoryState) (U : List CEnt) (env : Compiler.Env) (ρ : IEnv)
    (O V : List FVarId) (Tx : List Nat) (B : Nat) (rt : RTy) (w : IVal) (n₀ : Nat) (regs₀ : Regs) :
    String → Nat → Regs → MemoryState → Prop :=
  fun r n regs m => n₀ ≤ n ∧ OldName n r ∧ AgreeBelow n₀ regs₀ regs ∧ NamesBelow env n₀ ∧
    ∃ (L Bw : List Nat) (m₀ m₀' : MemoryState) (D : List Nat) (G : List CEnt) (rv : RuntimeValue),
      ListRel (VarAddr env regs₀) O L ∧ ListRel (VarAddr env regs₀) V Bw ∧
      CountViewD (U.map CEnt.a) D m₀' m ∧ HeapInv m₀' ∧ VS R M env ρ regs₀ m₀ ∧
      Extends m₀ m₀' ∧ CHeap U m G (L ++ Tx) ∧ CClosed G (L ++ Tx) ∧
      total G (L ++ Tx) + B < 2 ^ 32 ∧ (∀ p ∈ Bw, p % 2 = 1 ∨ p ∈ (L ++ Tx) ++ G.flatMap CEnt.ws) ∧
      regs r = some rv ∧ ImmRv R m₀ rt w rv

/-- **The code of a builtin call under the counted heap**: the invariant is kept, and the result
    register holds the immediate value of the call. -/
theorem genLet_prim_spec {R : RtCtx} {Pg : IProg} {M : MemoryState} {U : List CEnt}
    {env : Compiler.Env} {ρ : IEnv} {O V : List FVarId} {Tx : List Nat} {B : Nat} {f : Name}
    {args : Array (Arg .impure)} {xs : List FVarId} {vs : List IVal} {ps : List RTy} {rt : RTy}
    {w : IVal} (hprog : ctx.prog = Pg) (hargs : args.toList = xs.map Arg.fvar)
    (hxt : ListRel (fun x t => ∃ q, env.vars[x]? = some (q, t)) xs ps)
    (hxv : ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) xs vs)
    (hsig : PrimSig Pg f ps rt) (hspec : PrimSpecC R Pg call f ps rt)
    (hcall : ∃ n, callDecl Pg n f vs = .ok w) (n₀ : Nat) (regs₀ : Regs) (m₁ : MemoryState) :
    Triple ctx T call (genLet env (.fap f args) rt)
      (fun n r m => (n = n₀ ∧ r = regs₀ ∧ m = m₁) ∧ CntPre R M U env ρ O V Tx B [] n₀ regs₀ m₁)
      (PrimMid R M U env ρ O V Tx B rt w n₀ regs₀) := by
  have hxl : xs.length = ps.length := listRel_length hxt
  have hasz : args.size = ps.length := by
    rw [← Array.length_toList, hargs, List.length_map, hxl]
  simp only [genLet]
  refine Triple.bind_det (sigOf_runF (d := default) hprog (.inr hsig)) ?_
  have hlen' : (ps.length != args.size) = false := by simp [hasz]
  simp only [hlen', Bool.false_eq_true, ite_false, coerce_self]
  rw [hargs]
  refine Triple.conseq (Triple.bind (Triple.frame (CntPre R M U env ρ O V Tx B [] n₀ regs₀ m₁)
      (argsVar_spec (n₀ := n₀) (regs₀ := regs₀) (m₁ := m₁) xs ps hxt)) fun names => ?_)
    (fun n r m h => h) (fun _ _ _ _ h => h)
  have hadd : ∀ Q : Unit → Nat → Regs → MemoryState → Prop,
      Triple ctx T call (addRef f) (Q ()) Q := fun Q => by
    unfold addRef; exact Triple.modifyMod _ Q
  refine Triple.conseq (Triple.bind (hadd _) fun _ => Triple.bind (Triple.fresh _) fun x =>
    Triple.bind (Triple.emit _ _) fun _ => Triple.pure x _) ?_ (fun _ _ _ _ h => h)
  rintro n regs m ⟨⟨rfl, rfl, rfl, hqs⟩, hnb, L, Bw, hL, hV, m₀, D, G, hv, hinv, hvs, hch, hcl, hbud, hBw⟩
  obtain ⟨rvs, hm, hrl⟩ := regs_mapM_var hvs.1 hxl hqs hxv
  simp only [execOp, hm]
  refine (hspec m m₀ vs rvs w hrl hcall).bind fun res ⟨⟨m₂, hmem, hq⟩, rv, hr2, himm⟩ => ?_
  obtain ⟨m', rs⟩ := res
  simp only at hmem hr2
  subst hmem hr2
  obtain ⟨m₀', D', hv', hinv', hext⟩ := primView hch hv hinv hq m.depth
  refine OkOrFail.ok ⟨by omega, oldName_new digitFree_v, AgreeBelow.set digitFree_v (Nat.le_refl _) _,
    hnb, L, Bw, m₀, m₀', D', G, rv, hL, hV, hv', hinv', hvs, hext,
    hch.primFrame hq _, hcl, hbud, hBw, Regs.set_same _ _ _, himm⟩

/-- **A builtin call with an object result under the counted heap**: `let y := g xs`; the arguments
    are read, not consumed; the result is a box, owned by `y`. -/
theorem sim_primO_cntJ {R : RtCtx} {Pg : IProg} {M : MemoryState} {U : List CEnt}
    {env : Compiler.Env} {ρ : IEnv} {O V : List FVarId} {Tx : List Nat} {B : Nat}
    {d : LetDecl .impure} {k : Code .impure} {f : Name} {args : Array (Arg .impure)}
    {xs : List FVarId} {vs : List IVal} {ps : List RTy} {w : IVal}
    (hprog : ctx.prog = Pg) (hloop : ctx.loop = none) (hval : d.value = .fap f args)
    (hty : rtyOf d.type = .ok .obj) (hargs : args.toList = xs.map Arg.fvar)
    (hxt : ListRel (fun x t => ∃ q, env.vars[x]? = some (q, t)) xs ps)
    (hxv : ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) xs vs)
    (hsig : PrimSig Pg f ps .obj) (hspec : PrimSpecC R Pg call f ps .obj)
    (hcall : ∃ n, callDecl Pg n f vs = .ok w)
    (hyO : d.fvarId ∉ O) (hyV : d.fvarId ∉ V) (hB : 1 ≤ B)
    {Q : RuntimeValue → MemoryState → Prop}
    (ihk : ∀ r, CTripleJ ctx T call Φ (genCode { env with vars := env.vars.insert d.fvarId (r, .obj) } k)
      (CntPreE R M { env with vars := env.vars.insert d.fvarId (r, .obj) } ((d.fvarId, w) :: ρ)
        (d.fvarId :: O) V Tx (B - 1)) Q) :
    CTripleJ ctx T call Φ (genCode env (.let d k)) (CntPre R M U env ρ O V Tx B) Q := by
  have hyO' : ∀ z ∈ O, z ≠ d.fvarId := fun z hz h => hyO (h ▸ hz)
  have hyV' : ∀ z ∈ V, z ≠ d.fvarId := fun z hz h => hyV (h ▸ hz)
  rw [genCode]
  refine CTripleJ.bind_read ?_
  dsimp only
  split
  · rename_i f' args' hfa x' loop heq
    simp only [Prod.mk.injEq] at heq
    rw [hloop] at heq; exact absurd heq.2.2 (by simp)
  · simp only [rty, hty, pure_bind]
    refine CTripleJ.of_forall (ι := Nat × Regs × MemoryState)
      (Pi := fun i bs n r m => n = i.1 ∧ r = i.2.1 ∧ m = i.2.2 ∧ CntPre R M U env ρ O V Tx B bs n r m)
      (Q := fun _ => Q) (fun i => ?_)
      (fun bs n r m h => ⟨(n, r, m), ⟨rfl, rfl, rfl, h⟩, fun _ _ h => h⟩)
    obtain ⟨n₀, regs₀, m₁⟩ := i
    refine CTripleJ.bind (Q' := fun _ => PrimMid R M U env ρ O V Tx B .obj w n₀ regs₀) (fun bs => ?_)
      fun r => ?_
    · rw [hval]
      exact Triple.conseq (genLet_prim_spec (M := M) (U := U) (O := O) (V := V) (Tx := Tx) (B := B)
        hprog hargs hxt hxv hsig hspec hcall n₀ regs₀ m₁)
        (fun n r m ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2, h3⟩, by subst h1 h2 h3; exact h4⟩) (fun _ _ _ _ h => h)
    · rw [hval]
      refine CTripleJ.conseq (ihk r) ?_ (fun _ _ h => h)
      rintro bs n regs m ⟨hle, hold, hag, hnb, L, Bw, m₀, m₀', D, G, rv, hO, hV, hv, hinv, hvs, hext, hch,
        hcl, hbud, hBw, hr, kb, hkb, rfl, rfl⟩
      have hbl := boxWord_lt hkb
      have hodd : boxWord kb % 2 = 1 := by unfold boxWord; omega
      have hrel : Rv R m₀' .obj (.num kb) (.addr (.val (ptrAt (boxWord kb)))) := rv_box hkb
      refine ⟨U, namesBelow_let hnb hle hold, boxWord kb :: L, Bw,
        .cons ⟨r, by simp, hr, hbl⟩ (listRel_imp_mem hO fun z hz q h => h.let (hyO' z hz) hnb hag),
        listRel_imp_mem hV fun z hz q h => h.let (hyV' z hz) hnb hag, m₀', D, G, hv, hinv,
        ⟨varState_let (x := d.fvarId) hvs.1 hnb hext hag hr hrel, hvs.2.1.trans hext, hvs.2.2⟩,
        hch.cons_odd hodd, ?_, ?_, ?_⟩
      · intro q hq
        rcases List.mem_append.mp hq with hq | hq
        · rcases List.mem_cons.mp hq with rfl | hq
          · exact .inl hodd
          · exact hcl q (List.mem_append_left _ hq)
        · exact hcl q (List.mem_append_right _ hq)
      · have : total G (boxWord kb :: (L ++ Tx)) = total G (L ++ Tx) + 1 := by
          simp only [total, List.length_cons]; omega
        change total G (boxWord kb :: (L ++ Tx)) + (B - 1) < 2 ^ 32
        rw [this]; omega
      · intro q hq
        rcases hBw q hq with h1 | h1
        · exact .inl h1
        · rcases List.mem_append.mp h1 with h2 | h2
          · exact .inr (List.mem_append_left _ (List.mem_cons_of_mem _ h2))
          · exact .inr (List.mem_append_right _ h2)

/-- **A builtin call with a scalar result under the counted heap**: `y` is not a reference. -/
theorem sim_primS_cntJ {R : RtCtx} {Pg : IProg} {M : MemoryState} {U : List CEnt}
    {env : Compiler.Env} {ρ : IEnv} {O V : List FVarId} {Tx : List Nat} {B wd : Nat}
    {d : LetDecl .impure} {k : Code .impure} {f : Name} {args : Array (Arg .impure)}
    {xs : List FVarId} {vs : List IVal} {ps : List RTy} {w : IVal}
    (hprog : ctx.prog = Pg) (hloop : ctx.loop = none) (hval : d.value = .fap f args)
    (hty : rtyOf d.type = .ok (.u wd)) (hargs : args.toList = xs.map Arg.fvar)
    (hxt : ListRel (fun x t => ∃ q, env.vars[x]? = some (q, t)) xs ps)
    (hxv : ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) xs vs)
    (hsig : PrimSig Pg f ps (.u wd)) (hspec : PrimSpecC R Pg call f ps (.u wd))
    (hcall : ∃ n, callDecl Pg n f vs = .ok w)
    (hyO : d.fvarId ∉ O) (hyV : d.fvarId ∉ V)
    {Q : RuntimeValue → MemoryState → Prop}
    (ihk : ∀ r, CTripleJ ctx T call Φ (genCode { env with vars := env.vars.insert d.fvarId (r, .u wd) } k)
      (CntPreE R M { env with vars := env.vars.insert d.fvarId (r, .u wd) } ((d.fvarId, w) :: ρ)
        O V Tx B) Q) :
    CTripleJ ctx T call Φ (genCode env (.let d k)) (CntPre R M U env ρ O V Tx B) Q := by
  have hyO' : ∀ z ∈ O, z ≠ d.fvarId := fun z hz h => hyO (h ▸ hz)
  have hyV' : ∀ z ∈ V, z ≠ d.fvarId := fun z hz h => hyV (h ▸ hz)
  rw [genCode]
  refine CTripleJ.bind_read ?_
  dsimp only
  split
  · rename_i f' args' hfa x' loop heq
    simp only [Prod.mk.injEq] at heq
    rw [hloop] at heq; exact absurd heq.2.2 (by simp)
  · simp only [rty, hty, pure_bind]
    refine CTripleJ.of_forall (ι := Nat × Regs × MemoryState)
      (Pi := fun i bs n r m => n = i.1 ∧ r = i.2.1 ∧ m = i.2.2 ∧ CntPre R M U env ρ O V Tx B bs n r m)
      (Q := fun _ => Q) (fun i => ?_)
      (fun bs n r m h => ⟨(n, r, m), ⟨rfl, rfl, rfl, h⟩, fun _ _ h => h⟩)
    obtain ⟨n₀, regs₀, m₁⟩ := i
    refine CTripleJ.bind (Q' := fun _ => PrimMid R M U env ρ O V Tx B (.u wd) w n₀ regs₀) (fun bs => ?_)
      fun r => ?_
    · rw [hval]
      exact Triple.conseq (genLet_prim_spec (M := M) (U := U) (O := O) (V := V) (Tx := Tx) (B := B)
        hprog hargs hxt hxv hsig hspec hcall n₀ regs₀ m₁)
        (fun n r m ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2, h3⟩, by subst h1 h2 h3; exact h4⟩) (fun _ _ _ _ h => h)
    · rw [hval]
      refine CTripleJ.conseq (ihk r) ?_ (fun _ _ h => h)
      rintro bs n regs m ⟨hle, hold, hag, hnb, L, Bw, m₀, m₀', D, G, rv, hO, hV, hv, hinv, hvs, hext, hch,
        hcl, hbud, hBw, hr, -, hrel⟩
      exact ⟨U, namesBelow_let hnb hle hold, L, Bw,
        listRel_imp_mem hO fun z hz q h => h.let (hyO' z hz) hnb hag,
        listRel_imp_mem hV fun z hz q h => h.let (hyV' z hz) hnb hag, m₀', D, G, hv, hinv,
        ⟨varState_let (x := d.fvarId) hvs.1 hnb hext hag hr (Rv_mono_ext hext hrel),
          hvs.2.1.trans hext, hvs.2.2⟩, hch, hcl, hbud, hBw⟩

/-- **`cases` on an object under the counted heap, for a value with a known tag**: as
    `sim_cases_cntJ`, for any first-class value `v` whose representation has the tag `t`. -/
theorem sim_casesG_cntJ {sg8 : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
    {R : RtCtx} {M : MemoryState} {U : List CEnt} {env : Compiler.Env} {ρ : IEnv} {O V : List FVarId}
    {Tx : List Nat} {B : Nat} {cs : Cases .impure} {q : String} {v : IVal} {t : Nat}
    {code₀ : Code .impure}
    (hq : env.vars[cs.discr]? = some (q, .obj)) (hx : ρ.find? cs.discr = some v)
    (hfc : IVal.FirstClass v)
    (htg : ∀ (m₀ : MemoryState) (p : Pointer), HeapInv m₀ → Rv R m₀ .obj v (.addr (.val p)) →
      TagAt m₀ p.address.toNat t)
    (hw : ∀ (j k : Nat), (cs.alts[j]?.bind ctorTag?) = some k → k < 2 ^ 64)
    (halt : altForTag cs.alts.toList t = some code₀) (hacc : cs.discr ∈ O ∨ cs.discr ∈ V)
    {Q : RuntimeValue → MemoryState → Prop}
    (halts : ∀ (j : Nat) (h : j < cs.alts.size),
      CTripleJ ctx T call Φ (genCode env cs.alts[j].getCode)
        (fun bs n regs m => CntPre R M U env ρ O V Tx B bs n regs m ∧ cs.alts[j].getCode = code₀) Q) :
    CTripleJ ctx T call Φ (genCode env (.cases cs)) (CntPre R M U env ρ O V Tx B) Q := by
  rw [genCode_cases]
  refine CTripleJ.bind_var fun st hst => ?_
  obtain ⟨p, t'⟩ := st
  rw [hq] at hst
  obtain ⟨rfl, rfl⟩ : q = p ∧ RTy.obj = t' := by simpa using hst
  refine CTripleJ.conseq (objCases_specJ (genCode env) cs q hw
    (fun code bs n regs m => CntPre R M U env ρ O V Tx B bs n regs m ∧ code = code₀) Q
    halts hT8) ?_ (fun _ _ h => h)
  rintro bs n regs m hpre
  obtain ⟨hnb, hinvC⟩ := id hpre
  obtain ⟨L, Bw, hO, hV, m₀, D, G, hv, hinv, hvs, hch, hcl, hb, hBw⟩ := id hinvC
  obtain ⟨a, hpref, hpx⟩ : ∃ a, (a ∈ L ++ Tx ∨ a ∈ Bw) ∧ VarAddr env regs cs.discr a := by
    rcases hacc with hxa | hxa
    · obtain ⟨p, hp, hr⟩ := forall₂_mem hO hxa; exact ⟨p, .inl (List.mem_append_left _ hp), hr⟩
    · obtain ⟨p, hp, hr⟩ := forall₂_mem hV hxa; exact ⟨p, .inr hp, hr⟩
  obtain ⟨q', hq', hrq, halt'⟩ := hpx
  rw [hq] at hq'; cases hq'
  obtain ⟨s, t', rv, hs, hr, hrel⟩ := hvs.1 cs.discr _ hx hfc
  rw [hq] at hs; cases hs
  rw [hrq] at hr; cases hr
  have hP : (⟨UInt64.ofNat a⟩ : Pointer).address.toNat = a :=
    UInt64.toNat_ofNat_of_lt (show a < 2 ^ 64 from halt')
  have htag₀ := htg m₀ _ hinv hrel
  rw [hP] at htag₀
  have htag : TagAt m a t := by
    rcases htag₀ with h | ⟨h2, h0, hs⟩
    · exact .inl h
    · have haG : a ∈ G.map CEnt.a := by
        have h1 : a % 2 = 1 ∨ a ∈ (L ++ Tx) ++ G.flatMap CEnt.ws := by
          rcases hpref with h | h
          · exact .inr (List.mem_append_left _ h)
          · exact hBw a h
        rcases h1 with h | h
        · omega
        · rcases hcl a h with h' | h'
          · omega
          · exact h'
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp haG
      have hc := hch.obj g hg
      have hgs := hc.size
      obtain ⟨o, hoi, hl, hf, hob, hos, holt⟩ := hc.obj
      refine .inr ⟨h2, h0, hv.scalarAt hs (hch.udisj.rcAvoid (hch.sub g hg) (by omega) (by omega))
        ⟨o, Array.mem_of_getElem? hoi, hl, hf, by omega, by omega, by omega⟩⟩
  refine ⟨⟨UInt64.ofNat a⟩, hrq, hnb _ _ _ hq, t, by rw [hP]; exact htag, code₀, halt,
    fun n' regs' hn' hag => ⟨⟨hnb.mono hn', hinvC.mono hnb hag⟩, rfl⟩⟩

/-- A boxed number has the number as its tag (no runtime number objects). -/
theorem tagAt_num {R : RtCtx} (hnat : R.nat = NatRep.none) {n : Nat} (m₀ : MemoryState) (p : Pointer)
    (_ : HeapInv m₀) (h : Rv R m₀ .obj (.num n) (.addr (.val p))) : TagAt m₀ p.address.toNat n := by
  simp only [Rv, RObj, hnat] at h
  rcases h with ⟨h1, h2⟩ | ⟨-, h⟩
  · exact .inl ⟨h1, h2⟩
  · exact h.elim

end PureVeir.Proof.RcMain
