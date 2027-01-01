module

public import PureVeir.Proof.SimFap
public import PureVeir.Proof.ArgsT

/-!
# `fap` for callees with parameters and a result of any representation

The straight-line simulation `sim_fap` covers `let x := fap f ys` for a callee with an object signature (`ObjSig`): all
parameters and the result are objects, so the arguments are passed as pointers and the result is
a pointer. Lean's compiler also produces declarations with unboxed parameters and results
(`UInt64` arithmetic helpers, for instance). This file is the typed version:

* `SigT Pg f d ps rt`: the declaration of `f` has code, its parameter types have the
  representations `ps` and its result type the representation `rt`;
* `CallSpecT R Pg call f ps rt n`: the oracle at `@f`, on arguments related to `vs` at the
  representations `ps`, agrees with `callDecl Pg n f vs`, and its result is related at `rt`;
* `sim_fapT`: the simulation of the `let`, with the argument list at the parameter
  representations (`argsList_specT` of `ArgsT.lean`) and the result at `rt`.

The object case is the instance `ps = parameters ↦ .obj`, `rt = .obj` (`CallSpecT.toObj`).
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {ctx : FnCtx} {T : MTy → TypeAttr} {call : CallOracle}

/-- The declaration of `f` has code, parameters of representations `ps` and a result of
    representation `rt`. -/
def SigT (Pg : IProg) (f : Name) (d : Decl .impure) (ps : List RTy) (rt : RTy) : Prop :=
  Pg.decl? f = some d ∧ (∃ b, d.value = .code b) ∧
    d.params.toList.mapM (fun p => rtyOf p.type) = .ok ps ∧ rtyOf d.type = .ok rt

theorem SigT.of_obj {Pg : IProg} {f : Name} {d : Decl .impure} (h : ObjSig Pg f d) :
    SigT Pg f d (d.params.toList.map fun _ => RTy.obj) .obj := by
  obtain ⟨hd, hb, hps, hr⟩ := h
  refine ⟨hd, hb, ?_, hr⟩
  have key : ∀ (l : List (Param .impure)), (∀ p ∈ l, rtyOf p.type = .ok .obj) →
      l.mapM (fun p => rtyOf p.type) = .ok (l.map fun _ => RTy.obj) := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons p l ih =>
      intro hl
      rw [List.mapM_cons, hl p (by simp), ih (fun q hq => hl q (by simp [hq]))]
      rfl
  exact key _ hps

/-- The builtins with a specification: the emitted function of each is proved to
    meet its λpure meaning (`PrimSpec.lean`). -/
def specPrims : List Name :=
  [``Nat.decEq, ``Nat.beq, ``Nat.decLt, ``Nat.blt, ``Nat.decLe, ``Nat.ble, ``Nat.add, ``Nat.sub, ``Nat.mul, ``Nat.div, ``Nat.mod, ``Nat.shiftRight, ``Nat.land,``Nat.lor, ``Nat.xor, ``UInt8.add, ``UInt8.sub, ``UInt8.mul, ``UInt8.xor, ``UInt8.div, ``UInt8.ofNat, ``UInt8.toNat, ``UInt16.add, ``UInt16.ofNat, ``UInt16.toNat, ``UInt32.add, ``UInt32.ofNat, ``UInt32.toNat, ``UInt32.decLt, ``UInt64.add, ``UInt64.mul, ``UInt64.mod, ``UInt64.shiftLeft, ``UInt64.decEq, ``UInt64.ofNat, ``UInt64.toNat, `getObjTagNat,
   ``USize.mul, ``USize.sub, ``USize.ofNat, ``USize.toNat,
   -- The other 64-bit builtins (`PureVeir/Proof/UIntPassB/Spec64.lean`)
   ``UInt64.sub, ``UInt64.div, ``UInt64.land, ``UInt64.lor, ``UInt64.xor, ``UInt64.shiftRight, ``UInt64.decLt, ``UInt64.decLe, ``UInt64.complement, ``UInt64.neg,
   ``USize.add, ``USize.div, ``USize.mod, ``USize.land, ``USize.lor, ``USize.xor, ``USize.shiftLeft, ``USize.shiftRight, ``USize.decEq, ``USize.decLt, ``USize.decLe, ``USize.complement, ``USize.neg,
   -- The other 8-, 16- and 32-bit builtins (`PureVeir/Proof/FUInt/SpecW.lean`)
   ``UInt8.mod, ``UInt8.land, ``UInt8.lor, ``UInt8.shiftLeft, ``UInt8.shiftRight, ``UInt8.complement, ``UInt8.neg, ``UInt8.decEq, ``UInt8.decLt, ``UInt8.decLe, ``UInt16.sub, ``UInt16.mul, ``UInt16.div, ``UInt16.xor, ``UInt16.mod, ``UInt16.land, ``UInt16.lor, ``UInt16.shiftLeft, ``UInt16.shiftRight, ``UInt16.complement, ``UInt16.neg, ``UInt16.decEq, ``UInt16.decLt, ``UInt16.decLe, ``UInt32.sub, ``UInt32.mul, ``UInt32.div, ``UInt32.xor, ``UInt32.mod, ``UInt32.land, ``UInt32.lor, ``UInt32.shiftLeft, ``UInt32.shiftRight, ``UInt32.complement, ``UInt32.neg, ``UInt32.decEq, ``UInt32.decLe] ++
  -- The linked primitives, of any arity (`PureVeir/Semantics/NatCall.lean`)
  natCalls.map (·.name)

theorem natCalls_specPrims {e : NatCall} (h : e ∈ natCalls) : e.name ∈ specPrims :=
  List.mem_append_right _ (List.mem_map_of_mem h)

/-- `f` is a builtin with a specification, called at the signature of `builtinSig`. -/
def PrimSig (Pg : IProg) (f : Name) (ps : List RTy) (rt : RTy) : Prop :=
  Pg.decl? f = none ∧ f ∈ specPrims ∧ builtinSig f = some (ps, rt)

/-- A callee of `fap`: a declaration with code (`SigT`) or a builtin with a specification
    (`PrimSig`). -/
def FSig (Pg : IProg) (f : Name) (d : Decl .impure) (ps : List RTy) (rt : RTy) : Prop :=
  SigT Pg f d ps rt ∨ PrimSig Pg f ps rt

/-- The specification of a callee with the signature `ps`, `rt`, at the fuel `n`. -/
def CallSpecT (R : RtCtx) (Pg : IProg) (call : CallOracle) (f : Name) (ps : List RTy) (rt : RTy)
    (n : Nat) : Prop :=
  ∀ (m : MemoryState) (vs : List IVal) (args : List RuntimeValue) (w : IVal),
    HeapInv m → RvListT R m ps vs args → callDecl Pg n f vs = .ok w →
    OkOrFail (call (sym (mangle (nameStr f))) args.toArray m)
      fun r => Extends m r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv R r.1 rt w rv

/-- At an object signature, `CallSpecT` is the straight-line simulation `CallSpec`. -/
theorem CallSpecT.toObj {R : RtCtx} {Pg : IProg} {f : Name} {ps : List RTy} {n : Nat}
    (hps : ∀ t ∈ ps, t = RTy.obj) (h : CallSpecT R Pg call f ps .obj n) :
    ∀ (m : MemoryState) (vs : List IVal) (args : List RuntimeValue) (w : IVal),
      HeapInv m → ps.length = vs.length → RvList R m vs args → callDecl Pg n f vs = .ok w →
      OkOrFail (call (sym (mangle (nameStr f))) args.toArray m)
        fun r => Extends m r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv R r.1 .obj w rv := by
  intro m vs args w hinv hlen hrl hcd
  exact h m vs args w hinv (RvListT.of_obj hrl hps hlen) hcd

theorem sigOf_runT {Pg : IProg} {f : Name} {d : Decl .impure} {ps : List RTy} {rt : RTy}
    (hctx : ctx.prog = Pg) (hs : SigT Pg f d ps rt) (fs : FnState) (ms : ModState) :
    sigOf f ctx fs ms = .ok (((ps, rt), fs), ms) := by
  obtain ⟨hd, ⟨b, hb⟩, hps, hr⟩ := hs
  unfold sigOf
  rw [run_bind_ok (g := (MonadReader.read : GenM FnCtx)) (a := ctx) rfl]
  simp only [hctx, hd, hb]
  have hmap : ∀ (l : List (Param .impure)) (ts : List RTy),
      l.mapM (fun p => rtyOf p.type) = .ok ts →
      (l.mapM fun p => sigOf.liftExcept (rtyOf p.type)) ctx fs ms = .ok ((ts, fs), ms) := by
    intro l
    induction l with
    | nil => intro ts h; simp only [List.mapM_nil] at h; cases h; rfl
    | cons p l ih =>
      intro ts h
      rw [List.mapM_cons] at h
      cases hp : rtyOf p.type with
      | error e => rw [hp] at h; cases h
      | ok t =>
        rw [hp] at h
        simp only [bind, Except.bind] at h
        cases hl : l.mapM (fun p => rtyOf p.type) with
        | error e => rw [hl] at h; cases h
        | ok ts' =>
          rw [hl] at h
          simp only [bind, Except.bind, Except.ok.injEq] at h
          cases h
          rw [List.mapM_cons]
          have h1 : sigOf.liftExcept (rtyOf p.type) ctx fs ms = .ok ((t, fs), ms) := by
            simp only [sigOf.liftExcept, hp]; rfl
          rw [run_bind_ok h1, run_bind_ok (ih ts' hl)]
          rfl
  rw [run_bind_ok (hmap _ ps hps)]
  have h1 : sigOf.liftExcept (rtyOf d.type) ctx fs ms = .ok ((rt, fs), ms) := by
    simp only [sigOf.liftExcept, hr]; rfl
  rw [run_bind_ok h1]; rfl

/-- `CallSpecT` holds for a name that has neither a declaration nor a builtin: λpure's call of it
    does not return. -/
theorem callSpecT_noPrim {R : RtCtx} {Pg : IProg} {call : CallOracle} {g : Name}
    (hd : Pg.decl? g = none) (hp : Pg.prim? g = none) (ps : List RTy) (rt : RTy) (n : Nat) :
    CallSpecT R Pg call g ps rt n := by
  intro m vs args w _ _ hcd
  cases n with
  | zero => simp [callDecl] at hcd
  | succ n => simp [callDecl, hd, hp] at hcd

theorem sigOf_runF {Pg : IProg} {f : Name} {d : Decl .impure} {ps : List RTy} {rt : RTy}
    (hctx : ctx.prog = Pg) (hs : FSig Pg f d ps rt) (fs : FnState) (ms : ModState) :
    sigOf f ctx fs ms = .ok (((ps, rt), fs), ms) := by
  rcases hs with hs | ⟨hd, -, hb⟩
  · exact sigOf_runT hctx hs fs ms
  · unfold sigOf
    rw [run_bind_ok (g := (MonadReader.read : GenM FnCtx)) (a := ctx) rfl]
    simp only [hctx, hd, hb]
    rfl

/-- At any signature: `let x := fap f ys` at a binder of representation `rt`, for a callee
    whose parameters have the representations `ps` and whose result has the representation `rt`,
    under the specification of the callee at the fuels below the fuel of the `let`. -/
theorem sim_fapT {R : RtCtx} {Pg : IProg} {kf : Nat} {ρ : IEnv} {env : Compiler.Env}
    {w : IVal} {n₀ : Nat} {regs₀ : Regs} {m₀ : MemoryState} {f : Name}
    {args : Array (Arg .impure)} {d : Decl .impure} {ps : List RTy} {rt : RTy}
    (hty : ∀ p ∈ args.toList.zip ps, ArgTy env p.1 p.2) (hctx : ctx.prog = Pg)
    (hsig : FSig Pg f d ps rt) (hlen : args.size = ps.length)
    (hcs : ∀ k, k < kf → CallSpecT R Pg call f ps rt k) :
    Triple ctx T call (genLet env (.fap f args) rt)
      (fun n regs m => SemPre R Pg kf ρ env (.fap f args) w n₀ regs₀ m₀ n regs m ∧
        NamesBelow env n₀ ∧ RhoFC ρ)
      (LetPost R n₀ regs₀ m₀ rt w) := by
  simp only [genLet]
  refine Triple.bind_det (sigOf_runF hctx hsig) ?_
  have hlen' : (ps.length != args.size) = false := by simp [hlen]
  simp only [hlen', Bool.false_eq_true, ite_false, coerce_self, pure_bind]
  have hlmap : (args.toList.zip ps).map (·.1) = args.toList :=
    List.map_fst_zip (by simp [hlen])
  have hlsnd : (args.toList.zip ps).map (·.2) = ps :=
    List.map_snd_zip (by simp [hlen])
  let Fr : List IVal × Nat → Prop := fun X =>
    callDecl Pg X.2 f X.1 = .ok w ∧ kf = X.2 + 1 ∧ HeapInv m₀ ∧ X.1.length = args.size
  refine Triple.bind (Triple.conseq (Triple.exists (ι := List IVal × Nat) fun X =>
      Triple.by_cases (P := fun n r m => n = n₀ ∧ r = regs₀ ∧ m = m₀ ∧ n₀ ≤ n₀ ∧
          AgreeBelow n₀ regs₀ regs₀)
        (Q := fun names n r m => ArgsPostT R m₀ X.1 n₀ regs₀ ((args.toList.zip ps).map (·.2))
          names n r m ∧ Fr X)
        ((VarState R m₀ env ρ regs₀ ∧ NamesBelow env n₀ ∧ RhoFC ρ ∧
          ((args.toList.zip ps).map (·.1)).mapM (argVal ρ) = .ok X.1) ∧ Fr X)
        (fun hS => Triple.conseq (Triple.frame (Fr X) (argsList_specT hS.1.1 hS.1.2.1
            hS.1.2.2.1 _ X.1 n₀ regs₀ hS.1.2.2.2 hty)) (fun n r m h => ⟨h, hS.2⟩)
          (fun _ _ _ _ h => h))
        (argsList_shapeT _ _ hty)) ?_ (fun _ _ _ _ h => h)) fun names => ?_
  · rintro n regs m ⟨⟨rfl, rfl, rfl, hvs, hinv, hsrc⟩, hnb, hfc⟩
    obtain ⟨kf', vs, rfl, hargs, hcd⟩ := evalLet_fap hsrc
    refine ⟨(vs, kf'), ⟨rfl, rfl, rfl, Nat.le_refl _, AgreeBelow.refl _ _⟩,
      ⟨hvs, hnb, hfc, ?_⟩, hcd, rfl, hinv, (argVals_get hargs).1⟩
    rw [hlmap]; exact hargs
  · have hadd : ∀ Q : Unit → Nat → Regs → MemoryState → Prop,
        Triple ctx T call (addRef f) (Q ()) Q := fun Q => by
      unfold addRef; exact Triple.modifyMod _ Q
    refine Triple.conseq (Triple.bind (hadd _) fun _ => Triple.bind (Triple.fresh _) fun x =>
      Triple.bind (Triple.emit _ _) fun _ => Triple.pure x (LetPost R n₀ regs₀ m₀ rt w)) ?_
      (fun _ _ _ _ h => h)
    rintro n regs m ⟨⟨vs, kf'⟩, ⟨hmeq, hn0, hag, hnl, hnames⟩, hcd, hkf, hinv, hvsl⟩
    rw [hmeq]
    have hvl : vs.length = names.length := by
      rw [hnl, hvsl, hlsnd, hlen]
    obtain ⟨rvs, hm, hrl⟩ := regs_mapMT (regs := regs) (R := R) (m := m₀) names vs
      ((args.toList.zip ps).map (·.2)) hvl.symm (by rw [hnl] at *; omega)
      (fun j h1 h2 h3 => (hnames j h1 (by omega) (by omega)).2.2)
    simp only [execOp, hm]
    rw [hlsnd] at hrl
    refine (hcs kf' (by omega) m₀ vs rvs w hinv hrl hcd).bind
      fun r ⟨hext, hinv', rv, hr, hrel⟩ => ?_
    rw [hr]
    refine OkOrFail.ok ⟨by omega, oldName_new digitFree_v, ?_, hext, hinv', rv,
      Regs.set_same _ _ _, hrel⟩
    exact hag.trans (AgreeBelow.set digitFree_v hn0 _)

end PureVeir.Proof
