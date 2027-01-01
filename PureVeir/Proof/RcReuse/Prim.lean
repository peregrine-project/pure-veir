module

public import PureVeir.Proof.RcReuse.RulesB
public import PureVeir.Proof.RcMain.JoinP
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory
import all Veir.Data.LLVM.Int.Basic
import all Lean.Compiler.LCNF.Basic

/-!
# The rules of primitives and of join points with parameters without leaks,
with borrowed variables

The text of the rules of the leak-freedom development, with the invariant of `Inv.lean`.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Live.Reu

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {ctx : FnCtx} {T : MTy → TypeAttr} {call : CallOracle} {Φ : List MBlock → Prop} [LiveB] [BorB] [CntBound]

omit [CntBound] in
/-- The registers of the arguments (`regs_mapM_var`), for variables that can be read. -/
theorem regs_mapM_varA {R : RtCtx} {O : List FVarId} {m₀ : MemoryState} {env : Compiler.Env} {ρ : IEnv}
    {regs : Regs} (hvs : VarState R O m₀ env ρ regs) :
    ∀ {xs : List FVarId} {ps : List RTy} {names : List MArg} {vs : List IVal},
      (∀ x ∈ xs, Acc O env x) → xs.length = ps.length →
      ListRel (fun (z : FVarId × RTy) (a : MArg) => env.vars[z.1]? = some (a.1, z.2)) (xs.zip ps) names →
      ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) xs vs →
      ∃ rvs, names.mapM (fun a => regs a.1) = some rvs ∧ RvListT R m₀ ps vs rvs
  | [], [], [], [], _, _, .nil, .nil => ⟨[], rfl, rfl, rfl, fun j h1 => absurd h1 (by simp)⟩
  | x :: xs, t :: ps, a :: names, v :: vs, hA, hl, .cons hq hqs, .cons hv hvs' => by
    obtain ⟨rvs, hm, hlen, htl, hr⟩ := regs_mapM_varA hvs (fun z hz => hA z (List.mem_cons_of_mem _ hz))
      (by simpa using hl) hqs hvs'
    obtain ⟨s, t', rv, hs, hrv, hrel⟩ := hvs.old x v (hA x List.mem_cons_self) hv.1 hv.2
    have hq' : env.vars[x]? = some (a.1, t) := hq
    rw [hq'] at hs; cases hs
    refine ⟨rv :: rvs, ?_, by simp [hlen], by simp [htl], fun j h1 h2 h3 => ?_⟩
    · simp only [List.mapM_cons, hrv, hm]; rfl
    · cases j with
      | zero => exact hrel
      | succ j => exact hr j (by simpa using h1) (by simpa using h2) (by simpa using h3)

/-- The state after the code of a builtin call: the invariant on a view that extends the one before
    (with the registers `regs₀` of before), and the result register `r` holds the immediate value. -/
def PrimMid (R : RtCtx) (M : MemoryState) (U : List CEnt) (env : Compiler.Env) (ρ : IEnv)
    (O V : List FVarId) (W : List (FVarId × Nat)) (Tx : List Nat) (B : Nat) (rt : RTy) (w : IVal) (n₀ : Nat) (regs₀ : Regs) :
    String → Nat → Regs → MemoryState → Prop :=
  fun r n regs m => n₀ ≤ n ∧ OldName n r ∧ AgreeBelow n₀ regs₀ regs ∧ NamesBelow env n₀ ∧
    ∃ (L Bw : List Nat) (m₀ m₀' : MemoryState) (D : List Nat) (G K : List CEnt) (rv : RuntimeValue),
      ListRel (VarAddr env regs₀) O L ∧ ListRel (VarAddr env regs₀) V Bw ∧
      CountViewD (U.map CEnt.a) D m₀' m ∧ HeapInv m₀' ∧ VS R M O V W env ρ regs₀ K G m₀' ∧
      Extends m₀ m₀' ∧ CHeap K U m G (L ++ Tx) ∧ CClosed G (L ++ Tx) ∧
      total G (L ++ Tx) + B < CntBound.W ∧ (∀ p ∈ Bw, p % 2 = 1 ∨ p ∈ (L ++ Tx) ++ G.flatMap CEnt.ws) ∧
      regs r = some rv ∧ ImmRv R m₀ rt w rv

/-- **The code of a builtin call under the counted heap**: the invariant is kept, and the result
    register holds the immediate value of the call. -/
theorem genLet_prim_spec {R : RtCtx} [NoKinds R] {Pg : IProg} {M : MemoryState} {U : List CEnt}
    {env : Compiler.Env} {ρ : IEnv} {O V : List FVarId} {W : List (FVarId × Nat)} {Tx : List Nat} {B : Nat} {f : Name}
    {args : Array (Arg .impure)} {xs : List FVarId} {vs : List IVal} {ps : List RTy} {rt : RTy}
    {w : IVal} (hprog : ctx.prog = Pg) (hargs : args.toList = xs.map Arg.fvar)
    (hxt : ListRel (fun x t => ∃ q, env.vars[x]? = some (q, t)) xs ps)
    (hxv : ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) xs vs)
    (hacc : ∀ x ∈ xs, Acc (O ++ V) env x)
    (hsig : PrimSig Pg f ps rt) (hspec : PrimSpecC R Pg call f ps rt)
    (hcall : ∃ n, callDecl Pg n f vs = .ok w) (n₀ : Nat) (regs₀ : Regs) (m₁ : MemoryState) :
    Triple ctx T call (genLet env (.fap f args) rt)
      (fun n r m => (n = n₀ ∧ r = regs₀ ∧ m = m₁) ∧ CntPre R M U env ρ O V W Tx B [] n₀ regs₀ m₁)
      (PrimMid R M U env ρ O V W Tx B rt w n₀ regs₀) := by
  have hxl : xs.length = ps.length := listRel_length hxt
  have hasz : args.size = ps.length := by
    rw [← Array.length_toList, hargs, List.length_map, hxl]
  simp only [genLet]
  refine Triple.bind_det (sigOf_runF (d := default) hprog (.inr hsig)) ?_
  have hlen' : (ps.length != args.size) = false := by simp [hasz]
  simp only [hlen', Bool.false_eq_true, ite_false, coerce_self]
  rw [hargs]
  refine Triple.conseq (Triple.bind (Triple.frame (CntPre R M U env ρ O V W Tx B [] n₀ regs₀ m₁)
      (argsVar_spec (n₀ := n₀) (regs₀ := regs₀) (m₁ := m₁) xs ps hxt)) fun names => ?_)
    (fun n r m h => h) (fun _ _ _ _ h => h)
  have hadd : ∀ Q : Unit → Nat → Regs → MemoryState → Prop,
      Triple ctx T call (addRef f) (Q ()) Q := fun Q => by
    unfold addRef; exact Triple.modifyMod _ Q
  refine Triple.conseq (Triple.bind (hadd _) fun _ => Triple.bind (Triple.fresh _) fun x =>
    Triple.bind (Triple.emit _ _) fun _ => Triple.pure x _) ?_ (fun _ _ _ _ h => h)
  rintro n regs m ⟨⟨rfl, rfl, rfl, hqs⟩, hnb, L, Bw, hL, hV, m₀, D, G, K, hv, hinv, hvs, hch, hcl, hbud, hBw⟩
  obtain ⟨rvs, hm, hrl⟩ := regs_mapM_varA hvs.1 hacc hxl hqs hxv
  simp only [execOp, hm]
  refine (hspec m m₀ vs rvs w hrl hcall).bind fun res ⟨⟨m₂, hmem, hq⟩, rv, hr2, himm⟩ => ?_
  obtain ⟨m', rs⟩ := res
  simp only at hmem hr2
  subst hmem hr2
  obtain ⟨m₀', D', hv', hinv', hext⟩ := primView hch.toCHeap hv hinv hq m.depth
  refine OkOrFail.ok ⟨by omega, oldName_new digitFree_v, AgreeBelow.set digitFree_v (Nat.le_refl _) _,
    hnb, L, Bw, m₀, m₀', D', G, K, rv, hL, hV, hv', hinv',
    hvs.ext hv (fun e he => ⟨_, hch.obj e he⟩) hnb hext, hext,
    hch.primFrame hq _, hcl, hbud, hBw, Regs.set_same _ _ _, himm⟩

/-- **A builtin call with an object result under the counted heap**: `let y := g xs`; the arguments
    are read, not consumed; the result is a box, owned by `y`. -/
theorem sim_primO_cntJ {R : RtCtx} [NoKinds R] {Pg : IProg} {M : MemoryState} {U : List CEnt}
    {env : Compiler.Env} {ρ : IEnv} {O V : List FVarId} {W : List (FVarId × Nat)} {Tx : List Nat} {B : Nat}
    {d : LetDecl .impure} {k : Code .impure} {f : Name} {args : Array (Arg .impure)}
    {xs : List FVarId} {vs : List IVal} {ps : List RTy} {w : IVal}
    (hprog : ctx.prog = Pg) (hloop : ctx.loop = none) (hval : d.value = .fap f args)
    (hty : rtyOf d.type = .ok .obj) (hargs : args.toList = xs.map Arg.fvar)
    (hxt : ListRel (fun x t => ∃ q, env.vars[x]? = some (q, t)) xs ps)
    (hxv : ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) xs vs)
    (hacc : ∀ x ∈ xs, Acc (O ++ V) env x)
    (hsig : PrimSig Pg f ps .obj) (hspec : PrimSpecC R Pg call f ps .obj)
    (hcall : ∃ n, callDecl Pg n f vs = .ok w)
    (hyO : d.fvarId ∉ O) (hyV : d.fvarId ∉ V) (hyY : d.fvarId ∉ BorB.Y) (hyW : d.fvarId ∉ W.map Prod.fst) (hB : 1 ≤ B)
    {Q : RuntimeValue → MemoryState → Prop}
    (ihk : ∀ r, CTripleJ ctx T call Φ (genCode { env with vars := env.vars.insert d.fvarId (r, .obj) } k)
      (CntPreE R M { env with vars := env.vars.insert d.fvarId (r, .obj) } ((d.fvarId, w) :: ρ)
        (d.fvarId :: O) V W Tx (B - 1)) Q) :
    CTripleJ ctx T call Φ (genCode env (.let d k)) (CntPre R M U env ρ O V W Tx B) Q := by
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
      (Pi := fun i bs n r m => n = i.1 ∧ r = i.2.1 ∧ m = i.2.2 ∧ CntPre R M U env ρ O V W Tx B bs n r m)
      (Q := fun _ => Q) (fun i => ?_)
      (fun bs n r m h => ⟨(n, r, m), ⟨rfl, rfl, rfl, h⟩, fun _ _ h => h⟩)
    obtain ⟨n₀, regs₀, m₁⟩ := i
    refine CTripleJ.bind (Q' := fun _ => PrimMid R M U env ρ O V W Tx B .obj w n₀ regs₀) (fun bs => ?_)
      fun r => ?_
    · rw [hval]
      exact Triple.conseq (genLet_prim_spec (M := M) (U := U) (O := O) (V := V) (W := W) (Tx := Tx) (B := B)
        hprog hargs hxt hxv hacc hsig hspec hcall n₀ regs₀ m₁)
        (fun n r m ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2, h3⟩, by subst h1 h2 h3; exact h4⟩) (fun _ _ _ _ h => h)
    · rw [hval]
      refine CTripleJ.conseq (ihk r) ?_ (fun _ _ h => h)
      rintro bs n regs m ⟨hle, hold, hag, hnb, L, Bw, m₀, m₀', D, G, K, rv, hO, hV, hv, hinv, hvs, hext, hch,
        hcl, hbud, hBw, hr, kb, hkb, rfl, rfl⟩
      have hbl := boxWord_lt hkb
      have hodd : boxWord kb % 2 = 1 := by unfold boxWord; omega
      have hrel : Rv R m₀' .obj (.num kb) (.addr (.val (ptrAt (boxWord kb)))) := rv_box hkb
      refine ⟨U, namesBelow_let hnb hle hold, boxWord kb :: L, Bw,
        .cons ⟨r, by simp, hr, hbl⟩ (listRel_imp_mem hO fun z hz q h => h.let (hyO' z hz) hnb hag),
        listRel_imp_mem hV fun z hz q h => h.let (hyV' z hz) hnb hag, m₀', D, G, K, hv, hinv,
        hvs.let hv (fun e he => ⟨_, hch.obj e he⟩) hnb (Extends.refl _) hag hr hrel hyY hyW (fun _ h => h),
        hch.cons_odd hodd, ?_, ?_, ?_⟩
      · intro q hq
        rcases List.mem_append.mp hq with hq | hq
        · rcases List.mem_cons.mp hq with rfl | hq
          · exact .inl hodd
          · exact hcl q (List.mem_append_left _ hq)
        · exact hcl q (List.mem_append_right _ hq)
      · have : total G (boxWord kb :: (L ++ Tx)) = total G (L ++ Tx) + 1 := by
          simp only [total, List.length_cons]; omega
        change total G (boxWord kb :: (L ++ Tx)) + (B - 1) < CntBound.W
        rw [this]; omega
      · intro q hq
        rcases hBw q hq with h1 | h1
        · exact .inl h1
        · rcases List.mem_append.mp h1 with h2 | h2
          · exact .inr (List.mem_append_left _ (List.mem_cons_of_mem _ h2))
          · exact .inr (List.mem_append_right _ h2)

/-- **A builtin call with a scalar result under the counted heap**: `y` is not a reference. -/
theorem sim_primS_cntJ {R : RtCtx} [NoKinds R] {Pg : IProg} {M : MemoryState} {U : List CEnt}
    {env : Compiler.Env} {ρ : IEnv} {O V : List FVarId} {W : List (FVarId × Nat)} {Tx : List Nat} {B wd : Nat}
    {d : LetDecl .impure} {k : Code .impure} {f : Name} {args : Array (Arg .impure)}
    {xs : List FVarId} {vs : List IVal} {ps : List RTy} {w : IVal}
    (hprog : ctx.prog = Pg) (hloop : ctx.loop = none) (hval : d.value = .fap f args)
    (hty : rtyOf d.type = .ok (.u wd)) (hargs : args.toList = xs.map Arg.fvar)
    (hxt : ListRel (fun x t => ∃ q, env.vars[x]? = some (q, t)) xs ps)
    (hxv : ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) xs vs)
    (hacc : ∀ x ∈ xs, Acc (O ++ V) env x)
    (hsig : PrimSig Pg f ps (.u wd)) (hspec : PrimSpecC R Pg call f ps (.u wd))
    (hcall : ∃ n, callDecl Pg n f vs = .ok w)
    (hyO : d.fvarId ∉ O) (hyV : d.fvarId ∉ V) (hyY : d.fvarId ∉ BorB.Y) (hyW : d.fvarId ∉ W.map Prod.fst)
    {Q : RuntimeValue → MemoryState → Prop}
    (ihk : ∀ r, CTripleJ ctx T call Φ (genCode { env with vars := env.vars.insert d.fvarId (r, .u wd) } k)
      (CntPreE R M { env with vars := env.vars.insert d.fvarId (r, .u wd) } ((d.fvarId, w) :: ρ)
        O V W Tx B) Q) :
    CTripleJ ctx T call Φ (genCode env (.let d k)) (CntPre R M U env ρ O V W Tx B) Q := by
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
      (Pi := fun i bs n r m => n = i.1 ∧ r = i.2.1 ∧ m = i.2.2 ∧ CntPre R M U env ρ O V W Tx B bs n r m)
      (Q := fun _ => Q) (fun i => ?_)
      (fun bs n r m h => ⟨(n, r, m), ⟨rfl, rfl, rfl, h⟩, fun _ _ h => h⟩)
    obtain ⟨n₀, regs₀, m₁⟩ := i
    refine CTripleJ.bind (Q' := fun _ => PrimMid R M U env ρ O V W Tx B (.u wd) w n₀ regs₀) (fun bs => ?_)
      fun r => ?_
    · rw [hval]
      exact Triple.conseq (genLet_prim_spec (M := M) (U := U) (O := O) (V := V) (W := W) (Tx := Tx) (B := B)
        hprog hargs hxt hxv hacc hsig hspec hcall n₀ regs₀ m₁)
        (fun n r m ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2, h3⟩, by subst h1 h2 h3; exact h4⟩) (fun _ _ _ _ h => h)
    · rw [hval]
      refine CTripleJ.conseq (ihk r) ?_ (fun _ _ h => h)
      rintro bs n regs m ⟨hle, hold, hag, hnb, L, Bw, m₀, m₀', D, G, K, rv, hO, hV, hv, hinv, hvs, hext, hch,
        hcl, hbud, hBw, hr, -, hrel⟩
      exact ⟨U, namesBelow_let hnb hle hold, L, Bw,
        listRel_imp_mem hO fun z hz q h => h.let (hyO' z hz) hnb hag,
        listRel_imp_mem hV fun z hz q h => h.let (hyV' z hz) hnb hag, m₀', D, G, K, hv, hinv,
        (hvs.let hv (fun e he => ⟨_, hch.obj e he⟩) hnb (Extends.refl _) hag hr (Rv_mono_ext hext hrel) hyY hyW
          (fun _ h => h)).dropO, hch, hcl, hbud, hBw⟩

/-- **`cases` on an object under the counted heap, for a value with a known tag**: as
    `sim_cases_cntJ`, for any first-class value `v` whose representation has the tag `t`. -/
theorem sim_casesG_cntJ {sg8 : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
    {R : RtCtx} [NoKinds R] {M : MemoryState} {U : List CEnt} {env : Compiler.Env} {ρ : IEnv} {O V : List FVarId} {W : List (FVarId × Nat)}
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
        (fun bs n regs m => CntPre R M U env ρ O V W Tx B bs n regs m ∧ cs.alts[j].getCode = code₀) Q) :
    CTripleJ ctx T call Φ (genCode env (.cases cs)) (CntPre R M U env ρ O V W Tx B) Q := by
  rw [genCode_cases]
  refine CTripleJ.bind_var fun st hst => ?_
  obtain ⟨p, t'⟩ := st
  rw [hq] at hst
  obtain ⟨rfl, rfl⟩ : q = p ∧ RTy.obj = t' := by simpa using hst
  refine CTripleJ.conseq (objCases_specJ (genCode env) cs q hw
    (fun code bs n regs m => CntPre R M U env ρ O V W Tx B bs n regs m ∧ code = code₀) Q
    halts hT8) ?_ (fun _ _ h => h)
  rintro bs n regs m hpre
  obtain ⟨hnb, hinvC⟩ := id hpre
  obtain ⟨L, Bw, hO, hV, m₀, D, G, K, hv, hinv, hvs, hch, hcl, hb, hBw⟩ := id hinvC
  obtain ⟨a, hpref, hpx⟩ : ∃ a, (a ∈ L ++ Tx ∨ a ∈ Bw) ∧ VarAddr env regs cs.discr a := by
    rcases hacc with hxa | hxa
    · obtain ⟨p, hp, hr⟩ := forall₂_mem hO hxa; exact ⟨p, .inl (List.mem_append_left _ hp), hr⟩
    · obtain ⟨p, hp, hr⟩ := forall₂_mem hV hxa; exact ⟨p, .inr hp, hr⟩
  obtain ⟨q', hq', hrq, halt'⟩ := hpx
  rw [hq] at hq'; cases hq'
  obtain ⟨s, t', rv, hs, hr, hrel⟩ := hvs.1 cs.discr _ (hvs.acc hacc) hx hfc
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

omit [CntBound] in
/-- A new variable at a register that is set. -/
theorem varState_insertA {R : RtCtx} {O : List FVarId} {m : MemoryState} {env : Compiler.Env} {ρ : IEnv}
    {regs : Regs} {x : FVarId} {v : IVal} {s : String} {t : RTy} {rv : RuntimeValue}
    (h : VarState R O m env ρ regs) (hr : regs s = some rv) (hrel : Rv R m t v rv) (hyY : x ∉ BorB.Y) :
    VarState R (x :: O) m { env with vars := env.vars.insert x (s, t) } ((x, v) :: ρ) regs := by
  refine ⟨fun y w hacc hy hw => ?_, fun y hy a ⟨q, h1, h2, h3⟩ => ?_⟩
  · rw [IEnv.find?_cons] at hy
    by_cases hxy : x = y
    · subst hxy
      simp only [beq_self_eq_true, ite_true, Option.some.injEq] at hy
      subst hy
      exact ⟨s, t, rv, by simp, hr, hrel⟩
    · have hne : (x == y) = false := by simpa using hxy
      simp only [hne, Bool.false_eq_true, ite_false] at hy
      have hacc' : Acc O env y := by
        rcases hacc with h1 | h1 | ⟨q, t, h1, h2⟩
        · exact .inl ((List.mem_cons.mp h1).resolve_left (Ne.symm hxy))
        · exact .inr (.inl h1)
        · refine .inr (.inr ⟨q, t, ?_, h2⟩)
          simpa [Std.HashMap.getElem?_insert, hne] using h1
      obtain ⟨s', t', rv', h1, h2, h3⟩ := h.old y w hacc' hy hw
      exact ⟨s', t', rv', by simpa [Std.HashMap.getElem?_insert, hne] using h1, h2, h3⟩
  · have hne : (x == y) = false := by
      have : x ≠ y := fun h => hyY (h ▸ hy)
      simpa using this
    exact h.held y hy a ⟨q, by simpa [Std.HashMap.getElem?_insert, hne] using h1, h2, h3⟩

omit [CntBound] in
/-- The parameters of a join point (`varState_paramsT`), which become owned. -/
theorem varState_paramsA {R : RtCtx} {m : MemoryState} {regs : Regs} :
    ∀ (ps : List (Param .impure)) (names : List String) (tys : List RTy) (vs : List IVal)
      (rvs : List RuntimeValue), names.length = ps.length → tys.length = ps.length →
      vs.length = ps.length → rvs.length = ps.length →
      (∀ j (h : j < ps.length), ∃ s rv t, names[j]? = some s ∧ rvs[j]? = some rv ∧ tys[j]? = some t ∧
        regs s = some rv ∧ ∃ v, vs[j]? = some v ∧ Rv R m t v rv) → (∀ p ∈ ps, p.fvarId ∉ BorB.Y) →
      ∀ (M : Std.HashMap FVarId (String × RTy)) (ρacc : IEnv) (O : List FVarId),
        VarState R O m { vars := M } ρacc regs →
        VarState R (ps.map (·.fvarId) ++ O) m { vars := foldVars (ps.zip (names.zip tys)) M }
          (((ps.map (·.fvarId)).zip vs).reverse ++ ρacc) regs
  | [], _, _, _, _, _, _, _, _, _, _, M, ρacc, O, h => by simpa [foldVars] using h
  | p :: ps, s :: names, t :: tys, v :: vs, rv :: rvs, hn, ht, hv, hr, hj, hY, M, ρacc, O, h => by
    obtain ⟨s', rv', t', hs', hrv', ht', hreg, v', hv', hrel⟩ := hj 0 (by simp)
    simp at hs' hrv' hv' ht'
    subst hs' hrv' hv' ht'
    have h1 : VarState R (p.fvarId :: O) m { vars := M.insert p.fvarId (s, t) } ((p.fvarId, v) :: ρacc) regs :=
      varState_insertA (env := { vars := M }) h hreg hrel (hY p List.mem_cons_self)
    have := varState_paramsA ps names tys vs rvs (by simpa using hn) (by simpa using ht)
      (by simpa using hv) (by simpa using hr)
      (fun j hj' => by simpa using hj (j + 1) (by simpa using hj'))
      (fun q hq => hY q (List.mem_cons_of_mem _ hq)) _ _ _ h1
    have h2 : VarState R ((p :: ps).map (·.fvarId) ++ O) m
        { vars := foldVars (ps.zip (names.zip tys)) (M.insert p.fvarId (s, t)) }
        (((ps.map (·.fvarId)).zip vs).reverse ++ (p.fvarId, v) :: ρacc) regs :=
      this.sub fun z hz => by
        simp only [List.map_cons, List.cons_append, List.mem_cons, List.mem_append] at hz ⊢
        rcases hz with h | h | h
        · exact .inr (.inl h)
        · exact .inl h
        · exact .inr (.inr h)
    simpa [foldVars, List.reverse_cons, List.append_assoc] using h2

/-- **The join-point rule under the counted heap**: `jp j xs := b; k`. The continuation `k` is
    derived with the join point added to the frame (its block behaves as `b`), the body `b` for
    every argument list with the precondition, with the owned free variables `own` and the
    parameters owned, the token variables `Wj`, the budget `Bj vs`. -/
theorem sim_jp_cntJ {R : RtCtx} [NoKinds R] {Pg : IProg} {M : MemoryState} {env : Compiler.Env} {ρ : IEnv}
    {O V : List FVarId} {W : List (FVarId × Nat)} {Tx : List Nat} {B Bk : Nat} {Js : List JpR} {d : FunDecl .impure}
    {k : Code .impure} {ps : List RTy} {own : List FVarId} {Wj : List (FVarId × Nat)} {Bj : List IVal → Nat}
    {Pre : List IVal → Prop}
    (hps : d.params.toList.mapM (fun p => rtyOf p.type) = .ok ps) (hpo : ∀ t ∈ ps, t = .obj)
    (hnd : (jpParams d).Nodup) (hown : ∀ z ∈ own, z ∉ jpParams d) (hownW : ∀ w ∈ Wj, w.1 ∉ jpParams d)
    (hjY : ∀ y ∈ BorB.Y, y ∉ jpParams d)
    (ihk : ∀ l : String, CTripleJ ctx T call
      (JpsOK R Pg M Tx T call ((⟨⟨d.fvarId, l, env, ρ, jpParams d, d.value, own, Bj, Pre⟩, Wj⟩ : JpR) :: Js))
      (genCode { env with jps := env.jps.insert d.fvarId (l, ps) } k)
      (CntPreE R M { env with jps := env.jps.insert d.fvarId (l, ps) }
        ((d.fvarId, .jp ρ (jpParams d) d.value) :: ρ) O V W Tx (B + Bk))
      (fun rv m => ∃ w, (∃ kf, evalCode Pg kf ((d.fvarId, .jp ρ (jpParams d) d.value) :: ρ) k = .ok w) ∧
        CntPostE R BorB.K0 BorB.G0 BorB.T0 M Tx Bk w rv m))
    (ihb : ∀ (names : List String) (vs : List IVal) (Bk' : Nat), names.length = d.params.size → Pre vs →
      CTripleJ ctx T call (JpsOK R Pg M Tx T call Js)
        (genCode { env with vars := foldVars (d.params.toList.zip (names.zip ps)) env.vars } d.value)
        (CntPreE R M { env with vars := foldVars (d.params.toList.zip (names.zip ps)) env.vars }
          (bindParams ρ (jpParams d) vs) (jpParams d ++ own) [] Wj Tx (Bj vs + Bk'))
        (fun rv m => ∃ w, (∃ kf, evalCode Pg kf (bindParams ρ (jpParams d) vs) d.value = .ok w) ∧
          CntPostE R BorB.K0 BorB.G0 BorB.T0 M Tx Bk' w rv m)) :
    CTripleJ ctx T call (JpsOK R Pg M Tx T call Js) (genCode env (.jp d k))
      (CntPreE R M env ρ O V W Tx (B + Bk))
      (fun rv m => ∃ w, (∃ kf, evalCode Pg kf ρ (.jp d k) = .ok w) ∧ CntPostE R BorB.K0 BorB.G0 BorB.T0 M Tx Bk w rv m) := by
  intro fs ms fs' ms' h
  rw [genCode] at h
  obtain ⟨l, fs1, ms1, hl, h⟩ := GenM.bind_ok h
  rw [fresh_run] at hl; cases hl
  obtain ⟨ps0, fs1', ms1', hpsr, h⟩ := GenM.bind_ok h
  rw [mapM_rty_runT _ _ hps] at hpsr; cases hpsr
  obtain ⟨u, fs2, ms2, hk, h⟩ := GenM.bind_ok h
  obtain ⟨names, fs3, ms3, hn, h⟩ := GenM.bind_ok h
  rw [mapM_fresh_run] at hn; cases hn
  obtain ⟨u', fs4, ms4, hsb, h⟩ := GenM.bind_ok h
  rw [startBlock_run] at hsb; cases hsb
  let len := d.params.toList.length
  have hpl : ps.length = len := mapM_rtyOf_length _ _ hps
  let l := "jp" ++ toString fs.next
  let pnames := (List.range' fs2.next len).map (nm "p")
  let envB : Compiler.Env := { env with vars := foldVars (d.params.toList.zip (pnames.zip ps)) env.vars }
  obtain ⟨hnK, newK, termK, moreK, hbK, hlK, hsemK⟩ := ihk l _ _ _ _ hk
  have hpn : pnames.length = d.params.size := by simp [pnames, len]
  obtain ⟨hnB, newB, termB, moreB, hbB, hlB, -⟩ :=
    (genCode_struct (ctx := ctx) (T := T) (call := call) (fun _ _ => True) _ _) _ _ _ _ h
  let jpB : MBlock := MBlock.mk l (pnames.zip (ps.map RTy.mty)) (#[] ++ newB.toArray) termB
  have hlenp : pnames.length = len := by simp [pnames]
  refine ⟨?_, newK, termK, moreK ++ jpB :: moreB, ?_, ?_, ?_⟩
  · simp only at hnK hnB ⊢; omega
  · rw [hbB]; simp only at hbK ⊢; rw [hbK]; simp [closeBlock, jpB, l, pnames, len]
  · simp only at hnK hlK hnB hlB ⊢
    have h1 : LabelsIn fs.next (fs.next + 1) [jpB] :=
      ⟨by simp, fun b hb => by simp only [List.mem_singleton] at hb; subst hb; exact newName_fresh digitFree_jp _⟩
    have := (h1.append hlK (Nat.le_refl _) (Nat.le_succ _) hnK).append hlB (by omega) (by omega) hnB
    refine this.perm ?_
    have := (List.perm_middle (a := jpB) (l₁ := moreK) (l₂ := moreB)).symm
    simpa using this
  · intro bs hres regs m hp f
    obtain ⟨hΦ, U, hnb, hinv⟩ := hp
    have hresK : Resolves bs moreK := hres.append_left
    have hjpB : blockOf bs l = some jpB := hres jpB (by simp)
    have hresB : Resolves bs moreB := fun b hb => hres b (by simp [hb])
    have hnK' : fs.next + 1 ≤ fs2.next := hnK
    refine (hsemK bs hresK regs m ⟨?_, U, hnb.mono (Nat.le_succ _), CntInv.jp (env := env) (env' := { env with jps := env.jps.insert d.fvarId (l, ps) }) rfl hinv⟩ f).mono ?_
    · intro s hs
      rcases List.mem_cons.1 hs with rfl | hs
      · have hpl' : ps.length = d.params.size := by simpa [len] using hpl
        refine ⟨jpB, hjpB, by simp [jpB, pnames, jpParams, len, hpl'], ?_⟩
        intro regs' m' vs rvs Bk' hentry regs'' hbind f'
        obtain ⟨hpre, hxl, U', La, L, rfl, hLa, hL, hmem⟩ := hentry
        obtain ⟨-, newB', termB', moreB', hbB', -, hsemB'⟩ := ihb pnames vs Bk' hpn hpre _ _ _ _ h
        obtain ⟨rfl, rfl, rfl⟩ := closeBlock_inj (hbB.symm.trans hbB')
        have hops : jpB.ops.toList = newB := by simp [jpB]
        rw [hops]
        have hargl : jpB.args.length = (La.map fun a => RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩)).length :=
          bindInto_length hbind
        have hlr : La.length = len := by
          simp only [jpB, pnames, List.length_zip, List.length_map, List.length_range', hpl] at hargl
          omega
        have hlv : vs.length = len := by
          rw [← hxl]; simp [jpParams, len]
        obtain ⟨hreg, hagB⟩ := bindInto_names regs' len fs2.next (ps.map RTy.mty) _ regs''
          (by simp [hpl]) hbind
        have hnbB : NamesBelow envB (fs2.next + len) :=
          namesBelow_foldVars (n := fs2.next + len) (d.params.toList.zip (pnames.zip ps))
            env.vars (fun e he => by
              have he2 := (List.of_mem_zip (List.of_mem_zip he).2).1
              simp only [pnames, List.mem_map, List.mem_range'_1] at he2
              obtain ⟨c, hc, hce⟩ := he2
              rw [← hce]; exact ⟨"p", c, digitFree_p, by omega, rfl⟩)
            (hnb.mono (by omega))
        have hfst := jpParams_fst (d := d) (names := pnames) (ps := ps) (by simp [hlenp, len])
          (by simp [hpl, len])
        have hnd' : ((d.params.toList.zip (pnames.zip ps)).map (·.1.fvarId)).Nodup := by
          rw [hfst]; exact hnd
        -- the parameters' registers hold the arguments' addresses
        have hparams : ListRel (VarAddr envB regs'') (jpParams d) La := by
          refine listRel_of_get _ _ (by simp [jpParams, hlr, len]) fun i h1 h2 => ?_
          have hi : i < len := by simpa [jpParams, len] using h1
          have hmem2 : (d.params.toList[i]'(by simpa [len] using hi),
              (nm "p" (fs2.next + i), ps[i]'(by omega))) ∈ d.params.toList.zip (pnames.zip ps) := by
            apply List.mem_iff_getElem.mpr
            exact ⟨i, by simp [hpl, pnames, len]; omega, by simp [pnames, len]⟩
          have hget := foldVars_get _ env.vars hnd' _ hmem2
          refine ⟨nm "p" (fs2.next + i), ?_, ?_, hLa _ (List.getElem_mem h2)⟩
          · simp only [jpParams, List.getElem_map] at hget ⊢
            change (foldVars _ env.vars)[_]? = _
            rw [hget, hpo _ (List.getElem_mem _)]
          · rw [hreg i hi]; simp [List.getElem?_map, List.getElem?_eq_getElem h2]
        have hag0 : AgreeBelow fs2.next regs' regs'' := hagB
        -- the owned free variables: the same registers
        have hkeep : ∀ z ∉ jpParams d, ∀ p, VarAddr env regs' z p → VarAddr envB regs'' z p := by
          intro z hz p hp
          obtain ⟨q, hq, hr, hlt⟩ := hp
          have hzn : z ∉ (d.params.toList.zip (pnames.zip ps)).map (·.1.fvarId) := by
            rw [hfst]; exact hz
          refine ⟨q, ?_, ?_, hlt⟩
          · change (foldVars _ env.vars)[z]? = _
            rw [foldVars_get_not _ _ _ hzn]; exact hq
          · rw [hag0 q ((hnb z q .obj hq).mono (by omega))]; exact hr
        have hown' : ListRel (VarAddr envB regs'') own L :=
          listRel_imp_mem hL fun z hz p hp => hkeep z (hown z hz) p hp
        refine hsemB' bs hresB regs'' m' ⟨hΦ, U', ?_, La ++ L, [], ?_, .nil, ?_⟩ f'
        · show NamesBelow envB (fs2.next + len)
          exact hnbB
        · exact listRel_append hparams hown'
        · apply CMem.imp hmem
          intro K G m₀ hv
          obtain ⟨hvs0, hrv, hext, hglM, hK⟩ := hv
          refine ⟨?_, hext, hglM, hK.imp fun w hw a ha => hkeep w.1 (hownW w hw) a ha⟩
          have hnY : ∀ y ∈ BorB.Y, y ∉ (d.params.toList.zip (pnames.zip ps)).map (·.1.fvarId) := by
            intro y hy; rw [hfst]; exact hjY y hy
          have hvs1 : VarState R own m₀ { vars := env.vars } ρ regs'' :=
            (hvs0.mono (n := fs2.next) (hnb.mono (by omega)) (Extends.refl _) hag0).congr rfl
          have := varState_paramsA (R := R) (m := m₀) (regs := regs'') d.params.toList pnames ps vs
            (La.map fun a => RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩))
            (by simp [pnames, len]) (by rw [hpl]) (by rw [hlv]) (by simp [hlr, len])
            (fun i hi => by
              have hi' : i < La.length := by omega
              have hiv : i < vs.length := by omega
              have hit : i < ps.length := by omega
              refine ⟨nm "p" (fs2.next + i), (La.map fun a => RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩))[i]'(by simpa using hi'),
                ps[i], by
                  simp only [pnames, List.getElem?_map]
                  rw [List.getElem?_range' (by simpa [len] using hi)]; simp, by simp [hi'], by simp [hit], ?_,
                vs[i], by simp [hiv], ?_⟩
              · rw [hreg i hi]; simp [hi']
              · rw [hpo _ (List.getElem_mem _)]; exact hrv i hiv (by simpa using hi'))
            (fun p hp hy => hjY _ hy (List.mem_map.mpr ⟨p, hp, rfl⟩)) env.vars ρ own hvs1
          rw [List.append_nil]
          unfold bindParams jpParams
          exact this.congr rfl
      · exact hΦ s hs
    · rintro st ⟨w, ⟨kf, hkf⟩, hpost⟩
      exact ⟨w, ⟨kf + 1, by rw [evalCode_jp]; exact hkf⟩, hpost⟩

end PureVeir.Proof.RcMain.Live.Reu
