module

public import PureVeir.Proof.RcFree.Mem
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory
import all Veir.Data.LLVM.Int.Basic
import all Lean.Compiler.LCNF.Basic

/-!
# The rules of boxed literals, calls, jumps and scalar fields without leaks

The text of the rules of `RCJoinRules`, over the heap of `RcFree/Heap.lean`.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Free

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {ctx : FnCtx} {T : MTy → TypeAttr} {call : CallOracle} {Φ : List MBlock → Prop} [NumM] [LiveB]

theorem sim_boxLet_cntJ {R : RtCtx} {M : MemoryState} {U : List CEnt} {env : Compiler.Env}
    {ρ : IEnv} {O V : List FVarId} {Tx : List Nat} {B : Nat} {d : LetDecl .impure}
    {k : Code .impure} {v : IVal} {kb : Nat} (hkb : kb < 2 ^ 63)
    (hne : ∀ i a h, d.value ≠ .ctor i a h) (hnf : ∀ f a h, d.value ≠ .fap f a h)
    (hgl : genLet env d.value .obj = boxConst kb)
    (hrel : ∀ m, Rv R m .obj v (.addr (.val (ptrAt (boxWord kb)))))
    (hty : rtyOf d.type = .ok .obj) (hyO : d.fvarId ∉ O) (hyV : d.fvarId ∉ V) (hB : 1 ≤ B)
    {Q : RuntimeValue → MemoryState → Prop}
    (ihk : ∀ r, CTripleJ ctx T call Φ (genCode { env with vars := env.vars.insert d.fvarId (r, .obj) } k)
      (CntPreE R M { env with vars := env.vars.insert d.fvarId (r, .obj) } ((d.fvarId, v) :: ρ)
        (d.fvarId :: O) V Tx (B - 1)) Q) :
    CTripleJ ctx T call Φ (genCode env (.let d k)) (CntPre R M U env ρ O V Tx B) Q := by
  have hyO' : ∀ z ∈ O, z ≠ d.fvarId := fun z hz h => hyO (h ▸ hz)
  have hyV' : ∀ z ∈ V, z ≠ d.fvarId := fun z hz h => hyV (h ▸ hz)
  have hbl := boxWord_lt hkb
  have hodd : boxWord kb % 2 = 1 := by unfold boxWord; omega
  rw [genCode]
  refine CTripleJ.bind_read ?_
  dsimp only
  split
  · rename_i f args' hfa x' loop heq
    simp only [Prod.mk.injEq] at heq
    exact absurd heq.1 (hnf _ _ _)
  · simp only [rty, hty, pure_bind]
    refine CTripleJ.of_forall (ι := Nat × Regs × MemoryState)
      (Pi := fun i bs n r m => n = i.1 ∧ r = i.2.1 ∧ m = i.2.2 ∧ CntPre R M U env ρ O V Tx B bs n r m)
      (Q := fun _ => Q) (fun i => ?_)
      (fun bs n r m h => ⟨(n, r, m), ⟨rfl, rfl, rfl, h⟩, fun _ _ h => h⟩)
    obtain ⟨n₀, regs₀, m₁⟩ := i
    let Mid : String → Nat → Regs → MemoryState → Prop := fun r n regs m =>
      n₀ ≤ n ∧ OldName n r ∧ AgreeBelow n₀ regs₀ regs ∧ m = m₁ ∧
      regs r = some (.addr (.val (ptrAt (boxWord kb)))) ∧ CntPre R M U env ρ O V Tx B [] n₀ regs₀ m₁
    refine CTripleJ.bind (Q' := fun bs r n regs m => Mid r n regs m) (fun bs => ?_) fun r => ?_
    · rw [hgl]
      refine Triple.conseq (boxConst_spec hbl _) ?_ (fun _ _ _ _ h => h)
      rintro n regs m ⟨rfl, rfl, rfl, hpre⟩
      refine ⟨by omega, oldName_new digitFree_v, ?_, rfl, Regs.set_same _ _ _, hpre⟩
      exact (AgreeBelow.set digitFree_c (Nat.le_refl _) _).trans (AgreeBelow.set digitFree_v (by omega) _)
    · refine CTripleJ.conseq (ihk r) ?_ (fun _ _ h => h)
      rintro bs n regs m ⟨hle, hold, hag, rfl, hr, hnb, L, Bw, hO, hV, m₀, D, G, hv, hinv, hvs, hch, hcl,
        hbud, hBw⟩
      refine ⟨U, namesBelow_let hnb hle hold, boxWord kb :: L, Bw,
        .cons ⟨r, by simp, hr, hbl⟩ (listRel_imp_mem hO fun z hz q h => h.let (hyO' z hz) hnb hag),
        listRel_imp_mem hV fun z hz q h => h.let (hyV' z hz) hnb hag, m₀, D, G, hv, hinv,
        ⟨varState_let (x := d.fvarId) hvs.1 hnb (Extends.refl _) hag hr (hrel m₀), hvs.2⟩,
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

/-- `sim_call_cntJ` with the continuation's triple only for the results of the call; for the
    other values the continuation's structure (`h0`). -/
theorem sim_call_cntJR {R : RtCtx} {Pg : IProg} {M : MemoryState} {U : List CEnt} {env : Compiler.Env}
    {ρ : IEnv}
    {O V V' : List FVarId} {Tx : List Nat} {B Bk : Nat} {Bf : List IVal → Nat} {d : LetDecl .impure}
    {k : Code .impure}
    {f : Name} {args : Array (Arg .impure)} {xs : List FVarId} {vs : List IVal} {fd : Decl .impure}
    {ps : List RTy}
    (hprog : ctx.prog = Pg) (hloop : ctx.loop = none)
    (hval : d.value = .fap f args) (hty : rtyOf d.type = .ok .obj)
    (hargs : args.toList = xs.map Arg.fvar)
    (hxv : ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) xs vs)
    (hxo : ∀ x ∈ xs, ∃ q, env.vars[x]? = some (q, .obj))
    (hsig : SigT Pg f fd ps .obj) (hps : ∀ t ∈ ps, t = .obj) (hlen : xs.length = ps.length)
    {Pre : List IVal → Prop} (hspec : CallSpecC R Pg call f ps.length Bf Pre) (hpre : Pre vs)
    (hV' : ∀ y ∈ V', y ∈ O) (hyO : d.fvarId ∉ O) (hyV : d.fvarId ∉ V') (hB : Bf vs + Bk ≤ B)
    {Qw : IVal → RuntimeValue → MemoryState → Prop}
    (h0 : ∀ r, CTripleJ ctx T call Φ (genCode { env with vars := env.vars.insert d.fvarId (r, .obj) } k)
      (fun _ _ _ _ => False) (fun rv m => ∃ w, (∃ n, callDecl Pg n f vs = .ok w) ∧ Qw w rv m))
    (ihk : ∀ r w, IVal.FirstClass w → (∃ n, callDecl Pg n f vs = .ok w) → CTripleJ ctx T call Φ
      (genCode { env with vars := env.vars.insert d.fvarId (r, .obj) } k)
      (CntPreE R M { env with vars := env.vars.insert d.fvarId (r, .obj) } ((d.fvarId, w) :: ρ)
        (d.fvarId :: O) V' Tx Bk) (Qw w)) :
    CTripleJ ctx T call Φ (genCode env (.let d k)) (CntPre R M U env ρ (xs ++ O) V Tx B)
      (fun rv m => ∃ w, (∃ n, callDecl Pg n f vs = .ok w) ∧ Qw w rv m) := by
  have hasz : args.size = ps.length := by
    rw [← Array.length_toList, hargs, List.length_map, hlen]
  obtain ⟨hxvl, hxvg⟩ := listRel_get hxv
  have hyO' : ∀ z ∈ O, z ≠ d.fvarId := fun z hz h => hyO (h ▸ hz)
  have hyV' : ∀ z ∈ V', z ≠ d.fvarId := fun z hz h => hyV (h ▸ hz)
  rw [genCode]
  refine CTripleJ.bind_read ?_
  dsimp only
  split
  · rename_i f' args' hfa x' loop heq
    simp only [Prod.mk.injEq] at heq
    rw [hloop] at heq; exact absurd heq.2.2 (by simp)
  · simp only [rty, hty, pure_bind]
    refine CTripleJ.of_forall (ι := Nat × Regs × MemoryState)
      (Pi := fun i bs n r m => n = i.1 ∧ r = i.2.1 ∧ m = i.2.2 ∧
        CntPre R M U env ρ (xs ++ O) V Tx B bs n r m)
      (Q := fun _ rv m => ∃ w, (∃ n, callDecl Pg n f vs = .ok w) ∧ Qw w rv m) (fun i => ?_)
      (fun bs n r m h => ⟨(n, r, m), ⟨rfl, rfl, rfl, h⟩, fun _ _ h => h⟩)
    obtain ⟨n₀, regs₀, m₁⟩ := i
    let Mid : String → Nat → Regs → MemoryState → Prop := fun r n regs m =>
      n₀ ≤ n ∧ OldName n r ∧ AgreeBelow n₀ regs₀ regs ∧ NamesBelow env n₀ ∧
      ∃ (w : IVal) (p : Nat) (L' Bw : List Nat) (m₀ m₀' : MemoryState) (U' : List CEnt)
        (D' : List Nat) (G' : List CEnt),
        (∃ kn, callDecl Pg kn f vs = .ok w) ∧ IVal.FirstClass w ∧
        regs r = some (.addr (.val ⟨UInt64.ofNat p⟩)) ∧ p < 2 ^ 64 ∧
        ListRel (VarAddr env regs₀) O L' ∧ ListRel (VarAddr env regs₀) V' Bw ∧ (∀ q ∈ Bw, q ∈ L') ∧
        VS R M env ρ regs₀ m₀ ∧ Extends m₀ m₀' ∧
        CountViewD (U'.map CEnt.a) D' m₀' m ∧ HeapInv m₀' ∧ RObj R m₀' w p ∧
        CHeap U' m G' (p :: (L' ++ Tx)) ∧ CClosed G' (p :: (L' ++ Tx)) ∧
        total G' (p :: (L' ++ Tx)) + Bk < 2 ^ 32
    refine CTripleJ.bind (Q' := fun bs r n regs m => Mid r n regs m) (fun bs => ?_) fun r => ?_
    · rw [hval]
      simp only [genLet]
      refine Triple.bind_det (sigOf_runT hprog hsig) ?_
      have hlen' : (ps.length != args.size) = false := by simp [hasz]
      simp only [hlen', Bool.false_eq_true, ite_false, coerce_self]
      rw [hargs]
      refine Triple.conseq (Triple.bind (Triple.frame (CntPre R M U env ρ (xs ++ O) V Tx B bs n₀ regs₀ m₁)
          (argsObj_spec (n₀ := n₀) (regs₀ := regs₀) (m₁ := m₁) xs ps hlen hps hxo)) fun names => ?_)
        (fun n r m ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2, h3⟩, by subst h1 h2 h3; exact h4⟩)
        (fun _ _ _ _ h => h)
      have hadd : ∀ Q : Unit → Nat → Regs → MemoryState → Prop,
          Triple ctx T call (addRef f) (Q ()) Q := fun Q => by
        unfold addRef; exact Triple.modifyMod _ Q
      refine Triple.conseq (Triple.bind (hadd _) fun _ => Triple.bind (Triple.fresh _) fun x =>
        Triple.bind (Triple.emit _ _) fun _ => Triple.pure x Mid) ?_ (fun _ _ _ _ h => h)
      rintro n regs m ⟨⟨rfl, rfl, rfl, qs, rfl, hqs⟩, hnb, L, Bw, hL, hV, m₀, D, G, hv, hinv, hvs, hch,
        hcl, hbud, hBw⟩
      obtain ⟨Lxs, L', rfl, hLx, hLO⟩ := listRel_append_split hL
      obtain ⟨hlx, hgx⟩ := listRel_get hLx
      obtain ⟨Bw', hV'r, hBw'⟩ := forall₂_sub hLO V' hV'
      have hm := regs_mapM_addr hqs hLx
      simp only [execOp, hm]
      have hLlt : ∀ p ∈ Lxs, p < 2 ^ 64 := by
        intro p hp
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
        obtain ⟨q, -, -, hlt⟩ := hgx j (by omega) hj
        exact hlt
      have hrel : ∀ j (h1 : j < vs.length) (h2 : j < Lxs.length), RObj R m₀ vs[j] Lxs[j] := by
        intro j h1 h2
        have hjx : j < xs.length := by omega
        obtain ⟨hf, hfc⟩ := hxvg j hjx h1
        obtain ⟨q, hq, hrq, hlt⟩ := hgx j hjx h2
        obtain ⟨s', t', rv, hs', hr', hrel'⟩ := hvs.1 _ _ hf hfc
        rw [hq] at hs'
        simp only [Option.some.injEq, Prod.mk.injEq] at hs'
        obtain ⟨rfl, rfl⟩ := hs'
        rw [hrq] at hr'
        simp only [Option.some.injEq] at hr'
        subst hr'
        have e : (UInt64.ofNat Lxs[j]).toNat = Lxs[j] := UInt64.toNat_ofNat_of_lt (show Lxs[j] < 2 ^ 64 from hlt)
        have h0 : RObj R m₀ vs[j] (UInt64.ofNat Lxs[j]).toNat := hrel'
        rwa [e] at h0
      refine (hspec.spec U G Lxs (L' ++ Tx) vs Bk _ m₀ D hv hinv (hvs.2.2.ext hvs.2.1) (by omega) (by omega) hrel hLlt
        (by rwa [List.append_assoc] at hch) (by rwa [List.append_assoc] at hcl)
        (by rw [List.append_assoc] at hbud; omega) hpre).bind
        fun res ⟨w, hcd, hfc, p, hr2, hplt, U', m₀', D', G', hv', hinv', hext, hrw, hch', hcl', hbud'⟩ => ?_
      obtain ⟨m', rs⟩ := res
      simp only at hr2
      subst hr2
      refine OkOrFail.ok ⟨by omega, oldName_new digitFree_v, AgreeBelow.set digitFree_v (Nat.le_refl _) _,
        hnb, w, p, L', Bw', m₀, m₀', U', D', G', hcd, hfc, Regs.set_same _ _ _, hplt, hLO, hV'r, hBw', hvs,
        hext, hv', hinv', hrw, hch', hcl', hbud'⟩
    · rw [hval]
      dsimp only
      refine CTripleJ.of_forall_struct
        (ι := {w : IVal // IVal.FirstClass w ∧ ∃ kn, callDecl Pg kn f vs = .ok w})
        (Pi := fun X bs n regs m => CntPreE R M { env with vars := env.vars.insert d.fvarId (r, .obj) }
          ((d.fvarId, X.1) :: ρ) (d.fvarId :: O) V' Tx Bk bs n regs m ∧
          (∃ kn, callDecl Pg kn f vs = .ok X.1))
        (Q := fun X rv m => Qw X.1 rv m ∧ (∃ kn, callDecl Pg kn f vs = .ok X.1))
        (h0 r) (fun X => CTripleJ.frameStatic _ (ihk r X.1 X.2.1 X.2.2)) ?_
      rintro bs n regs m ⟨hle, hold, hag, hnb, w, p, L', Bw, m₀, m₀', U', D', G', hcd, hfc, hr, hplt,
        hLO, hV'r, hBw, hvs, hext, hv', hinv', hrw, hch', hcl', hbud'⟩
      have hrv : Rv R m₀' .obj w (.addr (.val ⟨UInt64.ofNat p⟩)) := by
        change RObj R m₀' w (UInt64.ofNat p).toNat
        have e : (UInt64.ofNat p).toNat = p := UInt64.toNat_ofNat_of_lt (show p < 2 ^ 64 from hplt)
        rw [e]; exact hrw
      refine ⟨⟨w, hfc, hcd⟩, ⟨⟨U', namesBelow_let hnb hle hold, p :: L', Bw,
        .cons ⟨r, by simp, hr, hplt⟩ (listRel_imp_mem hLO fun z hz q h => h.let (hyO' z hz) hnb hag),
        listRel_imp_mem hV'r fun z hz q h => h.let (hyV' z hz) hnb hag, m₀', D', G', hv', hinv',
        ⟨varState_let hvs.1 hnb hext hag hr hrv, hvs.2.1.trans hext, hvs.2.2⟩, hch', hcl', hbud', ?_⟩, hcd⟩,
        fun rv m' h => ⟨w, h.2, h.1⟩⟩
      intro q hq
      exact .inr (List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ (hBw q hq))))

/-- The call rule with the continuation's triple for every first-class value. -/
theorem sim_call_cntJ {R : RtCtx} {Pg : IProg} {M : MemoryState} {U : List CEnt} {env : Compiler.Env}
    {ρ : IEnv}
    {O V V' : List FVarId} {Tx : List Nat} {B Bk : Nat} {Bf : List IVal → Nat} {d : LetDecl .impure}
    {k : Code .impure}
    {f : Name} {args : Array (Arg .impure)} {xs : List FVarId} {vs : List IVal} {fd : Decl .impure}
    {ps : List RTy}
    (hprog : ctx.prog = Pg) (hloop : ctx.loop = none)
    (hval : d.value = .fap f args) (hty : rtyOf d.type = .ok .obj)
    (hargs : args.toList = xs.map Arg.fvar)
    (hxv : ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) xs vs)
    (hxo : ∀ x ∈ xs, ∃ q, env.vars[x]? = some (q, .obj))
    (hsig : SigT Pg f fd ps .obj) (hps : ∀ t ∈ ps, t = .obj) (hlen : xs.length = ps.length)
    {Pre : List IVal → Prop} (hspec : CallSpecC R Pg call f ps.length Bf Pre) (hpre : Pre vs)
    (hV' : ∀ y ∈ V', y ∈ O) (hyO : d.fvarId ∉ O) (hyV : d.fvarId ∉ V') (hB : Bf vs + Bk ≤ B)
    {Qw : IVal → RuntimeValue → MemoryState → Prop}
    (ihk : ∀ r w, IVal.FirstClass w → CTripleJ ctx T call Φ
      (genCode { env with vars := env.vars.insert d.fvarId (r, .obj) } k)
      (CntPreE R M { env with vars := env.vars.insert d.fvarId (r, .obj) } ((d.fvarId, w) :: ρ)
        (d.fvarId :: O) V' Tx Bk) (Qw w)) :
    CTripleJ ctx T call Φ (genCode env (.let d k)) (CntPre R M U env ρ (xs ++ O) V Tx B)
      (fun rv m => ∃ w, (∃ n, callDecl Pg n f vs = .ok w) ∧ Qw w rv m) :=
  sim_call_cntJR hprog hloop hval hty hargs hxv hxo hsig hps hlen hspec hpre hV' hyO hyV hB
    (fun r => CTripleJ.falsePre (ihk r (default : {w : IVal // IVal.FirstClass w}).1
      (default : {w : IVal // IVal.FirstClass w}).2) _) fun r w hw _ => ihk r w hw

/-- The state at a jump to `s`, with the registers of the jump (before the block's arguments are
    bound): the arguments `vs` at the addresses `La`, each holding one reference, the owned free
    variables of the body at the addresses `L`, the counting invariant for `La ++ L ++ Tx`, the
    relation of the definition's variables on the view (whose start view `M` has its global
    objects in place), and the budget `Bj vs + Bk`. -/
def JpEntry (R : RtCtx) (M : MemoryState) (Tx : List Nat) (s : JpC) (regs : Regs)
    (m : MemoryState) (vs : List IVal) (rvs : List RuntimeValue) (Bk : Nat) : Prop :=
  s.Pre vs ∧ s.xs.length = vs.length ∧ ∃ U La L,
    rvs = La.map (fun a => RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩)) ∧ (∀ a ∈ La, a < 2 ^ 64) ∧
    ListRel (VarAddr s.envD regs) s.own L ∧
    CMem U (fun m₀ => VarState R m₀ s.envD s.ρ' regs ∧
        (∀ i (h1 : i < vs.length) (h2 : i < rvs.length), Rv R m₀ .obj vs[i] rvs[i]) ∧ Extends M m₀ ∧
        GlobalsOK M)
      (La ++ L ++ Tx) [] (s.Bj vs + Bk) m

/-- **The block of a join point behaves as its body**: entered from a state with `JpEntry`, it
    returns (if it returns) an address related to the λpure result of the body, holding one
    reference, with the counting invariant for the callers' references and the budget `Bk`. -/
def JpBlockOK (R : RtCtx) (Pg : IProg) (M : MemoryState) (Tx : List Nat) (T : MTy → TypeAttr)
    (call : CallOracle) (bs : List MBlock) (s : JpC) : Prop :=
  ∃ b, blockOf bs s.l = some b ∧ b.args.length = s.xs.length ∧
    ∀ regs m vs rvs Bk, JpEntry R M Tx s regs m vs rvs Bk → ∀ regs'',
      bindInto regs b.args rvs = some regs'' → ∀ f,
        OkOrFail (runFrom T call bs f b.ops.toList b.term regs'' m) fun st =>
          ∃ w, (∃ kf, evalCode Pg kf (bindParams s.ρ' s.xs vs) s.body = .ok w) ∧
            CntPostE R M Tx Bk w st.1 st.2

/-- Every join point of `Js` behaves as its body in `bs`. -/
def JpsOK (R : RtCtx) (Pg : IProg) (M : MemoryState) (Tx : List Nat) (T : MTy → TypeAttr)
    (call : CallOracle) (Js : List JpC) (bs : List MBlock) : Prop :=
  ∀ s ∈ Js, JpBlockOK R Pg M Tx T call bs s

/-- **The `jmp` rule under the counted heap**: `jmp j xs` to a join point `s` of the frame, with
    the owned references exactly those of the arguments `xs` and of the owned free variables of
    the body: the arguments' references move to the block's parameters; the definition's variables
    stay related (the definition's environment and λpure environment are contained in those of the
    jump); the budget of the body is `Bj vs`. -/
theorem sim_jmp_cntJ {R : RtCtx} {Pg : IProg} {M : MemoryState} {U : List CEnt} {env : Compiler.Env}
    {ρ : IEnv} {V : List FVarId} {Tx : List Nat} {B Bk : Nat} {Js : List JpC} {s : JpC}
    {j : FVarId} {args : Array (Arg .impure)} {xs : List FVarId} {vs : List IVal} {ps : List RTy}
    (hs : s ∈ Js) (hjp : env.jps[j]? = some (s.l, ps)) (hps : ∀ t ∈ ps, t = .obj)
    (hlen : xs.length = ps.length) (hargs : args.toList = xs.map Arg.fvar)
    (hxo : ∀ x ∈ xs, ∃ q, env.vars[x]? = some (q, .obj))
    (hxv : ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) xs vs)
    (hρj : ρ.find? j = some (.jp s.ρ' s.xs s.body)) (hxl : s.xs.length = vs.length)
    (hpre : s.Pre vs) (hB : s.Bj vs ≤ B)
    (henv : ∀ (z : FVarId) (q : String) (t : RTy), s.envD.vars[z]? = some (q, t) →
      env.vars[z]? = some (q, t))
    (hown : ∀ z ∈ s.own, ∃ q, s.envD.vars[z]? = some (q, .obj))
    (hρ' : ∀ x v, s.ρ'.find? x = some v → IVal.FirstClass v →
      ρ.find? x = some v ∧ ∃ e, s.envD.vars[x]? = some e) :
    CTripleJ ctx T call (JpsOK R Pg M Tx T call Js) (genCode env (.jmp j args))
      (CntPre R M U env ρ (xs ++ s.own) V Tx (B + Bk))
      (fun rv m => ∃ w, (∃ kf, evalCode Pg kf ρ (.jmp j args) = .ok w) ∧ CntPostE R M Tx Bk w rv m) := by
  have hsz : ps.length = args.size := by
    rw [← hlen, ← Array.length_toList, hargs, List.length_map]
  rw [genCode]
  simp only [hjp, hsz, bne_self_eq_false, Bool.false_eq_true, ite_false, pure_bind]
  rw [hargs]
  refine CTripleJ.of_forall (ι := Nat × Regs × MemoryState)
    (Pi := fun i bs n r m => n = i.1 ∧ r = i.2.1 ∧ m = i.2.2 ∧ CntPre R M U env ρ (xs ++ s.own) V Tx (B + Bk) bs n r m)
    (Q := fun _ rv m => ∃ w, (∃ kf, evalCode Pg kf ρ (.jmp j args) = .ok w) ∧ CntPostE R M Tx Bk w rv m)
    (fun i => ?_) (fun bs n r m h => ⟨(n, r, m), ⟨rfl, rfl, rfl, h⟩, fun _ _ h => h⟩)
  obtain ⟨n₀, regs₀, m₁⟩ := i
  refine CTripleJ.bind (Q' := fun bs names n r m => (n = n₀ ∧ r = regs₀ ∧ m = m₁ ∧ ∃ qs : List String,
      names = qs.map (·, MTy.ptr) ∧ ListRel (fun x q => env.vars[x]? = some (q, .obj)) xs qs) ∧
      CntPre R M U env ρ (xs ++ s.own) V Tx (B + Bk) bs n₀ regs₀ m₁) (fun bs => ?_) (fun names => ?_)
  · refine Triple.conseq (Triple.frame (CntPre R M U env ρ (xs ++ s.own) V Tx (B + Bk) bs n₀ regs₀ m₁)
      (argsObj_spec (n₀ := n₀) (regs₀ := regs₀) (m₁ := m₁) xs ps hlen hps hxo)) ?_ (fun _ _ _ _ h => h)
    rintro n r m ⟨rfl, rfl, rfl, h⟩
    exact ⟨⟨rfl, rfl, rfl⟩, h⟩
  · refine CTriple.br _ _ fun bs n r m hp f => ?_
    obtain ⟨hΦ, ⟨rfl, rfl, rfl, qs, rfl, hqs⟩, hnb, L, Bw, hO, hV, hmem⟩ := hp
    obtain ⟨La, Lo, rfl, hLa, hLo⟩ := listRel_append_split hO
    have hregs := regs_mapM_addr hqs hLa
    obtain ⟨b, hb, hbl, hrun⟩ := hΦ s hs
    have hlenLa : La.length = vs.length := by
      rw [← listRel_length hLa, listRel_length hxv]
    obtain ⟨regs'', hr''⟩ := bindInto_some r b.args
      (La.map fun a => RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩)) (by simp [hbl, hxl, hlenLa])
    rw [runFrom_br (ops := []) (by rfl) hregs ⟨hb, hr''⟩]
    have hLaB : ∀ a ∈ La, a < 2 ^ 64 := listRel_varAddr_lt hLa
    refine (hrun r m vs _ Bk ⟨hpre, hxl, U, La, Lo, rfl, hLaB, ?_, ?_⟩ regs'' hr'' f).mono ?_
    · refine listRel_imp_mem hLo fun z hz p hp => ?_
      obtain ⟨q, hq, hr, hlt⟩ := hp
      obtain ⟨q', hq'⟩ := hown z hz
      have := henv z q' .obj hq'
      rw [hq] at this; cases this
      exact ⟨q, hq', hr, hlt⟩
    · have h1 := (hmem.setBw [] (by simp)).budget (B' := s.Bj vs + Bk) (by omega)
      apply CMem.imp h1
      intro m₀ hv
      refine ⟨?_, listRel_rv hv.1 hxv hLa, hv.2⟩
      intro x v hx hfc
      obtain ⟨hx', ⟨q1, t1⟩, he⟩ := hρ' x v hx hfc
      obtain ⟨s', t, rv, hs', hr, hrel⟩ := hv.1 x v hx' hfc
      have := henv x q1 t1 he
      rw [hs'] at this; cases this
      exact ⟨_, _, rv, he, hr, hrel⟩
    · rintro st ⟨w, ⟨kf, hkf⟩, hpost⟩
      refine ⟨w, ⟨kf + 1, ?_⟩, hpost⟩
      rw [evalCode_jmp]
      simp only [argVals, hargs, argVals_fvars hxv, Res.bind_ok, hρj, hxl, beq_self_eq_true, ite_true]
      exact hkf

/-- The counted invariant is unchanged by binding a join point (not a first-class value) and by
    the generator's join-point table. -/
theorem CntInv.jp {R : RtCtx} {M : MemoryState} {U : List CEnt} {env env' : Compiler.Env} {ρ : IEnv}
    {O V : List FVarId} {Tx : List Nat} {B : Nat} {regs : Regs} {m : MemoryState} {j : FVarId}
    {ρ' : IEnv} {xs : List FVarId} {b : Code .impure} (hv : env'.vars = env.vars)
    (h : CntInv R M U env ρ O V Tx B regs m) :
    CntInv R M U env' ((j, .jp ρ' xs b) :: ρ) O V Tx B regs m := by
  obtain ⟨L, Bw, hO, hV, hmem⟩ := h
  have e : ∀ y p, VarAddr env' regs y p ↔ VarAddr env regs y p := by
    intro y p; unfold VarAddr; rw [hv]
  refine ⟨L, Bw, forall₂_imp hO fun y p h => (e y p).2 h, forall₂_imp hV fun y p h => (e y p).2 h, ?_⟩
  refine hmem.imp fun m₀ hvs => ⟨?_, hvs.2⟩
  intro x v hx hfc
  rw [IEnv.find?_cons] at hx
  split at hx
  · cases hx; exact hfc.elim
  · obtain ⟨s, t, rv, h1, h2, h3⟩ := hvs.1 x v hx hfc
    exact ⟨s, t, rv, by rw [hv]; exact h1, h2, h3⟩

/-- **A scalar literal under the counted heap**: `let y : uw := (k : UIntw)`; `y` is not a
    reference (neither owned nor borrowed), the memory and the counts are unchanged. -/
theorem sim_slit_cntJ {R : RtCtx} {M : MemoryState} {U : List CEnt} {env : Compiler.Env}
    {ρ : IEnv} {O V : List FVarId} {Tx : List Nat} {B : Nat} {d : LetDecl .impure}
    {k : Code .impure} {l : LitValue} {n w : Nat}
    (hval : d.value = .lit l) (hl : litUInt l = some (n, w)) (hty : rtyOf d.type = .ok (.u w))
    (hyO : d.fvarId ∉ O) (hyV : d.fvarId ∉ V) {Q : RuntimeValue → MemoryState → Prop}
    (ihk : ∀ r, CTripleJ ctx T call Φ (genCode { env with vars := env.vars.insert d.fvarId (r, .u w) } k)
      (CntPre R M U { env with vars := env.vars.insert d.fvarId (r, .u w) } ((d.fvarId, .num n) :: ρ)
        O V Tx B) Q) :
    CTripleJ ctx T call Φ (genCode env (.let d k)) (CntPre R M U env ρ O V Tx B) Q := by
  obtain ⟨hk, -⟩ := litUInt_spec hl
  have hyO' : ∀ z ∈ O, z ≠ d.fvarId := fun z hz h => hyO (h ▸ hz)
  have hyV' : ∀ z ∈ V, z ≠ d.fvarId := fun z hz h => hyV (h ▸ hz)
  have hgen : genLet env (.lit l) (.u w) = constI w n := by
    cases l <;> simp only [litUInt, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hl <;>
      obtain ⟨rfl, rfl⟩ := hl <;> simp [genLet, litOf, coerce]
  rw [genCode]
  refine CTripleJ.bind_read ?_
  dsimp only
  split
  · rename_i f args' hfa x' loop heq
    simp only [Prod.mk.injEq] at heq
    rw [hval] at heq; exact absurd heq.1 (by simp)
  · simp only [rty, hty, pure_bind]
    refine CTripleJ.of_forall (ι := Nat × Regs × MemoryState)
      (Pi := fun i bs n r m => n = i.1 ∧ r = i.2.1 ∧ m = i.2.2 ∧ CntPre R M U env ρ O V Tx B bs n r m)
      (Q := fun _ => Q) (fun i => ?_)
      (fun bs n r m h => ⟨(n, r, m), ⟨rfl, rfl, rfl, h⟩, fun _ _ h => h⟩)
    obtain ⟨n₀, regs₀, m₁⟩ := i
    let Mid : String → Nat → Regs → MemoryState → Prop := fun r n' regs m =>
      n₀ ≤ n' ∧ OldName n' r ∧ AgreeBelow n₀ regs₀ regs ∧ m = m₁ ∧
      regs r = some (cInt w n) ∧ CntPre R M U env ρ O V Tx B [] n₀ regs₀ m₁
    refine CTripleJ.bind (Q' := fun bs r n' regs m => Mid r n' regs m) (fun bs => ?_) fun r => ?_
    · rw [hval, hgen]
      refine Triple.conseq (constI_spec w n _) ?_ (fun _ _ _ _ h => h)
      rintro n' regs m ⟨rfl, rfl, rfl, hpre⟩
      exact ⟨by omega, oldName_new digitFree_c, AgreeBelow.set digitFree_c (Nat.le_refl _) _, rfl,
        Regs.set_same _ _ _, hpre⟩
    · rw [hval]
      refine CTripleJ.conseq (ihk r) ?_ (fun _ _ h => h)
      rintro bs n' regs m ⟨hle, hold, hag, rfl, hr, hnb, L, Bw, hO, hV, m₀, D, G, hv, hinv, hvs, hch, hcl,
        hbud, hBw⟩
      have hrel : Rv R m₀ (.u w) (.num n) (cInt w n) := by
        show w = w ∧ (BitVec.ofInt w (n : Int)).toNat = n
        refine ⟨rfl, ?_⟩
        rw [bitVec_ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]
      exact ⟨namesBelow_let hnb hle hold, L, Bw,
        listRel_imp_mem hO fun z hz q h => h.let (hyO' z hz) hnb hag,
        listRel_imp_mem hV fun z hz q h => h.let (hyV' z hz) hnb hag, m₀, D, G, hv, hinv,
        ⟨varState_let (x := d.fvarId) hvs.1 hnb (Extends.refl _) hag hr hrel, hvs.2⟩, hch, hcl, hbud, hBw⟩

/-- **`cases` on a scalar under the counted heap**: the switch reads the discriminant's register;
    the selected alternative continues under the invariant. -/
theorem sim_scases_cntJ {R : RtCtx} {M : MemoryState} {U : List CEnt} {env : Compiler.Env}
    {ρ : IEnv} {O V : List FVarId} {Tx : List Nat} {B : Nat} {cs : Cases .impure} {q : String}
    {w kv : Nat} {code₀ : Code .impure}
    (hq : env.vars[cs.discr]? = some (q, .u w)) (hx : ρ.find? cs.discr = some (.num kv))
    (hw : ∀ (j k : Nat), (cs.alts[j]?.bind ctorTag?) = some k → k < 2 ^ w)
    (halt : altForTag cs.alts.toList kv = some code₀) {Q : RuntimeValue → MemoryState → Prop}
    (halts : ∀ (j : Nat) (h : j < cs.alts.size),
      CTripleJ ctx T call Φ (genCode env cs.alts[j].getCode)
        (fun bs n regs m => CntPre R M U env ρ O V Tx B bs n regs m ∧ cs.alts[j].getCode = code₀) Q) :
    CTripleJ ctx T call Φ (genCode env (.cases cs)) (CntPre R M U env ρ O V Tx B) Q := by
  rw [genCode_cases]
  refine CTripleJ.bind_var fun st hst => ?_
  obtain ⟨p, t⟩ := st
  rw [hq] at hst
  obtain ⟨rfl, rfl⟩ : q = p ∧ RTy.u w = t := by simpa using hst
  refine CTriple.conseq (casesTail_spec (genCode env) cs q w hw
    (fun code bs n regs m => Φ bs ∧ (CntPre R M U env ρ O V Tx B bs n regs m ∧ code = code₀)) Q halts)
    ?_ (fun _ _ h => h)
  rintro bs n regs m ⟨hΦ, hpre⟩
  obtain ⟨hnb, hinvC⟩ := id hpre
  obtain ⟨L, Bw, hO, hV, m₀, D, G, hv, hinv, hvs, hch, hcl, hb, hBw⟩ := id hinvC
  obtain ⟨s, t', rv, hs, hr, hrel⟩ := hvs.1 cs.discr _ hx trivial
  rw [hq] at hs; cases hs
  obtain ⟨bv, rfl, hbv⟩ := rv_u_num' hrel
  exact ⟨bv, Regs.int_of hr, code₀, by rw [hbv]; exact halt, fun n' hn' => ⟨hΦ, ⟨hnb.mono hn', hinvC⟩, rfl⟩⟩

/-- **A scalar projection under the counted heap**: `let y : uw := sproj n off x` reads the
    scalar field of the counted object of `x`; `y` is not a reference, the memory and the counts
    are unchanged. The layout premises are those of the persistent route (`SprojLayout`: `n` is
    `size + usize` of the constructor of `x`, the field has `w / 8` bytes) and that the field lies
    in the scalar area (`off + w / 8 ≤ ssize`). -/
theorem sim_sproj_cntJ {R : RtCtx} [NoKinds R] {M : MemoryState} {U : List CEnt} {env : Compiler.Env}
    {ρ : IEnv} {O V : List FVarId} {Tx : List Nat} {B : Nat} {d : LetDecl .impure}
    {k : Code .impure} {n off : Nat} {x : FVarId} {q : String} {w : Nat}
    {sg : IntegerType.Signedness} (hT : (T (.i w)).val = .integerType ⟨w, sg⟩)
    (hw : w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64)
    {ci : CtorInfo} {objs : List IVal} {sc : List (Nat × Nat)} {v : Nat}
    (hval : d.value = .sproj n off x) (hty : rtyOf d.type = .ok (.u w))
    (hq : env.vars[x]? = some (q, .obj)) (hx : ρ.find? x = some (.ctor ci objs sc))
    (hv : (sc.find? (·.1 == n + off)).map (·.2) = some v)
    (hn : n = ctorWords ci) (hwid : scalarWidth R ci (n + off) = w / 8)
    (hss : off + w / 8 ≤ ci.ssize)
    (hacc : x ∈ O ∨ x ∈ V) (hyO : d.fvarId ∉ O) (hyV : d.fvarId ∉ V)
    {Q : RuntimeValue → MemoryState → Prop}
    (ihk : ∀ r, CTripleJ ctx T call Φ (genCode { env with vars := env.vars.insert d.fvarId (r, .u w) } k)
      (CntPre R M U { env with vars := env.vars.insert d.fvarId (r, .u w) } ((d.fvarId, .num v) :: ρ)
        O V Tx B) Q) :
    CTripleJ ctx T call Φ (genCode env (.let d k)) (CntPre R M U env ρ O V Tx B) Q := by
  have hyO' : ∀ z ∈ O, z ≠ d.fvarId := fun z hz h => hyO (h ▸ hz)
  have hyV' : ∀ z ∈ V, z ≠ d.fvarId := fun z hz h => hyV (h ▸ hz)
  have hw8 : 8 * (w / 8) = w := by rcases hw with rfl | rfl | rfl | rfl <;> rfl
  rw [genCode]
  refine CTripleJ.bind_read ?_
  dsimp only
  split
  · rename_i f args' hfa x' loop heq
    simp only [Prod.mk.injEq] at heq
    rw [hval] at heq; exact absurd heq.1 (by simp)
  · simp only [rty, hty, pure_bind]
    refine CTripleJ.of_forall (ι := Nat × Regs × MemoryState)
      (Pi := fun i bs n r m => n = i.1 ∧ r = i.2.1 ∧ m = i.2.2 ∧ CntPre R M U env ρ O V Tx B bs n r m)
      (Q := fun _ => Q) (fun i => ?_)
      (fun bs n r m h => ⟨(n, r, m), ⟨rfl, rfl, rfl, h⟩, fun _ _ h => h⟩)
    obtain ⟨n₀, regs₀, m₁⟩ := i
    let Mid : String → Nat → Regs → MemoryState → Prop := fun r n' regs m =>
      n₀ ≤ n' ∧ OldName n' r ∧ AgreeBelow n₀ regs₀ regs ∧ m = m₁ ∧
      regs r = some (.int w (.val (BitVec.ofNat w v))) ∧ v < 2 ^ w ∧
      CntPre R M U env ρ O V Tx B [] n₀ regs₀ m₁
    refine CTripleJ.bind (Q' := fun bs r n' regs m => Mid r n' regs m) (fun bs => ?_) fun r => ?_
    · rw [hval]
      simp only [genLet]
      refine Triple.bind_var fun st hst => ?_
      obtain ⟨p, t⟩ := st
      have hload : Triple ctx T call (loadAt (.i w) p (ctorScalarOff n off))
          (fun n' r m => n' = n₀ ∧ r = regs₀ ∧ m = m₁ ∧ CntPre R M U env ρ O V Tx B bs n' r m)
          (fun r n' regs m => Mid r n' regs m) := by
        refine Triple.conseq (loadAt_spec (by unfold ctorScalarOff; omega) _) ?_ (fun _ _ _ _ h => h)
        rintro n' regs m ⟨rfl, rfl, rfl, hpre⟩
        obtain ⟨hnb, L, Bw, hO, hV, m₀, D, G, hvw, hinv, hvs, hch, hcl, hb, hBw⟩ := id hpre
        obtain ⟨pa, hpref, hpx⟩ : ∃ pa, (pa ∈ L ++ Tx ∨ pa ∈ Bw) ∧ VarAddr env regs x pa := by
          rcases hacc with hxa | hxa
          · obtain ⟨pa, hp, hr⟩ := forall₂_mem hO hxa; exact ⟨pa, .inl (List.mem_append_left _ hp), hr⟩
          · obtain ⟨pa, hp, hr⟩ := forall₂_mem hV hxa; exact ⟨pa, .inr hp, hr⟩
        rw [hq] at hst; cases hst
        obtain ⟨q', hq', hrq, hplt⟩ := hpx
        rw [hq] at hq'; cases hq'
        obtain ⟨s', t', rv₀, hs', hr₀, hrel₀⟩ := hvs.1 x _ hx trivial
        rw [hq] at hs'; cases hs'
        rw [hrq] at hr₀; cases hr₀
        have hP : (⟨UInt64.ofNat pa⟩ : Pointer).address.toNat = pa :=
          UInt64.toNat_ofNat_of_lt (show pa < 2 ^ 64 from hplt)
        have hrel' : RObj R m₀ (.ctor ci objs sc) pa := by
          have h0 : RObj R m₀ (.ctor ci objs sc) (⟨UInt64.ofNat pa⟩ : Pointer).address.toNat := hrel₀
          rwa [hP] at h0
        obtain ⟨hhdr, hhold, -, -, hscs⟩ : HeaderAt m₀ pa ci.cidx ci.size ∧
            HeapHolds m₀ pa (ctorBytes ci.size ci.usize ci.ssize) ∧ objs.length = ci.size ∧
            RFields R m₀ objs (pa + ctorObjOff 0) ∧ ScalarsAt R m₀ pa ci sc := by
          rw [RObj_ctorN] at hrel'
          rcases hrel' with ⟨-, -, -, -, hsc0, -⟩ | ⟨h1, h2, h3, h4, h5, -⟩
          · rw [hsc0] at hv; simp at hv
          · exact ⟨h1, h2, h3, h4, h5⟩
        have hsa := hscs (n + off) v hv
        have hoff : scalarOff ci (n + off) = ctorScalarOff n off := by
          simp only [scalarOff, ← hn, show ¬ (n + off < n) by omega, ite_false]
          congr 1; omega
        rw [hoff, hwid] at hsa
        have heven : pa % 2 = 0 := hhdr.2.2.2
        have hpG : pa ∈ G.map CEnt.a := by
          have h1 : pa % 2 = 1 ∨ pa ∈ (L ++ Tx) ++ G.flatMap CEnt.ws := by
            rcases hpref with h | h
            · exact .inr (List.mem_append_left _ h)
            · exact hBw pa h
          rcases h1 with h | h
          · omega
          · rcases hcl pa h with h' | h'
            · omega
            · exact h'
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hpG
        have hc := hch.obj g hg
        have hg8 := hch.udisj.size g (hch.sub g hg)
        have hcbE : ctorBytes ci.size ci.usize ci.ssize = 8 + 8 * ci.size + 8 * ci.usize + ci.ssize := rfl
        have hcw : ctorWords ci = ci.size + ci.usize := rfl
        have hcb : g.a + ctorBytes ci.size ci.usize ci.ssize ≤ g.a + g.s :=
          CAny.inObj hvw hc hhold (Nat.le_refl _) (by omega) (by omega)
        have hsa' : ScalarAt m (g.a + ctorScalarOff n off) (w / 8) v :=
          CHeapX.scalarAt hvw hch hg hsa (by unfold ctorScalarOff; omega)
            (by unfold ctorScalarOff; omega)
        refine ⟨⟨UInt64.ofNat g.a⟩, hrq, ?_⟩
        have hlt := hsa'.lt (by rcases hw with rfl | rfl | rfl | rfl <;> decide)
        rw [gepPtr_eq (by rw [hP]; omega), hP,
          llvmLoad_of_scalarAt hsa' (by unfold ctorScalarOff; omega) hT hw]
        refine OkOrFail.ok ⟨by omega, oldName_new digitFree_v, ?_, rfl, Regs.set_same _ _ _, ?_, hpre⟩
        · exact (AgreeBelow.set digitFree_a (Nat.le_refl _) _).trans
            (AgreeBelow.set digitFree_v (by omega) _)
        · have := hsa'.1; rwa [hw8] at this
      simp only
      split
      · exact Triple.bind (Triple.conseq (Triple.modifyMod _ (fun _ => _)) (fun _ _ _ h => h)
          (fun _ _ _ _ h => h)) fun _ => hload
      · exact hload
    · rw [hval]
      refine CTripleJ.conseq (ihk r) ?_ (fun _ _ h => h)
      rintro bs n' regs m ⟨hle, hold, hag, rfl, hr, hvlt, hnb, L, Bw, hO, hV, m₀, D, G, hvw, hinv, hvs,
        hch, hcl, hbud, hBw⟩
      have hrel : Rv R m₀ (.u w) (.num v) (.int w (.val (BitVec.ofNat w v))) := by
        show w = w ∧ (BitVec.ofNat w v).toNat = v
        exact ⟨rfl, by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hvlt]⟩
      exact ⟨namesBelow_let hnb hle hold, L, Bw,
        listRel_imp_mem hO fun z hz q h => h.let (hyO' z hz) hnb hag,
        listRel_imp_mem hV fun z hz q h => h.let (hyV' z hz) hnb hag, m₀, D, G, hvw, hinv,
        ⟨varState_let (x := d.fvarId) hvs.1 hnb (Extends.refl _) hag hr hrel, hvs.2⟩, hch, hcl, hbud, hBw⟩

/-- **A `usize` projection under the counted heap**: `let y : u64 := uproj i x` reads the word
    `i` of the counted object of `x` (`i < size + usize`, the persistent route's `UprojLayout`);
    `y` is not a reference, the memory and the counts are unchanged. -/
theorem sim_uproj_cntJ {R : RtCtx} [NoKinds R] {M : MemoryState} {U : List CEnt} {env : Compiler.Env}
    {ρ : IEnv} {O V : List FVarId} {Tx : List Nat} {B : Nat} {d : LetDecl .impure}
    {k : Code .impure} {n : Nat} {x : FVarId} {q : String}
    {sg : IntegerType.Signedness} (hT : (T (.i 64)).val = .integerType ⟨64, sg⟩)
    {ci : CtorInfo} {objs : List IVal} {sc : List (Nat × Nat)} {v : Nat}
    (hval : d.value = .uproj n x) (hty : rtyOf d.type = .ok (.u 64))
    (hq : env.vars[x]? = some (q, .obj)) (hx : ρ.find? x = some (.ctor ci objs sc))
    (hv : (sc.find? (·.1 == n)).map (·.2) = some v) (hn : n < ctorWords ci)
    (hacc : x ∈ O ∨ x ∈ V) (hyO : d.fvarId ∉ O) (hyV : d.fvarId ∉ V)
    {Q : RuntimeValue → MemoryState → Prop}
    (ihk : ∀ r, CTripleJ ctx T call Φ (genCode { env with vars := env.vars.insert d.fvarId (r, .u 64) } k)
      (CntPre R M U { env with vars := env.vars.insert d.fvarId (r, .u 64) } ((d.fvarId, .num v) :: ρ)
        O V Tx B) Q) :
    CTripleJ ctx T call Φ (genCode env (.let d k)) (CntPre R M U env ρ O V Tx B) Q := by
  have hyO' : ∀ z ∈ O, z ≠ d.fvarId := fun z hz h => hyO (h ▸ hz)
  have hyV' : ∀ z ∈ V, z ≠ d.fvarId := fun z hz h => hyV (h ▸ hz)
  rw [genCode]
  refine CTripleJ.bind_read ?_
  dsimp only
  split
  · rename_i f args' hfa x' loop heq
    simp only [Prod.mk.injEq] at heq
    rw [hval] at heq; exact absurd heq.1 (by simp)
  · simp only [rty, hty, pure_bind]
    refine CTripleJ.of_forall (ι := Nat × Regs × MemoryState)
      (Pi := fun i bs n r m => n = i.1 ∧ r = i.2.1 ∧ m = i.2.2 ∧ CntPre R M U env ρ O V Tx B bs n r m)
      (Q := fun _ => Q) (fun i => ?_)
      (fun bs n r m h => ⟨(n, r, m), ⟨rfl, rfl, rfl, h⟩, fun _ _ h => h⟩)
    obtain ⟨n₀, regs₀, m₁⟩ := i
    let Mid : String → Nat → Regs → MemoryState → Prop := fun r n' regs m =>
      n₀ ≤ n' ∧ OldName n' r ∧ AgreeBelow n₀ regs₀ regs ∧ m = m₁ ∧
      regs r = some (.int 64 (.val (BitVec.ofNat 64 v))) ∧ v < 2 ^ 64 ∧
      CntPre R M U env ρ O V Tx B [] n₀ regs₀ m₁
    refine CTripleJ.bind (Q' := fun bs r n' regs m => Mid r n' regs m) (fun bs => ?_) fun r => ?_
    · rw [hval]
      simp only [genLet, coerce, beq_self_eq_true, ite_true]
      refine Triple.bind_var fun st hst => ?_
      obtain ⟨p, t⟩ := st
      show Triple ctx T call (loadAt (.i 64) p (ctorScalarOff n 0) >>= fun r => pure r) _ _
      rw [bind_pure]
      · refine Triple.conseq (loadAt_spec (by unfold ctorScalarOff; omega) _) ?_ (fun _ _ _ _ h => h)
        rintro n' regs m ⟨rfl, rfl, rfl, hpre⟩
        obtain ⟨hnb, L, Bw, hO, hV, m₀, D, G, hvw, hinv, hvs, hch, hcl, hb, hBw⟩ := id hpre
        obtain ⟨pa, hpref, hpx⟩ : ∃ pa, (pa ∈ L ++ Tx ∨ pa ∈ Bw) ∧ VarAddr env regs x pa := by
          rcases hacc with hxa | hxa
          · obtain ⟨pa, hp, hr⟩ := forall₂_mem hO hxa; exact ⟨pa, .inl (List.mem_append_left _ hp), hr⟩
          · obtain ⟨pa, hp, hr⟩ := forall₂_mem hV hxa; exact ⟨pa, .inr hp, hr⟩
        rw [hq] at hst; cases hst
        obtain ⟨q', hq', hrq, hplt⟩ := hpx
        rw [hq] at hq'; cases hq'
        obtain ⟨s', t', rv₀, hs', hr₀, hrel₀⟩ := hvs.1 x _ hx trivial
        rw [hq] at hs'; cases hs'
        rw [hrq] at hr₀; cases hr₀
        have hP : (⟨UInt64.ofNat pa⟩ : Pointer).address.toNat = pa :=
          UInt64.toNat_ofNat_of_lt (show pa < 2 ^ 64 from hplt)
        have hrel' : RObj R m₀ (.ctor ci objs sc) pa := by
          have h0 : RObj R m₀ (.ctor ci objs sc) (⟨UInt64.ofNat pa⟩ : Pointer).address.toNat := hrel₀
          rwa [hP] at h0
        obtain ⟨hhdr, hhold, -, -, hscs⟩ : HeaderAt m₀ pa ci.cidx ci.size ∧
            HeapHolds m₀ pa (ctorBytes ci.size ci.usize ci.ssize) ∧ objs.length = ci.size ∧
            RFields R m₀ objs (pa + ctorObjOff 0) ∧ ScalarsAt R m₀ pa ci sc := by
          rw [RObj_ctorN] at hrel'
          rcases hrel' with ⟨-, -, -, -, hsc0, -⟩ | ⟨h1, h2, h3, h4, h5, -⟩
          · rw [hsc0] at hv; simp at hv
          · exact ⟨h1, h2, h3, h4, h5⟩
        have hsa := hscs n v hv
        have hoff : scalarOff ci n = ctorScalarOff n 0 := by simp only [scalarOff, hn, ite_true]
        have hwid : scalarWidth R ci n = 8 := by simp only [scalarWidth, hn, ite_true]
        rw [hoff, hwid] at hsa
        have heven : pa % 2 = 0 := hhdr.2.2.2
        have hpG : pa ∈ G.map CEnt.a := by
          have h1 : pa % 2 = 1 ∨ pa ∈ (L ++ Tx) ++ G.flatMap CEnt.ws := by
            rcases hpref with h | h
            · exact .inr (List.mem_append_left _ h)
            · exact hBw pa h
          rcases h1 with h | h
          · omega
          · rcases hcl pa h with h' | h'
            · omega
            · exact h'
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hpG
        have hc := hch.obj g hg
        have hg8 := hch.udisj.size g (hch.sub g hg)
        have hcbE : ctorBytes ci.size ci.usize ci.ssize = 8 + 8 * ci.size + 8 * ci.usize + ci.ssize := rfl
        have hcw : ctorWords ci = ci.size + ci.usize := rfl
        have hcb : g.a + ctorBytes ci.size ci.usize ci.ssize ≤ g.a + g.s :=
          CAny.inObj hvw hc hhold (Nat.le_refl _) (by omega) (by omega)
        have hsa' : ScalarAt m (g.a + ctorScalarOff n 0) 8 v :=
          CHeapX.scalarAt hvw hch hg hsa (by unfold ctorScalarOff; omega)
            (by unfold ctorScalarOff; omega)
        refine ⟨⟨UInt64.ofNat g.a⟩, hrq, ?_⟩
        have hlt := hsa'.lt (by decide)
        rw [gepPtr_eq (by rw [hP]; omega), hP,
          llvmLoad_i64_of_wordAt hsa' (by unfold ctorScalarOff; omega) hT]
        refine OkOrFail.ok ⟨by omega, oldName_new digitFree_v, ?_, rfl, Regs.set_same _ _ _, ?_, hpre⟩
        · exact (AgreeBelow.set digitFree_a (Nat.le_refl _) _).trans
            (AgreeBelow.set digitFree_v (by omega) _)
        · exact hsa'.1
    · rw [hval]
      refine CTripleJ.conseq (ihk r) ?_ (fun _ _ h => h)
      rintro bs n' regs m ⟨hle, hold, hag, rfl, hr, hvlt, hnb, L, Bw, hO, hV, m₀, D, G, hvw, hinv, hvs,
        hch, hcl, hbud, hBw⟩
      have hrel : Rv R m₀ (.u 64) (.num v) (.int 64 (.val (BitVec.ofNat 64 v))) := by
        show 64 = 64 ∧ (BitVec.ofNat 64 v).toNat = v
        exact ⟨rfl, by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hvlt]⟩
      exact ⟨namesBelow_let hnb hle hold, L, Bw,
        listRel_imp_mem hO fun z hz q h => h.let (hyO' z hz) hnb hag,
        listRel_imp_mem hV fun z hz q h => h.let (hyV' z hz) hnb hag, m₀, D, G, hvw, hinv,
        ⟨varState_let (x := d.fvarId) hvs.1 hnb (Extends.refl _) hag hr hrel, hvs.2⟩, hch, hcl, hbud, hBw⟩

end PureVeir.Proof.RcMain.Free
