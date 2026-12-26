module

public import PureVeir.Proof.DivCases.InitD
import all Veir.Interpreter.Memory
import all Lean.Compiler.LCNF.Basic

/-!
# `inc` and `dec` in the divergence simulation

`inc x n`, `dec x n` (reference counting on): `n` direct calls of `pg_inc` (`pg_dec`) on the
register of `x`, then the continuation. Against an oracle below `callT`, where `callT` meets the
forward clause `RCNop` and returns one value (`RCOne`), each call returns with the heap extended
or diverges or fails (`TripleS.callLoop`); the continuation does not end where the code does not
(`sim_rc_cfgD`, the dual of pure-veir's `sim_rc_cfg`).
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {ctx : FnCtx} {T : MTy → TypeAttr} {call : CallOracle}

/-- The register `p` (made before `n₀`) holds an address on which `callT`'s call of `f`, in every
heap extending `m₁`, extends the heap and returns one value, or fails. -/
def CallNopS (callT : CallOracle) (f p : String) (n₀ : Nat) (regs₀ : Regs) (m₁ : MemoryState) :
    Prop :=
  ∃ rv, regs₀ p = some rv ∧ OldName n₀ p ∧ ∀ m, Extends m₁ m → HeapInv m →
    OkOrFail (callT (sym f) #[rv] m) fun r => Extends m r.1 ∧ HeapInv r.1 ∧ r.2.size = 1

/-- **A list of calls `f(p)`** against an oracle below `callT`: the registers change only at names
made after `n₀`, the heap extends `m₁`, or a call diverges or fails. -/
theorem TripleS.callLoop {callT : CallOracle}
    (f p : String) (n₀ : Nat) (regs₀ : Regs) (m₁ : MemoryState)
    (hle : ∀ s vs m, Extends m₁ m → call s vs m = .ub none ∨ call s vs m = callT s vs m) :
    ∀ l : List Nat, TripleS ctx T call (forIn l PUnit.unit (callBody f p))
      (fun n regs m => CallInv n₀ regs₀ m₁ n regs m ∧ CallNopS callT f p n₀ regs₀ m₁)
      (fun _ n regs m => CallInv n₀ regs₀ m₁ n regs m ∧ CallNopS callT f p n₀ regs₀ m₁)
  | [] => by
    simp only [List.forIn_nil]
    exact TripleS.conseq (TripleS.pure _ _) (fun _ _ _ h => h) (fun _ _ _ _ h => h)
  | a :: l => by
    simp only [List.forIn_cons]
    refine TripleS.bind (Q := fun r n regs m => r = .yield PUnit.unit ∧
      CallInv n₀ regs₀ m₁ n regs m ∧ CallNopS callT f p n₀ regs₀ m₁) ?_ ?_
    · unfold callBody
      refine TripleS.bind (Q := fun r n regs m => ∃ j, r = "v" ++ toString j ∧ n₀ ≤ j ∧ n = j + 1 ∧
          AgreeBelow n₀ regs₀ regs ∧ Extends m₁ m ∧ HeapInv m ∧ CallNopS callT f p n₀ regs₀ m₁)
        (TripleS.conseq (TripleS.fresh _)
          (fun n r m h => ⟨n, rfl, h.1.1, rfl, h.1.2.1, h.1.2.2.1, h.1.2.2.2, h.2⟩)
          (fun _ _ _ _ h => h))
        fun r => ?_
      refine TripleS.bind (Q := fun _ n regs m => CallInv n₀ regs₀ m₁ n regs m ∧
          CallNopS callT f p n₀ regs₀ m₁)
        ?_ fun _ => TripleS.conseq (TripleS.pure _ _) (fun n r m h => ⟨rfl, h⟩) (fun _ _ _ _ h => h)
      refine TripleS.conseq (TripleS.emit _ _) ?_ (fun _ _ _ _ h => h)
      rintro n regs m ⟨j, rfl, hj, rfl, ha, hext, hinv, hN⟩
      obtain ⟨rv, hp, hold, hc⟩ := id hN
      have hrp : regs p = some rv := by rw [ha p hold]; exact hp
      have hmap : [(p, MTy.ptr)].mapM (fun a => regs a.1) = some [rv] := by simp [hrp]
      rcases hle (sym f) #[rv] m hext with e | e
      · exact .inl ⟨[rv], hmap, by rw [e]; exact .inl rfl⟩
      · rcases hc m hext hinv with ⟨o, hf⟩ | ⟨⟨m', rs⟩, hok, hext', hinv', hsz⟩
        · exact .inl ⟨[rv], hmap, by rw [e, hf]; exact .inr ⟨o, rfl⟩⟩
        · obtain ⟨rv', rfl⟩ : ∃ rv', rs = #[rv'] := by
            rcases rs with ⟨_ | ⟨rv', _ | _⟩⟩ <;> simp at hsz
            exact ⟨rv', rfl⟩
          refine .inr ⟨(regs.set ("v" ++ toString j) rv', m'), ?_,
            ⟨by omega, ha.trans (AgreeBelow.set digitFree_v hj _), hext.trans hext', hinv'⟩, hN⟩
          rw [execOp_call1 hrp, e, hok]
          rfl
    · rintro (b | b)
      · exact TripleS.conseq (TripleS.pure _ _) (fun n r m h => absurd h.1 (by simp))
          (fun _ _ _ _ h => h)
      · exact TripleS.conseq (TripleS.callLoop f p n₀ regs₀ m₁ hle l) (fun n r m h => h.2)
          (fun _ _ _ _ h => h)

variable {R : RtCtx} {Pg : IProg} {m₀ : MemoryState}

/-- **`inc`/`dec` of an object variable bound to `q` that does not end**: `N` calls of `f` that
extend the heap or diverge or fail, then the continuation, which does not end. -/
theorem sim_rc_cfgD {callT : CallOracle}
    (hle : ∀ s vs m, (s = sym "pg_alloc" ∨ Extends m₀ m) → call s vs m = .ub none ∨
      call s vs m = callT s vs m)
    {env : Compiler.Env} {ρ : IEnv} {x : FVarId} {q : String} {N : Nat} {f : String}
    {c k : Code .impure}
    (hrc : ∀ m v rv, HeapInv m → Rv R m .obj v rv →
      OkOrFail (callT (sym f) #[rv] m) fun r => Extends m r.1 ∧ HeapInv r.1 ∧ r.2.size = 1)
    (hq : env.vars[x]? = some (q, .obj))
    (hev : (∀ kf, evalCode Pg kf ρ c = .timeout) → (∀ kf, SrcOK R Pg ctx.self kf ρ c) →
      (∀ kf, evalCode Pg kf ρ k = .timeout) ∧ (∀ kf, SrcOK R Pg ctx.self kf ρ k) ∧
        ∃ v, ρ.find? x = some v ∧ IVal.FirstClass v)
    (ihk : CTripleD ctx T call (LoopTails R Pg ctx m₀) (genCode env k)
      (CPreD R Pg ctx T call m₀ env ρ k)) :
    CTripleD ctx T call (LoopTails R Pg ctx m₀)
      (forIn [:N] PUnit.unit (callBody f q) >>= fun _ => genCode env k)
      (CPreD R Pg ctx T call m₀ env ρ c) := by
  refine CTripleD.of_forall (ι := Nat × Regs × MemoryState)
    (Pi := fun i bs n r m => n = i.1 ∧ r = i.2.1 ∧ m = i.2.2 ∧
      CPreD R Pg ctx T call m₀ env ρ c bs n r m) (fun _ => ?_)
    (fun bs n r m h => ⟨(n, r, m), rfl, rfl, rfl, h⟩)
  rename_i i
  obtain ⟨n₀, regs₀, m₁⟩ := i
  let Φ : List MBlock → Prop := fun bs => CPreD R Pg ctx T call m₀ env ρ c bs n₀ regs₀ m₁
  refine CTripleD.bind (Q' := fun bs _ n regs m => CallInv n₀ regs₀ m₁ n regs m ∧ Φ bs)
    (fun bs => ?_) fun _ => ?_
  · rw [Std.Legacy.Range.forIn_eq_forIn_range']
    have mk := fun (m₂ : MemoryState) (hE : Extends m₀ m₂) =>
      TripleS.callLoop (ctx := ctx) (T := T) f q n₀ regs₀ m₂
        (fun s vs m h => hle s vs m (.inr (hE.trans h))) (List.range' [:N].start [:N].size [:N].step)
    refine TripleS.conseq (TripleS.frame (Φ bs)
      (TripleS.assume (Extends m₀ m₁) (mk m₁) (mk m₀ (Extends.refl _)))) ?_
      (fun _ _ _ _ h => ⟨h.1.1, h.2⟩)
    rintro n regs m ⟨rfl, rfl, rfl, h⟩
    refine ⟨⟨⟨⟨Nat.le_refl _, AgreeBelow.refl _ _, Extends.refl _, h.2.2.1⟩, ?_⟩, h.2.2.2.1⟩, h⟩
    obtain ⟨hvs, hnb, hinv, -, hdiv, hsok, -⟩ := h
    obtain ⟨-, -, v, hv, hfc⟩ := hev hdiv hsok
    obtain ⟨s', t', rv, hs', hr, hrel⟩ := hvs x v (fcEnv_find ρ x v hv hfc) hfc
    rw [hq] at hs'
    cases hs'
    exact ⟨rv, hr, hnb x q .obj hq, fun m he hi => hrc m v rv hi (Rv_mono_ext he hrel)⟩
  · refine CTripleD.conseq ihk ?_
    rintro bs n regs m ⟨⟨hle', hag, hem, hinv'⟩, hvs, hnb, hinv, hext, hdiv, hsok, hjp, hlp⟩
    obtain ⟨hk', hsk, -⟩ := hev hdiv hsok
    exact ⟨hvs.mono hnb hem hag, hnb.mono hle', hinv', hext.trans hem, hk', hsk,
      hjp.mono hle' hag hem, hlp⟩

/-- `RCNop`'s clause with `RCOne`: the call returns one value. -/
theorem okOrFail_one {callT : CallOracle} (hone : RCOne callT) {f : String}
    (hf : f = "pg_inc" ∨ f = "pg_dec") {a : Array RuntimeValue} {m : MemoryState}
    {Q : MemoryState × Array RuntimeValue → Prop} (h : OkOrFail (callT (sym f) a m) Q) :
    OkOrFail (callT (sym f) a m) fun r => Q r ∧ r.2.size = 1 := by
  rcases h with h | ⟨⟨m', rs⟩, he, hq⟩
  · exact .inl h
  · exact .inr ⟨(m', rs), he, hq, hone f hf a m m' rs he⟩

/-! ## The case lemmas -/

variable {rcOn : Bool} {sl : Option (Name × List RTy)} {rt : RTy}
  {Δ : FVarId → Option (List RTy)} {Γ : Ctx}

/-- The λpure run of `inc`/`dec` that does not end: the continuation does not end. -/
theorem rc_div_ev {ρ : IEnv} {c k : Code .impure} {x : FVarId}
    (hstep : ∀ kf, evalCode Pg (kf + 1) ρ c = evalCode Pg kf ρ k)
    (hsrc : ∀ kf, SrcOK R Pg ctx.self (kf + 1) ρ c →
      (∃ v, ρ.find? x = some v ∧ IVal.FirstClass v) ∧ SrcOK R Pg ctx.self kf ρ k) :
    (∀ kf, evalCode Pg kf ρ c = .timeout) → (∀ kf, SrcOK R Pg ctx.self kf ρ c) →
      (∀ kf, evalCode Pg kf ρ k = .timeout) ∧ (∀ kf, SrcOK R Pg ctx.self kf ρ k) ∧
        ∃ v, ρ.find? x = some v ∧ IVal.FirstClass v :=
  fun hd hs => ⟨fun kf => (hstep kf).symm.trans (hd (kf + 1)), fun kf => (hsrc kf (hs (kf + 1))).2,
    (hsrc 0 (hs 1)).1⟩

theorem sim_div_case_inc (H : CfgHypD rcOn ctx T call R Pg sl rt m₀) {x : FVarId} {N : Nat}
    {c p : Bool} {k : Code .impure} {hh : Purity.impure = .impure} (hon : rcOn = true)
    (hx : Γ x = some .obj) (hm : (!c && p) = false) (ih : CfgSimD ctx T call R Pg m₀ Δ Γ k) :
    CfgSimD ctx T call R Pg m₀ Δ Γ (.inc x N c p k hh) := by
  obtain ⟨callT, hle, hfwd, -, hone, -⟩ := H
  have hrc := (hfwd 0).rc hon
  intro env hobj hjo ρ
  rw [genCode]
  refine CTripleD.bind_var fun st hst => ?_
  obtain ⟨q, t⟩ := st
  have ht : t = .obj := by
    have := hobj x q t hst; rw [hx] at this; exact (Option.some.inj this).symm
  subst ht
  simp only [hm, Bool.false_eq_true, ite_false]
  refine sim_rc_cfgD hle (fun m v rv hi hr =>
    (okOrFail_one (hone hon) (.inl rfl) (hrc.inc m v rv hi hr)).mono fun _ h => ⟨h.1.1, h.1.2, h.2⟩)
    hst (rc_div_ev (fun kf => by simp only [evalCode]) (fun kf h => by simpa only [SrcOK] using h))
    (ih env hobj hjo ρ)

theorem sim_div_case_dec (H : CfgHypD rcOn ctx T call R Pg sl rt m₀) {x : FVarId} {N : Nat}
    {c p : Bool} {o : Option Nat} {k : Code .impure} {hh : Purity.impure = .impure}
    (hon : rcOn = true) (hx : Γ x = some .obj) (ih : CfgSimD ctx T call R Pg m₀ Δ Γ k) :
    CfgSimD ctx T call R Pg m₀ Δ Γ (.dec x N c p o k hh) := by
  obtain ⟨callT, hle, hfwd, -, hone, -⟩ := H
  have hrc := (hfwd 0).rc hon
  intro env hobj hjo ρ
  rw [genCode]
  refine CTripleD.bind_var fun st hst => ?_
  obtain ⟨q, t⟩ := st
  have ht : t = .obj := by
    have := hobj x q t hst; rw [hx] at this; exact (Option.some.inj this).symm
  subst ht
  refine sim_rc_cfgD hle (fun m v rv hi hr =>
    (okOrFail_one (hone hon) (.inr rfl) (hrc.dec m v rv hi hr)).mono fun _ h => ⟨h.1.1, h.1.2, h.2⟩)
    hst (rc_div_ev (fun kf => by simp only [evalCode]) (fun kf h => by simpa only [SrcOK] using h))
    (ih env hobj hjo ρ)

end PureVeir.Proof
