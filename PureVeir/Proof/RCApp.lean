module

public import PureVeir.Proof.RCPap
public import PureVeir.Proof.SimClo
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory
import all Veir.Data.LLVM.Int.Basic
import all Lean.Compiler.LCNF.Basic

/-!
# Closure applications under the counted heap

With reference counting the generator compiles `let y := h x` (a closure application with one
argument) as one call `pg_apply_1(c, x)` of the runtime helper (`applyFnRC`, the `pg_apply_1`
protocol of `compileProgRC`); the pass consumes `h` and `x` (`RC.consumed`): both references move
into the call, which returns one reference to the result.

* `ApplySpecC R Pg call Bf Pre`: the specification of the oracle at `@"pg_apply_1"` under the
  counted heap, as `CallSpecC` is for a declaration: on a counted heap whose references outside
  the heap are `c`, `x` and `Tx`, with `c` related to `vc` and `x` to `vx` on a view, the budget
  `Bf vc vx` and the precondition `Pre vc vx`, the call returns an address related on an extended
  view to the value of `applyVal Pg _ vc [vx]`, holding one reference, with the counting invariant
  for `Tx`.
* `sim_app_cntJ`: the rule for `let y := h x` under `ApplySpecC`.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {ctx : FnCtx} {T : MTy → TypeAttr} {call : CallOracle} {Φ : List MBlock → Prop}

/-- **The specification of `pg_apply_1` under the counted heap** (a named hypothesis on the
    oracle): the call consumes the references `c` (to a closure related to `vc`) and `x` (related
    to `vx`), and returns one reference to the result of the application. -/
structure ApplySpecC (R : RtCtx) (Pg : IProg) (call : CallOracle) (Bf : IVal → IVal → Nat)
    (Pre : IVal → IVal → Prop) : Prop where
  spec : ∀ (U G : List CEnt) (c x : Nat) (Tx : List Nat) (vc vx : IVal) (k : Nat)
      (m m₀ : MemoryState) (D : List Nat),
    CountViewD (U.map CEnt.a) D m₀ m → HeapInv m₀ → GlobalsOK m₀ →
    RObj R m₀ vc c → RObj R m₀ vx x → c < 2 ^ 64 → x < 2 ^ 64 →
    CHeap U m G (c :: x :: Tx) → CClosed G (c :: x :: Tx) →
    total G (c :: x :: Tx) + (Bf vc vx + k) < 2 ^ 32 → Pre vc vx →
    OkOrFail (call (sym "pg_apply_1")
        #[.addr (.val ⟨UInt64.ofNat c⟩), .addr (.val ⟨UInt64.ofNat x⟩)] m)
      fun r => ∃ w, (∃ n, applyVal Pg n vc [vx] = .ok w) ∧ IVal.FirstClass w ∧ ∃ p,
        r.2 = #[.addr (.val ⟨UInt64.ofNat p⟩)] ∧ p < 2 ^ 64 ∧
        ∃ (U' : List CEnt) (m₀' : MemoryState) (D' : List Nat) (G' : List CEnt),
          CountViewD (U'.map CEnt.a) D' m₀' r.1 ∧ HeapInv m₀' ∧ Extends m₀ m₀' ∧ RObj R m₀' w p ∧
          CHeap U' r.1 G' (p :: Tx) ∧ CClosed G' (p :: Tx) ∧ total G' (p :: Tx) + k < 2 ^ 32

/-- **`ApplySpecC` is monotone in the budget**. -/
theorem ApplySpecC.mono_budget {R : RtCtx} {Pg : IProg} {Bf Bf' : IVal → IVal → Nat}
    {Pre : IVal → IVal → Prop} (h : ApplySpecC R Pg call Bf Pre)
    (hle : ∀ vc vx, Bf vc vx ≤ Bf' vc vx) : ApplySpecC R Pg call Bf' Pre := by
  refine ⟨fun U G c x Tx vc vx k m m₀ D hv hinv hgl hrc hrx hc hx hch hcl hbud hpre => ?_⟩
  have hl := hle vc vx
  refine (h.spec U G c x Tx vc vx (k + (Bf' vc vx - Bf vc vx)) m m₀ D hv hinv hgl hrc hrx hc hx hch
    hcl (by omega) hpre).mono ?_
  rintro r ⟨w, hcd, hfc, p, hr2, hplt, U', m₀', D', G', hv', hinv', hext, hrw, hch', hcl', hbud'⟩
  exact ⟨w, hcd, hfc, p, hr2, hplt, U', m₀', D', G', hv', hinv', hext, hrw, hch', hcl', by omega⟩

/-- `sim_app_cntJ` with the continuation's triple only for the results of the evaluation; for the
    other values the continuation's structure (`h0`). -/
theorem sim_app_cntJR {R : RtCtx} {Pg : IProg} {M : MemoryState} {U : List CEnt} {env : Compiler.Env}
    {ρ : IEnv} {O V V' : List FVarId} {Tx : List Nat} {B Bk : Nat} {Bf : IVal → IVal → Nat}
    {Pre : IVal → IVal → Prop} {d : LetDecl .impure} {k : Code .impure} {h x : FVarId} {vh vx : IVal}
    (hN : ctx.applyN = false)
    (hval : d.value = .fvar h #[.fvar x]) (hty : rtyOf d.type = .ok .obj)
    (hqh : ∃ q, env.vars[h]? = some (q, .obj)) (hqx : ∃ q, env.vars[x]? = some (q, .obj))
    (hρh : ρ.find? h = some vh) (hfh : IVal.FirstClass vh) (hρx : ρ.find? x = some vx)
    (hfx : IVal.FirstClass vx)
    (hspec : ApplySpecC R Pg call Bf Pre) (hpre : Pre vh vx)
    (hV' : ∀ y ∈ V', y ∈ O) (hyO : d.fvarId ∉ O) (hyV : d.fvarId ∉ V') (hB : Bf vh vx + Bk ≤ B)
    {Qw : IVal → RuntimeValue → MemoryState → Prop}
    (h0 : ∀ r, CTripleJ ctx T call Φ (genCode { env with vars := env.vars.insert d.fvarId (r, .obj) } k)
      (fun _ _ _ _ => False) (fun rv m => ∃ w, (∃ n, applyVal Pg n vh [vx] = .ok w) ∧ Qw w rv m))
    (ihk : ∀ r w, IVal.FirstClass w → (∃ n, applyVal Pg n vh [vx] = .ok w) → CTripleJ ctx T call Φ
      (genCode { env with vars := env.vars.insert d.fvarId (r, .obj) } k)
      (CntPreE R M { env with vars := env.vars.insert d.fvarId (r, .obj) } ((d.fvarId, w) :: ρ)
        (d.fvarId :: O) V' Tx Bk) (Qw w)) :
    CTripleJ ctx T call Φ (genCode env (.let d k)) (CntPre R M U env ρ (h :: x :: O) V Tx B)
      (fun rv m => ∃ w, (∃ n, applyVal Pg n vh [vx] = .ok w) ∧ Qw w rv m) := by
  have hyO' : ∀ z ∈ O, z ≠ d.fvarId := fun z hz h => hyO (h ▸ hz)
  have hyV' : ∀ z ∈ V', z ≠ d.fvarId := fun z hz h => hyV (h ▸ hz)
  obtain ⟨qh, hqh⟩ := hqh
  obtain ⟨qx, hqx⟩ := hqx
  rw [genCode]
  refine CTripleJ.bind_read ?_
  dsimp only
  split
  · rename_i f' args' hfa x' loop heq
    simp only [Prod.mk.injEq] at heq
    rw [hval] at heq; exact absurd heq.1 (by simp)
  · simp only [rty, hty, pure_bind]
    refine CTripleJ.of_forall (ι := Nat × Regs × MemoryState)
      (Pi := fun i bs n r m => n = i.1 ∧ r = i.2.1 ∧ m = i.2.2 ∧
        CntPre R M U env ρ (h :: x :: O) V Tx B bs n r m)
      (Q := fun _ rv m => ∃ w, (∃ n, applyVal Pg n vh [vx] = .ok w) ∧ Qw w rv m) (fun i => ?_)
      (fun bs n r m h => ⟨(n, r, m), ⟨rfl, rfl, rfl, h⟩, fun _ _ h => h⟩)
    obtain ⟨n₀, regs₀, m₁⟩ := i
    let Mid : String → Nat → Regs → MemoryState → Prop := fun r n regs m =>
      n₀ ≤ n ∧ OldName n r ∧ AgreeBelow n₀ regs₀ regs ∧ NamesBelow env n₀ ∧
      ∃ (w : IVal) (p : Nat) (L' Bw : List Nat) (m₀ m₀' : MemoryState) (U' : List CEnt)
        (D' : List Nat) (G' : List CEnt),
        (∃ kn, applyVal Pg kn vh [vx] = .ok w) ∧ IVal.FirstClass w ∧
        regs r = some (.addr (.val ⟨UInt64.ofNat p⟩)) ∧ p < 2 ^ 64 ∧
        ListRel (VarAddr env regs₀) O L' ∧ ListRel (VarAddr env regs₀) V' Bw ∧ (∀ q ∈ Bw, q ∈ L') ∧
        VS R M env ρ regs₀ m₀ ∧ Extends m₀ m₀' ∧
        CountViewD (U'.map CEnt.a) D' m₀' m ∧ HeapInv m₀' ∧ RObj R m₀' w p ∧
        CHeap U' m G' (p :: (L' ++ Tx)) ∧ CClosed G' (p :: (L' ++ Tx)) ∧
        total G' (p :: (L' ++ Tx)) + Bk < 2 ^ 32
    refine CTripleJ.bind (Q' := fun bs r n regs m => Mid r n regs m) (fun bs => ?_) fun r => ?_
    · rw [hval]
      refine Triple.of_run_eq (genLet_fvar1 hN env h (.fvar x)) ?_
      refine Triple.bind_var fun ct hct => ?_
      obtain ⟨c, t⟩ := ct
      rw [hqh] at hct
      simp only [Option.some.injEq, Prod.mk.injEq] at hct
      obtain ⟨rfl, rfl⟩ := hct
      simp only [coerce, pure_bind]
      let Q1 : String → Nat → Regs → MemoryState → Prop := fun s n regs m =>
        OkOrFail (execOp T call (.call (nm "v" n) .ptr "pg_apply_1" [(qh, .ptr), (s, .ptr)]) (regs, m))
          fun st => Mid (nm "v" n) (n + 1) st.1 st.2
      have hobjx : ObjArg env (.fvar x) := fun s t hs => by rw [hqx] at hs; cases hs; rfl
      refine Triple.conseq (Triple.bind (argAs_spec hobjx Q1) fun s =>
        Triple.bind (Triple.fresh (p := "v") (fun r n regs m => OkOrFail (execOp T call
            (.call r .ptr "pg_apply_1" [(qh, .ptr), (s, .ptr)]) (regs, m))
            fun st => Mid r n st.1 st.2)) fun r =>
          Triple.bind (Triple.emit (.call r .ptr "pg_apply_1" [(qh, .ptr), (s, .ptr)])
            (fun _ => Mid r)) fun _ =>
          Triple.pure r Mid) ?_ (fun _ _ _ _ h => h)
      rintro n regs m ⟨rfl, rfl, rfl, hnb, L, Bw, hL, hV, m₀, D, G, hv, hinv, hvs, hch, hcl, hbud, hBw⟩
      refine ⟨fun x' hx' s hs => ?_, fun hnot => absurd rfl (hnot x)⟩
      cases hx'
      rw [hqx] at hs
      simp only [Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, -⟩ := hs
      cases hL with
      | cons hah hL' =>
        rename_i ph Lr
        cases hL' with
        | cons hax hLO =>
          rename_i px L'
          obtain ⟨q1, hq1, hr1, hph⟩ := hah
          rw [hqh] at hq1
          simp only [Option.some.injEq, Prod.mk.injEq] at hq1
          obtain ⟨rfl, -⟩ := hq1
          obtain ⟨q2, hq2, hr2, hpx⟩ := hax
          rw [hqx] at hq2
          simp only [Option.some.injEq, Prod.mk.injEq] at hq2
          obtain ⟨rfl, -⟩ := hq2
          obtain ⟨Bw', hV'r, hBw'⟩ := forall₂_sub hLO V' hV'
          have hrel1 : ∀ (z : FVarId) (q : String) (v : IVal) (pz : Nat), ρ.find? z = some v →
              IVal.FirstClass v → env.vars[z]? = some (q, .obj) →
              regs q = some (.addr (.val ⟨UInt64.ofNat pz⟩)) → pz < 2 ^ 64 → RObj R m₀ v pz := by
            intro z q v pz hz hfz hq hrz hlt
            obtain ⟨s', t', rv, hs', hr', hrel'⟩ := hvs.1 z v hz hfz
            rw [hq] at hs'
            simp only [Option.some.injEq, Prod.mk.injEq] at hs'
            obtain ⟨rfl, rfl⟩ := hs'
            rw [hrz] at hr'
            simp only [Option.some.injEq] at hr'
            subst hr'
            have e : (UInt64.ofNat pz).toNat = pz := UInt64.toNat_ofNat_of_lt (show pz < 2 ^ 64 from hlt)
            have h0 : RObj R m₀ v (UInt64.ofNat pz).toNat := hrel'
            rwa [e] at h0
          simp only [Q1, execOp, List.mapM_cons, List.mapM_nil, hr1, hr2]
          refine (hspec.spec U G ph px (L' ++ Tx) vh vx Bk m m₀ D hv hinv (hvs.2.2.ext hvs.2.1)
            (hrel1 h _ vh ph hρh hfh hqh hr1 hph) (hrel1 x _ vx px hρx hfx hqx hr2 hpx) hph hpx hch hcl
            (by simp only [List.cons_append] at hbud; omega) hpre).bind
            fun res ⟨w, hcd, hfc, p, hr2', hplt, U', m₀', D', G', hv', hinv', hext, hrw, hch', hcl', hbud'⟩ => ?_
          obtain ⟨m', rs⟩ := res
          simp only at hr2'
          subst hr2'
          refine OkOrFail.ok ⟨by omega, oldName_new digitFree_v, AgreeBelow.set digitFree_v (Nat.le_refl _) _,
            hnb, w, p, L', Bw', m₀, m₀', U', D', G', hcd, hfc, Regs.set_same _ _ _, hplt, hLO, hV'r, hBw', hvs,
            hext, hv', hinv', hrw, hch', hcl', hbud'⟩
    · rw [hval]
      dsimp only
      refine CTripleJ.of_forall_struct
        (ι := {w : IVal // IVal.FirstClass w ∧ ∃ kn, applyVal Pg kn vh [vx] = .ok w})
        (Pi := fun X bs n regs m => CntPreE R M { env with vars := env.vars.insert d.fvarId (r, .obj) }
          ((d.fvarId, X.1) :: ρ) (d.fvarId :: O) V' Tx Bk bs n regs m ∧
          (∃ kn, applyVal Pg kn vh [vx] = .ok X.1))
        (Q := fun X rv m => Qw X.1 rv m ∧ (∃ kn, applyVal Pg kn vh [vx] = .ok X.1))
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

/-- **The closure-application rule under the counted heap**: `let y := h x` with `h` and `x` owned
    object variables (their references first among the owned ones), bound to `vh` and `vx`: one
    call of `pg_apply_1` under its specification; `y` is owned with the returned reference and
    bound to the value of the application. -/
theorem sim_app_cntJ {R : RtCtx} {Pg : IProg} {M : MemoryState} {U : List CEnt} {env : Compiler.Env}
    {ρ : IEnv} {O V V' : List FVarId} {Tx : List Nat} {B Bk : Nat} {Bf : IVal → IVal → Nat}
    {Pre : IVal → IVal → Prop} {d : LetDecl .impure} {k : Code .impure} {h x : FVarId} {vh vx : IVal}
    (hN : ctx.applyN = false)
    (hval : d.value = .fvar h #[.fvar x]) (hty : rtyOf d.type = .ok .obj)
    (hqh : ∃ q, env.vars[h]? = some (q, .obj)) (hqx : ∃ q, env.vars[x]? = some (q, .obj))
    (hρh : ρ.find? h = some vh) (hfh : IVal.FirstClass vh) (hρx : ρ.find? x = some vx)
    (hfx : IVal.FirstClass vx)
    (hspec : ApplySpecC R Pg call Bf Pre) (hpre : Pre vh vx)
    (hV' : ∀ y ∈ V', y ∈ O) (hyO : d.fvarId ∉ O) (hyV : d.fvarId ∉ V') (hB : Bf vh vx + Bk ≤ B)
    {Qw : IVal → RuntimeValue → MemoryState → Prop}
    (ihk : ∀ r w, IVal.FirstClass w → CTripleJ ctx T call Φ
      (genCode { env with vars := env.vars.insert d.fvarId (r, .obj) } k)
      (CntPreE R M { env with vars := env.vars.insert d.fvarId (r, .obj) } ((d.fvarId, w) :: ρ)
        (d.fvarId :: O) V' Tx Bk) (Qw w)) :
    CTripleJ ctx T call Φ (genCode env (.let d k)) (CntPre R M U env ρ (h :: x :: O) V Tx B)
      (fun rv m => ∃ w, (∃ n, applyVal Pg n vh [vx] = .ok w) ∧ Qw w rv m) :=
  sim_app_cntJR hN hval hty hqh hqx hρh hfh hρx hfx hspec hpre hV' hyO hyV hB
    (fun r => CTripleJ.falsePre (ihk r (default : {w : IVal // IVal.FirstClass w}).1
      (default : {w : IVal // IVal.FirstClass w}).2) _) fun r w hw _ => ihk r w hw

end PureVeir.Proof
