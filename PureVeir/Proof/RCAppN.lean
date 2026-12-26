module

public import PureVeir.Proof.RCApp
public import PureVeir.Proof.SimChain
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory
import all Veir.Data.LLVM.Int.Basic
import all Lean.Compiler.LCNF.Basic

/-!
# Closure applications with any number of arguments under the counted heap

With reference counting the generator compiles `let y := h x₁ … xₖ` as a chain of `k` calls of
`pg_apply_1`, each on the result of the previous one (`genFvarChain`, protocol
`ctx.applyN = false`); the pass consumes `h` and every `xᵢ` (`RC.consumed`).

* `applyVal_append`: an application to `xs` followed by an application of its result to `ys` is
  the application to `xs ++ ys` (λpure semantics, any closure).
* `ChainC Pg Bf Pre A v vs`: every step of the chain satisfies the precondition `Pre` of
  `ApplySpecC`, with budget at most `A`, for every intermediate result.
* `appChain_cnt`: the loop of the chain under `ApplySpecC`.
* `sim_appN_cntJ`: the rule for `let y := h x₁ … xₖ` (`k ≥ 0` variable arguments).
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {ctx : FnCtx} {T : MTy → TypeAttr} {call : CallOracle} {Φ : List MBlock → Prop}

/-! ## Composition of applications -/

/-- **Composition of applications** (λpure): if `v` applied to `xs` returns `c` and `c` applied to
    `ys` returns `w`, then `v` applied to `xs ++ ys` returns `w` (at some fuel). -/
theorem applyVal_append {Pg : IProg} :
    ∀ (n : Nat) (v : IVal) (xs : List IVal) (c : IVal) {n' : Nat} {ys : List IVal} {w : IVal},
      applyVal Pg n v xs = .ok c → applyVal Pg n' c ys = .ok w →
      ∃ N, applyVal Pg N v (xs ++ ys) = .ok w
  | 0, v, xs, c, n', ys, w, h, _ => by simp [applyVal] at h
  | n + 1, v, [], c, n', ys, w, h, h' => by
    rw [applyVal_nil] at h; cases h; exact ⟨n', by simpa using h'⟩
  | n + 1, v, x :: xs, c, n', ys, w, h, h' => by
    cases v with
    | pap g us =>
      cases har : Pg.arity? g with
      | none => simp [applyVal, har] at h
      | some ar =>
        by_cases hlt : (us ++ x :: xs).length < ar
        · simp only [applyVal, har, hlt, ite_true] at h
          cases h
          cases ys with
          | nil =>
            cases n' with
            | zero => simp [applyVal] at h'
            | succ n' =>
              rw [applyVal_nil] at h'; cases h'
              exact ⟨n + 1, by simp only [List.append_nil, applyVal, har, hlt, ite_true]⟩
          | cons y ys =>
            cases n' with
            | zero => simp [applyVal] at h'
            | succ n' =>
              refine ⟨n' + 1, ?_⟩
              simp only [applyVal, har, List.cons_append, List.append_assoc] at h' ⊢
              exact h'
        · simp only [applyVal, har, hlt, ite_false] at h
          cases hc : callDecl Pg n g ((us ++ x :: xs).take ar) with
          | ok r =>
            rw [hc] at h
            simp only [Res.bind_ok] at h
            obtain ⟨N, hN⟩ := applyVal_append n r _ c h h'
            refine ⟨max n N + 1, ?_⟩
            have hge : ¬ (us ++ x :: (xs ++ ys)).length < ar := by
              simp only [List.length_append, List.length_cons] at hlt ⊢; omega
            have hle : ar ≤ (us ++ x :: xs).length := by omega
            have heq : us ++ x :: (xs ++ ys) = (us ++ x :: xs) ++ ys := by simp
            have ht : (us ++ x :: (xs ++ ys)).take ar = (us ++ x :: xs).take ar := by
              rw [heq, List.take_append_of_le_length hle]
            have hd : (us ++ x :: (xs ++ ys)).drop ar = (us ++ x :: xs).drop ar ++ ys := by
              rw [heq, List.drop_append_of_le_length hle]
            simp only [List.cons_append, applyVal, har, hge, ite_false, ht, hd]
            rw [callDecl_mono Pg hc (by simp) (Nat.le_max_left n N)]
            simp only [Res.bind_ok]
            exact applyVal_mono Pg hN (by simp) (Nat.le_max_right n N)
          | stuck => rw [hc] at h; cases h
          | timeout => rw [hc] at h; cases h
    | _ => simp [applyVal] at h

/-! ## The chain -/

/-- **The precondition of a chain of applications**: `v` applied to `vs` one argument at a time;
    each step satisfies `Pre` with budget at most `A`, for every intermediate result. -/
def ChainC (Pg : IProg) (Bf : IVal → IVal → Nat) (Pre : IVal → IVal → Prop) (A : Nat) :
    IVal → List IVal → Prop
  | _, [] => True
  | v, x :: xs => Pre v x ∧ Bf v x ≤ A ∧
      ∀ w, (∃ n, applyVal Pg n v [x] = .ok w) → IVal.FirstClass w → ChainC Pg Bf Pre A w xs

/-- The post-condition of the chain (as the intermediate condition of `sim_app_cntJ`): the
    register `r` holds a reference to the result `w` of the application of `vh` to `vs`. -/
def AppNMid (R : RtCtx) (Pg : IProg) (M : MemoryState) (env : Compiler.Env) (ρ : IEnv)
    (O V' : List FVarId) (Tx : List Nat) (Bk : Nat) (vh : IVal) (vs : List IVal) (n₀ : Nat)
    (regs₀ : Regs) : String → Nat → Regs → MemoryState → Prop := fun r n regs m =>
  n₀ ≤ n ∧ OldName n r ∧ AgreeBelow n₀ regs₀ regs ∧ NamesBelow env n₀ ∧
  ∃ (w : IVal) (p : Nat) (L' Bw : List Nat) (m₀ m₀' : MemoryState) (U' : List CEnt)
    (D' : List Nat) (G' : List CEnt),
    (∃ kn, applyVal Pg kn vh vs = .ok w) ∧ IVal.FirstClass w ∧
    regs r = some (.addr (.val ⟨UInt64.ofNat p⟩)) ∧ p < 2 ^ 64 ∧
    ListRel (VarAddr env regs₀) O L' ∧ ListRel (VarAddr env regs₀) V' Bw ∧ (∀ q ∈ Bw, q ∈ L') ∧
    VS R M env ρ regs₀ m₀ ∧ Extends m₀ m₀' ∧
    CountViewD (U'.map CEnt.a) D' m₀' m ∧ HeapInv m₀' ∧ RObj R m₀' w p ∧
    CHeap U' m G' (p :: (L' ++ Tx)) ∧ CClosed G' (p :: (L' ++ Tx)) ∧
    total G' (p :: (L' ++ Tx)) + Bk < 2 ^ 32

/-- The invariant of the loop of the chain: the register `c` holds a reference to the current
    closure `vc`, the arguments `ys` left (values `vys`, references `pys`) are still owned. -/
def AppNInv (R : RtCtx) (Pg : IProg) (M : MemoryState) (env : Compiler.Env) (ρ : IEnv)
    (O V' : List FVarId) (Tx : List Nat) (Bk : Nat) (Bf : IVal → IVal → Nat)
    (Pre : IVal → IVal → Prop) (A : Nat) (vh : IVal) (vs : List IVal) (n₀ : Nat) (regs₀ : Regs)
    (ys : List FVarId) (vys : List IVal) : String → Nat → Regs → MemoryState → Prop := fun c n regs m =>
  n₀ ≤ n ∧ OldName n c ∧ AgreeBelow n₀ regs₀ regs ∧ NamesBelow env n₀ ∧
  ∃ (vc : IVal) (pc : Nat) (pys L' Bw : List Nat) (m₀ m₀' : MemoryState) (U' : List CEnt)
    (D' : List Nat) (G' : List CEnt),
    (∀ w, (∃ kn, applyVal Pg kn vc vys = .ok w) → ∃ kn, applyVal Pg kn vh vs = .ok w) ∧
    IVal.FirstClass vc ∧ regs c = some (.addr (.val ⟨UInt64.ofNat pc⟩)) ∧ pc < 2 ^ 64 ∧
    ListRel (VarAddr env regs₀) ys pys ∧
    ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) ys vys ∧
    ListRel (VarAddr env regs₀) O L' ∧ ListRel (VarAddr env regs₀) V' Bw ∧ (∀ q ∈ Bw, q ∈ L') ∧
    VS R M env ρ regs₀ m₀ ∧ Extends m₀ m₀' ∧
    CountViewD (U'.map CEnt.a) D' m₀' m ∧ HeapInv m₀' ∧ RObj R m₀' vc pc ∧
    CHeap U' m G' (pc :: (pys ++ L' ++ Tx)) ∧ CClosed G' (pc :: (pys ++ L' ++ Tx)) ∧
    total G' (pc :: (pys ++ L' ++ Tx)) + (ys.length * A + Bk) < 2 ^ 32 ∧
    ChainC Pg Bf Pre A vc vys

/-- The relation of a variable of the environment to its address on the view. -/
theorem robj_of_vs {R : RtCtx} {M m₀ : MemoryState} {env : Compiler.Env} {ρ : IEnv} {regs : Regs}
    (hvs : VS R M env ρ regs m₀) {z : FVarId} {q : String} {v : IVal} {pz : Nat}
    (hz : ρ.find? z = some v) (hfz : IVal.FirstClass v) (hq : env.vars[z]? = some (q, .obj))
    (hrz : regs q = some (.addr (.val ⟨UInt64.ofNat pz⟩))) (hlt : pz < 2 ^ 64) : RObj R m₀ v pz := by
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

/-- **The loop of the chain of `pg_apply_1` calls** under `ApplySpecC`: from the invariant with
    the arguments `ys` left, the loop ends with the chain's result in the returned register. -/
theorem appChain_cnt {R : RtCtx} {Pg : IProg} {M : MemoryState} {env : Compiler.Env} {ρ : IEnv}
    {O V' : List FVarId} {Tx : List Nat} {Bk : Nat} {Bf : IVal → IVal → Nat}
    {Pre : IVal → IVal → Prop} {A : Nat} {vh : IVal} {vs : List IVal} {n₀ : Nat} {regs₀ : Regs}
    (hspec : ApplySpecC R Pg call Bf Pre) :
    ∀ (ys : List FVarId) (vys : List IVal) (c : String),
      (∀ y ∈ ys, ∃ q, env.vars[y]? = some (q, .obj)) →
      Triple ctx T call (forIn (ys.map Arg.fvar) c (chainStep env))
        (AppNInv R Pg M env ρ O V' Tx Bk Bf Pre A vh vs n₀ regs₀ ys vys c)
        (fun r => AppNMid R Pg M env ρ O V' Tx Bk vh vs n₀ regs₀ r)
  | [], vys, c, _ => by
    simp only [List.map_nil, List.forIn_nil]
    refine Triple.conseq (Triple.pure c _) ?_ (fun _ _ _ _ h => h)
    rintro n regs m ⟨hn, hold, hag, hnb, vc, pc, pys, L', Bw, m₀, m₀', U', D', G', hcomp, hfc, hrc, hplt,
      hpys, hvys, hLO, hV'r, hBw, hvs, hext, hv', hinv', hrw, hch', hcl', hbud', -⟩
    cases hpys
    cases hvys
    obtain ⟨kn, hkn⟩ := hcomp vc ⟨1, applyVal_nil Pg 0 vc⟩
    exact ⟨hn, hold, hag, hnb, vc, pc, L', Bw, m₀, m₀', U', D', G', ⟨kn, hkn⟩, hfc, hrc, hplt, hLO, hV'r,
      hBw, hvs, hext, hv', hinv', hrw, by simpa using hch', by simpa using hcl',
      by simpa using hbud'⟩
  | y :: ys, vys, c, hq => by
    simp only [List.map_cons, List.forIn_cons, chainStep, bind_assoc, pure_bind]
    let J : String → Nat → Regs → MemoryState → Prop :=
      fun c' => AppNInv R Pg M env ρ O V' Tx Bk Bf Pre A vh vs n₀ regs₀ ys vys.tail c'
    let Q2 : String → String → Nat → Regs → MemoryState → Prop := fun x r n regs m =>
      OkOrFail (execOp T call (.call r .ptr "pg_apply_1" [(c, .ptr), (x, .ptr)]) (regs, m))
        fun s => J r n s.1 s.2
    let Q1 : String → Nat → Regs → MemoryState → Prop := fun x n regs m => Q2 x (nm "v" n) (n + 1) regs m
    obtain ⟨qy, hqy⟩ := hq y List.mem_cons_self
    have hobjy : ObjArg env (.fvar y) := fun s t hs => by rw [hqy] at hs; cases hs; rfl
    refine Triple.conseq (Triple.bind (argAs_spec hobjy Q1) fun x =>
      Triple.bind (Triple.fresh (p := "v") (Q2 x)) fun r =>
      Triple.bind (Triple.emit (.call r .ptr "pg_apply_1" [(c, .ptr), (x, .ptr)]) (fun _ => J r))
        fun _ => appChain_cnt hspec ys vys.tail r fun z hz => hq z (List.mem_cons_of_mem _ hz))
      ?_ (fun _ _ _ _ h => h)
    rintro n regs m ⟨hn, hold, hag, hnb, vc, pc, pys, L', Bw, m₀, m₀', U', D', G', hcomp, hfc, hrc, hplt,
      hpys, hvys, hLO, hV'r, hBw, hvs, hext, hv', hinv', hrw, hch', hcl', hbud', hchain⟩
    refine ⟨fun x' hx' s hs => ?_, fun hnot => absurd rfl (hnot y)⟩
    cases hx'
    rw [hqy] at hs
    simp only [Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, -⟩ := hs
    cases hpys with
    | cons hay hpys' =>
      rename_i py pys'
      cases hvys with
      | cons hvy hvys' =>
        rename_i vy vys'
        obtain ⟨q2, hq2, hr2, hpy⟩ := hay
        have e2 : q2 = qy := by
          rw [hqy] at hq2
          simp only [Option.some.injEq, Prod.mk.injEq] at hq2
          exact hq2.1.symm
        rw [e2] at hr2
        obtain ⟨hρy, hfy⟩ := hvy
        obtain ⟨hpre, hBA, hnext⟩ := hchain
        have hr2' : regs qy = some (.addr (.val ⟨UInt64.ofNat py⟩)) := by
          rw [hag qy (hnb y qy .obj hqy)]; exact hr2
        have hry : RObj R m₀' vy py :=
          RObj_mono_ext hext _ _ (robj_of_vs hvs hρy hfy hqy hr2 hpy)
        simp only [Q1, Q2, execOp, List.mapM_cons, List.mapM_nil, hrc, hr2']
        have hchA : CHeap U' m G' (pc :: py :: (pys' ++ L' ++ Tx)) := by simpa using hch'
        have hclA : CClosed G' (pc :: py :: (pys' ++ L' ++ Tx)) := by simpa using hcl'
        have hbA : total G' (pc :: py :: (pys' ++ L' ++ Tx)) + (Bf vc vy + (ys.length * A + Bk)) <
            2 ^ 32 := by
          have e : total G' (pc :: py :: (pys' ++ L' ++ Tx)) = total G' (pc :: ((py :: pys') ++ L' ++ Tx)) := by
            simp
          rw [e]
          simp only [List.length_cons] at hbud'
          have : (ys.length + 1) * A = ys.length * A + A := Nat.succ_mul _ _
          omega
        refine (hspec.spec U' G' pc py (pys' ++ L' ++ Tx) vc vy (ys.length * A + Bk) m m₀' D' hv' hinv'
          (hvs.2.2.ext (hvs.2.1.trans hext)) hrw hry hplt hpy hchA hclA hbA hpre).bind
          fun res ⟨w1, hcd, hfc1, p, hr2'', hplt', U'', m₀'', D'', G'', hv'', hinv'', hext', hrw', hch'',
            hcl'', hbud''⟩ => ?_
        obtain ⟨m', rs⟩ := res
        simp only at hr2''
        subst hr2''
        refine OkOrFail.ok ⟨by omega, oldName_new digitFree_v,
          (hag.trans (AgreeBelow.set digitFree_v (by omega) _)), hnb, w1, p, pys', L', Bw, m₀, m₀'', U'',
          D'', G'', fun w hw => ?_, hfc1, Regs.set_same _ _ _, hplt', hpys', hvys', hLO, hV'r, hBw, hvs,
          hext.trans hext', hv'', hinv'', hrw', by simpa using hch'', by simpa using hcl'',
          by simpa using hbud'', hnext w1 hcd hfc1⟩
        obtain ⟨kn1, hk1⟩ := hcd
        obtain ⟨kn2, hk2⟩ := hw
        obtain ⟨N, hN⟩ := applyVal_append kn1 vc [vy] w1 hk1 hk2
        exact hcomp w ⟨N, by simpa using hN⟩

/-! ## The rule -/

/-- `sim_appN_cntJ` with the continuation's triple only for the results of the evaluation; for the
    other values the continuation's structure (`h0`). -/
theorem sim_appN_cntJR {R : RtCtx} {Pg : IProg} {M : MemoryState} {U : List CEnt} {env : Compiler.Env}
    {ρ : IEnv} {O V V' : List FVarId} {Tx : List Nat} {B Bk A : Nat} {Bf : IVal → IVal → Nat}
    {Pre : IVal → IVal → Prop} {d : LetDecl .impure} {k : Code .impure} {h : FVarId}
    {args : Array (Arg .impure)} {xs : List FVarId} {vh : IVal} {vs : List IVal}
    (hN : ctx.applyN = false)
    (hval : d.value = .fvar h args) (hargs : args.toList = xs.map Arg.fvar)
    (hty : rtyOf d.type = .ok .obj)
    (hqh : ∃ q, env.vars[h]? = some (q, .obj)) (hqx : ∀ x ∈ xs, ∃ q, env.vars[x]? = some (q, .obj))
    (hρh : ρ.find? h = some vh) (hfh : IVal.FirstClass vh)
    (hρx : ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) xs vs)
    (hspec : ApplySpecC R Pg call Bf Pre) (hchain : ChainC Pg Bf Pre A vh vs)
    (hV' : ∀ y ∈ V', y ∈ O) (hyO : d.fvarId ∉ O) (hyV : d.fvarId ∉ V') (hB : xs.length * A + Bk ≤ B)
    {Qw : IVal → RuntimeValue → MemoryState → Prop}
    (h0 : ∀ r, CTripleJ ctx T call Φ (genCode { env with vars := env.vars.insert d.fvarId (r, .obj) } k)
      (fun _ _ _ _ => False) (fun rv m => ∃ w, (∃ n, applyVal Pg n vh vs = .ok w) ∧ Qw w rv m))
    (ihk : ∀ r w, IVal.FirstClass w → (∃ n, applyVal Pg n vh vs = .ok w) → CTripleJ ctx T call Φ
      (genCode { env with vars := env.vars.insert d.fvarId (r, .obj) } k)
      (CntPreE R M { env with vars := env.vars.insert d.fvarId (r, .obj) } ((d.fvarId, w) :: ρ)
        (d.fvarId :: O) V' Tx Bk) (Qw w)) :
    CTripleJ ctx T call Φ (genCode env (.let d k)) (CntPre R M U env ρ (h :: (xs ++ O)) V Tx B)
      (fun rv m => ∃ w, (∃ n, applyVal Pg n vh vs = .ok w) ∧ Qw w rv m) := by
  have hyO' : ∀ z ∈ O, z ≠ d.fvarId := fun z hz h => hyO (h ▸ hz)
  have hyV' : ∀ z ∈ V', z ≠ d.fvarId := fun z hz h => hyV (h ▸ hz)
  obtain ⟨qh, hqh⟩ := hqh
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
        CntPre R M U env ρ (h :: (xs ++ O)) V Tx B bs n r m)
      (Q := fun _ rv m => ∃ w, (∃ n, applyVal Pg n vh vs = .ok w) ∧ Qw w rv m) (fun i => ?_)
      (fun bs n r m h => ⟨(n, r, m), ⟨rfl, rfl, rfl, h⟩, fun _ _ h => h⟩)
    obtain ⟨n₀, regs₀, m₁⟩ := i
    refine CTripleJ.bind (Q' := fun bs r n regs m => AppNMid R Pg M env ρ O V' Tx Bk vh vs n₀ regs₀ r n regs m)
      (fun bs => ?_) fun r => ?_
    · rw [hval]
      refine Triple.of_run_eq (genLet_fvar hN env h args) ?_
      refine Triple.bind_var fun ct hct => ?_
      obtain ⟨c, t⟩ := ct
      rw [hqh] at hct
      simp only [Option.some.injEq, Prod.mk.injEq] at hct
      obtain ⟨rfl, rfl⟩ := hct
      simp only [coerce, pure_bind, bind_pure]
      rw [hargs]
      refine Triple.conseq (appChain_cnt (A := A) hspec xs vs qh hqx) ?_ (fun _ _ _ _ h => h)
      rintro n regs m ⟨rfl, rfl, rfl, hnb, L, Bw, hL, hV, m₀, D, G, hv, hinv, hvs, hch, hcl, hbud, hBw⟩
      cases hL with
      | cons hah hL' =>
        rename_i ph Lr
        obtain ⟨Lx, L', rfl, hLx, hLO⟩ := listRel_append_split hL'
        obtain ⟨q1, hq1, hr1, hph⟩ := hah
        have e1 : q1 = qh := by
          rw [hqh] at hq1
          simp only [Option.some.injEq, Prod.mk.injEq] at hq1
          exact hq1.1.symm
        rw [e1] at hr1
        obtain ⟨Bw', hV'r, hBw'⟩ := forall₂_sub hLO V' hV'
        refine ⟨Nat.le_refl _, hnb h qh .obj hqh, AgreeBelow.refl _ _, hnb, vh, ph, Lx, L', Bw', m₀, m₀,
          U, D, G, fun w hw => hw, hfh, hr1, hph, hLx, hρx, hLO, hV'r, hBw', hvs, Extends.refl _, hv, hinv,
          robj_of_vs hvs hρh hfh hqh hr1 hph, by simpa using hch, by simpa using hcl, ?_, hchain⟩
        have e : total G (ph :: (Lx ++ L' ++ Tx)) = total G ((ph :: (Lx ++ L')) ++ Tx) := by simp
        rw [e]; omega
    · rw [hval]
      dsimp only
      refine CTripleJ.of_forall_struct
        (ι := {w : IVal // IVal.FirstClass w ∧ ∃ kn, applyVal Pg kn vh vs = .ok w})
        (Pi := fun X bs n regs m => CntPreE R M { env with vars := env.vars.insert d.fvarId (r, .obj) }
          ((d.fvarId, X.1) :: ρ) (d.fvarId :: O) V' Tx Bk bs n regs m ∧
          (∃ kn, applyVal Pg kn vh vs = .ok X.1))
        (Q := fun X rv m => Qw X.1 rv m ∧ (∃ kn, applyVal Pg kn vh vs = .ok X.1))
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

/-- **The rule for a closure application with `k` arguments under the counted heap**:
    `let y := h x₁ … xₖ` with `h` and the `xᵢ` owned object variables (their references first
    among the owned ones, in this order, with repetitions), bound to `vh` and `vs`: a chain of `k`
    calls of `pg_apply_1` under its specification, each step within the chain's precondition
    `ChainC` (budget at most `A` per step); `y` is owned with the returned reference and bound to
    the value of the application. -/
theorem sim_appN_cntJ {R : RtCtx} {Pg : IProg} {M : MemoryState} {U : List CEnt} {env : Compiler.Env}
    {ρ : IEnv} {O V V' : List FVarId} {Tx : List Nat} {B Bk A : Nat} {Bf : IVal → IVal → Nat}
    {Pre : IVal → IVal → Prop} {d : LetDecl .impure} {k : Code .impure} {h : FVarId}
    {args : Array (Arg .impure)} {xs : List FVarId} {vh : IVal} {vs : List IVal}
    (hN : ctx.applyN = false)
    (hval : d.value = .fvar h args) (hargs : args.toList = xs.map Arg.fvar)
    (hty : rtyOf d.type = .ok .obj)
    (hqh : ∃ q, env.vars[h]? = some (q, .obj)) (hqx : ∀ x ∈ xs, ∃ q, env.vars[x]? = some (q, .obj))
    (hρh : ρ.find? h = some vh) (hfh : IVal.FirstClass vh)
    (hρx : ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) xs vs)
    (hspec : ApplySpecC R Pg call Bf Pre) (hchain : ChainC Pg Bf Pre A vh vs)
    (hV' : ∀ y ∈ V', y ∈ O) (hyO : d.fvarId ∉ O) (hyV : d.fvarId ∉ V') (hB : xs.length * A + Bk ≤ B)
    {Qw : IVal → RuntimeValue → MemoryState → Prop}
    (ihk : ∀ r w, IVal.FirstClass w → CTripleJ ctx T call Φ
      (genCode { env with vars := env.vars.insert d.fvarId (r, .obj) } k)
      (CntPreE R M { env with vars := env.vars.insert d.fvarId (r, .obj) } ((d.fvarId, w) :: ρ)
        (d.fvarId :: O) V' Tx Bk) (Qw w)) :
    CTripleJ ctx T call Φ (genCode env (.let d k)) (CntPre R M U env ρ (h :: (xs ++ O)) V Tx B)
      (fun rv m => ∃ w, (∃ n, applyVal Pg n vh vs = .ok w) ∧ Qw w rv m) :=
  sim_appN_cntJR hN hval hargs hty hqh hqx hρh hfh hρx hspec hchain hV' hyO hyV hB
    (fun r => CTripleJ.falsePre (ihk r (default : {w : IVal // IVal.FirstClass w}).1
      (default : {w : IVal // IVal.FirstClass w}).2) _) fun r w hw _ => ihk r w hw

end PureVeir.Proof
