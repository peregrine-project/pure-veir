module

public import PureVeir.Proof.RCFragK
public import PureVeir.Proof.SimFapT
import all Veir.Interpreter.Memory
import all Lean.Compiler.LCNF.Basic

/-!
# Calls under the counted heap

* `CallSpecC`: the specification of a callee under the counted heap, the named hypothesis of the
  call rule: called on addresses each holding one reference that the callee owns, with the
  counting invariant and a budget `Bf + k`, the callee returns (if it returns) an address related
  to its λpure result on a view that extends the caller's, holding one reference, with the
  counting invariant for the caller's references and the budget `k`.
* `argsObj_spec`: the generator's argument list of object variables (registers, no code).
* `sim_call_cnt`: the call rule `let y := f xs` (a declaration with code, object parameters):
  the references of the owned `xs` move to the callee, the result reference comes back to `y`.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {ctx : FnCtx} {T : MTy → TypeAttr} {call : CallOracle}

/-- **The specification of the callee `f` under the counted heap** (the hypothesis of the call
    rule), with its arity `n` and the budget `Bf vs` the callee needs on the λpure arguments `vs`
    (a function of the arguments, so that the budget of a recursive callee may grow with its input):
    on the addresses `as` (each holding one
    reference that the callee owns), related on a view `m₀` to the λpure arguments `vs`, with the
    counting invariant for `as ++ Tx` (`Tx`: the caller's references), closed, with budget `Bf vs + k`,
    the arguments satisfying the callee's precondition `Pre vs` (e.g. their constructors),
    the call returns, if it returns, an address `p` related to the λpure result `w` of `f` on a
    view `m₀'` that extends `m₀`, holding one reference, with the counting invariant for
    `p :: Tx`, closed, with budget `k`. -/
structure CallSpecC (R : RtCtx) (Pg : IProg) (call : CallOracle) (f : Name) (n : Nat)
    (Bf : List IVal → Nat) (Pre : List IVal → Prop) : Prop where
  spec : ∀ (U G : List CEnt) (as Tx : List Nat) (vs : List IVal) (k : Nat) (m m₀ : MemoryState)
      (D : List Nat),
    CountViewD (U.map CEnt.a) D m₀ m → HeapInv m₀ → GlobalsOK m₀ → vs.length = as.length →
    as.length = n →
    (∀ j (h1 : j < vs.length) (h2 : j < as.length), RObj R m₀ vs[j] as[j]) →
    (∀ a ∈ as, a < 2 ^ 64) → CHeap U m G (as ++ Tx) → CClosed G (as ++ Tx) →
    total G (as ++ Tx) + (Bf vs + k) < 2 ^ 32 → Pre vs →
    OkOrFail (call (sym (mangle (nameStr f)))
        (as.map fun a => RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩)).toArray m)
      fun r => ∃ w, (∃ n, callDecl Pg n f vs = .ok w) ∧ IVal.FirstClass w ∧ ∃ p,
        r.2 = #[.addr (.val ⟨UInt64.ofNat p⟩)] ∧ p < 2 ^ 64 ∧
        ∃ (U' : List CEnt) (m₀' : MemoryState) (D' : List Nat) (G' : List CEnt),
          CountViewD (U'.map CEnt.a) D' m₀' r.1 ∧ HeapInv m₀' ∧ Extends m₀ m₀' ∧ RObj R m₀' w p ∧
          CHeap U' r.1 G' (p :: Tx) ∧ CClosed G' (p :: Tx) ∧ total G' (p :: Tx) + k < 2 ^ 32

/-- The generator's argument list of object variables: their registers, no code. -/
theorem argsObj_spec {env : Compiler.Env} {n₀ : Nat} {regs₀ : Regs} {m₁ : MemoryState} :
    ∀ (xs : List FVarId) (ps : List RTy), xs.length = ps.length → (∀ t ∈ ps, t = .obj) →
      (∀ x ∈ xs, ∃ q, env.vars[x]? = some (q, .obj)) →
      Triple ctx T call
        (((xs.map Arg.fvar).zip ps).mapM fun x => do return (← argAs env x.1 x.2, x.2.mty))
        (fun n r m => n = n₀ ∧ r = regs₀ ∧ m = m₁)
        (fun names n r m => n = n₀ ∧ r = regs₀ ∧ m = m₁ ∧ ∃ qs : List String,
          names = qs.map (·, MTy.ptr) ∧ ListRel (fun x q => env.vars[x]? = some (q, .obj)) xs qs)
  | [], [], _, _, _ => by
    simp only [List.map_nil, List.zip_nil_left, List.mapM_nil]
    exact Triple.conseq (Triple.pure [] _) (fun n r m h => ⟨h.1, h.2.1, h.2.2, [], rfl, .nil⟩)
      (fun _ _ _ _ h => h)
  | [], _ :: _, hl, _, _ => by simp at hl
  | _ :: _, [], hl, _, _ => by simp at hl
  | x :: xs, t :: ps, hl, hps, hxo => by
    obtain ⟨q, hq⟩ := hxo x List.mem_cons_self
    obtain rfl : t = .obj := hps t List.mem_cons_self
    have ih := argsObj_spec (env := env) (n₀ := n₀) (regs₀ := regs₀) (m₁ := m₁) xs ps
      (by simpa using hl)
      (fun t ht => hps t (List.mem_cons_of_mem _ ht)) (fun y hy => hxo y (List.mem_cons_of_mem _ hy))
    have hty : ArgTy env (.fvar x) .obj :=
      ⟨fun x' hx' s t' hs => by cases hx'; rw [hq] at hs; cases hs; rfl, fun h => absurd rfl (h x)⟩
    simp only [List.map_cons, List.zip_cons_cons, List.mapM_cons]
    refine Triple.conseq (Triple.bind (Triple.bind (argAs_specT hty _) fun s =>
        Triple.pure (s, RTy.obj.mty) _) fun b =>
      Triple.bind (Triple.frame (b = (q, MTy.ptr)) ih) fun bs =>
        Triple.conseq (Triple.pure (b :: bs) _) ?_ (fun _ _ _ _ h => h)) ?_ (fun _ _ _ _ h => h)
    · rintro n r m ⟨⟨h1, h2, h3, qs, rfl, hqs⟩, rfl⟩
      exact ⟨h1, h2, h3, q :: qs, rfl, .cons hq hqs⟩
    · rintro n r m ⟨h1, h2, h3⟩
      refine ⟨fun x' hx' s hs => ?_, fun h => absurd rfl (h x)⟩
      cases hx'
      rw [hq] at hs; cases hs
      exact ⟨⟨h1, h2, h3⟩, rfl⟩

/-- The registers of the argument list hold the addresses of the arguments. -/
theorem regs_mapM_addr {env : Compiler.Env} {regs : Regs} :
    ∀ {xs : List FVarId} {qs : List String} {L : List Nat},
      ListRel (fun x q => env.vars[x]? = some (q, .obj)) xs qs → ListRel (VarAddr env regs) xs L →
      (qs.map (·, MTy.ptr)).mapM (fun a => regs a.1) =
        some (L.map fun a => RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩))
  | [], [], [], .nil, .nil => rfl
  | _ :: _, _ :: _, _ :: _, .cons hq hqs, .cons ha has => by
    obtain ⟨q', hq', hr, -⟩ := ha
    rw [hq] at hq'
    simp only [Option.some.injEq, Prod.mk.injEq] at hq'
    obtain ⟨rfl, -⟩ := hq'
    simp only [List.map_cons, List.mapM_cons, hr, regs_mapM_addr hqs has]
    rfl

instance : Inhabited {w : IVal // IVal.FirstClass w} := ⟨⟨.erased, trivial⟩⟩

/-- **The call rule under the counted heap**: `let y := f xs` for a declaration `f` with code and
    object parameters, the arguments `xs` owned, under the callee's specification `CallSpecC`
    with budget `Bf vs` on the arguments `vs`: the references of `xs` move to the callee, the result holds one reference,
    owned by `y`; the accessible borrowed variables after the call (`V'`) are among the remaining
    owned ones; the budget left after the call is `Bk`. -/
theorem sim_call_cnt {R : RtCtx} {Pg : IProg} {M : MemoryState} {U : List CEnt} {env : Compiler.Env}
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
    (ihk : ∀ r w, IVal.FirstClass w → CTriple ctx T call
      (genCode { env with vars := env.vars.insert d.fvarId (r, .obj) } k)
      (CntPreE R M { env with vars := env.vars.insert d.fvarId (r, .obj) } ((d.fvarId, w) :: ρ)
        (d.fvarId :: O) V' Tx Bk) (Qw w)) :
    CTriple ctx T call (genCode env (.let d k)) (CntPre R M U env ρ (xs ++ O) V Tx B)
      (fun rv m => ∃ w, (∃ n, callDecl Pg n f vs = .ok w) ∧ Qw w rv m) := by
  have hasz : args.size = ps.length := by
    rw [← Array.length_toList, hargs, List.length_map, hlen]
  obtain ⟨hxvl, hxvg⟩ := listRel_get hxv
  have hyO' : ∀ z ∈ O, z ≠ d.fvarId := fun z hz h => hyO (h ▸ hz)
  have hyV' : ∀ z ∈ V', z ≠ d.fvarId := fun z hz h => hyV (h ▸ hz)
  rw [genCode]
  refine CTriple.bind_read ?_
  dsimp only
  split
  · rename_i f' args' hfa x' loop heq
    simp only [Prod.mk.injEq] at heq
    rw [hloop] at heq; exact absurd heq.2.2 (by simp)
  · simp only [rty, hty, pure_bind]
    refine CTriple.of_forall (ι := Nat × Regs × MemoryState)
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
    refine CTriple.bind (Q' := fun bs r n regs m => Mid r n regs m) (fun bs => ?_) fun r => ?_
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
      refine CTriple.of_forall (ι := {w : IVal // IVal.FirstClass w})
        (Pi := fun X bs n regs m => CntPreE R M { env with vars := env.vars.insert d.fvarId (r, .obj) }
          ((d.fvarId, X.1) :: ρ) (d.fvarId :: O) V' Tx Bk bs n regs m ∧
          (∃ kn, callDecl Pg kn f vs = .ok X.1))
        (Q := fun X rv m => Qw X.1 rv m ∧ (∃ kn, callDecl Pg kn f vs = .ok X.1))
        (fun X => CTriple.frameStatic _ (ihk r X.1 X.2)) ?_
      rintro bs n regs m ⟨hle, hold, hag, hnb, w, p, L', Bw, m₀, m₀', U', D', G', hcd, hfc, hr, hplt,
        hLO, hV'r, hBw, hvs, hext, hv', hinv', hrw, hch', hcl', hbud'⟩
      have hrv : Rv R m₀' .obj w (.addr (.val ⟨UInt64.ofNat p⟩)) := by
        change RObj R m₀' w (UInt64.ofNat p).toNat
        have e : (UInt64.ofNat p).toNat = p := UInt64.toNat_ofNat_of_lt (show p < 2 ^ 64 from hplt)
        rw [e]; exact hrw
      refine ⟨⟨w, hfc⟩, ⟨⟨U', namesBelow_let hnb hle hold, p :: L', Bw,
        .cons ⟨r, by simp, hr, hplt⟩ (listRel_imp_mem hLO fun z hz q h => h.let (hyO' z hz) hnb hag),
        listRel_imp_mem hV'r fun z hz q h => h.let (hyV' z hz) hnb hag, m₀', D', G', hv', hinv',
        ⟨varState_let hvs.1 hnb hext hag hr hrv, hvs.2.1.trans hext, hvs.2.2⟩, hch', hcl', hbud', ?_⟩, hcd⟩,
        fun rv m' h => ⟨w, h.2, h.1⟩⟩
      intro q hq
      exact .inr (List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ (hBw q hq))))

/-- A triple with a false precondition, for any post-condition, from any triple of the same code
    (its shape: the blocks and labels the generator makes). -/
theorem CTriple.falsePre {g : GenM Unit} {P : List MBlock → Nat → Regs → MemoryState → Prop}
    {Q₀ : RuntimeValue → MemoryState → Prop} (h : CTriple ctx T call g P Q₀)
    (Q : RuntimeValue → MemoryState → Prop) : CTriple ctx T call g (fun _ _ _ _ => False) Q := by
  intro fs ms fs' ms' hr
  obtain ⟨hn, new, term, more, hb, hl, -⟩ := h fs ms fs' ms' hr
  exact ⟨hn, new, term, more, hb, hl, fun _ _ _ _ hp => hp.elim⟩

/-! ## The fragment with constructors and calls -/

/-- **The fragment with constructors and calls**: `RCFragK` and `let y := f xs` for a declaration
    `f` with code and object parameters, the arguments owned, under the callee's specification
    `CallSpecC` (budget `Bf` for the callee, `Bk` left after the call); the result `w` of the call
    is any first-class value (the continuation is derived for each). -/
inductive RCFragL (R : RtCtx) (Pg : IProg) (call : CallOracle) (Tx : List Nat) :
    Compiler.Env → IEnv → List FVarId → List FVarId → Nat → Code .impure → Prop
  | ret (env : Compiler.Env) (ρ : IEnv) (V : List FVarId) (B : Nat) (x : FVarId) (q : String)
      (w : IVal) : env.vars[x]? = some (q, .obj) → ρ.find? x = some w → IVal.FirstClass w →
      RCFragL R Pg call Tx env ρ [x] V B (.return x)
  | inc (env : Compiler.Env) (ρ : IEnv) (O V : List FVarId) (B : Nat) (x : FVarId) (N : Nat)
      (cc pp : Bool) (k : Code .impure) (h : Purity.impure = .impure) (q : String) :
      env.vars[x]? = some (q, .obj) → (x ∈ O ∨ x ∈ V) → N ≤ B → (!cc && pp) = false →
      RCFragL R Pg call Tx env ρ (List.replicate N x ++ O) V (B - N) k →
      RCFragL R Pg call Tx env ρ O V B (.inc x N cc pp k h)
  | dec (env : Compiler.Env) (ρ : IEnv) (O' V V' : List FVarId) (B : Nat) (x : FVarId) (N : Nat)
      (cc pp : Bool) (o : Option Nat) (k : Code .impure) (h : Purity.impure = .impure) (q : String) :
      env.vars[x]? = some (q, .obj) → (∀ y ∈ V', y ∈ O') → RCFragL R Pg call Tx env ρ O' V' (B + N) k →
      RCFragL R Pg call Tx env ρ (List.replicate N x ++ O') V B (.dec x N cc pp o k h)
  | oproj (env : Compiler.Env) (ρ : IEnv) (O V : List FVarId) (B : Nat) (d : LetDecl .impure)
      (k : Code .impure) (i : Nat) (x : FVarId) (q : String) (ci : CtorInfo) (objs : List IVal)
      (sc : List (Nat × Nat)) (w : IVal) :
      d.value = .oproj i x → rtyOf d.type = .ok .obj → env.vars[x]? = some (q, .obj) →
      ρ.find? x = some (.ctor ci objs sc) → ci.cidx < 245 → objs[i]? = some w → IVal.FirstClass w →
      (x ∈ O ∨ x ∈ V) → d.fvarId ∉ O → d.fvarId ∉ V →
      (∀ r, RCFragL R Pg call Tx { env with vars := env.vars.insert d.fvarId (r, .obj) }
        ((d.fvarId, w) :: ρ) O (d.fvarId :: V) B k) →
      RCFragL R Pg call Tx env ρ O V B (.let d k)
  | cases (env : Compiler.Env) (ρ : IEnv) (O V : List FVarId) (B : Nat) (cs : Cases .impure)
      (q : String) (ci : CtorInfo) (os : List IVal) (sc : List (Nat × Nat)) (code₀ : Code .impure)
      (ρs : Nat → IEnv) (Os Vs : Nat → List FVarId) (Bs : Nat → Nat) :
      env.vars[cs.discr]? = some (q, .obj) → ρ.find? cs.discr = some (.ctor ci os sc) →
      (∀ (j k : Nat), (cs.alts[j]?.bind ctorTag?) = some k → k < 2 ^ 64) →
      altForTag cs.alts.toList ci.cidx = some code₀ → (cs.discr ∈ O ∨ cs.discr ∈ V) →
      RCFragL R Pg call Tx env ρ O V B code₀ →
      (∀ (j : Nat) (h : j < cs.alts.size),
        RCFragL R Pg call Tx env (ρs j) (Os j) (Vs j) (Bs j) cs.alts[j].getCode) →
      RCFragL R Pg call Tx env ρ O V B (.cases cs)
  | perm (env : Compiler.Env) (ρ : IEnv) (O O' V : List FVarId) (B : Nat) (c : Code .impure) :
      O.Perm O' → RCFragL R Pg call Tx env ρ O' V B c → RCFragL R Pg call Tx env ρ O V B c
  | ctor (env : Compiler.Env) (ρ : IEnv) (xs O V : List FVarId) (B : Nat) (d : LetDecl .impure)
      (k : Code .impure) (ci : CtorInfo) (args : Array (Arg .impure)) (vs : List IVal) :
      d.value = .ctor ci args → rtyOf d.type = .ok .obj → args.toList = xs.map Arg.fvar →
      ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) xs vs →
      (∀ x ∈ xs, ∃ q, env.vars[x]? = some (q, .obj)) → xs.length = ci.size → ci.cidx < 245 →
      ci.size < 256 → 0 < ci.size → ci.usize = 0 → ci.ssize = 0 → d.fvarId ∉ O → d.fvarId ∉ V →
      1 ≤ B →
      (∀ r, RCFragL R Pg call Tx (ctorEnv env d.fvarId r ci) ((d.fvarId, .ctor ci vs []) :: ρ)
        (d.fvarId :: O) V (B - 1) k) →
      RCFragL R Pg call Tx env ρ (xs ++ O) V B (.let d (RC.mkInit d.fvarId
        (RC.initWord ci.cidx ci.size (ctorBytes ci.size ci.usize ci.ssize)) k))
  | call (env : Compiler.Env) (ρ : IEnv) (xs O V V' : List FVarId) (B : Nat) (Bf : List IVal → Nat)
      (Pre : List IVal → Prop) (Bk : Nat)
      (d : LetDecl .impure) (k : Code .impure) (f : Name) (args : Array (Arg .impure))
      (vs : List IVal) (fd : Decl .impure) (ps : List RTy) :
      d.value = .fap f args → rtyOf d.type = .ok .obj → args.toList = xs.map Arg.fvar →
      ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) xs vs →
      (∀ x ∈ xs, ∃ q, env.vars[x]? = some (q, .obj)) →
      SigT Pg f fd ps .obj → (∀ t ∈ ps, t = .obj) → xs.length = ps.length →
      CallSpecC R Pg call f ps.length Bf Pre → Pre vs → (∀ y ∈ V', y ∈ O) → d.fvarId ∉ O → d.fvarId ∉ V' →
      Bf vs + Bk ≤ B →
      (∀ r w, IVal.FirstClass w → RCFragL R Pg call Tx
        { env with vars := env.vars.insert d.fvarId (r, .obj) } ((d.fvarId, w) :: ρ)
        (d.fvarId :: O) V' Bk k) →
      RCFragL R Pg call Tx env ρ (xs ++ O) V B (.let d k)
  | lit (env : Compiler.Env) (ρ : IEnv) (O V : List FVarId) (B : Nat) (d : LetDecl .impure)
      (k : Code .impure) (n : Nat) :
      d.value = .lit (.nat n) → n < 2 ^ 63 → rtyOf d.type = .ok .obj → d.fvarId ∉ O → d.fvarId ∉ V →
      1 ≤ B →
      (∀ r, RCFragL R Pg call Tx { env with vars := env.vars.insert d.fvarId (r, .obj) }
        ((d.fvarId, .num n) :: ρ) (d.fvarId :: O) V (B - 1) k) →
      RCFragL R Pg call Tx env ρ O V B (.let d k)
  | erased (env : Compiler.Env) (ρ : IEnv) (O V : List FVarId) (B : Nat) (d : LetDecl .impure)
      (k : Code .impure) :
      d.value = .erased → rtyOf d.type = .ok .obj → d.fvarId ∉ O → d.fvarId ∉ V → 1 ≤ B →
      (∀ r, RCFragL R Pg call Tx { env with vars := env.vars.insert d.fvarId (r, .obj) }
        ((d.fvarId, .erased) :: ρ) (d.fvarId :: O) V (B - 1) k) →
      RCFragL R Pg call Tx env ρ O V B (.let d k)
  | ctor0 (env : Compiler.Env) (ρ : IEnv) (O V : List FVarId) (B : Nat) (d : LetDecl .impure)
      (k : Code .impure) (ci : CtorInfo) (args : Array (Arg .impure)) :
      d.value = .ctor ci args → rtyOf d.type = .ok .obj → args.size = ci.size →
      (ci.size == 0 && ci.usize == 0 && ci.ssize == 0) = true → ci.cidx < 2 ^ 63 →
      d.fvarId ∉ O → d.fvarId ∉ V → 1 ≤ B →
      (∀ r, RCFragL R Pg call Tx (ctorEnv env d.fvarId r ci) ((d.fvarId, .ctor ci [] []) :: ρ)
        (d.fvarId :: O) V (B - 1) k) →
      RCFragL R Pg call Tx env ρ O V B (.let d k)

/-- **The ownership simulation under the counted heap for the fragment with constructors and
    calls**: as `sim_frag_cntK`, with calls of declarations under their specifications
    (`CallSpecC`, premises of the derivation). -/
theorem sim_frag_cntL {sg8 sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
    (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) {sg16 : IntegerType.Signedness}
    (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩) {pa : LLVM.PointerType}
    (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hinc : ∀ args m, call (sym "pg_inc") args m = runFuncCFG T call (fi + 4) incFnLit args m)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m)
    (hret : ctx.selfRet = .obj) {R : RtCtx} [NoKinds R] {Pg : IProg} (hprog : ctx.prog = Pg)
    (hloop : ctx.loop = none) {Tx : List Nat} {M : MemoryState} :
    ∀ {env : Compiler.Env} {ρ : IEnv} {O V : List FVarId} {B : Nat} {c : Code .impure},
      RCFragL R Pg call Tx env ρ O V B c → ∀ Bk,
      CTriple ctx T call (genCode env c) (CntPreE R M env ρ O V Tx (B + Bk))
        (fun rv m => ∃ w, (∃ kf, evalCode Pg kf ρ c = .ok w) ∧ CntPostE R M Tx Bk w rv m) := by
  intro env ρ O V B c hc
  induction hc with
  | ret env ρ V B x q w hq hx hfc =>
    intro Bk
    exact CTriple.liftU fun U => CTriple.conseq (sim_ret_cnt (U := U) (V := V) (B := B + Bk) hret hq hx hfc)
      (fun _ _ _ _ h => h) (fun rv m h => ⟨w, ⟨1, by simp [evalCode, hx, Res.ofOption]⟩, U,
        h.budget (by omega)⟩)
  | inc env ρ O V B x N cc pp k h q hq hacc hN hm _ ih =>
    intro Bk
    have e : B + Bk - N = B - N + Bk := by omega
    refine CTriple.liftU fun U => sim_inc_cnt hT fi hinc hq hacc (by omega : N ≤ B + Bk) hm ?_
    rw [e]
    refine CTriple.conseq (ih Bk) (fun _ _ _ _ h => ⟨U, h⟩) ?_
    rintro rv m ⟨w, ⟨kf, hkf⟩, hpost⟩
    exact ⟨w, ⟨kf + 1, by simp only [evalCode]; exact hkf⟩, hpost⟩
  | dec env ρ O' V V' B x N cc pp o k h q hq hV' _ ih =>
    intro Bk
    have e : B + Bk + N = B + N + Bk := by omega
    refine CTriple.liftU fun U => sim_dec_cnt hT8 hT hT16 hTp fi hdec hfree (V := V) hq hV' ?_
    rw [e]
    refine CTriple.conseq (ih Bk) (fun _ _ _ _ h => ⟨U, h⟩) ?_
    rintro rv m ⟨w, ⟨kf, hkf⟩, hpost⟩
    exact ⟨w, ⟨kf + 1, by simp only [evalCode]; exact hkf⟩, hpost⟩
  | oproj env ρ O V B d k i x q ci objs sc w' hval hty hq hx htag hw hfc hacc hyO hyV _ ih =>
    intro Bk
    refine CTriple.liftU fun U => sim_oproj_cnt hTp hval hty hq hx htag hw hfc hacc hyO hyV fun r =>
      CTriple.conseq (ih r Bk) (fun _ _ _ _ h => ⟨U, h⟩) ?_
    rintro rv m ⟨w, ⟨kf, hkf⟩, hpost⟩
    refine ⟨w, ⟨kf + 2, ?_⟩, hpost⟩
    have hl : evalLet Pg (kf + 1) ρ d.value = .ok w' := by
      rw [hval]; simp [evalLet, hx, hw, Res.ofOption]
    have hk' := evalCode_mono Pg hkf (by simp) (Nat.le_succ kf)
    simp only [evalCode, hl]
    exact hk'
  | cases env ρ O V B cs q ci os sc code₀ ρs Os Vs Bs hq hx hw halt hacc _ _ ih0 ih =>
    intro Bk
    refine CTriple.liftU fun U => sim_cases_cnt hT8 hq hx hw halt hacc fun j hj => ?_
    by_cases hj0 : cs.alts[j].getCode = code₀
    · rw [hj0]
      refine CTriple.conseq (CTriple.frameStatic (code₀ = code₀) (ih0 Bk))
        (fun _ _ _ _ h => ⟨⟨U, h.1⟩, h.2⟩) ?_
      rintro rv m ⟨⟨w, ⟨kf, hkf⟩, hpost⟩, -⟩
      exact ⟨w, ⟨kf + 1, by simp [evalCode, hx, tagOf, halt, hkf]⟩, hpost⟩
    · exact CTriple.conseq (CTriple.falsePre (ih j hj 0) _) (fun _ _ _ _ h => hj0 h.2) (fun _ _ h => h)
  | perm env ρ O O' V B c hp _ ih =>
    intro Bk
    exact CTriple.conseq (ih Bk) (fun _ _ _ _ ⟨U, hnb, hinv⟩ => ⟨U, hnb, hinv.perm hp⟩) (fun _ _ h => h)
  | ctor env ρ xs O V B d k ci args vs hval hty hargs hxv hxo hsz htag hsz256 hpos hus hss hyO hyV
      hB _ ih =>
    intro Bk
    have e : B + Bk - 1 = B - 1 + Bk := by omega
    refine CTriple.liftU fun U => sim_ctor_cnt hcall hval hty hargs hxv hxo hsz htag hsz256 hpos hus
      hss hyO hyV (by omega : 1 ≤ B + Bk) fun r => ?_
    rw [e]
    refine CTriple.conseq (ih r Bk) (fun _ _ _ _ h => h) ?_
    rintro rv m ⟨w, ⟨kf, hkf⟩, hpost⟩
    refine ⟨w, ⟨kf + 2, ?_⟩, hpost⟩
    have hvl : vs.length = ci.size := by rw [← (listRel_get hxv).1, hsz]
    have hl : evalLet Pg (kf + 1) ρ d.value = .ok (.ctor ci vs []) := by
      rw [hval]
      simp only [evalLet, argVals, hargs, argVals_fvars hxv, Res.bind_ok, hvl, beq_self_eq_true, ite_true]
    simp only [evalCode, hl, RC.mkInit]
    exact hkf
  | call env ρ xs O V V' B Bf Pre Bk d k f args vs fd ps hval hty hargs hxv hxo hsig hps hlen hspec hpre hV'
      hyO hyV hB _ ih =>
    intro Bk'
    refine CTriple.liftU fun U => CTriple.conseq (sim_call_cnt (U := U) (V := V) (Bk := Bk + Bk')
      (Qw := fun w rv m => ∃ w', (∃ kf, evalCode Pg kf ((d.fvarId, w) :: ρ) k = .ok w') ∧
        CntPostE R M Tx Bk' w' rv m) hprog hloop hval hty hargs hxv hxo hsig hps hlen hspec hpre hV' hyO hyV
      (by omega) fun r w hfc => ih r w hfc Bk') (fun _ _ _ _ h => h) ?_
    rintro rv m ⟨w, ⟨kn, hkn⟩, w', ⟨kf, hkf⟩, hpost⟩
    refine ⟨w', ⟨kn + kf + 2, ?_⟩, hpost⟩
    have hl : evalLet Pg (kn + kf + 1) ρ d.value = .ok w := by
      rw [hval]
      simp only [evalLet, argVals, hargs, argVals_fvars hxv, Res.bind_ok]
      exact callDecl_mono Pg hkn (by simp) (by omega)
    have hk' := evalCode_mono Pg hkf (by simp) (show kf ≤ kn + kf + 1 by omega)
    simp only [evalCode, hl, Res.bind_ok]
    exact hk'
  | lit env ρ O V B d k n hval hn hty hyO hyV hB _ ih =>
    intro Bk
    have e : B + Bk - 1 = B - 1 + Bk := by omega
    refine CTriple.liftU fun U => sim_boxLet_cnt (v := .num n) hn
      (fun i a h h' => by rw [hval] at h'; cases h') (fun f a h h' => by rw [hval] at h'; cases h')
      (by rw [hval]; exact genLet_lit_box hn) (fun m => rv_box hn) hty hyO hyV (by omega) fun r => ?_
    rw [e]
    refine CTriple.conseq (ih r Bk) (fun _ _ _ _ h => h) ?_
    rintro rv m ⟨w, ⟨kf, hkf⟩, hpost⟩
    refine ⟨w, ⟨kf + 2, ?_⟩, hpost⟩
    have hl : evalLet Pg (kf + 1) ρ d.value = .ok (.num n) := by rw [hval]; simp [evalLet, litVal]
    have hk' := evalCode_mono Pg hkf (by simp) (Nat.le_succ kf)
    simp only [evalCode, hl, Res.bind_ok]
    exact hk'
  | erased env ρ O V B d k hval hty hyO hyV hB _ ih =>
    intro Bk
    have e : B + Bk - 1 = B - 1 + Bk := by omega
    refine CTriple.liftU fun U => sim_boxLet_cnt (v := .erased) (kb := 0) (by decide)
      (fun i a h h' => by rw [hval] at h'; cases h') (fun f a h h' => by rw [hval] at h'; cases h')
      (by rw [hval]; exact genLet_erased_box) rv_erased_box hty hyO hyV (by omega) fun r => ?_
    rw [e]
    refine CTriple.conseq (ih r Bk) (fun _ _ _ _ h => h) ?_
    rintro rv m ⟨w, ⟨kf, hkf⟩, hpost⟩
    refine ⟨w, ⟨kf + 2, ?_⟩, hpost⟩
    have hl : evalLet Pg (kf + 1) ρ d.value = .ok .erased := by rw [hval]; simp [evalLet]
    have hk' := evalCode_mono Pg hkf (by simp) (Nat.le_succ kf)
    simp only [evalCode, hl, Res.bind_ok]
    exact hk'
  | ctor0 env ρ O V B d k ci args hval hty hsz h0 hc hyO hyV hB _ ih =>
    intro Bk
    have e : B + Bk - 1 = B - 1 + Bk := by omega
    refine CTriple.liftU fun U => sim_ctor0_cnt hval hty hsz h0 hc hyO hyV (by omega : 1 ≤ B + Bk)
      fun r => ?_
    rw [e]
    refine CTriple.conseq (ih r Bk) (fun _ _ _ _ h => h) ?_
    rintro rv m ⟨w, ⟨kf, hkf⟩, hpost⟩
    refine ⟨w, ⟨kf + 2, ?_⟩, hpost⟩
    have hs0 : ci.size = 0 := by simp only [Bool.and_eq_true, beq_iff_eq] at h0; exact h0.1.1
    have hnil : args.toList = [] := List.eq_nil_of_length_eq_zero (by simp [hsz, hs0])
    have hl : evalLet Pg (kf + 1) ρ d.value = .ok (.ctor ci [] []) := by
      rw [hval]
      simp [evalLet, argVals, hnil, hs0]
    have hk' := evalCode_mono Pg hkf (by simp) (Nat.le_succ kf)
    simp only [evalCode, hl, Res.bind_ok]
    exact hk'

/-- **A declaration of the fragment with constructors and calls under the counted heap**: as
    `compileDecl_cntK_correct`, with the body in `RCFragL` (the callees' specifications are
    premises of the derivation). -/
theorem compileDecl_cntL_correct {N : Bool} {R : RtCtx} [NoKinds R] {Pg : IProg}
    {sg8 sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
    (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) {sg16 : IntegerType.Signedness}
    (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩) {pa : LLVM.PointerType}
    (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hinc : ∀ args m, call (sym "pg_inc") args m = runFuncCFG T call (fi + 4) incFnLit args m)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m)
    {ms ms' : ModState} {d : Decl .impure} {fn : MFunc} {body : Code .impure}
    (hbody : d.value = .code body) {tys : List RTy}
    (htys : d.params.toList.mapM (fun p => rtyOf p.type) = .ok tys) (hobj : ∀ t ∈ tys, t = .obj)
    (hr : rtyOf d.type = .ok .obj) (hself : hasSelfTail d.name body = false)
    (hnd : (declParams d).Nodup) (hc : Compiler.compileDecl Pg ms d N = .ok (fn, ms'))
    {U : List CEnt} {Tx : List Nat} {B : Nat} {vs : List IVal}
    (hF : ∀ k, RCFragL R Pg call Tx { vars := foldVars (d.params.toList.zip
        (((List.range' k d.params.size).map (nm "x")).zip tys)) ∅ }
      (bindParams [] (declParams d) vs) (declParams d) [] B body)
    {as : List Nat} (hlen : vs.length = d.params.size) (hlenA : as.length = d.params.size)
    (has : ∀ a ∈ as, a < 2 ^ 64)
    {m m₀ : MemoryState} {D : List Nat} {G : List CEnt}
    (hv : CountViewD (U.map CEnt.a) D m₀ m) (hinv : HeapInv m₀)
    (hgl : GlobalsOK m₀)
    (hrel : ∀ j (h1 : j < vs.length) (h2 : j < as.length), RObj R m₀ vs[j] as[j])
    (hch : CHeap U m G (as ++ Tx)) (hcl : CClosed G (as ++ Tx))
    {Bk : Nat} (hb : total G (as ++ Tx) + (B + Bk) < 2 ^ 32) (f : Nat) :
    OkOrFail (runFuncCFG T call f fn
        (as.map fun a => RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩)).toArray m)
      fun r => ∃ w, (∃ kf, evalCode Pg kf (bindParams [] (declParams d) vs) body = .ok w) ∧
        ∃ rv, r.2 = #[rv] ∧ CntPostE R m₀ Tx Bk w rv r.1 :=
  compileDecl_cnt_of (B := B + Bk) hbody htys hobj hr hself hnd hc
    (fun k _ => sim_frag_cntL (ctx := declFnCtx Pg d tys N) hT8 hT hT16 hTp fi hinc hdec hfree hcall rfl rfl rfl
      (hF k) Bk)
    hlen hlenA has hv hinv hgl hrel hch hcl hb f

/-! ## The pass's output for a call -/

/-- **The pass's output for a call** of a declaration with one owned parameter, the argument
    owned and dead after the call: `rcCode` leaves `let y := f x; return y` unchanged (the
    reference of `x` moves to the callee, the result's reference to `y`). -/
theorem rcCode_call (C : RC.Ctx) (hjps : C.jps = []) {x : FVarId} {d : LetDecl .impure} {f : Name}
    (hval : d.value = .fap f #[.fvar x]) (hyx : d.fvarId ≠ x) (hx : C.isObj x = true)
    (hy : C.isObj d.fvarId = true) (hf : C.params f = some [true]) :
    RC.rcCode C [x] (.let d (.return d.fvarId)) = .let d (.return d.fvarId) := by
  have hxy : (x == d.fvarId) = false := by simpa using Ne.symm hyx
  have hyx' : (d.fvarId == x) = false := by simpa using hyx
  have hed : [x].eraseDups = [x] := rfl
  have hfv : RC.fv C.jpFV (Code.return d.fvarId) = [d.fvarId] := by rw [RC.fv]
  simp [RC.rcCode, RC.live, RC.fv, RC.consumed, RC.ownedArgs, RC.settle, RC.decs, RC.incs,
    RC.count, hval, hy, hx, hxy, hyx', hf, RC.mkInc, RC.mkDec, List.filter, List.countP,
    List.countP.go, RC.initAfter, RC.initHdr, List.zipIdx, hed, hfv]

/-- **`RCFragL` is inhabited by the pass's output for a call** with one owned argument, under the
    callee's specification with budget `Bf [v] ≤ B`. -/
theorem rcFragL_call {R : RtCtx} {Pg : IProg} {Tx : List Nat} {env : Compiler.Env} {ρ : IEnv}
    {x : FVarId} {q : String} {d : LetDecl .impure} {f : Name} {fd : Decl .impure} {v : IVal}
    (hval : d.value = .fap f #[.fvar x]) (hty : rtyOf d.type = .ok .obj)
    (hq : env.vars[x]? = some (q, .obj)) (hx : ρ.find? x = some v) (hfc : IVal.FirstClass v)
    (hsig : SigT Pg f fd [.obj] .obj) {Bf : List IVal → Nat} {Pre : List IVal → Prop} {B : Nat}
    (hspec : CallSpecC R Pg call f 1 Bf Pre) (hpre : Pre [v]) (hB : Bf [v] ≤ B) :
    RCFragL R Pg call Tx env ρ [x] [] B (.let d (.return d.fvarId)) := by
  have h := RCFragL.call (R := R) (Pg := Pg) (call := call) (Tx := Tx) env ρ [x] [] [] [] B Bf Pre 0 d
    (.return d.fvarId) f #[.fvar x] [v] fd [.obj] hval hty rfl (.cons ⟨hx, hfc⟩ .nil)
    (fun y hy => by rw [List.mem_singleton] at hy; subst hy; exact ⟨q, hq⟩) hsig (by simp) rfl hspec hpre
    (fun _ h => by cases h) (by simp) (by simp) (by omega) (fun r w hw =>
      .ret _ _ _ _ d.fvarId r w (by simp) (by simp [IEnv.find?_cons]) hw)
  simpa using h

/-- **The ownership simulation applies to the pass's output for a call** with one owned argument:
    the compiled code of `rcCode C [x] (let y := f x; return y)` returns the callee's result,
    holding the one reference, under the callee's specification. -/
theorem sim_rcCode_call {sg8 sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
    (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) {sg16 : IntegerType.Signedness}
    (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩) {pa : LLVM.PointerType}
    (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hinc : ∀ args m, call (sym "pg_inc") args m = runFuncCFG T call (fi + 4) incFnLit args m)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m)
    (hret : ctx.selfRet = .obj) {R : RtCtx} [NoKinds R] {Pg : IProg} (hprog : ctx.prog = Pg)
    (hloop : ctx.loop = none) {Tx : List Nat} {M : MemoryState}
    (C : RC.Ctx) (hjps : C.jps = []) {env : Compiler.Env} {ρ : IEnv}
    {x : FVarId} {q : String} {d : LetDecl .impure} {f : Name} {fd : Decl .impure} {v : IVal}
    (hval : d.value = .fap f #[.fvar x]) (hty : rtyOf d.type = .ok .obj)
    (hxo : C.isObj x = true) (hy : C.isObj d.fvarId = true) (hf : C.params f = some [true])
    (hyx : d.fvarId ≠ x) (hq : env.vars[x]? = some (q, .obj)) (hx : ρ.find? x = some v)
    (hfc : IVal.FirstClass v) (hsig : SigT Pg f fd [.obj] .obj) {Bf : List IVal → Nat} {Pre : List IVal → Prop} {B : Nat}
    (hspec : CallSpecC R Pg call f 1 Bf Pre) (hpre : Pre [v]) (hB : Bf [v] ≤ B) :
    CTriple ctx T call (genCode env (RC.rcCode C [x] (.let d (.return d.fvarId))))
      (CntPreE R M env ρ [x] [] Tx B)
      (fun rv m => ∃ w, (∃ kf, evalCode Pg kf ρ (RC.rcCode C [x] (.let d (.return d.fvarId))) =
        .ok w) ∧ CntPostE R M Tx 0 w rv m) := by
  rw [rcCode_call C hjps hval hyx hxo hy hf]
  exact sim_frag_cntL hT8 hT hT16 hTp fi hinc hdec hfree hcall hret hprog hloop
    (rcFragL_call hval hty hq hx hfc hsig hspec hpre hB) 0

/-! ## The callee specification is satisfiable by a returning callee -/

theorem RObj.firstClass {R : RtCtx} {m : MemoryState} {v : IVal} {a : Nat} (h : RObj R m v a) :
    IVal.FirstClass v := by
  cases v <;> simp_all [RObj, IVal.FirstClass]

/-- **`CallSpecC` holds for the identity**: a declaration `f` whose body returns its only
    parameter, called through an oracle that returns its argument and leaves the memory unchanged,
    satisfies the callee specification with arity `1` and budget `0`: the argument's reference
    becomes the result's. -/
theorem callSpecC_id {R : RtCtx} {Pg : IProg} {f : Name} {fd : Decl .impure} {p : Param .impure}
    (hd : Pg.decl? f = some fd) (hps : fd.params = #[p]) (hb : fd.value = .code (.return p.fvarId))
    (hcall : ∀ args m, call (sym (mangle (nameStr f))) args m = .ok (m, args)) :
    CallSpecC R Pg call f 1 (fun _ => 0) (fun _ => True) := by
  refine ⟨fun U G as Tx vs k m m₀ D hv hinv hgl hvl hn hrel has hch hcl hbud _ => ?_⟩
  rw [hcall]
  match as, vs, hvl, hn, hrel, has, hch, hcl, hbud with
  | [a], [v], _, _, hrel, has, hch, hcl, hbud =>
    have hr := hrel 0 (by simp) (by simp)
    simp only [List.getElem_cons_zero] at hr
    have hcd : callDecl Pg 2 f [v] = .ok v := by
      simp [callDecl, hd, hb, hps, declParams, bindParams, evalCode, IEnv.find?, Res.ofOption]
    exact OkOrFail.ok ⟨v, ⟨2, hcd⟩, hr.firstClass, a, rfl, has a (by simp), U, m₀, D, G, hv, hinv,
      Extends.refl _, hr, hch, hcl, by simpa using hbud⟩

/-- **`CallSpecC` is monotone in the budget**: a callee that runs within the budget `Bf vs` runs
    within any larger budget `Bf' vs`. -/
theorem CallSpecC.mono_budget {R : RtCtx} {Pg : IProg} {f : Name} {n : Nat}
    {Bf Bf' : List IVal → Nat} {Pre : List IVal → Prop} (h : CallSpecC R Pg call f n Bf Pre)
    (hle : ∀ vs, Bf vs ≤ Bf' vs) : CallSpecC R Pg call f n Bf' Pre := by
  refine ⟨fun U G as Tx vs k m m₀ D hv hinv hgl hvl hn hrel has hch hcl hbud hpre => ?_⟩
  have hl := hle vs
  refine (h.spec U G as Tx vs (k + (Bf' vs - Bf vs)) m m₀ D hv hinv hgl hvl hn hrel has hch hcl
    (by omega) hpre).mono ?_
  rintro r ⟨w, hcd, hfc, p, hr2, hplt, U', m₀', D', G', hv', hinv', hext, hrw, hch', hcl', hbud'⟩
  exact ⟨w, hcd, hfc, p, hr2, hplt, U', m₀', D', G', hv', hinv', hext, hrw, hch', hcl', by omega⟩

/-- Values related to addresses are first class. -/
theorem firstClass_of_rel {R : RtCtx} {m : MemoryState} {vs : List IVal} {as : List Nat}
    (hvl : vs.length = as.length) (hrel : ∀ j (h1 : j < vs.length) (h2 : j < as.length),
      RObj R m vs[j] as[j]) : ∀ v ∈ vs, IVal.FirstClass v := by
  intro v hv
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
  exact (hrel j hj (by omega)).firstClass

/-- **`CallSpecC` from the declaration theorem**: a declaration `f` with code (object parameters,
    distinct, no self tail call), compiled by `compileDecl` to `fn` and called through an oracle
    that runs `fn`, whose body is in `RCFragL` with budget `Bf vs` for every input `vs` with
    `Pre vs`, satisfies `CallSpecC` with its arity, budget `Bf` and precondition `Pre`. The derivations of its body may use `CallSpecC` of
    other callees, so the specifications compose along a call graph without cycles (a recursive
    callee needs its own specification in its derivation, which this theorem does not give). -/
theorem callSpecC_of_decl {sg8 sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
    (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) {sg16 : IntegerType.Signedness}
    (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩) {pa : LLVM.PointerType}
    (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hinc : ∀ args m, call (sym "pg_inc") args m = runFuncCFG T call (fi + 4) incFnLit args m)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m)
    {N : Bool} {R : RtCtx} [NoKinds R] {Pg : IProg} {ms ms' : ModState} {f : Name} {fd : Decl .impure}
    {fn : MFunc} {body : Code .impure} (hd : Pg.decl? f = some fd) (hbody : fd.value = .code body)
    {tys : List RTy} (htys : fd.params.toList.mapM (fun p => rtyOf p.type) = .ok tys)
    (hobj : ∀ t ∈ tys, t = .obj) (hr : rtyOf fd.type = .ok .obj)
    (hself : hasSelfTail fd.name body = false) (hnd : (declParams fd).Nodup)
    (hc : Compiler.compileDecl Pg ms fd N = .ok (fn, ms')) {fuel : Nat} {call' : CallOracle}
    (hfn : ∀ args m, call' (sym (mangle (nameStr f))) args m = runFuncCFG T call fuel fn args m)
    {Bf : List IVal → Nat} {Pre : List IVal → Prop}
    (hF : ∀ (Tx : List Nat) (vs : List IVal), vs.length = fd.params.size →
      (∀ v ∈ vs, IVal.FirstClass v) → Pre vs → ∀ k,
      RCFragL R Pg call Tx { vars := foldVars (fd.params.toList.zip
        (((List.range' k fd.params.size).map (nm "x")).zip tys)) ∅ }
        (bindParams [] (declParams fd) vs) (declParams fd) [] (Bf vs) body) :
    CallSpecC R Pg call' f fd.params.size Bf Pre := by
  refine ⟨fun U G as Tx vs k m m₀ D hv hinv hgl hvl hn hrel has hch hcl hbud hpre => ?_⟩
  rw [hfn]
  refine (compileDecl_cntL_correct hT8 hT hT16 hTp fi hinc hdec hfree hcall hbody htys hobj hr hself hnd hc
    (hF Tx vs (by omega) (firstClass_of_rel hvl hrel) hpre) (by omega) hn has hv hinv hgl hrel hch hcl hbud
    fuel).mono ?_
  rintro r ⟨w, ⟨kf, hev⟩, rv, hr2, U', p, hp, hplt, m₀', D', G', hv', hinv', ⟨hrw, hext⟩, hch', hcl',
    hb', -⟩
  have hrw' : RObj R m₀' w p := by
    subst hp
    have e : (UInt64.ofNat p).toNat = p := UInt64.toNat_ofNat_of_lt (show p < 2 ^ 64 from hplt)
    have h0 : RObj R m₀' w (UInt64.ofNat p).toNat := hrw
    rwa [e] at h0
  refine ⟨w, ⟨kf + 1, ?_⟩, hrw'.firstClass, p, by rw [hr2, hp], hplt, U', m₀', D', G', hv', hinv',
    hext, hrw', hch', hcl', hb'⟩
  have hsz : (fd.params.size == vs.length) = true := by simp; omega
  simp only [callDecl, hd, hbody, hsz, ite_true]
  exact hev

/-- **The premises of the call rule are satisfiable together**: the pass's output for a call of
    the identity is in `RCFragL`, its callee specification given by `callSpecC_id`. -/
theorem rcFragL_call_id {R : RtCtx} {Pg : IProg} {Tx : List Nat} {env : Compiler.Env} {ρ : IEnv}
    {x : FVarId} {q : String} {d : LetDecl .impure} {f : Name} {fd : Decl .impure}
    {p : Param .impure} {v : IVal}
    (hval : d.value = .fap f #[.fvar x]) (hty : rtyOf d.type = .ok .obj)
    (hq : env.vars[x]? = some (q, .obj)) (hx : ρ.find? x = some v) (hfc : IVal.FirstClass v)
    (hd : Pg.decl? f = some fd) (hps : fd.params = #[p]) (hb : fd.value = .code (.return p.fvarId))
    (hpt : rtyOf p.type = .ok .obj) (hft : rtyOf fd.type = .ok .obj)
    (hcall : ∀ args m, call (sym (mangle (nameStr f))) args m = .ok (m, args)) (B : Nat) :
    RCFragL R Pg call Tx env ρ [x] [] B (.let d (.return d.fvarId)) := by
  have hsig : SigT Pg f fd [.obj] .obj := by
    refine ⟨hd, ⟨_, hb⟩, ?_, hft⟩
    rw [hps]
    simp [hpt]
    rfl
  exact rcFragL_call hval hty hq hx hfc hsig (callSpecC_id hd hps hb hcall) trivial (Nat.zero_le B)

/-- **The pass's output for a constructor without fields**: `rcCode` leaves `let y := ctor i [];
    return y` unchanged (no allocation, nothing to count), and it is in `RCFragL`. -/
theorem rcCode_ctor0 (C : RC.Ctx) (hjps : C.jps = []) {d : LetDecl .impure} {ci : CtorInfo}
    (hval : d.value = .ctor ci #[]) (hy : C.isObj d.fvarId = true) (hsz : ci.size = 0)
    (hus : ci.usize = 0) (hss : ci.ssize = 0) :
    RC.rcCode C [] (.let d (.return d.fvarId)) = .let d (.return d.fvarId) := by
  have hfv : RC.fv C.jpFV (Code.return d.fvarId) = [d.fvarId] := by rw [RC.fv]
  simp [RC.rcCode, RC.live, RC.fv, RC.consumed, RC.ownedArgs, RC.settle, RC.decs, RC.incs,
    RC.count, hval, hy, RC.mkInc, RC.mkDec, List.filter, List.countP, List.countP.go,
    RC.initAfter, RC.initHdr, hsz, hus, hss, List.zipIdx, hfv, List.eraseDups]

theorem rcFragL_ctor0 {R : RtCtx} {Pg : IProg} {Tx : List Nat} {env : Compiler.Env} {ρ : IEnv}
    {d : LetDecl .impure} {ci : CtorInfo} (hval : d.value = .ctor ci #[])
    (hty : rtyOf d.type = .ok .obj) (hsz : ci.size = 0) (hus : ci.usize = 0) (hss : ci.ssize = 0)
    (hc : ci.cidx < 2 ^ 63) {B : Nat} (hB : 1 ≤ B) :
    RCFragL R Pg call Tx env ρ [] [] B (.let d (.return d.fvarId)) :=
  .ctor0 env ρ [] [] B d (.return d.fvarId) ci #[] hval hty (by simp [hsz]) (by simp [hsz, hus, hss])
    hc (by simp) (by simp) hB fun r =>
      .ret _ _ _ _ d.fvarId r (.ctor ci [] []) (by simp [ctorEnv]) (by simp [IEnv.find?_cons]) trivial

end PureVeir.Proof
