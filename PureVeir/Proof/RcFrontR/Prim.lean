module

public import PureVeir.Proof.RcFrontR.RulesB
public import PureVeir.Proof.RcReuse.Prim
public import PureVeir.Proof.RcFree.Prim
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory
import all Veir.Data.LLVM.Int.Basic
import all Lean.Compiler.LCNF.Basic

/-!
# The rules of builtins and of join points with tokens and number objects

The text of `RcReuse/Prim.lean` with the builtins of `RcFree/Prim.lean`: the result of a builtin is a box, a
scalar, or a new reference to a number object. `CHeapX.rtResult` is `Free.CHeapX.rtResult` beside the tokens: a
runtime call changes the count word of a counted object, or adds a number object above the universe, so the
tokens are kept.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Free.Reu

open PureVeir.Proof.RcBig.RcMain (numTag tagAt_numG regs_mapM_mem)
open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

attribute [local instance] rankAny

/-- The lemmas about `Held` carry an argument that they do not use. -/
local instance livePrim : PureVeir.Proof.RcMain.Live.LiveB := ⟨False, 0⟩

export PureVeir.Proof.RcMain.Live.Reu (regs_mapM_varA varState_insertA varState_paramsA)

section
variable [NumM] [LiveB] {K : List CEnt} {X : List Nat} {U G : List CEnt} {m m' m₀ : MemoryState}
  {T D : List Nat}

/-- A new number object beside the tokens. -/
theorem CHeapX.newNum (h : CHeapX K X U m G T) (hcl : CClosed G T) {e : CEnt} (hn : NewNum m m' e) :
    CHeapX K X (e :: U) m' (e :: G) (e.a :: T) ∧ CClosed (e :: G) (e.a :: T) ∧
      total (e :: G) (e.a :: T) = total G T + 1 := by
  obtain ⟨h1, h2, h3⟩ := Free.CHeapX.newNum h.toCHeapX hcl hn
  refine ⟨⟨h1, fun k hk => ?_, h.tnd⟩, h2, h3⟩
  obtain ⟨c, hnum, -⟩ := hn.num
  obtain ⟨o, hoi, -, -, hb, -, -⟩ := hnum.obj
  have hpast := hn.grow.past e.i o hoi (hn.new _ (self_mem_idxs e))
  rw [hb] at hpast
  have hk := h.toks k hk
  exact hk.newU (h.below hpast k hk.mem).1 (cObj_grow hn.grow hk.obj)

/-- **The number result of a runtime call**, beside the tokens. -/
theorem CHeapX.rtResult (hch : CHeapX K X U m G T) (hcl : CClosed G T)
    (hv : CountViewD (U.map CEnt.a) D m₀ m) (hinv : HeapInv m₀)
    {A : Pointer → Prop} {r : MemoryState × Array RuntimeValue} (hr : CntMem A m r) {p : Pointer} {n : Nat}
    (hrp : r.2 = #[.addr (.val p)]) (hn : NatObj cntRep r.1 p.address.toNat n)
    (hA : ∀ x, A x → (x.address.toNat % 2 = 1 ∨ x.address.toNat ∈ T ++ G.flatMap CEnt.ws) ∧
      ∃ k, NatObj cntRep m₀ x.address.toNat k) :
    ∃ U' D' m₀' G', CountViewD (U'.map CEnt.a) D' m₀' r.1 ∧ HeapInv m₀' ∧ Extends m₀ m₀' ∧
      CHeapX K X U' r.1 G' (p.address.toNat :: T) ∧ CClosed G' (p.address.toNat :: T) ∧
      total G' (p.address.toNat :: T) = total G T + 1 ∧ (∀ g ∈ G, g ∈ G') ∧
      NatObj cntRep m₀' p.address.toNat n := by
  obtain ⟨m', rs⟩ := r
  obtain ⟨hinv', hr⟩ := hr
  simp only at hrp hn hinv' hr
  subst hrp
  have hC := hch.toCHeapX.ulim (hv.heapInv hinv)
  have hodd : ∀ {q : Nat}, q % 2 = 1 → CClosed G (q :: T) := fun hq x hx => by
    rcases List.mem_cons.mp (show x ∈ _ :: (T ++ G.flatMap CEnt.ws) from hx) with rfl | hx
    · exact .inl hq
    · exact hcl x hx
  have htot : ∀ q : Nat, total G (q :: T) = total G T + 1 := fun q => by
    simp only [total, List.length_cons]; omega
  have hbox : ∀ {q k : Nat}, q % 2 = 1 → NatObj cntRep m' q k → ∀ M, NatObj cntRep M q k :=
    fun hq hk M => hk.imp id fun ⟨_, h⟩ => by have := (cntRep.tag h).2.1; omega
  rcases hr with ⟨hq, hb⟩ | ⟨x, hx, hAx, h2, m₁, hq, hso, hcnt⟩ | ⟨x, e, hx, hex, hN⟩
  · have hp := hb p rfl
    obtain ⟨m₀', D', hv', hinv₀', hext⟩ := hv.grow hinv hinv' hC hq.grow
    exact ⟨U, D', m₀', G, hv', hinv₀', hext, (hch.quiet hq).cons_odd hp, hodd hp, htot _, fun _ h => h,
      hbox hp hn _⟩
  · obtain rfl : p = x := by simpa using hx
    obtain ⟨hpr, k, hk⟩ := hA p hAx
    have hpr : p.address.toNat ∈ T ++ G.flatMap CEnt.ws := by
      rcases hpr with h | h
      · omega
      · exact h
    have hpG : p.address.toNat ∈ G.map CEnt.a := (hcl _ hpr).resolve_left (by omega)
    obtain ⟨g, hg, hga⟩ := List.mem_map.mp hpG
    have hinv₁ : HeapInv m₁ := by
      refine ⟨fun s i hs => ?_, fun o ho => hinv'.2 o (by rw [hso.objects]; exact ho)⟩
      rw [← hso.objects]; exact hinv'.1 s i (by rw [hso.globals]; exact hs)
    obtain ⟨m₀', D', hv', hinv₀', hext⟩ := hv.grow hinv hinv₁ hC hq.grow
    have h1 : 1 ≤ refs G T g.a := hga ▸ refs_pos hpr
    obtain ⟨c, hc⟩ : ∃ c, refs G T g.a = c + 1 := ⟨refs G T g.a - 1, by omega⟩
    obtain ⟨c0, hcg, hk0⟩ := hch.toCHeapX.cNum_of_at hv hg (n := k) (by
      rcases hk with ⟨-, h4⟩ | ⟨-, h4⟩
      · unfold boxWord at h4; omega
      · rwa [hga])
    rw [← hga] at hso hcnt
    obtain ⟨c', hc', hk'⟩ := hcnt _ _ hcg.count hk0
    have hch₁ := hch.quiet hq
    have hch' : CHeapX K X U m' G (g.a :: T) := by
      by_cases htg : Tight g
      · have hcn : NumM.cnt = .counted := htg.resolve_right fun h => by
          obtain ⟨j, -, -, -, -, hw, -⟩ := hcg.arr
          rw [arrI_num hw] at h; cases h
        exact hch₁.incr hg htg hso hc (by rw [hk'.eq hcn, hc] at hc'; exact hc')
      · exact ⟨(hch₁.toCHeapX.touch hg htg hso hc' (hk'.re fun h => htg (.inl h))).reT hg htg
          (fun c hc => refs_cons_ne hc) fun p hp => List.mem_cons.mp hp, hch₁.toks_store hg hso, hch.tnd⟩
    have hf := DFrame.ofSameOutside hso
    obtain ⟨D'', hv''⟩ := hf.view hv' (by simpa using hch.sub g hg)
    have hcl' : CClosed G (g.a :: T) := fun x hx => by
      rcases List.mem_cons.mp (show x ∈ _ :: (T ++ G.flatMap CEnt.ws) from hx) with rfl | hx
      · exact .inr (hga ▸ hpG)
      · exact hcl x hx
    have hk' := hk.mono hext
    have hkn : k = n := natObj_cntRep_unique (hch'.toCHeapX.natObj hv'' (.inr hpG) hk') hn
    subst hkn
    rw [hga] at hch' hcl'
    exact ⟨U, D'', m₀', G, hv'', hinv₀', hext, hch', hcl', htot _, fun _ h => h, hk'⟩
  · obtain rfl : p = x := by simpa using hx
    obtain ⟨m₀', D', hv', hinv₀', hext⟩ := hv.grow hinv hinv' hC hN.grow
    obtain ⟨h1, h2, h3⟩ := hch.newNum hcl hN
    rw [hex] at h1 h2 h3
    refine ⟨e :: U, D', m₀', e :: G, hv'.mono fun c hc => List.mem_cons_of_mem _ hc, hinv₀', hext, h1, h2,
      h3, fun g hg => List.mem_cons_of_mem _ hg, hn.imp id fun ⟨h4, h5⟩ => ⟨h4, ?_⟩⟩
    rw [← hex] at h5 ⊢
    refine hN.cntAt_up hv' (fun c hc i b s ho hi => ?_) h5
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hc
    obtain ⟨o, hoi, -, -, hb, -, -⟩ := ho
    have := (hch.toCHeapX.below (A := b)
      (fun o' ho' => by rw [← hb]; exact hN.grow.past i o hoi hi o' ho') f hf).1
    have := hch.udisj.size f hf; omega
end

variable {ctx : FnCtx} {T : MTy → TypeAttr} {call : CallOracle} {Φ : List MBlock → Prop} [NumM] [LiveB] [CntBound]

/-- The counted heap with the result `rv` of a builtin: an object result is one more reference. -/
def ResHeap (K U : List CEnt) (m : MemoryState) (G : List CEnt) (Tk : List Nat) (B : Nat) (rt : RTy)
    (rv : RuntimeValue) : Prop :=
  match rt with
  | .obj => ∃ p, p < 2 ^ 64 ∧ rv = .addr (.val ⟨UInt64.ofNat p⟩) ∧ CHeap K U m G (p :: Tk) ∧
      CClosed G (p :: Tk) ∧ total G (p :: Tk) = B + 1
  | .u _ => CHeap K U m G Tk ∧ CClosed G Tk ∧ total G Tk = B

/-- **The specification of a builtin under the counted heap with tokens**: `Free.PrimSpecC` for every `K`. -/
def PrimSpecC (R : RtCtx) (Pg : IProg) (call : CallOracle) (f : Name) (ps : List RTy) (rt : RTy) :
    Prop :=
  ∀ (K U G : List CEnt) (Tk D : List Nat) (m m₀ : MemoryState) (vs : List IVal) (args : List RuntimeValue)
    (w : IVal), CountViewD (U.map CEnt.a) D m₀ m → HeapInv m₀ → CHeap K U m G Tk → CClosed G Tk →
    (rt = .obj → total G Tk + 1 < CntBound.W) → RvListT R m₀ ps vs args →
    (∀ p : Pointer, .addr (.val p) ∈ args →
      p.address.toNat % 2 = 1 ∨ p.address.toNat ∈ Tk ++ G.flatMap CEnt.ws) →
    (∃ n, callDecl Pg n f vs = .ok w) →
    OkOrFail (call (sym (mangle (nameStr f))) args.toArray m)
      fun r => ∃ U' D' m₀' G' rv, r.2 = #[rv] ∧ CountViewD (U'.map CEnt.a) D' m₀' r.1 ∧ HeapInv m₀' ∧
        Extends m₀ m₀' ∧ Rv R m₀' rt w rv ∧ (∀ g ∈ G, g ∈ G') ∧ ResHeap K U' r.1 G' Tk (total G Tk) rt rv

omit [CntBound] in
/-- A held address is a box or a reference. -/
theorem Held.ref_or {G : List CEnt} {T : List Nat} {a : Nat} (h : Held G T a) :
    a % 2 = 1 ∨ a ∈ T ++ G.flatMap CEnt.ws := by
  cases h with
  | odd _ h => exact .inl h
  | root _ h => exact .inr (List.mem_append_left _ h)
  | field e _ he _ hw => exact .inr (List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, he, hw⟩))

variable [BorB]

/-- The state after the code of a builtin call: the invariant on a view that extends the one before
    (with the registers `regs₀` of before), and the result register `r` holds the result. -/
def PrimMid (R : RtCtx) (M : MemoryState) (env : Compiler.Env) (ρ : IEnv)
    (O V : List FVarId) (W : List (FVarId × Nat)) (Tx : List Nat) (B : Nat) (rt : RTy) (w : IVal) (n₀ : Nat)
    (regs₀ : Regs) : String → Nat → Regs → MemoryState → Prop :=
  fun r n regs m => n₀ ≤ n ∧ OldName n r ∧ AgreeBelow n₀ regs₀ regs ∧ NamesBelow env n₀ ∧
    ∃ (L Bw : List Nat) (m₀' : MemoryState) (D : List Nat) (U G K : List CEnt) (rv : RuntimeValue) (B₀ : Nat),
      ListRel (VarAddr env regs₀) O L ∧ ListRel (VarAddr env regs₀) V Bw ∧
      CountViewD (U.map CEnt.a) D m₀' m ∧ HeapInv m₀' ∧ VS R M O V W env ρ regs₀ K G m₀' ∧
      ResHeap K U m G (L ++ Tx) B₀ rt rv ∧
      B₀ + B < CntBound.W ∧ (∀ p ∈ Bw, p % 2 = 1 ∨ p ∈ (L ++ Tx) ++ G.flatMap CEnt.ws) ∧
      regs r = some rv ∧ Rv R m₀' rt w rv

/-- **The code of a builtin call under the counted heap**: the invariant is kept, and the result
    register holds the result of the call. -/
theorem genLet_prim_spec {R : RtCtx} [KindsK R] {Pg : IProg} {M : MemoryState} {U : List CEnt}
    {env : Compiler.Env} {ρ : IEnv} {O V : List FVarId} {W : List (FVarId × Nat)} {Tx : List Nat} {B : Nat} {f : Name}
    {args : Array (Arg .impure)} {xs : List FVarId} {vs : List IVal} {ps : List RTy} {rt : RTy}
    {w : IVal} (hprog : ctx.prog = Pg) (hargs : args.toList = xs.map Arg.fvar)
    (hxt : ListRel (fun x t => ∃ q, env.vars[x]? = some (q, t)) xs ps)
    (hxv : ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) xs vs)
    (hacc : ∀ x ∈ xs, Acc (O ++ V) env x) (hTx : ∀ a ∈ BorB.T0, a ∈ Tx)
    (hsig : PrimSig Pg f ps rt) (hspec : PrimSpecC R Pg call f ps rt) (hB : rt = .obj → 1 ≤ B)
    (hcall : ∃ n, callDecl Pg n f vs = .ok w) (n₀ : Nat) (regs₀ : Regs) (m₁ : MemoryState) :
    Triple ctx T call (genLet env (.fap f args) rt)
      (fun n r m => (n = n₀ ∧ r = regs₀ ∧ m = m₁) ∧ CntPre R M U env ρ O V W Tx B [] n₀ regs₀ m₁)
      (PrimMid R M env ρ O V W Tx B rt w n₀ regs₀) := by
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
  have hrefs : ∀ p : Pointer, .addr (.val p) ∈ rvs →
      p.address.toNat % 2 = 1 ∨ p.address.toNat ∈ (L ++ Tx) ++ G.flatMap CEnt.ws := by
    intro p hp
    obtain ⟨x, hx, q, t, v, hq, hr, hfv, hfc⟩ := regs_mapM_mem hxl hqs hxv hm _ hp
    obtain ⟨s, t', rv, hs, hrv, hrel⟩ := hvs.1 x v (hacc x hx) hfv hfc
    rw [hq] at hs; cases hs
    rw [hr] at hrv; cases hrv
    cases t with
    | u k => simp [Rv] at hrel
    | obj =>
      have hget : ∀ a, VarAddr env regs x a → p.address.toNat = a := by
        rintro a ⟨q', hq', hr', hlt⟩
        rw [hq] at hq'; cases hq'
        rw [hr] at hr'; cases hr'
        exact UInt64.toNat_ofNat_of_lt hlt
      rcases hacc x hx with hxa | hxa | ⟨q', t', hq', ht'⟩
      · rcases List.mem_append.mp hxa with hxa | hxa
        · obtain ⟨a, ha, hr'⟩ := forall₂_mem hL hxa
          rw [hget a hr']
          exact .inr (List.mem_append_left _ (List.mem_append_left _ ha))
        · obtain ⟨a, ha, hr'⟩ := forall₂_mem hV hxa
          rw [hget a hr']
          exact hBw a ha
      · have hpv : VarAddr env regs x p.address.toNat := ⟨q, hq, by rw [hr]; simp, p.address.toNat_lt⟩
        exact Held.ref_or (hvs.heldY (fun b hb => List.mem_append_right _ (hTx b hb)) hxa hpv)
      · rw [hq] at hq'; cases hq'; exact absurd rfl ht'
  simp only [execOp, hm]
  refine (hspec K U G (L ++ Tx) D m m₀ vs rvs w hv hinv hch hcl (fun h => by have := hB h; omega) hrl hrefs
    hcall).bind fun res ⟨U', D', m₀', G', rv, hr2, hv', hinv', hext, hrel, hGG, hres⟩ => ?_
  obtain ⟨m', rs⟩ := res
  simp only at hr2
  subst hr2
  have hvs' := hvs.ext hv (fun e he => ⟨_, hch.obj e he⟩) hnb hext
  exact OkOrFail.ok ⟨by omega, oldName_new digitFree_v, AgreeBelow.set digitFree_v (Nat.le_refl _) _,
    hnb, L, Bw, m₀', D', U', G', K, rv, _, hL, hV, hv', hinv', ⟨hvs'.1, hvs'.2.1.mono hGG, hvs'.2.2⟩, hres, hbud,
    fun p hp => (hBw p hp).imp id fun h => (List.mem_append.mp h).elim (List.mem_append_left _) fun h => by
      obtain ⟨g, hg, hgp⟩ := List.mem_flatMap.mp h
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨g, hGG g hg, hgp⟩),
    Regs.set_same _ _ _, hrel⟩

/-- **A builtin call with an object result under the counted heap**: `let y := g xs`; the arguments
    are read, not consumed; the result is a number, owned by `y`. -/
theorem sim_primO_cntJ {R : RtCtx} [KindsK R] {Pg : IProg} {M : MemoryState} {U : List CEnt}
    {env : Compiler.Env} {ρ : IEnv} {O V : List FVarId} {W : List (FVarId × Nat)} {Tx : List Nat} {B : Nat}
    {d : LetDecl .impure} {k : Code .impure} {f : Name} {args : Array (Arg .impure)}
    {xs : List FVarId} {vs : List IVal} {ps : List RTy} {w : IVal}
    (hprog : ctx.prog = Pg) (hloop : ctx.loop = none) (hval : d.value = .fap f args)
    (hty : rtyOf d.type = .ok .obj) (hargs : args.toList = xs.map Arg.fvar)
    (hxt : ListRel (fun x t => ∃ q, env.vars[x]? = some (q, t)) xs ps)
    (hxv : ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) xs vs)
    (hacc : ∀ x ∈ xs, Acc (O ++ V) env x) (hTx : ∀ a ∈ BorB.T0, a ∈ Tx)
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
    refine CTripleJ.bind (Q' := fun _ => PrimMid R M env ρ O V W Tx B .obj w n₀ regs₀) (fun bs => ?_)
      fun r => ?_
    · rw [hval]
      exact Triple.conseq (genLet_prim_spec (M := M) (U := U) (O := O) (V := V) (W := W) (Tx := Tx) (B := B)
        hprog hargs hxt hxv hacc hTx hsig hspec (fun _ => hB) hcall n₀ regs₀ m₁)
        (fun n r m ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2, h3⟩, by subst h1 h2 h3; exact h4⟩) (fun _ _ _ _ h => h)
    · rw [hval]
      refine CTripleJ.conseq (ihk r) ?_ (fun _ _ h => h)
      rintro bs n regs m ⟨hle, hold, hag, hnb, L, Bw, m₀', D, U', G, K, rv, B₀, hO, hV, hv, hinv, hvs,
        ⟨p, hbl, rfl, hch, hcl, htot⟩, hbud, hBw, hr, hrel⟩
      refine ⟨U', namesBelow_let hnb hle hold, p :: L, Bw,
        .cons ⟨r, by simp, hr, hbl⟩ (listRel_imp_mem hO fun z hz q h => h.let (hyO' z hz) hnb hag),
        listRel_imp_mem hV fun z hz q h => h.let (hyV' z hz) hnb hag, m₀', D, G, K, hv, hinv,
        hvs.let hv (fun e he => ⟨_, hch.obj e he⟩) hnb (Extends.refl _) hag hr hrel hyY hyW (fun _ h => h),
        hch, hcl, ?_, ?_⟩
      · change total G (p :: (L ++ Tx)) + (B - 1) < CntBound.W
        rw [htot]; omega
      · intro q hq
        rcases hBw q hq with h1 | h1
        · exact .inl h1
        · rcases List.mem_append.mp h1 with h2 | h2
          · exact .inr (List.mem_append_left _ (List.mem_cons_of_mem _ h2))
          · exact .inr (List.mem_append_right _ h2)

/-- **A builtin call with a scalar result under the counted heap**: `y` is not a reference. -/
theorem sim_primS_cntJ {R : RtCtx} [KindsK R] {Pg : IProg} {M : MemoryState} {U : List CEnt}
    {env : Compiler.Env} {ρ : IEnv} {O V : List FVarId} {W : List (FVarId × Nat)} {Tx : List Nat} {B wd : Nat}
    {d : LetDecl .impure} {k : Code .impure} {f : Name} {args : Array (Arg .impure)}
    {xs : List FVarId} {vs : List IVal} {ps : List RTy} {w : IVal}
    (hprog : ctx.prog = Pg) (hloop : ctx.loop = none) (hval : d.value = .fap f args)
    (hty : rtyOf d.type = .ok (.u wd)) (hargs : args.toList = xs.map Arg.fvar)
    (hxt : ListRel (fun x t => ∃ q, env.vars[x]? = some (q, t)) xs ps)
    (hxv : ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) xs vs)
    (hacc : ∀ x ∈ xs, Acc (O ++ V) env x) (hTx : ∀ a ∈ BorB.T0, a ∈ Tx)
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
    refine CTripleJ.bind (Q' := fun _ => PrimMid R M env ρ O V W Tx B (.u wd) w n₀ regs₀) (fun bs => ?_)
      fun r => ?_
    · rw [hval]
      exact Triple.conseq (genLet_prim_spec (M := M) (U := U) (O := O) (V := V) (W := W) (Tx := Tx) (B := B)
        hprog hargs hxt hxv hacc hTx hsig hspec (fun h => by cases h) hcall n₀ regs₀ m₁)
        (fun n r m ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2, h3⟩, by subst h1 h2 h3; exact h4⟩) (fun _ _ _ _ h => h)
    · rw [hval]
      refine CTripleJ.conseq (ihk r) ?_ (fun _ _ h => h)
      rintro bs n regs m ⟨hle, hold, hag, hnb, L, Bw, m₀', D, U', G, K, rv, B₀, hO, hV, hv, hinv, hvs,
        ⟨hch, hcl, htot⟩, hbud, hBw, hr, hrel⟩
      exact ⟨U', namesBelow_let hnb hle hold, L, Bw,
        listRel_imp_mem hO fun z hz q h => h.let (hyO' z hz) hnb hag,
        listRel_imp_mem hV fun z hz q h => h.let (hyV' z hz) hnb hag, m₀', D, G, K, hv, hinv,
        (hvs.let hv (fun e he => ⟨_, hch.obj e he⟩) hnb (Extends.refl _) hag hr hrel hyY hyW
          (fun _ h => h)).dropO, hch, hcl, by rw [htot]; exact hbud, hBw⟩

/-- **`cases` on an object under the counted heap, for a value with a known tag**: as
    `sim_cases_cntJ`, for any first-class value `v` whose representation has the tag `t`. -/
theorem sim_casesG_cntJ {sg8 : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
    {R : RtCtx} [KindsK R] {M : MemoryState} {U : List CEnt} {env : Compiler.Env} {ρ : IEnv} {O V : List FVarId} {W : List (FVarId × Nat)}
    {Tx : List Nat} {B : Nat} {cs : Cases .impure} {q : String} {v : IVal} {t : Nat}
    {code₀ : Code .impure}
    (hq : env.vars[cs.discr]? = some (q, .obj)) (hx : ρ.find? cs.discr = some v)
    (hfc : IVal.FirstClass v)
    (htg : ∀ (m₀ : MemoryState) (p : Pointer), HeapInv m₀ →
      (NumM.cnt = .none → ∀ k, ¬ R.nat.At m₀ p.address.toNat k) → Rv R m₀ .obj v (.addr (.val p)) →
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
  have haG : a % 2 = 1 ∨ a ∈ G.map CEnt.a := by
    have h1 : a % 2 = 1 ∨ a ∈ (L ++ Tx) ++ G.flatMap CEnt.ws := by
      rcases hpref with h | h
      · exact .inr (List.mem_append_left _ h)
      · exact hBw a h
    exact h1.elim .inl (hcl a)
  have htag₀ := htg m₀ _ hinv (fun hcn k hk => by
    rw [hP] at hk
    have := (R.nat.tag hk).2.1
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp (haG.resolve_left (by omega))
    obtain ⟨c, -, hc⟩ := hch.toCHeapX.cNum_of_at hv hg hk
    simp [CntOK, hcn] at hc) hrel
  rw [hP] at htag₀
  have htag : TagAt m a t := by
    rcases htag₀ with h | ⟨h2, h0, hs⟩
    · exact .inl h
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp (haG.resolve_left (by omega))
      have hc := hch.obj g hg
      have hgs := hc.size
      obtain ⟨o, hoi, hl, hf, hob, hos, holt⟩ := hc.obj
      refine .inr ⟨h2, h0, hv.scalarAt hs (hch.udisj.rcAvoid (hch.sub g hg) (by omega) (by omega))
        ⟨o, Array.mem_of_getElem? hoi, hl, hf, by omega, by omega, by omega⟩⟩
  refine ⟨⟨UInt64.ofNat a⟩, hrq, hnb _ _ _ hq, t, by rw [hP]; exact htag, code₀, halt,
    fun n' regs' hn' hag => ⟨⟨hnb.mono hn', hinvC.mono hnb hag⟩, rfl⟩⟩

/-- **The join-point rule under the counted heap**: `jp j xs := b; k`. The continuation `k` is
    derived with the join point added to the frame (its block behaves as `b`), the body `b` for
    every argument list with the precondition, with the owned free variables `own` and the
    parameters owned, the budget `Bj vs`. -/
theorem sim_jp_cntJ {R : RtCtx} [KindsK R] {Pg : IProg} {M : MemoryState} {env : Compiler.Env} {ρ : IEnv}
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

end PureVeir.Proof.RcMain.Free.Reu
