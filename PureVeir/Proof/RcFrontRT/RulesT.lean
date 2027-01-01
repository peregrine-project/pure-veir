module

public import PureVeir.Proof.RcFrontR.RulesT
public import PureVeir.Proof.RcFrontRT.RulesA
public import PureVeir.Proof.RcFrontRT.RulesB
public import PureVeir.Proof.RcFrontRT.Reuse
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory
import all Veir.Data.LLVM.Int.Basic
import all Lean.Compiler.LCNF.Basic

/-!
# The rules of reset, reuse and of the release of a token, for runs that return

The text of `RcFrontR/RulesT.lean` with budgets of references and bytes. A reuse pays the bytes of a new object
(`ctorCost`): the token may be a box.
-/

@[expose] public section

namespace PureVeir.Proof.RcRet.Tok

open PureVeir.Proof.RcMain.Free
open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

attribute [local instance] rankAny

/-- The lemmas about `Held` carry an argument that they do not use. -/
local instance liveRulesT : PureVeir.Proof.RcMain.Live.LiveB := ⟨False, 0⟩

export PureVeir.Proof.RcMain.Live.Reu (PZ varState_dead)
export PureVeir.Proof.RcMain.Free.Reu (VS.keepH CHeapX.permK CHeapX.tokObj)

variable {ctx : FnCtx} {T : MTy → TypeAttr} {call : CallOracle} {Φ : List MBlock → Prop} [NumM] [LiveB] [LimB] [BorB]

/-- The invariant with the facts `Z`. -/
def CntInvZ (R : RtCtx) (M : MemoryState) (U : List CEnt) (env : Compiler.Env) (ρ : IEnv)
    (O V : List FVarId) (W : List (FVarId × Nat)) (Z : List (FVarId × FVarId × Nat)) (Tx : List Nat) (B : Bud)
    (regs : Regs) (m : MemoryState) : Prop :=
  ∃ L Bw, ListRel (VarAddr env regs) O L ∧ ListRel (VarAddr env regs) V Bw ∧
    CMem U (fun K G m₀ => VS R M O V W env ρ regs K G m₀ ∧ PZ env regs Z m₀) (L ++ Tx) Bw B m

theorem CntInv.toZ {R : RtCtx} {M : MemoryState} {U : List CEnt} {env : Compiler.Env} {ρ : IEnv}
    {O V : List FVarId} {W : List (FVarId × Nat)} {Tx : List Nat} {B : Bud} {regs : Regs} {m : MemoryState}
    (h : CntInv R M U env ρ O V W Tx B regs m) : CntInvZ R M U env ρ O V W [] Tx B regs m := by
  obtain ⟨L, Bw, h1, h2, h3⟩ := h
  exact ⟨L, Bw, h1, h2, h3.imp fun _ _ _ h => ⟨h, fun _ ht => by cases ht⟩⟩

/-- The pre-condition of code with the facts `Z`. -/
def CntPreZ (R : RtCtx) (M : MemoryState) (env : Compiler.Env) (ρ : IEnv) (O V : List FVarId)
    (W : List (FVarId × Nat)) (Z : List (FVarId × FVarId × Nat)) (Tx : List Nat) (B : Bud) :
    List MBlock → Nat → Regs → MemoryState → Prop :=
  match Z with
  | [] => CntPreE R M env ρ O V W Tx B
  | t :: Z => fun _ n regs m => ∃ U, NamesBelow env n ∧ CntInvZ R M U env ρ O V W (t :: Z) Tx B regs m

theorem CntPreZ.toZ {R : RtCtx} {M : MemoryState} {env : Compiler.Env} {ρ : IEnv}
    {O V : List FVarId} {W : List (FVarId × Nat)} {Z : List (FVarId × FVarId × Nat)} {Tx : List Nat} {B : Bud}
    {bs : List MBlock} {n : Nat} {regs : Regs} {m : MemoryState}
    (h : CntPreZ R M env ρ O V W Z Tx B bs n regs m) :
    ∃ U, NamesBelow env n ∧ CntInvZ R M U env ρ O V W Z Tx B regs m := by
  cases Z with
  | nil => obtain ⟨U, h1, h2⟩ := h; exact ⟨U, h1, h2.toZ⟩
  | cons t Z => exact h

omit [NumM] [LiveB] [LimB] [BorB] in
/-- **A call `let y := f xs` of a function on objects**, for any fact `Post` about the state after the call, which
    returns (`sim_fapG` of `RcReuse/RulesT.lean`). -/
theorem sim_fapG {Pg : IProg} {env : Compiler.Env} {d : LetDecl .impure} {k : Code .impure} {f : Name}
    {args : Array (Arg .impure)} {xs : List FVarId} {fd : Decl .impure} {ps : List RTy}
    (hprog : ctx.prog = Pg) (hloop : ctx.loop = none) (hval : d.value = .fap f args)
    (hty : rtyOf d.type = .ok .obj) (hargs : args.toList = xs.map Arg.fvar)
    (hxo : ∀ x ∈ xs, ∃ q, env.vars[x]? = some (q, .obj)) (hsig : SigT Pg f fd ps .obj)
    (hps : ∀ t ∈ ps, t = .obj) (hlen : xs.length = ps.length)
    {P : List MBlock → Nat → Regs → MemoryState → Prop} {Post : Regs → Nat → MemoryState → Prop}
    (hP : ∀ bs n regs m, P bs n regs m → NamesBelow env n)
    (hcallS : ∀ bs n regs m, P bs n regs m → ∃ Lxs, ListRel (VarAddr env regs) xs Lxs ∧
      OkOrFail (call (sym (mangle (nameStr f)))
        (Lxs.map fun a => RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩)).toArray m)
        fun r => ∃ p, r.2 = #[.addr (.val ⟨UInt64.ofNat p⟩)] ∧ p < 2 ^ 64 ∧ Post regs p r.1)
    {Q : RuntimeValue → MemoryState → Prop}
    (ihk : ∀ r, CTripleJ ctx T call Φ (genCode { env with vars := env.vars.insert d.fvarId (r, .obj) } k)
      (fun _ n regs m => ∃ n₀ regs₀ p, n₀ ≤ n ∧ OldName n r ∧ AgreeBelow n₀ regs₀ regs ∧ NamesBelow env n₀ ∧
        regs r = some (.addr (.val ⟨UInt64.ofNat p⟩)) ∧ p < 2 ^ 64 ∧ Post regs₀ p m) Q) :
    CTripleJ ctx T call Φ (genCode env (.let d k)) P Q := by
  have hasz : args.size = ps.length := by
    rw [← Array.length_toList, hargs, List.length_map, hlen]
  rw [genCode]
  refine CTripleJ.bind_read ?_
  dsimp only
  split
  · rename_i f' args' hfa x' loop heq
    simp only [Prod.mk.injEq] at heq
    rw [hloop] at heq; exact absurd heq.2.2 (by simp)
  · simp only [rty, hty, pure_bind]
    refine CTripleJ.of_forall (ι := Nat × Regs × MemoryState)
      (Pi := fun i bs n r m => n = i.1 ∧ r = i.2.1 ∧ m = i.2.2 ∧ P bs n r m)
      (Q := fun _ => Q) (fun i => ?_)
      (fun bs n r m h => ⟨(n, r, m), ⟨rfl, rfl, rfl, h⟩, fun _ _ h => h⟩)
    obtain ⟨n₀, regs₀, m₁⟩ := i
    let Mid : String → Nat → Regs → MemoryState → Prop := fun r n regs m =>
      ∃ n₀ regs₀ p, n₀ ≤ n ∧ OldName n r ∧ AgreeBelow n₀ regs₀ regs ∧ NamesBelow env n₀ ∧
        regs r = some (.addr (.val ⟨UInt64.ofNat p⟩)) ∧ p < 2 ^ 64 ∧ Post regs₀ p m
    refine CTripleJ.bind (Q' := fun bs r n regs m => Mid r n regs m) (fun bs => ?_) fun r => ?_
    · rw [hval]
      simp only [genLet]
      refine Triple.bind_det (sigOf_runT hprog hsig) ?_
      have hlen' : (ps.length != args.size) = false := by simp [hasz]
      simp only [hlen', Bool.false_eq_true, ite_false, coerce_self]
      rw [hargs]
      refine Triple.conseq (Triple.bind (Triple.frame (P bs n₀ regs₀ m₁)
          (argsObj_spec (n₀ := n₀) (regs₀ := regs₀) (m₁ := m₁) xs ps hlen hps hxo)) fun names => ?_)
        (fun n r m ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2, h3⟩, by subst h1 h2 h3; exact h4⟩)
        (fun _ _ _ _ h => h)
      have hadd : ∀ Q : Unit → Nat → Regs → MemoryState → Prop,
          Triple ctx T call (addRef f) (Q ()) Q := fun Q => by
        unfold addRef; exact Triple.modifyMod _ Q
      refine Triple.conseq (Triple.bind (hadd _) fun _ => Triple.bind (Triple.fresh _) fun x =>
        Triple.bind (Triple.emit _ _) fun _ => Triple.pure x Mid) ?_ (fun _ _ _ _ h => h)
      rintro n regs m ⟨⟨rfl, rfl, rfl, qs, rfl, hqs⟩, hpre⟩
      obtain ⟨Lxs, hLx, hrun⟩ := hcallS _ _ _ _ hpre
      have hm := regs_mapM_addr hqs hLx
      simp only [execOp, hm]
      refine hrun.bind fun res ⟨p, hr2, hplt, hpost⟩ => ?_
      obtain ⟨m', rs⟩ := res
      simp only at hr2
      subst hr2
      exact OkOrFail.ok ⟨n, regs, p, by omega, oldName_new digitFree_v,
        AgreeBelow.set digitFree_v (Nat.le_refl _) _, hP _ _ _ _ hpre, Regs.set_same _ _ _, hplt, hpost⟩
    · rw [hval]
      exact ihk r

/-! ## The rules -/

/-- **A projection before a reset**: as `sim_oproj_cntJ`, and the fact that `y` holds the field `i` of `x`
    is added to `Z`. -/
theorem sim_oprojZ_cntJ {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa)
    {R : RtCtx} [NoKinds R] {M : MemoryState} {env : Compiler.Env} {ρ : IEnv} {O V : List FVarId}
    {W : List (FVarId × Nat)} {Z : List (FVarId × FVarId × Nat)} {Tx : List Nat}
    {B : Bud} {d : LetDecl .impure} {k : Code .impure} {i : Nat} {x : FVarId} {q : String}
    {ci : CtorInfo} {objs : List IVal} {sc : List (Nat × Nat)} {w : IVal}
    (hval : d.value = .oproj i x) (hty : rtyOf d.type = .ok .obj)
    (hq : env.vars[x]? = some (q, .obj)) (hx : ρ.find? x = some (.ctor ci objs sc)) (htag : ci.cidx < 245)
    (hw : objs[i]? = some w) (hfc : IVal.FirstClass w) (hacc : x ∈ O)
    (hyO : d.fvarId ∉ O) (hyV : d.fvarId ∉ V) (hyY : d.fvarId ∉ BorB.Y) (hyW : d.fvarId ∉ W.map Prod.fst)
    (hyZ : ∀ t ∈ Z, t.1 ≠ d.fvarId ∧ t.2.1 ≠ d.fvarId) {Q : RuntimeValue → MemoryState → Prop}
    (ihk : ∀ r, CTripleJ ctx T call Φ
      (genCode { env with vars := env.vars.insert d.fvarId (r, .obj) } k)
      (CntPreZ R M { env with vars := env.vars.insert d.fvarId (r, .obj) } ((d.fvarId, w) :: ρ) O
        (d.fvarId :: V) W ((d.fvarId, x, i) :: Z) Tx B) Q) :
    CTripleJ ctx T call Φ (genCode env (.let d k)) (CntPreZ R M env ρ O V W Z Tx B) Q := by
  rw [genCode]
  refine CTripleJ.bind_read ?_
  dsimp only
  split
  · rename_i f args hfa x' loop heq
    simp only [Prod.mk.injEq] at heq
    rw [hval] at heq; exact absurd heq.1 (by simp)
  · simp only [rty, hty, pure_bind]
    refine CTripleJ.of_forall (ι := Nat × Regs × MemoryState)
      (Pi := fun i bs n r m => n = i.1 ∧ r = i.2.1 ∧ m = i.2.2 ∧ CntPreZ R M env ρ O V W Z Tx B bs n r m)
      (Q := fun _ => Q) (fun i => ?_)
      (fun bs n r m h => ⟨(n, r, m), ⟨rfl, rfl, rfl, h⟩, fun _ _ h => h⟩)
    obtain ⟨n₀, regs₀, m₁⟩ := i
    let Qin : String → Nat → Regs → MemoryState → Prop := fun r n regs m => n₀ ≤ n ∧ OldName n r ∧
      AgreeBelow n₀ regs₀ regs ∧ m = m₁ ∧ ∃ (U : List CEnt) (g : CEnt) (hi : i < g.ws.length),
        regs r = some (.addr (.val ⟨UInt64.ofNat g.ws[i]⟩)) ∧ g.ws[i] < 2 ^ 64 ∧
        ∃ m₀ D G K L Bw, g ∈ G ∧ ListRel (VarAddr env regs₀) O L ∧ ListRel (VarAddr env regs₀) V Bw ∧
          CountViewD (U.map CEnt.a) D m₀ m₁ ∧ HeapInv m₀ ∧
          (VS R M O V W env ρ regs₀ K G m₀ ∧ PZ env regs₀ Z m₀) ∧
          CHeap K U m₁ G (L ++ Tx) ∧ CClosed G (L ++ Tx) ∧ Fits G (L ++ Tx) B m₁ ∧
          (∀ p ∈ Bw, p % 2 = 1 ∨ p ∈ (L ++ Tx) ++ G.flatMap CEnt.ws) ∧ RObj R m₀ w g.ws[i] ∧
          NamesBelow env n₀ ∧ VarAddr env regs₀ x g.a ∧ PtrAt m₀ (g.a + ctorObjOff i) g.ws[i]
    refine CTripleJ.bind (Q' := fun bs r n regs m => Qin r n regs m) (fun bs => ?_) fun r => ?_
    · rw [hval]
      simp only [genLet, coerce]
      refine Triple.conseq (Triple.bind (Triple.var env x _) fun st =>
        Triple.bind (loadAt_spec (by unfold ctorObjOff; omega) _) fun r => Triple.pure r Qin) ?_
        (fun _ _ _ _ h => h)
      rintro n regs m ⟨rfl, rfl, rfl, hpre⟩
      obtain ⟨U, hnb, L, Bw, hO, hV, m₀, D, G, K, hv, hinv, hvs, hch, hcl, hb, hBw⟩ := hpre.toZ
      -- the address of `x`
      obtain ⟨p, hpL, hpx⟩ := forall₂_mem hO hacc
      intro st hst
      rw [hq] at hst; cases hst
      obtain ⟨q', hq', hrq, hplt⟩ := hpx
      rw [hq] at hq'; cases hq'
      obtain ⟨s', t', rv₀, hs', hr₀, hrel₀⟩ := hvs.1.1 x _ (hvs.1.acc (.inl hacc)) hx trivial
      rw [hq] at hs'; cases hs'
      rw [hrq] at hr₀; cases hr₀
      have hP : (⟨UInt64.ofNat p⟩ : Pointer).address.toNat = p :=
        UInt64.toNat_ofNat_of_lt (show p < 2 ^ 64 from hplt)
      have hrel' : RObj R m₀ (.ctor ci objs sc) p := by
        have h0 : RObj R m₀ (.ctor ci objs sc) (⟨UInt64.ofNat p⟩ : Pointer).address.toNat := hrel₀
        rwa [hP] at h0
      have hiobjs : i < objs.length := (List.getElem?_eq_some_iff.mp hw).1
      obtain ⟨hhdr, -, hlen, -, -⟩ : HeaderAt m₀ p ci.cidx ci.size ∧
          HeapHolds m₀ p (ctorBytes ci.size ci.usize ci.ssize) ∧ objs.length = ci.size ∧
          RFields R m₀ objs (p + ctorObjOff 0) ∧ ScalarsAt R m₀ p ci sc := by
        rw [RObj_ctorN] at hrel'
        rcases hrel' with ⟨-, -, -, hos, -⟩ | ⟨h1, h2, h3, h4, h5, -⟩
        · rw [hos] at hiobjs; simp at hiobjs
        · exact ⟨h1, h2, h3, h4, h5⟩
      have heven : p % 2 = 0 := hhdr.2.2.2
      have hpG : p ∈ G.map CEnt.a :=
        (hcl p (List.mem_append_left _ (List.mem_append_left _ hpL))).resolve_left (by omega)
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hpG
      have hgU := hch.sub g hg
      have hc := (hch.obj g hg).cObj_of_header hv hch.udisj hgU hhdr htag
      have hgl := hc.len_eq hv hch.udisj.toOld hgU hhdr
      have hi : i < g.ws.length := by rw [hgl, ← hlen]; exact hiobjs
      have hgs := hc.size
      have hglt := hc.lt
      have hlen256 := hc.len
      have hfld : PtrAt m (g.a + ctorObjOff i) g.ws[i] := by
        have h8 := hc.obj.scalarAt (b := g.a + 8 + 8 * i) (k := 8) (by omega) (by omega) (hc.fields i hi)
        unfold ctorObjOff
        rwa [show g.a + (8 + 8 * i) = g.a + 8 + 8 * i by omega]
      obtain ⟨P', hP', q'', hq'', hrw⟩ := field_of_rv hrel₀ hw
      cases hP'
      rw [hP] at hq''
      have hq''m := hv.ptrAt hq'' (hch.udisj.rcAvoid hgU (by unfold ctorObjOff; omega)
        (by unfold ctorObjOff; omega)) (by simpa using hfld.2.1)
      have heq := hq''m.unique hfld
      subst heq
      refine ⟨⟨UInt64.ofNat g.a⟩, hrq, ?_⟩
      rw [gepPtr_eq (by rw [hP]; unfold ctorObjOff; omega), hP,
        llvmLoad_ptr_of_wordAt hfld (by unfold ctorObjOff; omega) hTp]
      refine OkOrFail.ok ⟨by omega, oldName_new digitFree_v, ?_, rfl, U, g, hi, ?_, ?_, m₀, D, G, K, L, Bw,
        hg, hO, hV, hv, hinv, hvs, hch, hcl, hb, hBw, hrw, hnb, ⟨q, hq, hrq, hplt⟩, hq''⟩
      · exact (AgreeBelow.set digitFree_a (Nat.le_refl _) _).trans (AgreeBelow.set digitFree_v (by omega) _)
      · rw [Regs.set_same]
      · have := (hc.fields i hi).1; simpa using this
    · rw [hval]
      refine CTripleJ.conseq (ihk r) ?_ (fun _ _ h => h)
      rintro bs n regs m ⟨hle, hold, hag, rfl, U, g, hi, hr, hwlt, m₀, D, G, K, L, Bw, hg, hO, hV, hv, hinv,
        ⟨hvs, hpz⟩, hch, hcl, hb, hBw, hrw, hnb, hxg, hpt⟩
      have hyO' : ∀ z ∈ O, z ≠ d.fvarId := fun z hz h => hyO (h ▸ hz)
      have hyV' : ∀ z ∈ V, z ≠ d.fvarId := fun z hz h => hyV (h ▸ hz)
      have hrel : Rv R m₀ .obj w (.addr (.val ⟨UInt64.ofNat g.ws[i]⟩)) := by
        change RObj R m₀ w (UInt64.ofNat g.ws[i]).toNat
        have e : (UInt64.ofNat g.ws[i]).toNat = g.ws[i] := UInt64.toNat_ofNat_of_lt (show g.ws[i] < 2 ^ 64 from hwlt)
        rw [e]; exact hrw
      refine ⟨U, namesBelow_let hnb hle hold, L, g.ws[i] :: Bw,
        listRel_imp_mem hO fun z hz p h => h.let (hyO' z hz) hnb hag,
        .cons ⟨r, by simp [Std.HashMap.getElem?_insert], hr, hwlt⟩
          (listRel_imp_mem hV fun z hz p h => h.let (hyV' z hz) hnb hag),
        m₀, D, G, K, hv, hinv, ⟨(hvs.letY (x := d.fvarId) hnb hag hr hrel hyW fun hY => absurd hY hyY).mvV, ?_⟩,
          hch, hcl, hb, ?_⟩
      · intro t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · exact ⟨g.a, g.ws[i], hxg.let (hyO' x hacc) hnb hag, hpt,
            ⟨r, by simp [Std.HashMap.getElem?_insert], hr, hwlt⟩⟩
        · obtain ⟨a, p, h1, h2, h3⟩ := hpz t ht
          exact ⟨a, p, h1.let (hyZ t ht).2 hnb hag, h2, h3.let (hyZ t ht).1 hnb hag⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact .inr (List.mem_append_right _ (List.mem_flatMap.mpr ⟨g, hg, List.getElem_mem hi⟩))
        · exact hBw p hp

/-- **The rule of a reset** `let w := f x` with the mask `M`: the reference of `x` is released, the
    variables `zs` that hold the fields in the mask become owned, `w` is a token variable. -/
theorem sim_resetM_cntJ {R : RtCtx} [NoKinds R] [CntR R] {Pg : IProg} {M₀ : MemoryState} {env : Compiler.Env} {ρ : IEnv}
    {O V V' zs : List FVarId} {W : List (FVarId × Nat)} {Z : List (FVarId × FVarId × Nat)} {Tx : List Nat}
    {B Bk : Bud} {n M : Nat} {d : LetDecl .impure} {k : Code .impure} {f : Name} {x : FVarId} {fd : Decl .impure}
    {q : String} {v₀ v : IVal}
    (hprog : ctx.prog = Pg) (hloop : ctx.loop = none) (hval : d.value = .fap f #[.fvar x])
    (hty : rtyOf d.type = .ok .obj) (hsig : SigT Pg f fd [.obj] .obj) (hspec : ResetSpecC call f n M)
    (hq : env.vars[x]? = some (q, .obj)) (hx : ρ.find? x = some v₀) (hv₀ : RArg n M v₀)
    (hzs : ListRel (fun z i => (z, x, i) ∈ Z ∧ z ∈ V) zs ((List.range n).filter M.testBit))
    (hTx : ∀ a ∈ BorB.T0, a ∈ Tx)
    (hRC : ∀ z v, z ∈ zs ∨ z ∈ O ∨ z ∈ BorB.Y → ρ.find? z = some v → IVal.FirstClass v → SVal v)
    (hV' : ∀ y ∈ V', y ∈ O) (hyO : d.fvarId ∉ O) (hyz : d.fvarId ∉ zs) (hyY : d.fvarId ∉ BorB.Y)
    (hyW : d.fvarId ∉ W.map Prod.fst) (hB : (⟨zs.length, 0⟩ : Bud) + Bk ≤ B) {Q : RuntimeValue → MemoryState → Prop}
    (ihk : ∀ r, CTripleJ ctx T call Φ (genCode { env with vars := env.vars.insert d.fvarId (r, .obj) } k)
      (CntPreE R M₀ { env with vars := env.vars.insert d.fvarId (r, .obj) } ((d.fvarId, v) :: ρ)
        (zs ++ O) V' ((d.fvarId, n) :: W) Tx Bk) Q) :
    CTripleJ ctx T call Φ (genCode env (.let d k)) (CntPreZ R M₀ env ρ (x :: O) V W Z Tx B) Q := by
  let Post : Regs → Nat → MemoryState → Prop := fun regs p m =>
    ∃ (Lz L' Bw : List Nat) (U' : List CEnt) (m₀' : MemoryState) (D' : List Nat) (G' K K' : List CEnt),
      ListRel (VarAddr env regs) zs Lz ∧ ListRel (VarAddr env regs) O L' ∧
      ListRel (VarAddr env regs) V' Bw ∧ (∀ q ∈ Bw, q ∈ L') ∧ TokRes K n p K' ∧
      CountViewD (U'.map CEnt.a) D' m₀' m ∧ HeapInv m₀' ∧ VS R M₀ (zs ++ O) V' W env ρ regs K G' m₀' ∧
      CHeap K' U' m G' (Lz ++ (L' ++ Tx)) ∧ CClosed G' (Lz ++ (L' ++ Tx)) ∧
      Fits G' (Lz ++ (L' ++ Tx)) Bk m
  refine sim_fapG (xs := [x]) (Post := Post) hprog hloop hval hty (by simp)
    (by simpa using ⟨q, hq⟩) hsig (by simp) (by simp)
    (fun bs n regs m h => by obtain ⟨U, h1, -⟩ := h.toZ; exact h1) (fun bs n₀ regs m h => ?_) fun r => ?_
  · obtain ⟨U, hnb, L, Bw₀, hO, hV, m₀, D, G, K, hv, hinv, ⟨hvs, hpz⟩, hch, hcl, hb, hBw⟩ := h.toZ
    cases hO with
    | cons hxa hO' =>
    rename_i a L'
    refine ⟨[a], .cons hxa .nil, ?_⟩
    have hrx := hvs.1.robj (hvs.acc (.inl List.mem_cons_self)) hxa hx (RcMain.Live.Reu.RArg.firstClass hv₀)
    -- the variables `zs` hold the fields in the mask
    obtain ⟨Lz, hsh, hLz, hLm⟩ : ∃ Lz, RShape G m a n M Lz ∧ ListRel (VarAddr env regs) zs Lz ∧
        ∀ b ∈ Lz, b ∈ G.flatMap CEnt.ws := by
      rcases RcMain.Free.Reu.rarg_shape hv hch.toCHeapX hcl hv₀ List.mem_cons_self hrx with
        ⟨hodd, hM⟩ | ⟨g, hg, tg, rfl, hc, htg, h245, hM⟩
      · rw [filter_maskOK hM] at hzs
        cases hzs
        exact ⟨[], .inl ⟨hodd, rfl⟩, .nil, fun _ h => by cases h⟩
      refine ⟨_, .inr ⟨g, hg, tg, rfl, htg, h245, hM, rfl⟩, ?_, fun b hb => List.mem_flatMap.mpr ⟨g, hg, mem_selK hb⟩⟩
      have hgU := hch.sub g hg
      have h1 := selK_eq_filterM hM
      have key : ∀ {zs : List FVarId} {is : List Nat} {as : List Nat},
          ListRel (fun z i => (z, x, i) ∈ Z ∧ z ∈ V) zs is →
          ListRel (fun i a => ∃ h : i < g.ws.length, a = g.ws[i]) is as →
          ListRel (VarAddr env regs) zs as := by
        intro zs is as h1
        induction h1 generalizing as with
        | nil => intro h2; cases h2; exact .nil
        | cons hz _ ih =>
          intro h2
          cases h2 with
          | cons ha h2 =>
          obtain ⟨hi, rfl⟩ := ha
          obtain ⟨a', p, h3, h4, h5⟩ := hpz _ hz.1
          rw [h3.unique hxa] at h4
          unfold ctorObjOff at h4
          rw [show ∀ i, g.a + (8 + 8 * i) = g.a + 8 + 8 * i from fun i => by omega] at h4
          rw [← hc.field_view hv hch.udisj.toOld hgU hi h4]
          exact .cons h5 (ih h2)
      exact key hzs h1
    have hzl : zs.length = Lz.length := listRel_length hLz
    obtain ⟨Bw, hV'r, hBw'⟩ := forall₂_sub hO' V' hV'
    refine (hspec.spec K U G a Lz (L' ++ Tx) Bk m m₀ D hv hinv hch hcl (let ⟨_, _, _, h⟩ := hxa; h) hsh
      (by rw [← hzl]; exact hb.budget hB)).mono ?_
    rintro r ⟨p, hr2, hplt, U', m₀', D', G', K', htr, hv', hinv', hk, hch', hcl', hb'⟩
    refine ⟨p, hr2, hplt, _, L', Bw, U', m₀', D', G', K, K', hLz, hO', hV'r, hBw', htr, hv', hinv', ?_,
      hch', hcl', hb'⟩
    refine hvs.keepH hv hch.toCHeapX hcl
      (fun b hb => List.mem_append_right _ (List.mem_append_right _ (hTx b hb))) (fun b hb => ?_) hk
      (fun y hy => ?_) (fun y hy b hyb => ?_) (fun y v hy => hRC y v ?_)
    · rcases List.mem_append.mp hb with hb | hb
      · exact hcl b (List.mem_append_right _ (hLm b hb))
      · exact hcl b (List.mem_append_left _ (List.mem_cons_of_mem _ hb))
    · rcases hy with hy | hy
      · rcases List.mem_append.mp hy with hy | hy
        · obtain ⟨i, -, hi⟩ := forall₂_mem hzs hy; exact .inr hi.2
        · exact .inl (List.mem_cons_of_mem _ hy)
      · exact .inl (List.mem_cons_of_mem _ (hV' y hy))
    · have hy' : y ∈ zs ∨ y ∈ O := hy.elim List.mem_append.mp fun h => .inr (hV' y h)
      rcases hy' with hy' | hy'
      · obtain ⟨b', hb', hyb'⟩ := forall₂_mem hLz hy'
        rw [hyb.unique hyb']; exact .root _ (List.mem_append_left _ hb')
      · obtain ⟨b', hb', hyb'⟩ := forall₂_mem hO' hy'
        rw [hyb.unique hyb']; exact .root _ (List.mem_append_right _ (List.mem_append_left _ hb'))
    · rcases hy with (hy | hy) | hy
      · exact (List.mem_append.mp hy).imp id .inl
      · exact .inr (.inl (hV' y hy))
      · exact .inr (.inr hy)
  · refine CTripleJ.conseq (ihk r) ?_ (fun _ _ h => h)
    rintro bs n₁ regs m ⟨n₀, regs₀, p, hle, hold, hag, hnb, hr, hplt, Lz, L', Bw, U', m₀', D', G', K, K',
      hLz, hO', hV'r, hBw, htr, hv', hinv', hvs, hch', hcl', hb'⟩
    have hw : VarAddr { env with vars := env.vars.insert d.fvarId (r, .obj) } regs d.fvarId p :=
      ⟨r, by simp, hr, hplt⟩
    have hyA : ∀ z ∈ zs ++ O, z ≠ d.fvarId := fun z hz h => by
      rcases List.mem_append.mp hz with hz | hz
      · exact hyz (h ▸ hz)
      · exact hyO (h ▸ hz)
    have hyV' : ∀ z ∈ V', z ≠ d.fvarId := fun z hz h => hyO (h ▸ hV' z hz)
    have hdA : d.fvarId ∉ (zs ++ O) ++ V' := fun h => by
      rcases List.mem_append.mp h with h | h
      · exact hyA _ h rfl
      · exact hyV' _ h rfl
    have hW : ∀ w ∈ W, ∀ a, VarAddr env regs₀ w.1 a →
        VarAddr { env with vars := env.vars.insert d.fvarId (r, .obj) } regs w.1 a := fun w hw' a h =>
      h.let (fun e => hyW (e ▸ List.mem_map.mpr ⟨w, hw', rfl⟩)) hnb hag
    obtain ⟨ks, hks, hperm⟩ := hvs.2.2.2.imp hW
    refine ⟨U', namesBelow_let hnb hle hold, Lz ++ L', Bw,
      listRel_imp_mem (listRel_append hLz hO') fun z hz q h => h.let (hyA z hz) hnb hag,
      listRel_imp_mem hV'r fun z hz q h => h.let (hyV' z hz) hnb hag, m₀', D', G', K', hv', hinv',
      ⟨varState_dead hvs.1 hnb hag hdA hyY, hvs.2.1, hvs.2.2.1, ?_⟩, by rw [List.append_assoc]; exact hch',
      by rw [List.append_assoc]; exact hcl', by rw [List.append_assoc]; exact hb', fun q hq =>
        .inr (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (hBw q hq))))⟩
    rcases htr with ⟨rfl, rfl⟩ | ⟨g, rfl, rfl, hsz⟩
    · exact ⟨none :: ks, .cons hw hks, by simpa using hperm⟩
    · exact ⟨some g :: ks, .cons ⟨hw, hsz⟩ hks, by simpa using hperm.cons g⟩

/-- **The rule of a reuse** `let y := f w ys` with the token variable `w`; it pays the bytes of a new object. -/
theorem sim_reuse_cntJ {R : RtCtx} [NoKinds R] [CntR R] {Pg : IProg} {M : MemoryState} {U : List CEnt} {env : Compiler.Env}
    {ρ : IEnv} {ys O V : List FVarId} {W : List (FVarId × Nat)} {Tx : List Nat} {B : Bud} {n : Nat}
    {d : LetDecl .impure} {k : Code .impure} {f : Name} {args : Array (Arg .impure)} {w : FVarId}
    {vs : List IVal} {fd : Decl .impure} {ps : List RTy} {ci : CtorInfo} {t : Nat}
    (hprog : ctx.prog = Pg) (hloop : ctx.loop = none) (hval : d.value = .fap f args)
    (hty : rtyOf d.type = .ok .obj) (hargs : args.toList = (w :: ys).map Arg.fvar)
    (hsig : SigT Pg f fd ps .obj) (hps : ∀ t ∈ ps, t = .obj) (hlen : ys.length + 1 = ps.length)
    (hspec : ReuseSpecC R call f t n)
    (hxv : ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) ys vs)
    (hxo : ∀ x ∈ w :: ys, ∃ q, env.vars[x]? = some (q, .obj)) (hyn : ys.length = n)
    (hci : ci.cidx = t) (hcn : ci.size = n) (hus : ci.usize = 0) (hss : ci.ssize = 0)
    (hTx : ∀ a ∈ BorB.T0, a ∈ Tx) (hrc : SVals vs)
    (hRC : ∀ z v, z ∈ O ∨ z ∈ V ∨ z ∈ BorB.Y → ρ.find? z = some v → IVal.FirstClass v → SVal v)
    (hyO : d.fvarId ∉ O) (hyV : d.fvarId ∉ V) (hyY : d.fvarId ∉ BorB.Y)
    (hyW : d.fvarId ∉ W.map Prod.fst) (hB : ctorCost ci ≤ B) {Q : RuntimeValue → MemoryState → Prop}
    (ihk : ∀ r, CTripleJ ctx T call Φ (genCode { env with vars := env.vars.insert d.fvarId (r, .obj) } k)
      (CntPreE R M { env with vars := env.vars.insert d.fvarId (r, .obj) } ((d.fvarId, .ctor ci vs []) :: ρ)
        (d.fvarId :: O) V W Tx (B - ctorCost ci)) Q) :
    CTripleJ ctx T call Φ (genCode env (.let d k))
      (CntPre R M U env ρ (ys ++ O) V ((w, n) :: W) Tx B) Q := by
  let Post : Regs → Nat → MemoryState → Prop := fun regs p m =>
    ∃ (L' Bw : List Nat) (U' : List CEnt) (m₀' : MemoryState) (D' : List Nat) (G' K : List CEnt),
      ListRel (VarAddr env regs) O L' ∧ ListRel (VarAddr env regs) V Bw ∧
      (∀ p ∈ Bw, p % 2 = 1 ∨ p ∈ (L' ++ Tx) ++ G'.flatMap CEnt.ws) ∧
      CountViewD (U'.map CEnt.a) D' m₀' m ∧ HeapInv m₀' ∧ VS R M O V W env ρ regs K G' m₀' ∧
      RObj R m₀' (.ctor ci vs []) p ∧
      CHeap K U' m G' (p :: (L' ++ Tx)) ∧ CClosed G' (p :: (L' ++ Tx)) ∧
      Fits G' (p :: (L' ++ Tx)) (B - ctorCost ci) m
  refine sim_fapG (xs := w :: ys) (Post := Post) hprog hloop hval hty hargs hxo hsig hps
    (by simpa using hlen) (fun _ _ _ _ h => h.1) (fun bs n₀ regs m h => ?_) fun r => ?_
  · obtain ⟨hnb, L, Bw, hO, hV, m₀, D, G, K, hv, hinv, hvs, hch, hcl, hb, hBw⟩ := h
    obtain ⟨Ly, L', rfl, hLy, hLO⟩ := listRel_append_split hO
    obtain ⟨ks, hks, hperm⟩ := hvs.2.2.2
    cases hks with
    | cons hk0 hks =>
    rename_i k0 ks
    -- the token of `w`
    obtain ⟨a, K₀, hwa, htr, hKp⟩ : ∃ a K₀, VarAddr env regs w a ∧
        (∃ K₁, K.Perm K₁ ∧ TokRes K₀ n a K₁) ∧ K₀.Perm (ks.filterMap id ++ BorB.K0) := by
      cases k0 with
      | none => exact ⟨1, K, hk0, ⟨K, .refl _, .inl ⟨rfl, rfl⟩⟩, by simpa using hperm⟩
      | some g =>
        exact ⟨g.a, _, hk0.1, ⟨_, by simpa using hperm, .inr ⟨g, rfl, rfl, hk0.2⟩⟩, .refl _⟩
    obtain ⟨K₁, hK₁, htr⟩ := htr
    refine ⟨a :: Ly, .cons hwa hLy, ?_⟩
    obtain ⟨hly, hgy⟩ := listRel_get hLy
    obtain ⟨hvl, hvg⟩ := listRel_get hxv
    rw [List.append_assoc] at hch hcl hb
    have hacc : ∀ x ∈ ys, Acc ((ys ++ O) ++ V) env x := fun x hx =>
      .inl (List.mem_append_left _ (List.mem_append_left _ hx))
    have hLlt : ∀ p ∈ Ly, p < 2 ^ 64 := listRel_varAddr_lt hLy
    have hBk : ctorCost ci + (B - ctorCost ci) ≤ B := by
      refine ⟨?_, ?_⟩
      · have := hB.1; simp only [Bud.add_r, Bud.sub_r]; omega
      · have := hB.2; simp only [Bud.add_b, Bud.sub_b]; omega
    refine (hspec.spec K₀ K₁ U G a Ly (L' ++ Tx) ci vs (B - ctorCost ci) m m₀ D hv hinv htr (by omega) (by omega) hLlt
      (fun j h1 h2 => hvs.1.robj (hacc _ (List.getElem_mem (by omega : j < ys.length))) (hgy j (by omega) h2)
        (hvg j (by omega) h1).1 (hvg j (by omega) h1).2) hrc hci hcn hus hss (hch.permK hK₁) hcl
      (hb.budget hBk)).mono ?_
    rintro r ⟨p, hr2, ⟨hplt, U', m₀', D', e, hv', hinv', hrw, hch', hcl', htot, hk, hew⟩, hrm, hra⟩
    have hBwG : ∀ p ∈ Bw, p % 2 = 1 ∨ p ∈ G.map CEnt.a := fun p hp => by
      rcases hBw p hp with h | h
      · exact .inl h
      · exact hcl p (by simpa only [List.append_assoc] using h)
    have hTG : ∀ b ∈ Ly ++ (L' ++ Tx) ++ G.map CEnt.a, b % 2 = 1 ∨ b ∈ G.map CEnt.a := fun b hb => by
      rcases List.mem_append.mp hb with hb | hb
      · exact hcl b (List.mem_append_left _ hb)
      · exact .inr hb
    have hvs₁ : VS R M O V ((w, n) :: W) env ρ regs K (e :: G) m₀' := by
      refine hvs.keepH hv hch.toCHeapX hcl
        (fun b hb => List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (hTx b hb))))
        hTG hk (fun y hy => hy.imp (List.mem_append_right _) id) (fun y hy b hyb => ?_)
        (fun y v hy => hRC y v ?_)
      · rcases hy with hy | hy
        · obtain ⟨b', hb', hyb'⟩ := forall₂_mem hLO hy
          rw [hyb.unique hyb']
          exact .root _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ hb')))
        · obtain ⟨b', hb', hyb'⟩ := forall₂_mem hV hy
          rw [hyb.unique hyb']
          rcases hBwG b' hb' with h | h
          · exact .odd _ h
          · exact .root _ (List.mem_append_right _ h)
      · rcases hy with (hy | hy) | hy
        · exact .inl hy
        · exact .inr (.inl hy)
        · exact .inr (.inr hy)
    refine ⟨p, hr2, hplt, L', Bw, U', m₀', D', e :: G, K₀, hLO, hV, ?_, hv', hinv',
      ⟨hvs₁.1, hvs₁.2.1, hvs₁.2.2.1, ks, hks, hKp⟩, hrw, hch', hcl', ⟨?_, hrm, hra⟩⟩
    · -- the borrowed addresses are referenced after the reuse
      intro b hb'
      rcases hBw b hb' with h | h
      · exact .inl h
      rcases List.mem_append.mp h with h | h
      · rw [List.append_assoc] at h
        rcases List.mem_append.mp h with h | h
        · exact .inr (List.mem_append_right _ (by
            rw [List.flatMap_cons]; exact List.mem_append_left _ (hew b h)))
        · exact .inr (List.mem_append_left _ h)
      · exact .inr (List.mem_append_right _ (by rw [List.flatMap_cons]; exact List.mem_append_right _ h))
    · have h1 := hb.refs
      have h2 := hB.1
      simp only [ctorCost, Bud.sub_r] at h2 ⊢
      omega
  · refine CTripleJ.conseq (ihk r) ?_ (fun _ _ h => h)
    rintro bs n₁ regs m ⟨n₀, regs₀, p, hle, hold, hag, hnb, hr, hplt, L', Bw, U', m₀', D', G', K, hLO, hV,
      hBw, hv', hinv', hvs, hrw, hch', hcl', hb'⟩
    have hyO' : ∀ z ∈ O, z ≠ d.fvarId := fun z hz h => hyO (h ▸ hz)
    have hyV' : ∀ z ∈ V, z ≠ d.fvarId := fun z hz h => hyV (h ▸ hz)
    have hrv : Rv R m₀' .obj (.ctor ci vs []) (.addr (.val ⟨UInt64.ofNat p⟩)) := by
      change RObj R m₀' _ (UInt64.ofNat p).toNat
      have e : (UInt64.ofNat p).toNat = p := UInt64.toNat_ofNat_of_lt (show p < 2 ^ 64 from hplt)
      rw [e]; exact hrw
    refine ⟨U', namesBelow_let hnb hle hold, p :: L', Bw,
      .cons ⟨r, by simp, hr, hplt⟩ (listRel_imp_mem hLO fun z hz q h => h.let (hyO' z hz) hnb hag),
      listRel_imp_mem hV fun z hz q h => h.let (hyV' z hz) hnb hag, m₀', D', G', K, hv', hinv',
      hvs.let hv' (fun e he => ⟨_, hch'.obj e he⟩) hnb (Extends.refl _) hag hr hrv hyY hyW (fun _ h => h),
      hch', hcl', hb', fun q hq => ?_⟩
    rcases hBw q hq with h1 | h1
    · exact .inl h1
    · rcases List.mem_append.mp h1 with h1 | h1
      · exact .inr (List.mem_append_left _ (List.mem_cons_of_mem _ h1))
      · exact .inr (List.mem_append_right _ h1)

/-- One `pg_dec` on a token variable: the cell of the token is freed, a box is unchanged. -/
theorem CntInv.decTok [NoArr] (ho : NumM.old = false) {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
    (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) {sg16 : IntegerType.Signedness}
    (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩) {pa : LLVM.PointerType}
    (hTp : (T .ptr).val = .llvmPointerType pa) (hdec : RunsAt T call "pg_dec" decM) (hfree : FreeOK call)
    {R : RtCtx} [NoKinds R] {M : MemoryState} {U : List CEnt} {env : Compiler.Env} {ρ : IEnv} {O V V' : List FVarId}
    {W : List (FVarId × Nat)} {Tx : List Nat} {B : Bud} {w : FVarId} {n : Nat} {q : String} {regs : Regs}
    {m : MemoryState} {rv : RuntimeValue} (hq : env.vars[w]? = some (q, .obj)) (hr : regs q = some rv)
    (hV' : ∀ y ∈ V', y ∈ O) (hTx : ∀ a ∈ BorB.T0, a ∈ Tx)
    (h : CntInv R M U env ρ O V ((w, n) :: W) Tx B regs m) :
    OkOrFail (call (sym "pg_dec") #[rv] m)
      (fun r => (∃ v, r.2 = #[v]) ∧ CntInv R M U env ρ O V' W Tx B regs r.1) := by
  obtain ⟨L, Bw, hO, hV, m₀, D, G, K, hv, hinv, hvs, hch, hcl, hb, hBw⟩ := h
  obtain ⟨ks, hks, hperm⟩ := hvs.2.2.2
  cases hks with
  | cons hk0 hks =>
  rename_i k0 ks
  obtain ⟨a, K₀, G₁, hwa, hch₁, hcl₁, hK₀, hGG, htot⟩ : ∃ a K₀ G₁, VarAddr env regs w a ∧
      CHeap K₀ U m G₁ (a :: (L ++ Tx)) ∧ CClosed G₁ (a :: (L ++ Tx)) ∧
      K₀.Perm (ks.filterMap id ++ BorB.K0) ∧ (∀ e ∈ G, e ∈ G₁) ∧
      total G₁ (a :: (L ++ Tx)) = total G (L ++ Tx) + 1 := by
    cases k0 with
    | none =>
      refine ⟨1, K, G, hk0, hch.cons_odd (by omega), fun p hp => ?_, by simpa using hperm, fun _ h => h, ?_⟩
      · rcases List.mem_cons.mp hp with rfl | hp
        · exact .inl (by omega)
        · exact hcl p hp
      · exact total_cons _ _ _
    | some g =>
      obtain ⟨h1, h2, h3⟩ := (hch.permK (K' := g :: (ks.filterMap id ++ BorB.K0))
        (by simpa using hperm)).tokObj hcl
      exact ⟨g.a, _, g :: G, hk0.1, h1, h2, .refl _, fun _ h => List.mem_cons_of_mem _ h, h3⟩
  obtain ⟨q', hq', hrq, hlt⟩ := hwa
  rw [hq] at hq'; cases hq'
  rw [hr] at hrq; cases hrq
  refine (decCall_spec ho hT8 hT hT16 hTp hdec hfree hch₁ hlt).mono ?_
  rintro r ⟨hr2, hdp, G', hsub, hch', hfr⟩
  obtain ⟨D', hv'⟩ := hfr.base.view hv hch₁.sub
  have hcl' := CClosed.after hcl₁ hsub hch' hch₁.sub
  obtain ⟨Bw', hV'r, hBw'⟩ := forall₂_sub hO V' hV'
  have hvs₁ : VS R M O V W env ρ regs K₀ G₁ m₀ :=
    ⟨hvs.1, hvs.2.1.mono hGG, hvs.2.2.1, ks, hks, hK₀⟩
  refine ⟨⟨_, hr2⟩, L, Bw', hO, hV'r, m₀, D', G', K₀, hv', hinv,
    (hvs₁.subOK (fun a ha => List.mem_append_right _ (hTx a ha)) ⟨fun e he => hsub.subset he, hch₁.nodup,
      fun e he => (hch₁.obj e he).even, hcl'⟩).sub fun z hz => .inl (hz.elim id (hV' z)),
    hch', hcl', ?_, fun p hp => .inr (List.mem_append_left _ (List.mem_append_left _ (hBw' p hp)))⟩
  have h1 := total_sublist hsub (L ++ Tx)
  have h2 := total_cons G₁ (L ++ Tx) a
  exact hb.of hfr (hdp ▸ hb.arena.depth) (by omega) (Nat.le_refl _)

/-- **The rule of `dec w`** for a token variable that no path used. -/
theorem sim_decTok_cntJ [NoArr] (ho : NumM.old = false) {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
    (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) {sg16 : IntegerType.Signedness}
    (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩) {pa : LLVM.PointerType}
    (hTp : (T .ptr).val = .llvmPointerType pa) (hdec : RunsAt T call "pg_dec" decM) (hfree : FreeOK call)
    {R : RtCtx} [NoKinds R] {M : MemoryState} {U : List CEnt} {env : Compiler.Env} {ρ : IEnv} {O V V' : List FVarId}
    {W : List (FVarId × Nat)} {Tx : List Nat} {B : Bud} {w : FVarId} {n : Nat} {cc pp : Bool} {o : Option Nat}
    {k : Code .impure} {h : Purity.impure = .impure} {q : String}
    (hq : env.vars[w]? = some (q, .obj)) (hV' : ∀ y ∈ V', y ∈ O) (hTx : ∀ a ∈ BorB.T0, a ∈ Tx)
    {Q : RuntimeValue → MemoryState → Prop}
    (ihk : CTripleJ ctx T call Φ (genCode env k) (CntPre R M U env ρ O V' W Tx B) Q) :
    CTripleJ ctx T call Φ (genCode env (.dec w 1 cc pp o k h))
      (CntPre R M U env ρ O V ((w, n) :: W) Tx B) Q := by
  rw [genCode]
  refine CTripleJ.bind_var fun st hst => ?_
  obtain ⟨q', t⟩ := st
  rw [hq] at hst
  obtain ⟨rfl, rfl⟩ : q = q' ∧ RTy.obj = t := by simpa using hst
  refine CTripleJ.of_forall (ι := Nat × Regs × MemoryState)
    (Pi := fun i bs n' r m => n' = i.1 ∧ r = i.2.1 ∧ m = i.2.2 ∧
      CntPre R M U env ρ O V ((w, n) :: W) Tx B bs n' r m)
    (Q := fun _ => Q) (fun _ => ?_)
    (fun bs n r m h => ⟨(n, r, m), ⟨rfl, rfl, rfl, h⟩, fun _ _ h => h⟩)
  rename_i i
  obtain ⟨n₀, regs₀, m₁⟩ := i
  let I : Nat → MemoryState → Prop := fun j m => NamesBelow env n₀ ∧
    (j = 0 → CntInv R M U env ρ O V ((w, n) :: W) Tx B regs₀ m) ∧
    (0 < j → CntInv R M U env ρ O V' W Tx B regs₀ m)
  have hstep : ∀ j m rv, regs₀ q = some rv → j < 1 → I j m →
      OkOrFail (call (sym "pg_dec") #[rv] m) (fun r => (∃ v, r.2 = #[v]) ∧ I (j + 1) r.1) := by
    rintro j m rv hrv hj ⟨hnb, h0, -⟩
    exact ((h0 (by omega)).decTok ho hT8 hT hT16 hTp hdec hfree hq hrv hV' hTx).mono fun r hr =>
      ⟨hr.1, hnb, fun h => absurd h (by omega), fun _ => hr.2⟩
  refine CTripleJ.bind (Q' := fun bs _ n regs m => n₀ ≤ n ∧ AgreeBelow n₀ regs₀ regs ∧ I 1 m)
    (fun bs => ?_) fun _ => ?_
  · rw [Std.Legacy.Range.forIn_eq_forIn_range']
    have hlen : (List.range' [:1].start [:1].size [:1].step).length = 1 := by
      simp [Std.Legacy.Range.size]
    have hloop := Triple.callLoopI (ctx := ctx) (T := T) (call := call) "pg_dec" q n₀ regs₀
      I 1 (fun j _ hj hI => by
        obtain ⟨hnb, h0, -⟩ := hI
        obtain ⟨_, _, -, -, _, _, _, _, -, -, hvs, -⟩ := h0 (by omega)
        obtain ⟨ks, hks, -⟩ := hvs.2.2.2
        cases hks with
        | cons hk0 hks' =>
        rename_i k0 ks'
        obtain ⟨a, q', hq', hr', -⟩ : ∃ a, VarAddr env regs₀ w a := by
          cases k0 with
          | none => exact ⟨_, hk0⟩
          | some g => exact ⟨_, hk0.1⟩
        rw [hq] at hq'; cases hq'
        exact ⟨hnb w q .obj hq, _, hr'⟩) hstep _ 0 (by rw [hlen]; omega)
    rw [hlen, Nat.zero_add] at hloop
    refine Triple.conseq hloop ?_ (fun _ _ _ _ h => h)
    rintro n' regs m ⟨rfl, rfl, rfl, hnb, hinv⟩
    exact ⟨Nat.le_refl _, AgreeBelow.refl _ _, hnb, fun _ => hinv, fun h => absurd h (by omega)⟩
  · refine CTripleJ.conseq ihk ?_ (fun _ _ h => h)
    rintro bs n' regs m ⟨hle, hag, hnb, -, hinv⟩
    exact ⟨hnb.mono hle, (hinv (by omega)).mono hnb hag⟩

end PureVeir.Proof.RcRet.Tok
