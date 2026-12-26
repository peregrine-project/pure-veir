module

public import PureVeir.Proof.RCBorrowYDefs
import all Veir.Interpreter.Memory
import all Lean.Compiler.LCNF.Basic

/-!
# Rules with borrowed variables: projections and boxes

The owned-only `sim_oproj_cnt`, `sim_boxLet_cnt`, `sim_ctor0_cnt` (`PureVeir/Proof/RCCode.lean`,
`PureVeir/Proof/RCCtorRule.lean`) for the invariant `CntPreY` with borrowed variables `Yv`: the
proofs of the owned-only development with `YOK` of the start registers carried to the continuation (the registers of
`Yv` do not change).
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {ctx : FnCtx} {T : MTy → TypeAttr} {call : CallOracle}

/-- After a constructor binding `y` (not a borrowed variable). -/
theorem YOK.ctorEnv {env : Compiler.Env} {regs regs' : Regs} {Yv : List FVarId} {Tx : List Nat}
    {n : Nat} {y : FVarId} {r : String} {i : CtorInfo} (h : YOK env regs Yv Tx) (hy : y ∉ Yv)
    (hn : NamesBelow env n) (ha : AgreeBelow n regs regs') :
    YOK (PureVeir.Proof.ctorEnv env y r i) regs' Yv Tx := fun z hz => by
  obtain ⟨a, ha', hin⟩ := h z hz
  exact ⟨a, ha'.ctorEnv (fun e => hy (e ▸ hz)) hn ha, hin⟩

/-- **The projection rule with borrowed variables** (the owned-only `sim_oproj_cnt` with `YOK` carried; `x`
    may be a borrowed variable of `Yv`): `let y := oproj i x` on an accessible `x`
    bound to a constructor value: the field is read from the live counted object of `x`, and `y`
    is accessible (borrowed) with the address of the field, a reference held by that object. -/
theorem sim_oproj_cntY {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa)
    {R : RtCtx} [NoKinds R] {M : MemoryState} {U : List CEnt} {env : Compiler.Env} {ρ : IEnv} {O V Yv : List FVarId} {Tx : List Nat}
    {B : Nat} {d : LetDecl .impure} {k : Code .impure} {i : Nat} {x : FVarId} {q : String}
    {ci : CtorInfo} {objs : List IVal} {sc : List (Nat × Nat)} {w : IVal}
    (hval : d.value = .oproj i x) (hty : rtyOf d.type = .ok .obj)
    (hq : env.vars[x]? = some (q, .obj)) (hx : ρ.find? x = some (.ctor ci objs sc))
    (htag : ci.cidx < 245)
    (hw : objs[i]? = some w) (hfc : IVal.FirstClass w) (hacc : x ∈ O ∨ x ∈ V ∨ x ∈ Yv)
    (hyO : d.fvarId ∉ O) (hyV : d.fvarId ∉ V) (hyY : d.fvarId ∉ Yv)
    {Q : RuntimeValue → MemoryState → Prop}
    (ihk : ∀ r, CTriple ctx T call
      (genCode { env with vars := env.vars.insert d.fvarId (r, .obj) } k)
      (CntPreY R M U { env with vars := env.vars.insert d.fvarId (r, .obj) } ((d.fvarId, w) :: ρ) O
        (d.fvarId :: V) Yv Tx B) Q) :
    CTriple ctx T call (genCode env (.let d k)) (CntPreY R M U env ρ O V Yv Tx B) Q := by
  have hacc' : x ∈ O ∨ x ∈ Yv ++ V := by
    rcases hacc with h | h | h
    · exact .inl h
    · exact .inr (List.mem_append_right _ h)
    · exact .inr (List.mem_append_left _ h)
  rw [genCode]
  refine CTriple.bind_read ?_
  dsimp only
  split
  · rename_i f args hfa x' loop heq
    simp only [Prod.mk.injEq] at heq
    rw [hval] at heq; exact absurd heq.1 (by simp)
  · simp only [rty, hty, pure_bind]
    refine CTriple.of_forall (ι := Nat × Regs × MemoryState)
      (Pi := fun i bs n r m => n = i.1 ∧ r = i.2.1 ∧ m = i.2.2 ∧ CntPreY R M U env ρ O V Yv Tx B bs n r m)
      (Q := fun _ => Q) (fun i => ?_)
      (fun bs n r m h => ⟨(n, r, m), ⟨rfl, rfl, rfl, h⟩, fun _ _ h => h⟩)
    obtain ⟨n₀, regs₀, m₁⟩ := i
    -- the facts of the start state: `x` at a live counted object `g`, its field `i` is `g.ws[i]`
    let Qin : String → Nat → Regs → MemoryState → Prop := fun r n regs m => n₀ ≤ n ∧ OldName n r ∧
      AgreeBelow n₀ regs₀ regs ∧ m = m₁ ∧ ∃ (g : CEnt) (hi : i < g.ws.length),
        regs r = some (.addr (.val ⟨UInt64.ofNat g.ws[i]⟩)) ∧ g.ws[i] < 2 ^ 64 ∧
        ∃ m₀ D G L Bw, g ∈ G ∧ ListRel (VarAddr env regs₀) O L ∧ ListRel (VarAddr env regs₀) (Yv ++ V) Bw ∧
          CountViewD (U.map CEnt.a) D m₀ m₁ ∧ HeapInv m₀ ∧ VS R M env ρ regs₀ m₀ ∧
          CHeap U m₁ G (L ++ Tx) ∧ CClosed G (L ++ Tx) ∧ total G (L ++ Tx) + B < 2 ^ 32 ∧
          (∀ p ∈ Bw, p % 2 = 1 ∨ p ∈ (L ++ Tx) ++ G.flatMap CEnt.ws) ∧ RObj R m₀ w g.ws[i] ∧
          NamesBelow env n₀ ∧ YOK env regs₀ Yv Tx
    refine CTriple.bind (Q' := fun bs r n regs m => Qin r n regs m) (fun bs => ?_) fun r => ?_
    · rw [hval]
      simp only [genLet, coerce]
      refine Triple.conseq (Triple.bind (Triple.var env x _) fun st =>
        Triple.bind (loadAt_spec (by unfold ctorObjOff; omega) _) fun r => Triple.pure r Qin) ?_
        (fun _ _ _ _ h => h)
      rintro n regs m ⟨rfl, rfl, rfl, ⟨hnb, L, Bw, hO, hV, m₀, D, G, hv, hinv, hvs, hch, hcl, hb, hBw⟩, hY⟩
      -- the address of `x`
      obtain ⟨p, hpref, hpx⟩ : ∃ p, (p ∈ L ++ Tx ∨ p ∈ Bw) ∧ VarAddr env regs x p := by
        rcases hacc' with hxa | hxa
        · obtain ⟨p, hp, hr⟩ := forall₂_mem hO hxa; exact ⟨p, .inl (List.mem_append_left _ hp), hr⟩
        · obtain ⟨p, hp, hr⟩ := forall₂_mem hV hxa; exact ⟨p, .inr hp, hr⟩
      intro st hst
      rw [hq] at hst; cases hst
      obtain ⟨q', hq', hrq, hplt⟩ := hpx
      rw [hq] at hq'; cases hq'
      obtain ⟨s', t', rv₀, hs', hr₀, hrel₀⟩ := hvs.1 x _ hx trivial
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
      have hpG : p ∈ G.map CEnt.a := by
        have h1 : p % 2 = 1 ∨ p ∈ (L ++ Tx) ++ G.flatMap CEnt.ws := by
          rcases hpref with h | h
          · exact .inr (List.mem_append_left _ h)
          · exact hBw p h
        rcases h1 with h | h
        · omega
        · rcases hcl p h with h' | h'
          · omega
          · exact h'
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hpG
      have hgU := hch.sub g hg
      have hc := (hch.obj g hg).cObj_of_header hv hch.udisj hgU hhdr htag
      have hgl := hc.len_eq hv hch.udisj hgU hhdr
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
      refine OkOrFail.ok ⟨by omega, oldName_new digitFree_v, ?_, rfl, g, hi, ?_, ?_, m₀, D, G, L, Bw,
        hg, hO, hV, hv, hinv, hvs, hch, hcl, hb, hBw, hrw, hnb, hY⟩
      · exact (AgreeBelow.set digitFree_a (Nat.le_refl _) _).trans (AgreeBelow.set digitFree_v (by omega) _)
      · rw [Regs.set_same]
      · have := (hc.fields i hi).1; simpa using this
    · rw [hval]
      refine CTriple.conseq (ihk r) ?_ (fun _ _ h => h)
      rintro bs n regs m ⟨hle, hold, hag, rfl, g, hi, hr, hwlt, m₀, D, G, L, Bw, hg, hO, hV, hv, hinv,
        hvs, hch, hcl, hb, hBw, hrw, hnb, hY⟩
      have hyO' : ∀ z ∈ O, z ≠ d.fvarId := fun z hz h => hyO (h ▸ hz)
      have hyV' : ∀ z ∈ Yv ++ V, z ≠ d.fvarId := fun z hz h => by
        rcases List.mem_append.mp hz with hz | hz
        · exact hyY (h ▸ hz)
        · exact hyV (h ▸ hz)
      have hrel : Rv R m₀ .obj w (.addr (.val ⟨UInt64.ofNat g.ws[i]⟩)) := by
        change RObj R m₀ w (UInt64.ofNat g.ws[i]).toNat
        have e : (UInt64.ofNat g.ws[i]).toNat = g.ws[i] := UInt64.toNat_ofNat_of_lt (show g.ws[i] < 2 ^ 64 from hwlt)
        rw [e]; exact hrw
      have hinvC : CntInv R M U { env with vars := env.vars.insert d.fvarId (r, .obj) } ((d.fvarId, w) :: ρ)
          O (d.fvarId :: (Yv ++ V)) Tx B regs m := by
        refine ⟨L, g.ws[i] :: Bw,
          listRel_imp_mem hO fun z hz p h => h.let (hyO' z hz) hnb hag,
          .cons ⟨r, by simp, hr, hwlt⟩
            (listRel_imp_mem hV fun z hz p h => h.let (hyV' z hz) hnb hag),
          m₀, D, G, hv, hinv, ⟨varState_let hvs.1 hnb (Extends.refl _) hag hr hrel, hvs.2⟩, hch, hcl, hb,
          ?_⟩
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact .inr (List.mem_append_right _ (List.mem_flatMap.mpr ⟨g, hg, List.getElem_mem hi⟩))
        · exact hBw p hp
      exact ⟨⟨namesBelow_let hnb hle hold, hinvC.permV List.perm_middle.symm⟩, hY.let hyY hnb hag⟩

/-- **The rule for a constructor without fields with borrowed variables** (the owned-only `sim_ctor0_cnt`
    with `YOK` carried): `let y := ctor i []`
    is `lean_box cidx` (no allocation, nothing inserted by the pass); `y` owns the box, one token
    more (one unit of the budget). -/
theorem sim_ctor0_cntY {R : RtCtx} [NoKinds R] {M : MemoryState} {U : List CEnt} {env : Compiler.Env}
    {ρ : IEnv} {O V Yv : List FVarId} {Tx : List Nat} {B : Nat} {d : LetDecl .impure}
    {k : Code .impure} {ci : CtorInfo} {args : Array (Arg .impure)}
    (hval : d.value = .ctor ci args) (hty : rtyOf d.type = .ok .obj) (hsz : args.size = ci.size)
    (h0 : (ci.size == 0 && ci.usize == 0 && ci.ssize == 0) = true) (hc : ci.cidx < 2 ^ 63)
    (hyO : d.fvarId ∉ O) (hyV : d.fvarId ∉ V) (hyY : d.fvarId ∉ Yv) (hB : 1 ≤ B)
    {Q : RuntimeValue → MemoryState → Prop}
    (ihk : ∀ r, CTriple ctx T call (genCode (ctorEnv env d.fvarId r ci) k)
      (CntPreYE R M (ctorEnv env d.fvarId r ci) ((d.fvarId, .ctor ci [] []) :: ρ) (d.fvarId :: O) V
        Yv Tx (B - 1)) Q) :
    CTriple ctx T call (genCode env (.let d k)) (CntPreY R M U env ρ O V Yv Tx B) Q := by
  have hyO' : ∀ z ∈ O, z ≠ d.fvarId := fun z hz h => hyO (h ▸ hz)
  have hyV' : ∀ z ∈ Yv ++ V, z ≠ d.fvarId := fun z hz h => by
    rcases List.mem_append.mp hz with hz | hz
    · exact hyY (h ▸ hz)
    · exact hyV (h ▸ hz)
  have hbl := boxWord_lt hc
  have hodd : boxWord ci.cidx % 2 = 1 := by unfold boxWord; omega
  rw [genCode]
  refine CTriple.bind_read ?_
  dsimp only
  split
  · rename_i f args' hfa x' loop heq
    simp only [Prod.mk.injEq] at heq
    rw [hval] at heq; exact absurd heq.1 (by simp)
  · simp only [rty, hty, pure_bind]
    refine CTriple.of_forall (ι := Nat × Regs × MemoryState)
      (Pi := fun i bs n r m => n = i.1 ∧ r = i.2.1 ∧ m = i.2.2 ∧ CntPreY R M U env ρ O V Yv Tx B bs n r m)
      (Q := fun _ => Q) (fun i => ?_)
      (fun bs n r m h => ⟨(n, r, m), ⟨rfl, rfl, rfl, h⟩, fun _ _ h => h⟩)
    obtain ⟨n₀, regs₀, m₁⟩ := i
    let Mid : String → Nat → Regs → MemoryState → Prop := fun r n regs m =>
      n₀ ≤ n ∧ OldName n r ∧ AgreeBelow n₀ regs₀ regs ∧ m = m₁ ∧
      regs r = some (.addr (.val (ptrAt (boxWord ci.cidx)))) ∧ CntPreY R M U env ρ O V Yv Tx B [] n₀ regs₀ m₁
    refine CTriple.bind (Q' := fun bs r n regs m => Mid r n regs m) (fun bs => ?_) fun r => ?_
    · rw [hval]
      simp only [genLet]
      have hc' : (args.size != ci.size) = false := by simp [hsz]
      simp only [hc', Bool.false_eq_true, ite_false, h0, ite_true]
      refine Triple.conseq (boxConst_spec hbl _) ?_ (fun _ _ _ _ h => h)
      rintro n regs m ⟨rfl, rfl, rfl, hpre⟩
      refine ⟨by omega, oldName_new digitFree_v, ?_, rfl, Regs.set_same _ _ _, hpre⟩
      exact (AgreeBelow.set digitFree_c (Nat.le_refl _) _).trans (AgreeBelow.set digitFree_v (by omega) _)
    · rw [hval]
      change CTriple ctx T call (genCode (ctorEnv env d.fvarId r ci) k) _ Q
      refine CTriple.conseq (ihk r) ?_ (fun _ _ h => h)
      rintro bs n regs m ⟨hle, hold, hag, rfl, hr, ⟨hnb, L, Bw, hO, hV, m₀, D, G, hv, hinv, hvs, hch, hcl,
        hbud, hBw⟩, hY⟩
      have hrel : Rv R m₀ .obj (.ctor ci [] []) (.addr (.val (ptrAt (boxWord ci.cidx)))) := by
        show RObj R m₀ (.ctor ci [] []) (ptrAt (boxWord ci.cidx)).address.toNat
        simp only [Bool.and_eq_true, beq_iff_eq] at h0
        obtain ⟨⟨hs0, hu0⟩, hss0⟩ := h0
        rw [ptrAt_address hbl, RObj_ctorN]
        exact .inl ⟨hs0, hu0, hss0, rfl, rfl, hc, rfl⟩
      refine ⟨U, ⟨namesBelow_ctorEnv hnb hle hold, boxWord ci.cidx :: L, Bw,
        .cons ⟨r, by simp [ctorEnv], hr, hbl⟩ (listRel_imp_mem hO fun z hz q h => h.ctorEnv (hyO' z hz) hnb hag),
        listRel_imp_mem hV fun z hz q h => h.ctorEnv (hyV' z hz) hnb hag, m₀, D, G, hv, hinv,
        ⟨varState_let (x := d.fvarId) hvs.1 hnb (Extends.refl _) hag hr hrel, hvs.2⟩,
        hch.cons_odd hodd, ?_, ?_, ?_⟩, hY.ctorEnv hyY hnb hag⟩
      · intro q hq
        rcases List.mem_append.mp hq with hq | hq
        · rcases List.mem_cons.mp hq with rfl | hq
          · exact .inl hodd
          · exact hcl q (List.mem_append_left _ hq)
        · exact hcl q (List.mem_append_right _ hq)
      · have : total G (boxWord ci.cidx :: (L ++ Tx)) = total G (L ++ Tx) + 1 := by
          simp only [total, List.length_cons]; omega
        change total G (boxWord ci.cidx :: (L ++ Tx)) + (B - 1) < 2 ^ 32
        rw [this]; omega
      · intro q hq
        rcases hBw q hq with h1 | h1
        · exact .inl h1
        · rcases List.mem_append.mp h1 with h2 | h2
          · exact .inr (List.mem_append_left _ (List.mem_cons_of_mem _ h2))
          · exact .inr (List.mem_append_right _ h2)

/-- **A `let` whose value is a box with borrowed variables** (the owned-only `sim_boxLet_cnt` with `YOK`
    carried; not a constructor): the generator's
    code for the value is `lean_box kb`, and the λpure value `v` is realised by that box on every
    memory; `y` owns the box, one token and one unit of budget. -/
theorem sim_boxLet_cntY {R : RtCtx} [NoKinds R] {M : MemoryState} {U : List CEnt} {env : Compiler.Env}
    {ρ : IEnv} {O V Yv : List FVarId} {Tx : List Nat} {B : Nat} {d : LetDecl .impure}
    {k : Code .impure} {v : IVal} {kb : Nat} (hkb : kb < 2 ^ 63)
    (hne : ∀ i a h, d.value ≠ .ctor i a h) (hnf : ∀ f a h, d.value ≠ .fap f a h)
    (hgl : genLet env d.value .obj = boxConst kb)
    (hrel : ∀ m, Rv R m .obj v (.addr (.val (ptrAt (boxWord kb)))))
    (hty : rtyOf d.type = .ok .obj) (hyO : d.fvarId ∉ O) (hyV : d.fvarId ∉ V) (hyY : d.fvarId ∉ Yv) (hB : 1 ≤ B)
    {Q : RuntimeValue → MemoryState → Prop}
    (ihk : ∀ r, CTriple ctx T call (genCode { env with vars := env.vars.insert d.fvarId (r, .obj) } k)
      (CntPreYE R M { env with vars := env.vars.insert d.fvarId (r, .obj) } ((d.fvarId, v) :: ρ)
        (d.fvarId :: O) V Yv Tx (B - 1)) Q) :
    CTriple ctx T call (genCode env (.let d k)) (CntPreY R M U env ρ O V Yv Tx B) Q := by
  have hyO' : ∀ z ∈ O, z ≠ d.fvarId := fun z hz h => hyO (h ▸ hz)
  have hyV' : ∀ z ∈ Yv ++ V, z ≠ d.fvarId := fun z hz h => by
    rcases List.mem_append.mp hz with hz | hz
    · exact hyY (h ▸ hz)
    · exact hyV (h ▸ hz)
  have hbl := boxWord_lt hkb
  have hodd : boxWord kb % 2 = 1 := by unfold boxWord; omega
  rw [genCode]
  refine CTriple.bind_read ?_
  dsimp only
  split
  · rename_i f args' hfa x' loop heq
    simp only [Prod.mk.injEq] at heq
    exact absurd heq.1 (hnf _ _ _)
  · simp only [rty, hty, pure_bind]
    refine CTriple.of_forall (ι := Nat × Regs × MemoryState)
      (Pi := fun i bs n r m => n = i.1 ∧ r = i.2.1 ∧ m = i.2.2 ∧ CntPreY R M U env ρ O V Yv Tx B bs n r m)
      (Q := fun _ => Q) (fun i => ?_)
      (fun bs n r m h => ⟨(n, r, m), ⟨rfl, rfl, rfl, h⟩, fun _ _ h => h⟩)
    obtain ⟨n₀, regs₀, m₁⟩ := i
    let Mid : String → Nat → Regs → MemoryState → Prop := fun r n regs m =>
      n₀ ≤ n ∧ OldName n r ∧ AgreeBelow n₀ regs₀ regs ∧ m = m₁ ∧
      regs r = some (.addr (.val (ptrAt (boxWord kb)))) ∧ CntPreY R M U env ρ O V Yv Tx B [] n₀ regs₀ m₁
    refine CTriple.bind (Q' := fun bs r n regs m => Mid r n regs m) (fun bs => ?_) fun r => ?_
    · rw [hgl]
      refine Triple.conseq (boxConst_spec hbl _) ?_ (fun _ _ _ _ h => h)
      rintro n regs m ⟨rfl, rfl, rfl, hpre⟩
      refine ⟨by omega, oldName_new digitFree_v, ?_, rfl, Regs.set_same _ _ _, hpre⟩
      exact (AgreeBelow.set digitFree_c (Nat.le_refl _) _).trans (AgreeBelow.set digitFree_v (by omega) _)
    · refine CTriple.conseq (ihk r) ?_ (fun _ _ h => h)
      rintro bs n regs m ⟨hle, hold, hag, rfl, hr, ⟨hnb, L, Bw, hO, hV, m₀, D, G, hv, hinv, hvs, hch, hcl,
        hbud, hBw⟩, hY⟩
      refine ⟨U, ⟨namesBelow_let hnb hle hold, boxWord kb :: L, Bw,
        .cons ⟨r, by simp, hr, hbl⟩ (listRel_imp_mem hO fun z hz q h => h.let (hyO' z hz) hnb hag),
        listRel_imp_mem hV fun z hz q h => h.let (hyV' z hz) hnb hag, m₀, D, G, hv, hinv,
        ⟨varState_let (x := d.fvarId) hvs.1 hnb (Extends.refl _) hag hr (hrel m₀), hvs.2⟩,
        hch.cons_odd hodd, ?_, ?_, ?_⟩, hY.let hyY hnb hag⟩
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

end PureVeir.Proof
