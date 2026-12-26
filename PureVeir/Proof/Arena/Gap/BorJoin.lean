module

public import PureVeir.Proof.Arena.Gap.Ops
public import PureVeir.Proof.RcBorrow.Join
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory
import all Veir.Data.LLVM.Int.Basic
import all Lean.Compiler.LCNF.Basic

/-!
# The counting proof with borrowed variables in a world with a gap: the rules and a declaration

The texts of `sim_ctor_cntJ` (`RcBorrow/RulesA.lean`), `sim_pap_cntJ` (`RcBorrow/RulesC.lean`),
`sim_frag_cntJ` and `compileDecl_cntJ_correct` (`RcBorrow/Join.lean`), for an oracle whose `pg_alloc`
allocates in the memory with a gap. In the first two rules the facts of the start state are moved to the
memory with the gap (`viewPad`, `heapInvPad`, `cHeapPad`); the rest is unchanged.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Live.Bor.Gap

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF PureVeir.Proof.Arena

variable {ctx : FnCtx} {T : MTy → TypeAttr} {call : CallOracle} {Φ : List MBlock → Prop} [LiveB] [PadC]

section
variable [BorB]

theorem sim_ctor_cntJ (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a (pad m))
    {R : RtCtx} [NoKinds R] {M : MemoryState} {U : List CEnt} {env : Compiler.Env} {ρ : IEnv} {O V : List FVarId}
    {Tx : List Nat} {B : Nat} {d : LetDecl .impure} {k : Code .impure} {ci : CtorInfo}
    {args : Array (Arg .impure)}
    {xs : List FVarId} {vs : List IVal}
    (hval : d.value = .ctor ci args) (hty : rtyOf d.type = .ok .obj)
    (hargs : args.toList = xs.map Arg.fvar)
    (hxv : ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) xs vs)
    (hxo : ∀ x ∈ xs, ∃ q, env.vars[x]? = some (q, .obj))
    (hsz : xs.length = ci.size) (htag : ci.cidx < 245) (hsz256 : ci.size < 256) (hpos : 0 < ci.size)
    (hus : ci.usize = 0) (hss : ci.ssize = 0)
    (hyO : d.fvarId ∉ O) (hyV : d.fvarId ∉ V) (hyY : d.fvarId ∉ BorB.Y) (hB : 1 ≤ B)
    {Q : RuntimeValue → MemoryState → Prop}
    (ihk : ∀ r, CTripleJ ctx T call Φ (genCode (ctorEnv env d.fvarId r ci) k)
      (CntPreE R M (ctorEnv env d.fvarId r ci) ((d.fvarId, .ctor ci vs []) :: ρ) (d.fvarId :: O) V Tx
        (B - 1)) Q) :
    CTripleJ ctx T call Φ (genCode env (.let d (RC.mkInit d.fvarId
        (RC.initWord ci.cidx ci.size (ctorBytes ci.size ci.usize ci.ssize)) k)))
      (CntPre R M U env ρ (xs ++ O) V Tx B) Q := by
  have hcb : ctorBytes ci.size ci.usize ci.ssize = 8 + 8 * ci.size + 8 * ci.usize + ci.ssize := rfl
  have hb : ctorBytes ci.size ci.usize ci.ssize < 2 ^ 64 := by omega
  have hne : (ci.size == 0 && ci.usize == 0 && ci.ssize == 0) = false := by
    have : (ci.size == 0) = false := by simp; omega
    simp [this]
  have hasz : args.size = ci.size := by
    rw [← Array.length_toList, hargs, List.length_map, hsz]
  have hak : ∀ j (hj : j < args.size), ∃ hj' : j < xs.length, args[j] = .fvar xs[j] := by
    intro j hj
    have hj' : j < xs.length := by omega
    refine ⟨hj', ?_⟩
    rw [← Array.getElem_toList]
    simp [hargs]
  have hO : ∀ j (hj : j < args.size), ObjArg env args[j] := by
    intro j hj
    obtain ⟨hj', he⟩ := hak j hj
    rw [he]
    obtain ⟨q, hq⟩ := hxo _ (List.getElem_mem hj')
    intro s t hst; rw [hq] at hst; cases hst; rfl
  obtain ⟨hxvl, hxvg⟩ := listRel_get hxv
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
      (Pi := fun i bs n r m => n = i.1 ∧ r = i.2.1 ∧ pad m = i.2.2 ∧
        CntPre R M U env ρ (xs ++ O) V Tx B bs n r m)
      (Q := fun _ => Q) (fun i => ?_)
      (fun bs n r m h => ⟨(n, r, pad m), ⟨rfl, rfl, rfl, h⟩, fun _ _ h => h⟩)
    obtain ⟨n₀, regs₀, m₁⟩ := i
    -- the facts of the start state
    let Fx : List Pointer → Prop := fun qs => ∃ (Lxs L' Bw : List Nat) (m₀ : MemoryState)
      (D : List Nat) (G : List CEnt),
      qs = Lxs.map (fun p => (⟨UInt64.ofNat p⟩ : Pointer)) ∧ NamesBelow env n₀ ∧
      ListRel (VarAddr env regs₀) xs Lxs ∧ ListRel (VarAddr env regs₀) O L' ∧
      ListRel (VarAddr env regs₀) V Bw ∧ CountViewD (U.map CEnt.a) D m₀ m₁ ∧ HeapInv m₀ ∧
      VS R M env ρ regs₀ m₀ ∧ CHeap U m₁ G (Lxs ++ (L' ++ Tx)) ∧
      CClosed G (Lxs ++ (L' ++ Tx)) ∧ total G (Lxs ++ (L' ++ Tx)) + B < 2 ^ 32 ∧
      (∀ p ∈ Bw, p % 2 = 1 ∨ p ∈ (Lxs ++ (L' ++ Tx)) ++ G.flatMap CEnt.ws)
    let Mid : String → Nat → Regs → MemoryState → Prop := fun r n regs m => ∃ qs : List Pointer,
      (n₀ ≤ n ∧ OldName n r ∧ AgreeBelow n₀ regs₀ regs ∧
        ∃ P, regs r = some (.addr (.val P)) ∧ PureVeir.Proof.allocCtor m₁ ci qs = .ok (m, P)) ∧ Fx qs
    refine CTripleJ.bind (Q' := fun bs r n regs m => Mid r n regs m) (fun bs => ?_) fun r => ?_
    · rw [hval]
      refine Triple.conseq (Triple.exists (ι := List Pointer)
        (P := fun qs n regs m => (n = n₀ ∧ regs = regs₀ ∧ pad m = m₁ ∧ ArgsRegs env n₀ regs₀ args qs) ∧ Fx qs)
        (Q := fun qs r n regs m => (n₀ ≤ n ∧ OldName n r ∧ AgreeBelow n₀ regs₀ regs ∧
          ∃ P, regs r = some (.addr (.val P)) ∧ PureVeir.Proof.allocCtor m₁ ci qs = .ok (m, P)) ∧ Fx qs)
        fun qs => Triple.frame _ (Arena.Gap.ctorOps_spec hcall hO hasz hb hne)) ?_ (fun _ _ _ _ h => h)
      rintro n regs m ⟨rfl, rfl, rfl, hnb, L, Bw, hL, hV, m₀, D, G, hv, hinv, hvs, hch, hcl, hbud, hBw⟩
      replace hvs := hvs.mono hnb (extendsPad (c := PadC.c) (Q := PadC.q) hinv) (AgreeBelow.refl _ _)
      replace hv := viewPad (c := PadC.c) (Q := PadC.q) hv
      replace hch := cHeapPad (c := PadC.c) (Q := PadC.q) hch
      replace hinv := heapInvPad (c := PadC.c) (Q := PadC.q) hinv
      obtain ⟨Lxs, L', rfl, hLx, hLO⟩ := listRel_append_split hL
      obtain ⟨hlx, hgx⟩ := listRel_get hLx
      refine ⟨Lxs.map (fun p => (⟨UInt64.ofNat p⟩ : Pointer)), ⟨rfl, rfl, rfl, ?_⟩,
        Lxs, L', Bw, _, _, G, rfl, hnb, hLx, hLO, hV, hv, hinv, hvs, ?_, ?_, ?_, ?_⟩
      · refine ⟨by simp [hasz, ← hlx, hsz], fun j hj hj' => ?_⟩
        obtain ⟨hjx, hja⟩ := hak j hj
        have hjl : j < Lxs.length := by omega
        obtain ⟨q, hq, hrq, hlt⟩ := hgx j hjx hjl
        exact ⟨xs[j], q, hja, hq, hnb _ _ _ hq, by simp [hrq]⟩
      · rwa [List.append_assoc] at hch
      · rwa [List.append_assoc] at hcl
      · rwa [List.append_assoc] at hbud
      · intro p hp; have := hBw p hp; rwa [List.append_assoc Lxs L' Tx] at this
    · rw [hval]
      change CTripleJ ctx T call Φ (genCode (ctorEnv env d.fvarId r ci) (.inc d.fvarId
        (RC.initWord ci.cidx ci.size (ctorBytes ci.size ci.usize ci.ssize)) false true k rfl)) _ Q
      rw [genCode]
      refine CTripleJ.bind_var fun st hst => ?_
      have hst' : st = (r, .obj) := by simp [ctorEnv] at hst; exact hst.symm
      subst hst'
      simp only [Bool.not_false, Bool.and_self, ite_true]
      rw [if_pos (show (RTy.obj == RTy.obj) = true from rfl)]
      refine CTripleJ.bind (Q' := fun bs h n regs m => OkOrFail
          (execOp T call (.store h (.i 64) r) (regs, m))
          (fun s => CntPreE R M (ctorEnv env d.fvarId r ci) ((d.fvarId, .ctor ci vs []) :: ρ)
            (d.fvarId :: O) V Tx (B - 1) bs n s.1 s.2))
        (fun bs => Triple.conseq (constI_spec 64 _ _) ?_ (fun _ _ _ _ h => h)) fun h => ?_
      rotate_left
      · refine CTripleJ.bind (Q' := fun bs _ n regs m => CntPreE R M (ctorEnv env d.fvarId r ci)
          ((d.fvarId, .ctor ci vs []) :: ρ) (d.fvarId :: O) V Tx (B - 1) bs n regs m)
          (fun bs => Triple.emit _ (fun _ n regs m => CntPreE R M (ctorEnv env d.fvarId r ci)
            ((d.fvarId, .ctor ci vs []) :: ρ) (d.fvarId :: O) V Tx (B - 1) bs n regs m)) fun _ => ?_
        exact CTripleJ.conseq (ihk r) (fun _ _ _ _ h => h) (fun _ _ h => h)
      rintro n regs m ⟨qs, ⟨hle, hold, hag, P, hrP, hal⟩, Lxs, L', Bw, m₀, D, G, rfl, hnb, hLx, hLO,
        hV, hv, hinv, hvs, hch, hcl, hbud, hBw⟩
      have hne_rc : r ≠ nm "c" n := hold.ne digitFree_c (Nat.le_refl _)
      simp only [execOp, Regs.set_same, Regs.set_other _ _ hne_rc, hrP]
      obtain ⟨hlx, hgx⟩ := listRel_get hLx
      have hLlt : ∀ p ∈ Lxs, p < 2 ^ 64 := by
        intro p hp
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
        obtain ⟨q, -, -, hlt⟩ := hgx j (by omega) hj
        exact hlt
      have hlen : (Lxs.map fun p => (⟨UInt64.ofNat p⟩ : Pointer)).length = ci.size := by
        rw [List.length_map, ← hlx, hsz]
      have hws : (ctorEnt m₁ ci (Lxs.map fun p => (⟨UInt64.ofNat p⟩ : Pointer)) P).ws = Lxs :=
        map_ptr_toNat Lxs hLlt
      obtain ⟨hobj, hlt, -, -, h64k, -, -, -, -, -⟩ := allocCtor_facts hal hlen (by omega) hsz256 hb hus hss
      have hlive : LiveHolds m P.address.toNat 8 :=
        ⟨_, by rw [hobj]; exact Array.mem_push_self, rfl, Nat.le_refl _, by simp; omega, by simp; omega⟩
      obtain ⟨m'', hst⟩ := llvmStore_i64_ok hlive (by omega)
        (BitVec.ofNat 64 (RC.initWord ci.cidx ci.size (ctorBytes ci.size ci.usize ci.ssize)))
      have hP : P = ptrAt P.address.toNat := by show P = ⟨UInt64.ofNat P.address.toNat⟩; simp
      simp only [cInt, bitVec_ofInt_natCast]
      rw [hP, hst]
      simp only [Interp.bind_ok, Interp.pure_eq]
      refine OkOrFail.ok ?_
      dsimp only
      -- the counted heap with the new object
      obtain ⟨hN, hcobj, -, -⟩ := ctorInit_facts hal hlen htag hsz256 hus hss hst
      obtain ⟨hch', hcl', htot⟩ := CHeapX.alloc hch hcl hN hws hcobj
      -- the view, with the heap limit of the memory
      let m₀s : MemoryState := { m₀ with heapLimit := m₁.heapLimit }
      have hvs' : CountViewD (U.map CEnt.a) D m₀s m₁ := ⟨hv.size, hv.objects, hv.globals, hv.bytes⟩
      have hexs : Extends m₀ m₀s := ⟨fun _ _ h _ => h, fun _ _ => rfl, fun _ _ h => h, rfl⟩
      have hinvs : HeapInv m₀s := hinv
      have hvss : VS R M env ρ regs₀ m₀s := hvs.mono hnb hexs (AgreeBelow.refl _ _)
      obtain ⟨m₀', hal₀, hv', -⟩ := allocCtor_view hvs' rfl hal hlen hb
      obtain ⟨-, -, -, -, -, hhdr₀, -, -, -, -⟩ := allocCtor_facts hal₀ hlen (by omega) hsz256 hb hus hss
      have hv'' := hv'.init (c := P.address.toNat) (by omega : ci.cidx < 256) hsz256 (by omega) hhdr₀ hst
      -- the new value on the view
      have hrel : ∀ j (h1 : j < vs.length) (h2 : j < (Lxs.map fun p => (⟨UInt64.ofNat p⟩ : Pointer)).length),
          RObj R m₀s vs[j] (Lxs.map fun p => (⟨UInt64.ofNat p⟩ : Pointer))[j].address.toNat := by
        intro j h1 h2
        have hjx : j < xs.length := by omega
        have hjl : j < Lxs.length := by simpa using h2
        obtain ⟨hf, hfc⟩ := hxvg j hjx h1
        obtain ⟨q, hq, hrq, -⟩ := hgx j hjx hjl
        obtain ⟨s', t', rv, hs', hr', hrel'⟩ := hvss.1 _ _ hf hfc
        rw [hq] at hs'
        simp only [Option.some.injEq, Prod.mk.injEq] at hs'
        obtain ⟨rfl, rfl⟩ := hs'
        rw [hrq] at hr'
        simp only [Option.some.injEq] at hr'
        subst hr'
        simp only [List.getElem_map]
        exact hrel'
      obtain ⟨hext, hinv', hrv⟩ := alloc_ctor_spec (R := R) hinvs (by omega : ci.cidx < 256) hsz256 hb
        (by omega : vs.length = ci.size) hlen hrel hal₀ (ctorHasFields_of_pos hpos)
      have hag' : AgreeBelow n₀ regs₀ (regs.set (nm "c" n)
          (.int 64 (.val (BitVec.ofNat 64 (RC.initWord ci.cidx ci.size (ctorBytes ci.size ci.usize ci.ssize)))))) :=
        hag.trans (AgreeBelow.set digitFree_c hle _)
      have hrP' : (regs.set (nm "c" n)
          (.int 64 (.val (BitVec.ofNat 64 (RC.initWord ci.cidx ci.size (ctorBytes ci.size ci.usize ci.ssize)))))) r =
          some (.addr (.val P)) := by rw [Regs.set_other _ _ hne_rc]; exact hrP
      have hvsn : VS R M (ctorEnv env d.fvarId r ci) ((d.fvarId, .ctor ci vs []) :: ρ) _ m₀' :=
        ⟨(varState_let (x := d.fvarId) hvss.1 hnb hext hag' hrP' hrv).congr rfl, hvss.2.1.trans hext, hvss.2.2⟩
      refine ⟨ctorEnt m₁ ci (Lxs.map fun p => (⟨UInt64.ofNat p⟩ : Pointer)) P :: U, namesBelow_ctorEnv hnb (by omega : n₀ ≤ n + 1) (hold.mono (by omega)),
        P.address.toNat :: L', Bw, .cons ⟨r, by simp [ctorEnv], by rw [hrP']; simp, UInt64.toNat_lt _⟩
          (listRel_imp_mem hLO fun z hz p h => h.ctorEnv (hyO' z hz) hnb hag'),
        listRel_imp_mem hV fun z hz p h => h.ctorEnv (hyV' z hz) hnb hag',
        m₀', _, ctorEnt m₁ ci (Lxs.map fun p => (⟨UInt64.ofNat p⟩ : Pointer)) P :: G, hv'', hinv', hvsn,
        hch', hcl', ?_, ?_⟩
      · have htot' := htot
        change total _ (P.address.toNat :: (L' ++ Tx)) = _ at htot'
        change total _ (P.address.toNat :: (L' ++ Tx)) + (B - 1) < 2 ^ 32
        rw [htot']; omega
      · intro p hp
        rcases hBw p hp with h1 | h1
        · exact .inl h1
        · right
          have hgoal : p ∈ Lxs ∨ p ∈ L' ++ Tx ∨ p ∈ G.flatMap CEnt.ws := by
            rcases List.mem_append.mp h1 with h2 | h2
            · rcases List.mem_append.mp h2 with h3 | h3
              · exact .inl h3
              · exact .inr (.inl h3)
            · exact .inr (.inr h2)
          rcases hgoal with h2 | h2 | h2
          · exact List.mem_append_right _ (by rw [List.flatMap_cons, hws]; exact List.mem_append_left _ h2)
          · exact List.mem_append_left _ (List.mem_cons_of_mem _ h2)
          · exact List.mem_append_right _ (by rw [List.flatMap_cons]; exact List.mem_append_right _ h2)

/-- **The partial-application rule under the counted heap**: `let y := pap f xs; init y` (the
    pass's counted header store) for a declaration `f` with more parameters than `xs`, the
    arguments owned object variables bound to first-class values `vs`: the closure is allocated
    and initialised with count `1`, the references of `xs` move into it, `y` is owned with the new
    reference and bound to `pap f vs`. -/
theorem sim_pap_cntJ (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a (pad m))
    {R : RtCtx} [NoKinds R] {Pg : IProg} (hprog : ctx.prog = Pg) {M : MemoryState} {U : List CEnt}
    {env : Compiler.Env} {ρ : IEnv} {O V : List FVarId} {Tx : List Nat} {B : Nat}
    {d : LetDecl .impure} {k : Code .impure} {f : Name} {fd : Decl .impure} {ps : List RTy}
    {rt : RTy} {args : Array (Arg .impure)} {xs : List FVarId} {vs : List IVal}
    (hval : d.value = .pap f args) (hty : rtyOf d.type = .ok .obj) (hsig : SigT Pg f fd ps rt)
    (hclo : R.cloSym f = sym (mangle (nameStr f) ++ "._clo")) (hRf : R.arity f = ps.length)
    (har : R.arity f < 2 ^ 16)
    (hargs : args.toList = xs.map Arg.fvar)
    (hxv : ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) xs vs)
    (hxo : ∀ x ∈ xs, ∃ q, env.vars[x]? = some (q, .obj)) (hlt : xs.length < ps.length)
    (hyO : d.fvarId ∉ O) (hyV : d.fvarId ∉ V) (hyY : d.fvarId ∉ BorB.Y) (hB : 1 ≤ B)
    {Q : RuntimeValue → MemoryState → Prop}
    (ihk : ∀ r, CTripleJ ctx T call Φ (genCode { env with vars := env.vars.insert d.fvarId (r, .obj) } k)
      (CntPreE R M { env with vars := env.vars.insert d.fvarId (r, .obj) } ((d.fvarId, .pap f vs) :: ρ)
        (d.fvarId :: O) V Tx (B - 1)) Q) :
    CTripleJ ctx T call Φ (genCode env (.let d (RC.mkInit d.fvarId
        (RC.initWord cloTag 0 (cloObjOff args.size)) k)))
      (CntPre R M U env ρ (xs ++ O) V Tx B) Q := by
  have hasz : args.size = xs.length := by
    rw [← Array.length_toList, hargs, List.length_map]
  have hnf : args.size < 65536 := by omega
  have hak : ∀ j (hj : j < args.size), ∃ hj' : j < xs.length, args[j] = .fvar xs[j] := by
    intro j hj
    have hj' : j < xs.length := by omega
    refine ⟨hj', ?_⟩
    rw [← Array.getElem_toList]
    simp [hargs]
  have hO : ∀ j (hj : j < args.size), ObjArg env args[j] := by
    intro j hj
    obtain ⟨hj', he⟩ := hak j hj
    rw [he]
    obtain ⟨q, hq⟩ := hxo _ (List.getElem_mem hj')
    intro s t hst; rw [hq] at hst; cases hst; rfl
  obtain ⟨hxvl, hxvg⟩ := listRel_get hxv
  have hyO' : ∀ z ∈ O, z ≠ d.fvarId := fun z hz h => hyO (h ▸ hz)
  have hyV' : ∀ z ∈ V, z ≠ d.fvarId := fun z hz h => hyV (h ▸ hz)
  rw [genCode]
  refine CTripleJ.bind_read ?_
  dsimp only
  split
  · rename_i f' args' hfa x' loop heq
    simp only [Prod.mk.injEq] at heq
    rw [hval] at heq; exact absurd heq.1 (by simp)
  · simp only [rty, hty, pure_bind]
    refine CTripleJ.of_forall (ι := Nat × Regs × MemoryState)
      (Pi := fun i bs n r m => n = i.1 ∧ r = i.2.1 ∧ pad m = i.2.2 ∧
        CntPre R M U env ρ (xs ++ O) V Tx B bs n r m)
      (Q := fun _ => Q) (fun i => ?_)
      (fun bs n r m h => ⟨(n, r, pad m), ⟨rfl, rfl, rfl, h⟩, fun _ _ h => h⟩)
    obtain ⟨n₀, regs₀, m₁⟩ := i
    -- the facts of the start state
    let Fx : List Pointer → Prop := fun qs => ∃ (Lxs L' Bw : List Nat) (m₀ : MemoryState)
      (D : List Nat) (G : List CEnt),
      qs = Lxs.map (fun p => (⟨UInt64.ofNat p⟩ : Pointer)) ∧ NamesBelow env n₀ ∧
      ListRel (VarAddr env regs₀) xs Lxs ∧ ListRel (VarAddr env regs₀) O L' ∧
      ListRel (VarAddr env regs₀) V Bw ∧ CountViewD (U.map CEnt.a) D m₀ m₁ ∧ HeapInv m₀ ∧
      VS R M env ρ regs₀ m₀ ∧ CHeap U m₁ G (Lxs ++ (L' ++ Tx)) ∧
      CClosed G (Lxs ++ (L' ++ Tx)) ∧ total G (Lxs ++ (L' ++ Tx)) + B < 2 ^ 32 ∧
      (∀ p ∈ Bw, p % 2 = 1 ∨ p ∈ (Lxs ++ (L' ++ Tx)) ++ G.flatMap CEnt.ws)
    let Mid : String → Nat → Regs → MemoryState → Prop := fun r n regs m => ∃ qs : List Pointer,
      (n₀ ≤ n ∧ OldName n r ∧ AgreeBelow n₀ regs₀ regs ∧
        ∃ P, regs r = some (.addr (.val P)) ∧
          allocPap m₁ (sym (mangle (nameStr f) ++ "._clo")) ps.length qs = .ok (m, P)) ∧ Fx qs
    refine CTripleJ.bind (Q' := fun bs r n regs m => Mid r n regs m) (fun bs => ?_) fun r => ?_
    · rw [hval]
      refine Triple.conseq (Triple.exists (ι := List Pointer)
        (P := fun qs n regs m => (n = n₀ ∧ regs = regs₀ ∧ pad m = m₁ ∧ ArgsRegs env n₀ regs₀ args qs) ∧ Fx qs)
        (Q := fun qs r n regs m => (n₀ ≤ n ∧ OldName n r ∧ AgreeBelow n₀ regs₀ regs ∧
          ∃ P, regs r = some (.addr (.val P)) ∧
            allocPap m₁ (sym (mangle (nameStr f) ++ "._clo")) ps.length qs = .ok (m, P)) ∧ Fx qs)
        fun qs => Triple.frame _ (Arena.Gap.papOps_spec hcall hprog hsig hO (by omega) hnf)) ?_
        (fun _ _ _ _ h => h)
      rintro n regs m ⟨rfl, rfl, rfl, hnb, L, Bw, hL, hV, m₀, D, G, hv, hinv, hvs, hch, hcl, hbud, hBw⟩
      replace hvs := hvs.mono hnb (extendsPad (c := PadC.c) (Q := PadC.q) hinv) (AgreeBelow.refl _ _)
      replace hv := viewPad (c := PadC.c) (Q := PadC.q) hv
      replace hch := cHeapPad (c := PadC.c) (Q := PadC.q) hch
      replace hinv := heapInvPad (c := PadC.c) (Q := PadC.q) hinv
      obtain ⟨Lxs, L', rfl, hLx, hLO⟩ := listRel_append_split hL
      obtain ⟨hlx, hgx⟩ := listRel_get hLx
      refine ⟨Lxs.map (fun p => (⟨UInt64.ofNat p⟩ : Pointer)), ⟨rfl, rfl, rfl, ?_⟩,
        Lxs, L', Bw, _, _, G, rfl, hnb, hLx, hLO, hV, hv, hinv, hvs, ?_, ?_, ?_, ?_⟩
      · refine ⟨by simp [hasz, ← hlx], fun j hj hj' => ?_⟩
        obtain ⟨hjx, hja⟩ := hak j hj
        have hjl : j < Lxs.length := by omega
        obtain ⟨q, hq, hrq, hlt⟩ := hgx j hjx hjl
        exact ⟨xs[j], q, hja, hq, hnb _ _ _ hq, by simp [hrq]⟩
      · rwa [List.append_assoc] at hch
      · rwa [List.append_assoc] at hcl
      · rwa [List.append_assoc] at hbud
      · intro p hp; have := hBw p hp; rwa [List.append_assoc Lxs L' Tx] at this
    · rw [hval]
      change CTripleJ ctx T call Φ (genCode { env with vars := env.vars.insert d.fvarId (r, .obj) }
        (.inc d.fvarId (RC.initWord cloTag 0 (cloObjOff args.size)) false true k rfl)) _ Q
      rw [genCode]
      refine CTripleJ.bind_var fun st hst => ?_
      have hst' : st = (r, .obj) := by simp at hst; exact hst.symm
      subst hst'
      simp only [Bool.not_false, Bool.and_self, ite_true]
      rw [if_pos (show (RTy.obj == RTy.obj) = true from rfl)]
      refine CTripleJ.bind (Q' := fun bs h n regs m => OkOrFail
          (execOp T call (.store h (.i 64) r) (regs, m))
          (fun s => CntPreE R M { env with vars := env.vars.insert d.fvarId (r, .obj) }
            ((d.fvarId, .pap f vs) :: ρ) (d.fvarId :: O) V Tx (B - 1) bs n s.1 s.2))
        (fun bs => Triple.conseq (constI_spec 64 _ _) ?_ (fun _ _ _ _ h => h)) fun h => ?_
      rotate_left
      · refine CTripleJ.bind (Q' := fun bs _ n regs m => CntPreE R M
          { env with vars := env.vars.insert d.fvarId (r, .obj) }
          ((d.fvarId, .pap f vs) :: ρ) (d.fvarId :: O) V Tx (B - 1) bs n regs m)
          (fun bs => Triple.emit _ (fun _ n regs m => CntPreE R M
            { env with vars := env.vars.insert d.fvarId (r, .obj) }
            ((d.fvarId, .pap f vs) :: ρ) (d.fvarId :: O) V Tx (B - 1) bs n regs m)) fun _ => ?_
        exact CTripleJ.conseq (ihk r) (fun _ _ _ _ h => h) (fun _ _ h => h)
      rintro n regs m ⟨qs, ⟨hle, hold, hag, P, hrP, hal⟩, Lxs, L', Bw, m₀, D, G, rfl, hnb, hLx, hLO,
        hV, hv, hinv, hvs, hch, hcl, hbud, hBw⟩
      have hne_rc : r ≠ nm "c" n := hold.ne digitFree_c (Nat.le_refl _)
      simp only [execOp, Regs.set_same, Regs.set_other _ _ hne_rc, hrP]
      obtain ⟨hlx, hgx⟩ := listRel_get hLx
      have hLlt : ∀ p ∈ Lxs, p < 2 ^ 64 := by
        intro p hp
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
        obtain ⟨q, -, -, hlt⟩ := hgx j (by omega) hj
        exact hlt
      have hlen : (Lxs.map fun p => (⟨UInt64.ofNat p⟩ : Pointer)).length = args.size := by
        rw [List.length_map, ← hlx, hasz]
      have hlenq : (Lxs.map fun p => (⟨UInt64.ofNat p⟩ : Pointer)).length < 65536 := by omega
      have hws : (Lxs.map fun p => (⟨UInt64.ofNat p⟩ : Pointer)).map (·.address.toNat) = Lxs :=
        map_ptr_toNat Lxs hLlt
      obtain ⟨hobj, hlt64, -, -, h64k, -, -, -, -, -⟩ := allocPap_facts hal hlenq
      have hlive : LiveHolds m P.address.toNat 8 :=
        ⟨_, by rw [hobj]; exact Array.mem_push_self, rfl, Nat.le_refl _,
          by simp; unfold cloObjOff; omega, by simp; unfold cloObjOff at hlt64 ⊢; omega⟩
      obtain ⟨m'', hst⟩ := llvmStore_i64_ok hlive (by omega)
        (BitVec.ofNat 64 (RC.initWord cloTag 0 (cloObjOff args.size)))
      have hP : P = ptrAt P.address.toNat := by show P = ⟨UInt64.ofNat P.address.toNat⟩; simp
      simp only [cInt, bitVec_ofInt_natCast]
      rw [hP, hst]
      simp only [Interp.bind_ok, Interp.pure_eq]
      refine OkOrFail.ok ?_
      dsimp only
      have hst' : m.llvmStore (ptrAt P.address.toNat) (.int 64 (.val (BitVec.ofNat 64
          (RC.initWord cloTag 0 (cloObjOff (Lxs.map fun p => (⟨UInt64.ofNat p⟩ : Pointer)).length))))) =
          .ok m'' := by rw [hlen]; exact hst
      -- the counted heap with the new closure
      rw [← hws] at hch hcl
      obtain ⟨hch', hcl', htot⟩ := CHeapX.allocClo hch hcl hal hlenq hst'
      rw [hws] at hch hcl htot
      -- the view, with the heap limit of the memory
      let m₀s : MemoryState := { m₀ with heapLimit := m₁.heapLimit }
      have hvs' : CountViewD (U.map CEnt.a) D m₀s m₁ := ⟨hv.size, hv.objects, hv.globals, hv.bytes⟩
      have hexs : Extends m₀ m₀s := ⟨fun _ _ h _ => h, fun _ _ => rfl, fun _ _ h => h, rfl⟩
      have hinvs : HeapInv m₀s := hinv
      have hvss : VS R M env ρ regs₀ m₀s := hvs.mono hnb hexs (AgreeBelow.refl _ _)
      have hglv : GlobalsOK m₀s := hvss.2.2.ext hvss.2.1
      have hres : ∀ fp, m₀s.pointerToGlobal (R.cloSym f) = some fp →
          m₀s.globalAt? fp = some (R.cloSym f) := fun fp hp => globalAt_of_globalsOK hglv hp
      -- the captured values on the view
      have hrel : ∀ j (h1 : j < vs.length) (h2 : j < (Lxs.map fun p => (⟨UInt64.ofNat p⟩ : Pointer)).length),
          RObj R m₀s vs[j] (Lxs.map fun p => (⟨UInt64.ofNat p⟩ : Pointer))[j].address.toNat := by
        intro j h1 h2
        have hjx : j < xs.length := by omega
        have hjl : j < Lxs.length := by simpa using h2
        obtain ⟨hf, hfc⟩ := hxvg j hjx h1
        obtain ⟨q, hq, hrq, -⟩ := hgx j hjx hjl
        obtain ⟨s', t', rv, hs', hr', hrel'⟩ := hvss.1 _ _ hf hfc
        rw [hq] at hs'
        simp only [Option.some.injEq, Prod.mk.injEq] at hs'
        obtain ⟨rfl, rfl⟩ := hs'
        rw [hrq] at hr'
        simp only [Option.some.injEq] at hr'
        subst hr'
        simp only [List.getElem_map]
        exact hrel'
      have hal' : allocPap m₁ (R.cloSym f) (R.arity f) (Lxs.map fun p => (⟨UInt64.ofNat p⟩ : Pointer)) =
          .ok (m, P) := by rw [hclo, hRf]; exact hal
      obtain ⟨m₀', hv'', hinv', hext, hrv, -, -, -⟩ := papInit_view hvs' rfl hinvs hres har
        (by omega : vs.length = (Lxs.map fun p => (⟨UInt64.ofNat p⟩ : Pointer)).length) hlenq hrel
        (by omega : vs.length < R.arity f) hal' hst'
      have hag' : AgreeBelow n₀ regs₀ (regs.set (nm "c" n)
          (.int 64 (.val (BitVec.ofNat 64 (RC.initWord cloTag 0 (cloObjOff args.size)))))) :=
        hag.trans (AgreeBelow.set digitFree_c hle _)
      have hrP' : (regs.set (nm "c" n)
          (.int 64 (.val (BitVec.ofNat 64 (RC.initWord cloTag 0 (cloObjOff args.size)))))) r =
          some (.addr (.val P)) := by rw [Regs.set_other _ _ hne_rc]; exact hrP
      have hrv' : Rv R m₀' .obj (.pap f vs) (.addr (.val P)) := hrv
      have hvsn : VS R M { env with vars := env.vars.insert d.fvarId (r, .obj) }
          ((d.fvarId, .pap f vs) :: ρ) _ m₀' :=
        ⟨varState_let (x := d.fvarId) hvss.1 hnb hext hag' hrP' hrv', hvss.2.1.trans hext, hvss.2.2⟩
      let e := cloEnt m₁ (Lxs.map fun p => (⟨UInt64.ofNat p⟩ : Pointer)) P
      have hea : e.a = P.address.toNat := rfl
      have hews : e.ws = Lxs := hws
      refine ⟨e :: U, namesBelow_let hnb (by omega : n₀ ≤ n + 1) (hold.mono (by omega)),
        P.address.toNat :: L', Bw, .cons ⟨r, by simp, by rw [hrP']; simp, UInt64.toNat_lt _⟩
          (listRel_imp_mem hLO fun z hz p h => h.let (hyO' z hz) hnb hag'),
        listRel_imp_mem hV fun z hz p h => h.let (hyV' z hz) hnb hag',
        m₀', _, e :: G, hv'', hinv', hvsn, hch', hcl', ?_, ?_⟩
      · change total (e :: G) (P.address.toNat :: (L' ++ Tx)) + (B - 1) < 2 ^ 32
        rw [htot]; omega
      · intro p hp
        rcases hBw p hp with h1 | h1
        · exact .inl h1
        · right
          have hgoal : p ∈ Lxs ∨ p ∈ L' ++ Tx ∨ p ∈ G.flatMap CEnt.ws := by
            rcases List.mem_append.mp h1 with h2 | h2
            · rcases List.mem_append.mp h2 with h3 | h3
              · exact .inl h3
              · exact .inr (.inl h3)
            · exact .inr (.inr h2)
          rcases hgoal with h2 | h2 | h2
          · exact List.mem_append_right _ (by rw [List.flatMap_cons, hews]; exact List.mem_append_left _ h2)
          · exact List.mem_append_left _ (List.mem_cons_of_mem _ h2)
          · exact List.mem_append_right _ (by rw [List.flatMap_cons]; exact List.mem_append_right _ h2)

end


/-- **The counted simulation for the fragment with join points**: as `sim_frag_cntL`, for block
    lists in which the join points `Js` behave as their bodies. -/
theorem sim_frag_cntJ [BorB] {sg8 sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
    (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩) {pa : LLVM.PointerType}
    (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hinc : ∀ args m, call (sym "pg_inc") args m = runFuncCFG T call (fi + 4) incFnLit args m)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a (pad m))
    (hret : ctx.selfRet = .obj) {R : RtCtx} [NoKinds R] (hnat : R.nat = NatRep.none) {Pg : IProg}
    (hprog : ctx.prog = Pg)
    (hloop : ctx.loop = none) (hN : ctx.applyN = false) {Tx : List Nat} {M : MemoryState}
    (hE : EntryOK M BorB.G0 BorB.T0) (hTx : ∀ a ∈ BorB.T0, a ∈ Tx) :
    ∀ {Js : List JpC} {env : Compiler.Env} {ρ : IEnv} {O V : List FVarId} {B : Nat} {c : Code .impure},
      RCFragJ R Pg call BorB.Y Js env ρ O V B c → ∀ Bk,
      CTripleJ ctx T call (JpsOK R Pg M Tx T call Js) (genCode env c) (CntPreE R M env ρ O V Tx (B + Bk))
        (fun rv m => ∃ w, (∃ kf, evalCode Pg kf ρ c = .ok w) ∧ CntPostE R M Tx Bk w rv m) := by
  intro Js env ρ O V B c hc
  induction hc with
  | ret Js env ρ V B x q w hq hx hfc =>
    intro Bk
    exact CTripleJ.liftU fun U => CTripleJ.conseq (CTripleJ.of_CTriple (sim_ret_cnt (U := U) (V := V) (B := B + Bk) hret hq hx hfc))
      (fun _ _ _ _ h => h) (fun rv m h => ⟨w, ⟨1, by simp [evalCode, hx, Res.ofOption]⟩, U,
        h.budget (by omega)⟩)
  | inc Js env ρ O V B x N cc pp k h q hq hacc hN hm _ ih =>
    intro Bk
    have e : B + Bk - N = B - N + Bk := by omega
    refine CTripleJ.liftU fun U => sim_inc_cntJ hT fi hinc hq hacc (by omega : N ≤ B + Bk) hm ?_
    rw [e]
    refine CTripleJ.conseq (ih Bk) (fun _ _ _ _ h => ⟨U, h⟩) ?_
    rintro rv m ⟨w, ⟨kf, hkf⟩, hpost⟩
    exact ⟨w, ⟨kf + 1, by simp only [evalCode]; exact hkf⟩, hpost⟩
  | dec Js env ρ O' V V' B x N cc pp o k h q hq hV' _ ih =>
    intro Bk
    have e : B + Bk + N = B + N + Bk := by omega
    refine CTripleJ.liftU fun U => sim_dec_cntJ hT8 hT hT16 hTp fi hdec hfree (V := V) hq hV' ?_
    rw [e]
    refine CTripleJ.conseq (ih Bk) (fun _ _ _ _ h => ⟨U, h⟩) ?_
    rintro rv m ⟨w, ⟨kf, hkf⟩, hpost⟩
    exact ⟨w, ⟨kf + 1, by simp only [evalCode]; exact hkf⟩, hpost⟩
  | oproj Js env ρ O V B d k i x q ci objs sc w' hval hty hq hx htag hw hfc hacc hyO hyV hyY _ ih =>
    intro Bk
    refine CTripleJ.liftU fun U => sim_oproj_cntJ hTp hval hty hq hx htag hw hfc hacc hyO hyV hE hyY fun r =>
      CTripleJ.conseq (ih r Bk) (fun _ _ _ _ h => ⟨U, h⟩) ?_
    rintro rv m ⟨w, ⟨kf, hkf⟩, hpost⟩
    refine ⟨w, ⟨kf + 2, ?_⟩, hpost⟩
    have hl : evalLet Pg (kf + 1) ρ d.value = .ok w' := by
      rw [hval]; simp [evalLet, hx, hw, Res.ofOption]
    have hk' := evalCode_mono Pg hkf (by simp) (Nat.le_succ kf)
    simp only [evalCode, hl]
    exact hk'
  | casesT Js env ρ O V B cs q ci os sc code₀ hq hx hw halt hacc _ ih0 =>
    intro Bk
    refine CTripleJ.liftU fun U => sim_cases_cntJ hT8 hq hx hw halt hacc fun j hj => ?_
    by_cases hj0 : cs.alts[j].getCode = code₀
    · rw [hj0]
      refine CTripleJ.conseq (CTripleJ.frameStatic (code₀ = code₀) (ih0 Bk))
        (fun _ _ _ _ h => ⟨⟨U, h.1⟩, h.2⟩) ?_
      rintro rv m ⟨⟨w, ⟨kf, hkf⟩, hpost⟩, -⟩
      exact ⟨w, ⟨kf + 1, by simp [evalCode, hx, tagOf, halt, hkf]⟩, hpost⟩
    · exact CTripleJ.conseq (CTripleJ.of_CTriple (genCode_struct _ env _))
        (fun _ _ _ _ h => hj0 h.2) (fun _ _ h => h)
  | perm Js env ρ O O' V B c hp _ ih =>
    intro Bk
    exact CTripleJ.conseq (ih Bk) (fun _ _ _ _ ⟨U, hnb, hinv⟩ => ⟨U, hnb, hinv.perm hp⟩) (fun _ _ h => h)
  | ctor Js env ρ xs O V B d k ci args vs hval hty hargs hxv hxo hsz htag hsz256 hpos hus hss hyO hyV hyY
      hB _ ih =>
    intro Bk
    have e : B + Bk - 1 = B - 1 + Bk := by omega
    refine CTripleJ.liftU fun U => sim_ctor_cntJ hcall hval hty hargs hxv hxo hsz htag hsz256 hpos hus
      hss hyO hyV hyY (by omega : 1 ≤ B + Bk) fun r => ?_
    rw [e]
    refine CTripleJ.conseq (ih r Bk) (fun _ _ _ _ h => h) ?_
    rintro rv m ⟨w, ⟨kf, hkf⟩, hpost⟩
    refine ⟨w, ⟨kf + 2, ?_⟩, hpost⟩
    have hvl : vs.length = ci.size := by rw [← (listRel_get hxv).1, hsz]
    have hl : evalLet Pg (kf + 1) ρ d.value = .ok (.ctor ci vs []) := by
      rw [hval]
      simp only [evalLet, argVals, hargs, argVals_fvars hxv, Res.bind_ok, hvl, beq_self_eq_true, ite_true]
    simp only [evalCode, hl, RC.mkInit]
    exact hkf
  | pap Js env ρ xs O V B d k f fd ps rt args vs hval hty hsig hclo hRf har hargs hxv hxo hlt hyO hyV hyY
      hB _ ih =>
    intro Bk
    have e : B + Bk - 1 = B - 1 + Bk := by omega
    refine CTripleJ.liftU fun U => sim_pap_cntJ hcall hprog hval hty hsig hclo hRf har hargs hxv hxo hlt
      hyO hyV hyY (by omega : 1 ≤ B + Bk) fun r => ?_
    rw [e]
    refine CTripleJ.conseq (ih r Bk) (fun _ _ _ _ h => h) ?_
    rintro rv m ⟨w, ⟨kf, hkf⟩, hpost⟩
    refine ⟨w, ⟨kf + 2, ?_⟩, hpost⟩
    have hvl : vs.length = xs.length := (listRel_get hxv).1.symm
    have hps : ps.length = fd.params.size := by
      have := mapM_rtyOf_length fd.params.toList ps hsig.2.2.1
      simpa using this
    have har' : Pg.arity? f = some ps.length := by
      simp [IProg.arity?, hsig.1, hps]
    have hl : evalLet Pg (kf + 1) ρ d.value = .ok (.pap f vs) := by
      rw [hval]
      simp only [evalLet, argVals, hargs, argVals_fvars hxv, Res.bind_ok, har']
      rw [if_pos (by omega)]
    simp only [evalCode, hl, RC.mkInit]
    exact hkf
  | access Js env ρ O V B c y q v hy hq hv hfc _ ih =>
    intro Bk
    exact CTripleJ.conseq (ih Bk) (fun _ _ _ _ ⟨U, hnb, hinv⟩ =>
      ⟨U, hnb, hinv.access hE hTx hy hq hv hfc⟩) (fun _ _ h => h)
  | callB Js env ρ xs O V V' B Bf Pre Bk d k f args vs fd ps fl hval hty hargs hxv hxo hsig hps hlen hfl
      hbor hspec hpre hV' hyO hyV hyY hB _ ih =>
    intro Bk'
    refine CTripleJ.liftU fun U => CTripleJ.conseq (sim_callB_cntJR (U := U) (V := V) (Bk := Bk + Bk')
      (Qw := fun w rv m => ∃ w', (∃ kf, evalCode Pg kf ((d.fvarId, w) :: ρ) k = .ok w') ∧
        CntPostE R M Tx Bk' w' rv m) hprog hloop hval hty hargs hxv hxo hsig hps hlen hspec hpre hfl hbor
      hE hTx hV' hyO hyV hyY
      (by omega) (fun r => CTripleJ.of_CTriple (genCode_struct _ _ k))
      fun r w hfc hcd => ih r w hfc hcd Bk') (fun _ _ _ _ h => h) ?_
    rintro rv m ⟨w, ⟨kn, hkn⟩, w', ⟨kf, hkf⟩, hpost⟩
    refine ⟨w', ⟨kn + kf + 2, ?_⟩, hpost⟩
    have hl : evalLet Pg (kn + kf + 1) ρ d.value = .ok w := by
      rw [hval]
      simp only [evalLet, argVals, hargs, argVals_fvars hxv, Res.bind_ok]
      exact callDecl_mono Pg hkn (by simp) (by omega)
    have hk' := evalCode_mono Pg hkf (by simp) (show kf ≤ kn + kf + 1 by omega)
    simp only [evalCode, hl, Res.bind_ok]
    exact hk'
  | appR Js env ρ O V V' B Bf Pre Bk d k h x vh vx hval hty hqh hqx hρh hfh hρx hfx hspec hpre hV' hyO hyV hyY
      hB _ ih =>
    intro Bk'
    refine CTripleJ.liftU fun U => CTripleJ.conseq (sim_app_cntJR (U := U) (V := V) (Bk := Bk + Bk')
      (Qw := fun w rv m => ∃ w', (∃ kf, evalCode Pg kf ((d.fvarId, w) :: ρ) k = .ok w') ∧
        CntPostE R M Tx Bk' w' rv m) hN hval hty hqh hqx hρh hfh hρx hfx hspec hpre hV' hyO hyV hyY
      (by omega) (fun r => CTripleJ.of_CTriple (genCode_struct _ _ k))
      fun r w hfc hcd => ih r w hfc hcd Bk') (fun _ _ _ _ h => h) ?_
    rintro rv m ⟨w, ⟨kn, hkn⟩, w', ⟨kf, hkf⟩, hpost⟩
    refine ⟨w', ⟨kn + kf + 2, ?_⟩, hpost⟩
    have hl : evalLet Pg (kn + kf + 1) ρ d.value = .ok w := by
      rw [hval]
      simp only [evalLet, argVals, List.mapM_cons, List.mapM_nil, argVal, hρx, hρh, Res.bind_ok]
      exact applyVal_mono Pg hkn (by simp) (by omega)
    have hk' := evalCode_mono Pg hkf (by simp) (show kf ≤ kn + kf + 1 by omega)
    simp only [evalCode, hl, Res.bind_ok]
    exact hk'
  | lit Js env ρ O V B d k n hval hn hty hyO hyV hyY hB _ ih =>
    intro Bk
    have e : B + Bk - 1 = B - 1 + Bk := by omega
    refine CTripleJ.liftU fun U => sim_boxLet_cntJ (v := .num n) hn
      (fun i a h h' => by rw [hval] at h'; cases h') (fun f a h h' => by rw [hval] at h'; cases h')
      (by rw [hval]; exact genLet_lit_box hn) (fun m => rv_box hn) hty hyO hyV hyY (by omega) fun r => ?_
    rw [e]
    refine CTripleJ.conseq (ih r Bk) (fun _ _ _ _ h => h) ?_
    rintro rv m ⟨w, ⟨kf, hkf⟩, hpost⟩
    refine ⟨w, ⟨kf + 2, ?_⟩, hpost⟩
    have hl : evalLet Pg (kf + 1) ρ d.value = .ok (.num n) := by rw [hval]; simp [evalLet, litVal]
    have hk' := evalCode_mono Pg hkf (by simp) (Nat.le_succ kf)
    simp only [evalCode, hl, Res.bind_ok]
    exact hk'
  | erased Js env ρ O V B d k hval hty hyO hyV hyY hB _ ih =>
    intro Bk
    have e : B + Bk - 1 = B - 1 + Bk := by omega
    refine CTripleJ.liftU fun U => sim_boxLet_cntJ (v := .erased) (kb := 0) (by decide)
      (fun i a h h' => by rw [hval] at h'; cases h') (fun f a h h' => by rw [hval] at h'; cases h')
      (by rw [hval]; exact genLet_erased_box) rv_erased_box hty hyO hyV hyY (by omega) fun r => ?_
    rw [e]
    refine CTripleJ.conseq (ih r Bk) (fun _ _ _ _ h => h) ?_
    rintro rv m ⟨w, ⟨kf, hkf⟩, hpost⟩
    refine ⟨w, ⟨kf + 2, ?_⟩, hpost⟩
    have hl : evalLet Pg (kf + 1) ρ d.value = .ok .erased := by rw [hval]; simp [evalLet]
    have hk' := evalCode_mono Pg hkf (by simp) (Nat.le_succ kf)
    simp only [evalCode, hl, Res.bind_ok]
    exact hk'
  | ctor0 Js env ρ O V B d k ci args hval hty hsz h0 hc hyO hyV hyY hB _ ih =>
    intro Bk
    have e : B + Bk - 1 = B - 1 + Bk := by omega
    refine CTripleJ.liftU fun U => sim_ctor0_cntJ hval hty hsz h0 hc hyO hyV hyY (by omega : 1 ≤ B + Bk)
      fun r => ?_
    rw [e]
    refine CTripleJ.conseq (ih r Bk) (fun _ _ _ _ h => h) ?_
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
  | slit Js env ρ O V B d k l n w hval hl hty hyO hyV hyY _ ih =>
    intro Bk
    refine CTripleJ.liftU fun U => sim_slit_cntJ hval hl hty hyO hyV hyY fun r => ?_
    refine CTripleJ.conseq (ih r Bk) (fun _ _ _ _ h => ⟨U, h⟩) ?_
    rintro rv m ⟨w', ⟨kf, hkf⟩, hpost⟩
    refine ⟨w', ⟨kf + 2, ?_⟩, hpost⟩
    have hl' : evalLet Pg (kf + 1) ρ d.value = .ok (.num n) := by
      rw [hval]; simp [evalLet, (litUInt_spec hl).2]
    have hk' := evalCode_mono Pg hkf (by simp) (Nat.le_succ kf)
    simp only [evalCode, hl', Res.bind_ok]
    exact hk'
  | scasesT Js env ρ O V B cs q w kv code₀ hq hx hw halt _ ih0 =>
    intro Bk
    refine CTripleJ.liftU fun U => sim_scases_cntJ hq hx hw halt fun j hj => ?_
    by_cases hj0 : cs.alts[j].getCode = code₀
    · rw [hj0]
      refine CTripleJ.conseq (CTripleJ.frameStatic (code₀ = code₀) (ih0 Bk))
        (fun _ _ _ _ h => ⟨⟨U, h.1⟩, h.2⟩) ?_
      rintro rv m ⟨⟨w', ⟨kf, hkf⟩, hpost⟩, -⟩
      exact ⟨w', ⟨kf + 1, by simp [evalCode, hx, tagOf, halt, hkf]⟩, hpost⟩
    · exact CTripleJ.conseq (CTripleJ.of_CTriple (genCode_struct _ env _))
        (fun _ _ _ _ h => hj0 h.2) (fun _ _ h => h)
  | jmp Js env ρ V B s j args xs vs ps hs hjp hps hlen hargs hxo hxv hρj hxl hpre hB henv hown hρ' =>
    intro Bk
    exact CTripleJ.liftU fun U => sim_jmp_cntJ hs hjp hps hlen hargs hxo hxv hρj hxl hpre hB henv hown hρ'
  | jp Js env ρ O V B d k ps own Bj Pre hps hpo hnd hown hjY _ _ ihk ihb =>
    intro Bk
    exact sim_jp_cntJ hps hpo hnd hown hjY (fun l => ihk l Bk)
      (fun names vs Bk' hn hpre => ihb names vs hn hpre Bk')
  | casesN Js env ρ O V B cs q kv code₀ hq hx hw halt hacc _ ih0 =>
    intro Bk
    refine CTripleJ.liftU fun U => sim_casesG_cntJ hT8 hq hx trivial (tagAt_num hnat) hw halt hacc
      fun j hj => ?_
    by_cases hj0 : cs.alts[j].getCode = code₀
    · rw [hj0]
      refine CTripleJ.conseq (CTripleJ.frameStatic (code₀ = code₀) (ih0 Bk))
        (fun _ _ _ _ h => ⟨⟨U, h.1⟩, h.2⟩) ?_
      rintro rv m ⟨⟨w, ⟨kf, hkf⟩, hpost⟩, -⟩
      exact ⟨w, ⟨kf + 1, by simp [evalCode, hx, tagOf, halt, hkf]⟩, hpost⟩
    · exact CTripleJ.conseq (CTripleJ.of_CTriple (genCode_struct _ env _))
        (fun _ _ _ _ h => hj0 h.2) (fun _ _ h => h)
  | primO Js env ρ O V B d k f args xs vs ps w hval hty hargs hxt hxv hsig hspec hcd hyO hyV hyY hB _ ih =>
    intro Bk
    have e : B + Bk - 1 = B - 1 + Bk := by omega
    refine CTripleJ.liftU fun U => sim_primO_cntJ hprog hloop hval hty hargs hxt hxv hsig hspec hcd hyO
      hyV hyY (by omega) fun r => ?_
    rw [e]
    refine CTripleJ.conseq (ih r Bk) (fun _ _ _ _ h => h) ?_
    rintro rv m ⟨w', ⟨kf, hkf⟩, hpost⟩
    obtain ⟨kn, hkn⟩ := hcd
    refine ⟨w', ⟨kn + kf + 2, ?_⟩, hpost⟩
    have hl : evalLet Pg (kn + kf + 1) ρ d.value = .ok w := by
      rw [hval]
      simp only [evalLet, argVals, hargs, argVals_fvars hxv, Res.bind_ok]
      exact callDecl_mono Pg hkn (by simp) (by omega)
    have hk' := evalCode_mono Pg hkf (by simp) (show kf ≤ kn + kf + 1 by omega)
    simp only [evalCode, hl, Res.bind_ok]
    exact hk'
  | primS Js env ρ O V B d k f args xs vs ps wd w hval hty hargs hxt hxv hsig hspec hcd hyO hyV hyY _ ih =>
    intro Bk
    refine CTripleJ.liftU fun U => sim_primS_cntJ hprog hloop hval hty hargs hxt hxv hsig hspec hcd hyO
      hyV hyY fun r => ?_
    refine CTripleJ.conseq (ih r Bk) (fun _ _ _ _ h => h) ?_
    rintro rv m ⟨w', ⟨kf, hkf⟩, hpost⟩
    obtain ⟨kn, hkn⟩ := hcd
    refine ⟨w', ⟨kn + kf + 2, ?_⟩, hpost⟩
    have hl : evalLet Pg (kn + kf + 1) ρ d.value = .ok w := by
      rw [hval]
      simp only [evalLet, argVals, hargs, argVals_fvars hxv, Res.bind_ok]
      exact callDecl_mono Pg hkn (by simp) (by omega)
    have hk' := evalCode_mono Pg hkf (by simp) (show kf ≤ kn + kf + 1 by omega)
    simp only [evalCode, hl, Res.bind_ok]
    exact hk'


/-- **A declaration with join points under the counted heap**: as `compileDecl_cntL_correct`,
    for a body in the fragment with join points (`RCFragJ`, no join points around the body). -/
theorem compileDecl_cntJ_correct {Y : List FVarId} {N : Bool} {R : RtCtx} [NoKinds R] (hnat : R.nat = NatRep.none) {Pg : IProg}
    {sg8 sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
    (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩) {pa : LLVM.PointerType}
    (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hinc : ∀ args m, call (sym "pg_inc") args m = runFuncCFG T call (fi + 4) incFnLit args m)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a (pad m))
    {ms ms' : ModState} {d : Decl .impure} {fn : MFunc} {body : Code .impure}
    (hbody : d.value = .code body) {tys : List RTy}
    (htys : d.params.toList.mapM (fun p => rtyOf p.type) = .ok tys) (hobj : ∀ t ∈ tys, t = .obj)
    (hr : rtyOf d.type = .ok .obj) (hself : hasSelfTail d.name body = false)
    (hnd : (declParams d).Nodup) (hc : Compiler.compileDecl Pg ms d N = .ok (fn, ms')) (hN : N = false)
    {U : List CEnt} {Tx : List Nat} {B : Nat} {vs : List IVal} {fl : List Bool}
    (hF : ∀ k, RCFragJ R Pg call Y [] { vars := foldVars (d.params.toList.zip
        (((List.range' k d.params.size).map (nm "x")).zip tys)) ∅ }
      (bindParams [] (declParams d) vs) (selT fl (declParams d)) [] B body)
    (hY : ∀ y ∈ Y, y ∈ declParams d → y ∈ selF fl (declParams d))
    {as : List Nat} (hlen : vs.length = d.params.size) (hlenA : as.length = d.params.size)
    (has : ∀ a ∈ as, a < 2 ^ 64)
    {m m₀ : MemoryState} {D : List Nat} {G : List CEnt}
    (hv : CountViewD (U.map CEnt.a) D m₀ m) (hinv : HeapInv m₀)
    (hgl : GlobalsOK m₀)
    (hrel : ∀ j (h1 : j < vs.length) (h2 : j < as.length), RObj R m₀ vs[j] as[j])
    (hbor : ∀ a ∈ selF fl as, Held G Tx a)
    (hch : CHeap U m G (selT fl as ++ Tx)) (hcl : CClosed G (selT fl as ++ Tx))
    {Bk : Nat} (hb : total G (selT fl as ++ Tx) + (B + Bk) < 2 ^ 32) (f : Nat) :
    OkOrFail (runFuncCFG T call f fn
        (as.map fun a => RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩)).toArray m)
      fun r => ∃ w, (∃ kf, evalCode Pg kf (bindParams [] (declParams d) vs) body = .ok w) ∧
        ∃ rv, r.2 = #[rv] ∧ CntPostE R m₀ Tx Bk w rv r.1 := by
  letI : BorB := ⟨Y, G, Tx⟩
  exact compileDecl_cnt_of (B := B + Bk) hbody htys hobj hr hself hnd hc
    (fun k M hE => CTriple.conseq (sim_frag_cntJ (ctx := declFnCtx Pg d tys N) (M := M) hT8 hT hT16 hT64
      hTp fi hinc hdec hfree hcall rfl hnat rfl rfl hN hE (fun _ h => h) (hF k) Bk)
      (fun bs _ _ _ h => ⟨jpsOK_nil bs, h⟩) (fun _ _ h => h))
    hlen hlenA has hv hinv hgl hrel hbor rfl rfl hY hch hcl hb f

end PureVeir.Proof.RcMain.Live.Bor.Gap
