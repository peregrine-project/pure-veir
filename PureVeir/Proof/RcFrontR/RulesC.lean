module

public import PureVeir.Proof.RcFrontR.Inv
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory
import all Veir.Data.LLVM.Int.Basic
import all Lean.Compiler.LCNF.Basic

/-!
# Partial applications and closure applications with tokens and number objects

The text of `RcReuse/RulesC.lean` over the heap of `RcFrontR/Heap.lean`. The rule `pap` is for an oracle that
allocates in the memory of the world `wo` (`padO wo m`).
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Free.Reu

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF
open PureVeir.Proof.Arena (W padO)
open PureVeir.Proof.RcMain.Free.Bor (viewPadO heapInvPadO extendsPadO papOps_specW)

attribute [local instance] rankAny

/-- The lemmas about `Held` carry an argument that they do not use. -/
local instance liveRulesC : PureVeir.Proof.RcMain.Live.LiveB := ⟨False, 0⟩

variable {ctx : FnCtx} {T : MTy → TypeAttr} {call : CallOracle} {Φ : List MBlock → Prop} [NumM] [LiveB] [BorB] [CntBound]

/-- **The partial-application rule under the counted heap**: `let y := pap f xs; init y` (the
    pass's counted header store) for a declaration `f` with more parameters than `xs`, the
    arguments owned object variables bound to first-class values `vs`: the closure is allocated
    and initialised with count `1`, the references of `xs` move into it, `y` is owned with the new
    reference and bound to `pap f vs`. -/
theorem sim_pap_cntJ {wo : Arena.W} (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a (padO wo m))
    {R : RtCtx} [KindsK R] {Pg : IProg} (hprog : ctx.prog = Pg) {M : MemoryState} {U : List CEnt}
    {env : Compiler.Env} {ρ : IEnv} {O V : List FVarId} {W : List (FVarId × Nat)} {Tx : List Nat} {B : Nat}
    {d : LetDecl .impure} {k : Code .impure} {f : Name} {fd : Decl .impure} {ps : List RTy}
    {rt : RTy} {args : Array (Arg .impure)} {xs : List FVarId} {vs : List IVal}
    (hval : d.value = .pap f args) (hty : rtyOf d.type = .ok .obj) (hsig : SigT Pg f fd ps rt)
    (hclo : R.cloSym f = sym (mangle (nameStr f) ++ "._clo")) (hRf : R.arity f = ps.length)
    (har : R.arity f < 2 ^ 16)
    (hargs : args.toList = xs.map Arg.fvar)
    (hxv : ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) xs vs)
    (hxo : ∀ x ∈ xs, ∃ q, env.vars[x]? = some (q, .obj)) (hlt : xs.length < ps.length)
    (hyO : d.fvarId ∉ O) (hyV : d.fvarId ∉ V) (hyY : d.fvarId ∉ BorB.Y) (hyW : d.fvarId ∉ W.map Prod.fst) (hB : 1 ≤ B)
    {Q : RuntimeValue → MemoryState → Prop}
    (ihk : ∀ r, CTripleJ ctx T call Φ (genCode { env with vars := env.vars.insert d.fvarId (r, .obj) } k)
      (CntPreE R M { env with vars := env.vars.insert d.fvarId (r, .obj) } ((d.fvarId, .pap f vs) :: ρ)
        (d.fvarId :: O) V W Tx (B - 1)) Q) :
    CTripleJ ctx T call Φ (genCode env (.let d (RC.mkInit d.fvarId
        (RC.initWord cloTag 0 (cloObjOff args.size)) k)))
      (CntPre R M U env ρ (xs ++ O) V W Tx B) Q := by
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
      (Pi := fun i bs n r m => n = i.1 ∧ r = i.2.1 ∧ padO wo m = i.2.2 ∧
        CntPre R M U env ρ (xs ++ O) V W Tx B bs n r m)
      (Q := fun _ => Q) (fun i => ?_)
      (fun bs n r m h => ⟨(n, r, padO wo m), ⟨rfl, rfl, rfl, h⟩, fun _ _ h => h⟩)
    obtain ⟨n₀, regs₀, m₁⟩ := i
    -- the facts of the start state
    let Fx : List Pointer → Prop := fun qs => ∃ (Lxs L' Bw : List Nat) (m₀ : MemoryState)
      (D : List Nat) (G K : List CEnt),
      qs = Lxs.map (fun p => (⟨UInt64.ofNat p⟩ : Pointer)) ∧ NamesBelow env n₀ ∧
      ListRel (VarAddr env regs₀) xs Lxs ∧ ListRel (VarAddr env regs₀) O L' ∧
      ListRel (VarAddr env regs₀) V Bw ∧ CountViewD (U.map CEnt.a) D m₀ m₁ ∧ HeapInv m₀ ∧
      VS R M (xs ++ O) V W env ρ regs₀ K G m₀ ∧ CHeap K U m₁ G (Lxs ++ (L' ++ Tx)) ∧
      CClosed G (Lxs ++ (L' ++ Tx)) ∧ total G (Lxs ++ (L' ++ Tx)) + B < CntBound.W ∧
      (∀ p ∈ Bw, p % 2 = 1 ∨ p ∈ (Lxs ++ (L' ++ Tx)) ++ G.flatMap CEnt.ws)
    let Mid : String → Nat → Regs → MemoryState → Prop := fun r n regs m => ∃ qs : List Pointer,
      (n₀ ≤ n ∧ OldName n r ∧ AgreeBelow n₀ regs₀ regs ∧
        ∃ P, regs r = some (.addr (.val P)) ∧
          allocPap m₁ (sym (mangle (nameStr f) ++ "._clo")) ps.length qs = .ok (m, P)) ∧ Fx qs
    refine CTripleJ.bind (Q' := fun bs r n regs m => Mid r n regs m) (fun bs => ?_) fun r => ?_
    · rw [hval]
      refine Triple.conseq (Triple.exists (ι := List Pointer)
        (P := fun qs n regs m => (n = n₀ ∧ regs = regs₀ ∧ padO wo m = m₁ ∧ ArgsRegs env n₀ regs₀ args qs) ∧ Fx qs)
        (Q := fun qs r n regs m => (n₀ ≤ n ∧ OldName n r ∧ AgreeBelow n₀ regs₀ regs ∧
          ∃ P, regs r = some (.addr (.val P)) ∧
            allocPap m₁ (sym (mangle (nameStr f) ++ "._clo")) ps.length qs = .ok (m, P)) ∧ Fx qs)
        fun qs => Triple.frame _ (papOps_specW hcall hprog hsig hO (by omega) hnf)) ?_
        (fun _ _ _ _ h => h)
      rintro n regs m ⟨rfl, rfl, rfl, hnb, L, Bw, hL, hV, m₀, D, G, K, hv, hinv, hvs, hch, hcl, hbud, hBw⟩
      replace hvs := hvs.ext hv (fun e he => ⟨_, hch.obj e he⟩) hnb (extendsPadO (w := wo) hinv)
      obtain ⟨D', hv⟩ := viewPadO (w := wo) hv
      replace hch := cHeapPadO (w := wo) hch
      replace hinv := heapInvPadO (w := wo) hinv
      obtain ⟨Lxs, L', rfl, hLx, hLO⟩ := listRel_append_split hL
      obtain ⟨hlx, hgx⟩ := listRel_get hLx
      refine ⟨Lxs.map (fun p => (⟨UInt64.ofNat p⟩ : Pointer)), ⟨rfl, rfl, rfl, ?_⟩,
        Lxs, L', Bw, _, _, G, K, rfl, hnb, hLx, hLO, hV, hv, hinv, hvs, ?_, ?_, ?_, ?_⟩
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
            ((d.fvarId, .pap f vs) :: ρ) (d.fvarId :: O) V W Tx (B - 1) bs n s.1 s.2))
        (fun bs => Triple.conseq (constI_spec 64 _ _) ?_ (fun _ _ _ _ h => h)) fun h => ?_
      rotate_left
      · refine CTripleJ.bind (Q' := fun bs _ n regs m => CntPreE R M
          { env with vars := env.vars.insert d.fvarId (r, .obj) }
          ((d.fvarId, .pap f vs) :: ρ) (d.fvarId :: O) V W Tx (B - 1) bs n regs m)
          (fun bs => Triple.emit _ (fun _ n regs m => CntPreE R M
            { env with vars := env.vars.insert d.fvarId (r, .obj) }
            ((d.fvarId, .pap f vs) :: ρ) (d.fvarId :: O) V W Tx (B - 1) bs n regs m)) fun _ => ?_
        exact CTripleJ.conseq (ihk r) (fun _ _ _ _ h => h) (fun _ _ h => h)
      rintro n regs m ⟨qs, ⟨hle, hold, hag, P, hrP, hal⟩, Lxs, L', Bw, m₀, D, G, K, rfl, hnb, hLx, hLO,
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
      have hvss : VS R M (xs ++ O) V W env ρ regs₀ K G m₀s :=
        hvs.ext hv (fun e he => ⟨_, hch.obj e he⟩) hnb hexs
      have hglv : GlobalsOK m₀s := hvss.gl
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
        obtain ⟨s', t', rv, hs', hr', hrel'⟩ := hvss.1 _ _ (.inl (List.mem_append_left _ (List.mem_append_left _ (List.getElem_mem hjx)))) hf hfc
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
      let e := cloEnt m₁ (Lxs.map fun p => (⟨UInt64.ofNat p⟩ : Pointer)) P
      have hea : e.a = P.address.toNat := rfl
      have hews : e.ws = Lxs := hws
      have hvsn := (hvss.sub (fun z hz => hz.imp (List.mem_append_right _) id) : VS R M O V W env ρ regs₀ K G m₀s).let
        (x := d.fvarId) (G' := e :: G) hvs' (fun e he => ⟨_, hch.obj e he⟩)
        hnb hext hag' hrP' hrv' hyY hyW (fun e he => List.mem_cons_of_mem _ he)
      refine ⟨e :: U, namesBelow_let hnb (by omega : n₀ ≤ n + 1) (hold.mono (by omega)),
        P.address.toNat :: L', Bw, .cons ⟨r, by simp, by rw [hrP']; simp, UInt64.toNat_lt _⟩
          (listRel_imp_mem hLO fun z hz p h => h.let (hyO' z hz) hnb hag'),
        listRel_imp_mem hV fun z hz p h => h.let (hyV' z hz) hnb hag',
        m₀', _, e :: G, K, hv'', hinv', hvsn, hch', hcl', ?_, ?_⟩
      · change total (e :: G) (P.address.toNat :: (L' ++ Tx)) + (B - 1) < CntBound.W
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

/-- `sim_app_cntJ` with the continuation's triple only for the results of the evaluation; for the
    other values the continuation's structure (`h0`). -/
theorem sim_app_cntJR {R : RtCtx} [KindsK R] [CntR R] {Pg : IProg} {M : MemoryState} {U : List CEnt} {env : Compiler.Env}
    {ρ : IEnv} {O V V' : List FVarId} {W : List (FVarId × Nat)} {Tx : List Nat} {B Bk : Nat} {Bf : IVal → IVal → Nat}
    {Pre : IVal → IVal → Prop} {d : LetDecl .impure} {k : Code .impure} {h x : FVarId} {vh vx : IVal}
    (hN : ctx.applyN = false)
    (hval : d.value = .fvar h #[.fvar x]) (hty : rtyOf d.type = .ok .obj)
    (hqh : ∃ q, env.vars[h]? = some (q, .obj)) (hqx : ∃ q, env.vars[x]? = some (q, .obj))
    (hρh : ρ.find? h = some vh) (hfh : IVal.FirstClass vh) (hρx : ρ.find? x = some vx)
    (hfx : IVal.FirstClass vx)
    (hspec : ApplySpecC R Pg call Bf Pre) (hpre : Pre vh vx)
    (hV' : ∀ y ∈ V', y ∈ O) (hTx : ∀ a ∈ BorB.T0, a ∈ Tx)
    (hRC : ∀ x v, x ∈ O ∨ x ∈ BorB.Y → ρ.find? x = some v → IVal.FirstClass v → SVal v) (hyO : d.fvarId ∉ O) (hyV : d.fvarId ∉ V') (hyY : d.fvarId ∉ BorB.Y) (hyW : d.fvarId ∉ W.map Prod.fst) (hB : Bf vh vx + Bk ≤ B)
    {Qw : IVal → RuntimeValue → MemoryState → Prop}
    (h0 : ∀ r, CTripleJ ctx T call Φ (genCode { env with vars := env.vars.insert d.fvarId (r, .obj) } k)
      (fun _ _ _ _ => False) (fun rv m => ∃ w, (∃ n, applyVal Pg n vh [vx] = .ok w) ∧ Qw w rv m))
    (ihk : ∀ r w, IVal.FirstClass w → (∃ n, applyVal Pg n vh [vx] = .ok w) → CTripleJ ctx T call Φ
      (genCode { env with vars := env.vars.insert d.fvarId (r, .obj) } k)
      (CntPreE R M { env with vars := env.vars.insert d.fvarId (r, .obj) } ((d.fvarId, w) :: ρ)
        (d.fvarId :: O) V' W Tx Bk) (Qw w)) :
    CTripleJ ctx T call Φ (genCode env (.let d k)) (CntPre R M U env ρ (h :: x :: O) V W Tx B)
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
        CntPre R M U env ρ (h :: x :: O) V W Tx B bs n r m)
      (Q := fun _ rv m => ∃ w, (∃ n, applyVal Pg n vh [vx] = .ok w) ∧ Qw w rv m) (fun i => ?_)
      (fun bs n r m h => ⟨(n, r, m), ⟨rfl, rfl, rfl, h⟩, fun _ _ h => h⟩)
    obtain ⟨n₀, regs₀, m₁⟩ := i
    let Mid : String → Nat → Regs → MemoryState → Prop := fun r n regs m =>
      n₀ ≤ n ∧ OldName n r ∧ AgreeBelow n₀ regs₀ regs ∧ NamesBelow env n₀ ∧
      ∃ (w : IVal) (p : Nat) (L' Bw : List Nat) (m₀' : MemoryState) (U' : List CEnt)
        (D' : List Nat) (G' K : List CEnt),
        (∃ kn, applyVal Pg kn vh [vx] = .ok w) ∧ IVal.FirstClass w ∧
        regs r = some (.addr (.val ⟨UInt64.ofNat p⟩)) ∧ p < 2 ^ 64 ∧
        ListRel (VarAddr env regs₀) O L' ∧ ListRel (VarAddr env regs₀) V' Bw ∧ (∀ q ∈ Bw, q ∈ L') ∧
        VS R M O V' W env ρ regs₀ K G' m₀' ∧
        CountViewD (U'.map CEnt.a) D' m₀' m ∧ HeapInv m₀' ∧ RObj R m₀' w p ∧
        CHeap K U' m G' (p :: (L' ++ Tx)) ∧ CClosed G' (p :: (L' ++ Tx)) ∧
        total G' (p :: (L' ++ Tx)) + Bk < CntBound.W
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
      rintro n regs m ⟨rfl, rfl, rfl, hnb, L, Bw, hL, hV, m₀, D, G, K, hv, hinv, hvs, hch, hcl, hbud, hBw⟩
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
          have hrel1 : ∀ (z : FVarId) (q : String) (v : IVal) (pz : Nat), z ∈ h :: x :: O → ρ.find? z = some v →
              IVal.FirstClass v → env.vars[z]? = some (q, .obj) →
              regs q = some (.addr (.val ⟨UInt64.ofNat pz⟩)) → pz < 2 ^ 64 → RObj R m₀ v pz := by
            intro z q v pz hzO hz hfz hq hrz hlt
            obtain ⟨s', t', rv, hs', hr', hrel'⟩ := hvs.1 z v (.inl (List.mem_append_left _ hzO)) hz hfz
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
          refine (hspec.spec K U G ph px (L' ++ Tx) vh vx Bk m m₀ D hv hinv (hvs.gl)
            (hrel1 h _ vh ph (by simp) hρh hfh hqh hr1 hph) (hrel1 x _ vx px (by simp) hρx hfx hqx hr2 hpx) hph hpx hch hcl
            (by simp only [List.cons_append] at hbud; omega) hpre).bind
            fun res ⟨w, hcd, hfc, p, hr2', hplt, U', m₀', D', G', hv', hinv', hext, hrw, hch', hcl', hbud'⟩ => ?_
          obtain ⟨m', rs⟩ := res
          simp only at hr2'
          subst hr2'
          have hvs' : VS R M O V' W env ρ regs K G' m₀' := hvs.keep (T := L' ++ Tx) hv hch.toCHeapX hcl
            (fun b hb => List.mem_append_right _ (hTx b hb))
            (fun b hb => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb)) hext
            (fun x hx => .inl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hx.elim id (hV' x)))))
            (fun x hx a hxa => by
              obtain ⟨p', hp', hxp⟩ := forall₂_mem hLO (hx.elim id (hV' x))
              rw [hxa.unique hxp]; exact List.mem_append_left _ hp')
            (fun x v hx => hRC x v (hx.imp (fun h => h.elim id (hV' x)) id))
          refine OkOrFail.ok ⟨by omega, oldName_new digitFree_v, AgreeBelow.set digitFree_v (Nat.le_refl _) _,
            hnb, w, p, L', Bw', m₀', U', D', G', K, hcd, hfc, Regs.set_same _ _ _, hplt, hLO, hV'r, hBw', hvs',
            hv', hinv', hrw, hch', hcl', hbud'⟩
    · rw [hval]
      dsimp only
      refine CTripleJ.of_forall_struct
        (ι := {w : IVal // IVal.FirstClass w ∧ ∃ kn, applyVal Pg kn vh [vx] = .ok w})
        (Pi := fun X bs n regs m => CntPreE R M { env with vars := env.vars.insert d.fvarId (r, .obj) }
          ((d.fvarId, X.1) :: ρ) (d.fvarId :: O) V' W Tx Bk bs n regs m ∧
          (∃ kn, applyVal Pg kn vh [vx] = .ok X.1))
        (Q := fun X rv m => Qw X.1 rv m ∧ (∃ kn, applyVal Pg kn vh [vx] = .ok X.1))
        (h0 r) (fun X => CTripleJ.frameStatic _ (ihk r X.1 X.2.1 X.2.2)) ?_
      rintro bs n regs m ⟨hle, hold, hag, hnb, w, p, L', Bw, m₀', U', D', G', K, hcd, hfc, hr, hplt,
        hLO, hV'r, hBw, hvs, hv', hinv', hrw, hch', hcl', hbud'⟩
      have hrv : Rv R m₀' .obj w (.addr (.val ⟨UInt64.ofNat p⟩)) := by
        change RObj R m₀' w (UInt64.ofNat p).toNat
        have e : (UInt64.ofNat p).toNat = p := UInt64.toNat_ofNat_of_lt (show p < 2 ^ 64 from hplt)
        rw [e]; exact hrw
      refine ⟨⟨w, hfc, hcd⟩, ⟨⟨U', namesBelow_let hnb hle hold, p :: L', Bw,
        .cons ⟨r, by simp, hr, hplt⟩ (listRel_imp_mem hLO fun z hz q h => h.let (hyO' z hz) hnb hag),
        listRel_imp_mem hV'r fun z hz q h => h.let (hyV' z hz) hnb hag, m₀', D', G', K, hv', hinv',
        hvs.let hv' (fun e he => ⟨_, hch'.obj e he⟩) hnb (Extends.refl _) hag hr hrv hyY hyW (fun _ h => h), hch', hcl', hbud', ?_⟩, hcd⟩,
        fun rv m' h => ⟨w, h.2, h.1⟩⟩
      intro q hq
      exact .inr (List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ (hBw q hq))))

end PureVeir.Proof.RcMain.Free.Reu
