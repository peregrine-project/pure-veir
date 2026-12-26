module

public import PureVeir.Proof.RcFree.Mem
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory
import all Veir.Data.LLVM.Int.Basic
import all Lean.Compiler.LCNF.Basic

/-!
# Partial applications and closure applications without leaks

The text of the rules of `RCPap`, `RCApp` and `RCAppN`, over the heap of `RcFree/Heap.lean`.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Free

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {ctx : FnCtx} {T : MTy → TypeAttr} {call : CallOracle} {Φ : List MBlock → Prop} [NumM] [LiveB]

/-- **The partial-application rule under the counted heap**: `let y := pap f xs; init y` (the
    pass's counted header store) for a declaration `f` with more parameters than `xs`, the
    arguments owned object variables bound to first-class values `vs`: the closure is allocated
    and initialised with count `1`, the references of `xs` move into it, `y` is owned with the new
    reference and bound to `pap f vs`. -/
theorem sim_pap_cntJ (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m)
    {R : RtCtx} {Pg : IProg} (hprog : ctx.prog = Pg) {M : MemoryState} {U : List CEnt}
    {env : Compiler.Env} {ρ : IEnv} {O V : List FVarId} {Tx : List Nat} {B : Nat}
    {d : LetDecl .impure} {k : Code .impure} {f : Name} {fd : Decl .impure} {ps : List RTy}
    {rt : RTy} {args : Array (Arg .impure)} {xs : List FVarId} {vs : List IVal}
    (hval : d.value = .pap f args) (hty : rtyOf d.type = .ok .obj) (hsig : SigT Pg f fd ps rt)
    (hclo : R.cloSym f = sym (mangle (nameStr f) ++ "._clo")) (hRf : R.arity f = ps.length)
    (har : R.arity f < 2 ^ 16)
    (hargs : args.toList = xs.map Arg.fvar)
    (hxv : ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) xs vs)
    (hxo : ∀ x ∈ xs, ∃ q, env.vars[x]? = some (q, .obj)) (hlt : xs.length < ps.length)
    (hyO : d.fvarId ∉ O) (hyV : d.fvarId ∉ V) (hB : 1 ≤ B)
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
      (Pi := fun i bs n r m => n = i.1 ∧ r = i.2.1 ∧ m = i.2.2 ∧
        CntPre R M U env ρ (xs ++ O) V Tx B bs n r m)
      (Q := fun _ => Q) (fun i => ?_)
      (fun bs n r m h => ⟨(n, r, m), ⟨rfl, rfl, rfl, h⟩, fun _ _ h => h⟩)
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
        (P := fun qs n regs m => (n = n₀ ∧ regs = regs₀ ∧ m = m₁ ∧ ArgsRegs env n₀ regs₀ args qs) ∧ Fx qs)
        (Q := fun qs r n regs m => (n₀ ≤ n ∧ OldName n r ∧ AgreeBelow n₀ regs₀ regs ∧
          ∃ P, regs r = some (.addr (.val P)) ∧
            allocPap m₁ (sym (mangle (nameStr f) ++ "._clo")) ps.length qs = .ok (m, P)) ∧ Fx qs)
        fun qs => Triple.frame _ (papOps_spec hcall hprog hsig hO (by omega) hnf)) ?_
        (fun _ _ _ _ h => h)
      rintro n regs m ⟨rfl, rfl, rfl, hnb, L, Bw, hL, hV, m₀, D, G, hv, hinv, hvs, hch, hcl, hbud, hBw⟩
      obtain ⟨Lxs, L', rfl, hLx, hLO⟩ := listRel_append_split hL
      obtain ⟨hlx, hgx⟩ := listRel_get hLx
      refine ⟨Lxs.map (fun p => (⟨UInt64.ofNat p⟩ : Pointer)), ⟨rfl, rfl, rfl, ?_⟩,
        Lxs, L', Bw, m₀, D, G, rfl, hnb, hLx, hLO, hV, hv, hinv, hvs, ?_, ?_, ?_, ?_⟩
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

end PureVeir.Proof.RcMain.Free
