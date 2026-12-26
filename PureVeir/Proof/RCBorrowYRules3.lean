module

public import PureVeir.Proof.RCBorrowYDefs
import all Veir.Interpreter.Memory
import all Lean.Compiler.LCNF.Basic

/-!
# Borrowed variables kept through constructors and calls

The owned-only constructor rule (`sim_ctor_cnt`) and the call rule with borrowed arguments
(`sim_callB_cnt`) under the invariant `CntPreY` (`PureVeir.Proof.RCBorrowYDefs`): the proofs with
the facts `YOK` of the borrowed variables `Yv` carried through (their registers do not change).

* `sim_ctor_cntY`: `let y := ctor i xs; init y` as `sim_ctor_cnt`, `Yv` kept.
* `sim_callB_cntY`: `let y := f xs` under `CallSpecCB … fl`; a borrowed argument is an owned
  variable of the caller or one of its borrowed variables `Yv` (whose address is a box or among the
  callers' references, which the callee does not release); `Yv` kept after the call.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

/-- `YOK` after the environment of a constructor binding a variable that is not borrowed. -/
theorem YOK.ctorEnv3 {env : Compiler.Env} {regs regs' : Regs} {Yv : List FVarId} {Tx : List Nat}
    {n : Nat} {y : FVarId} {r : String} {i : CtorInfo} (h : YOK env regs Yv Tx) (hy : y ∉ Yv)
    (hn : NamesBelow env n) (ha : AgreeBelow n regs regs') :
    YOK (ctorEnv env y r i) regs' Yv Tx := fun z hz => by
  obtain ⟨a, ha', hin⟩ := h z hz
  exact ⟨a, ha'.ctorEnv (fun e => hy (e ▸ hz)) hn ha, hin⟩

/-- A list of addresses from one address per variable. -/
theorem listRel_of_exists {α β : Type} {r : α → β → Prop} :
    ∀ (xs : List α), (∀ x ∈ xs, ∃ a, r x a) → ∃ as, ListRel r xs as
  | [], _ => ⟨[], .nil⟩
  | x :: xs, h => by
    obtain ⟨a, ha⟩ := h x List.mem_cons_self
    obtain ⟨as, has⟩ := listRel_of_exists xs fun y hy => h y (List.mem_cons_of_mem _ hy)
    exact ⟨a :: as, .cons ha has⟩

variable {ctx : FnCtx} {T : MTy → TypeAttr} {call : CallOracle}

/-- **The constructor rule with borrowed variables**: as `sim_ctor_cnt`, the borrowed variables
    `Yv` kept. -/
theorem sim_ctor_cntY (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m)
    {R : RtCtx} [NoKinds R] {M : MemoryState} {U : List CEnt} {env : Compiler.Env} {ρ : IEnv} {O V Yv : List FVarId}
    {Tx : List Nat} {B : Nat} {d : LetDecl .impure} {k : Code .impure} {ci : CtorInfo}
    {args : Array (Arg .impure)}
    {xs : List FVarId} {vs : List IVal}
    (hval : d.value = .ctor ci args) (hty : rtyOf d.type = .ok .obj)
    (hargs : args.toList = xs.map Arg.fvar)
    (hxv : ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) xs vs)
    (hxo : ∀ x ∈ xs, ∃ q, env.vars[x]? = some (q, .obj))
    (hsz : xs.length = ci.size) (htag : ci.cidx < 245) (hsz256 : ci.size < 256) (hpos : 0 < ci.size)
    (hus : ci.usize = 0) (hss : ci.ssize = 0)
    (hyO : d.fvarId ∉ O) (hyV : d.fvarId ∉ V) (hyY : d.fvarId ∉ Yv) (hB : 1 ≤ B)
    {Q : RuntimeValue → MemoryState → Prop}
    (ihk : ∀ r, CTriple ctx T call (genCode (ctorEnv env d.fvarId r ci) k)
      (CntPreYE R M (ctorEnv env d.fvarId r ci) ((d.fvarId, .ctor ci vs []) :: ρ) (d.fvarId :: O) V Yv Tx
        (B - 1)) Q) :
    CTriple ctx T call (genCode env (.let d (RC.mkInit d.fvarId
        (RC.initWord ci.cidx ci.size (ctorBytes ci.size ci.usize ci.ssize)) k)))
      (CntPreY R M U env ρ (xs ++ O) V Yv Tx B) Q := by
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
  have hyV' : ∀ z ∈ Yv ++ V, z ≠ d.fvarId := fun z hz h => by
    rcases List.mem_append.mp hz with hz | hz
    · exact hyY (h ▸ hz)
    · exact hyV (h ▸ hz)
  rw [genCode]
  refine CTriple.bind_read ?_
  dsimp only
  split
  · rename_i f args' hfa x' loop heq
    simp only [Prod.mk.injEq] at heq
    rw [hval] at heq; exact absurd heq.1 (by simp)
  · simp only [rty, hty, pure_bind]
    refine CTriple.of_forall (ι := Nat × Regs × MemoryState)
      (Pi := fun i bs n r m => n = i.1 ∧ r = i.2.1 ∧ m = i.2.2 ∧
        CntPreY R M U env ρ (xs ++ O) V Yv Tx B bs n r m)
      (Q := fun _ => Q) (fun i => ?_)
      (fun bs n r m h => ⟨(n, r, m), ⟨rfl, rfl, rfl, h⟩, fun _ _ h => h⟩)
    obtain ⟨n₀, regs₀, m₁⟩ := i
    -- the facts of the start state
    let Fx : List Pointer → Prop := fun qs => ∃ (Lxs L' Bw : List Nat) (m₀ : MemoryState)
      (D : List Nat) (G : List CEnt),
      qs = Lxs.map (fun p => (⟨UInt64.ofNat p⟩ : Pointer)) ∧ NamesBelow env n₀ ∧
      ListRel (VarAddr env regs₀) xs Lxs ∧ ListRel (VarAddr env regs₀) O L' ∧
      ListRel (VarAddr env regs₀) (Yv ++ V) Bw ∧ YOK env regs₀ Yv Tx ∧ CountViewD (U.map CEnt.a) D m₀ m₁ ∧ HeapInv m₀ ∧
      VS R M env ρ regs₀ m₀ ∧ CHeap U m₁ G (Lxs ++ (L' ++ Tx)) ∧
      CClosed G (Lxs ++ (L' ++ Tx)) ∧ total G (Lxs ++ (L' ++ Tx)) + B < 2 ^ 32 ∧
      (∀ p ∈ Bw, p % 2 = 1 ∨ p ∈ (Lxs ++ (L' ++ Tx)) ++ G.flatMap CEnt.ws)
    let Mid : String → Nat → Regs → MemoryState → Prop := fun r n regs m => ∃ qs : List Pointer,
      (n₀ ≤ n ∧ OldName n r ∧ AgreeBelow n₀ regs₀ regs ∧
        ∃ P, regs r = some (.addr (.val P)) ∧ PureVeir.Proof.allocCtor m₁ ci qs = .ok (m, P)) ∧ Fx qs
    refine CTriple.bind (Q' := fun bs r n regs m => Mid r n regs m) (fun bs => ?_) fun r => ?_
    · rw [hval]
      refine Triple.conseq (Triple.exists (ι := List Pointer)
        (P := fun qs n regs m => (n = n₀ ∧ regs = regs₀ ∧ m = m₁ ∧ ArgsRegs env n₀ regs₀ args qs) ∧ Fx qs)
        (Q := fun qs r n regs m => (n₀ ≤ n ∧ OldName n r ∧ AgreeBelow n₀ regs₀ regs ∧
          ∃ P, regs r = some (.addr (.val P)) ∧ PureVeir.Proof.allocCtor m₁ ci qs = .ok (m, P)) ∧ Fx qs)
        fun qs => Triple.frame _ (ctorOps_spec hcall hO hasz hb hne)) ?_ (fun _ _ _ _ h => h)
      rintro n regs m ⟨rfl, rfl, rfl, ⟨hnb, L, Bw, hL, hV, m₀, D, G, hv, hinv, hvs, hch, hcl, hbud, hBw⟩, hY⟩
      obtain ⟨Lxs, L', rfl, hLx, hLO⟩ := listRel_append_split hL
      obtain ⟨hlx, hgx⟩ := listRel_get hLx
      refine ⟨Lxs.map (fun p => (⟨UInt64.ofNat p⟩ : Pointer)), ⟨rfl, rfl, rfl, ?_⟩,
        Lxs, L', Bw, m₀, D, G, rfl, hnb, hLx, hLO, hV, hY, hv, hinv, hvs, ?_, ?_, ?_, ?_⟩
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
      change CTriple ctx T call (genCode (ctorEnv env d.fvarId r ci) (.inc d.fvarId
        (RC.initWord ci.cidx ci.size (ctorBytes ci.size ci.usize ci.ssize)) false true k rfl)) _ Q
      rw [genCode]
      refine CTriple.bind_var fun st hst => ?_
      have hst' : st = (r, .obj) := by simp [ctorEnv] at hst; exact hst.symm
      subst hst'
      simp only [Bool.not_false, Bool.and_self, ite_true]
      rw [if_pos (show (RTy.obj == RTy.obj) = true from rfl)]
      refine CTriple.bind (Q' := fun bs h n regs m => OkOrFail
          (execOp T call (.store h (.i 64) r) (regs, m))
          (fun s => CntPreYE R M (ctorEnv env d.fvarId r ci) ((d.fvarId, .ctor ci vs []) :: ρ)
            (d.fvarId :: O) V Yv Tx (B - 1) bs n s.1 s.2))
        (fun bs => Triple.conseq (constI_spec 64 _ _) ?_ (fun _ _ _ _ h => h)) fun h => ?_
      rotate_left
      · refine CTriple.bind (Q' := fun bs _ n regs m => CntPreYE R M (ctorEnv env d.fvarId r ci)
          ((d.fvarId, .ctor ci vs []) :: ρ) (d.fvarId :: O) V Yv Tx (B - 1) bs n regs m)
          (fun bs => Triple.emit _ (fun _ n regs m => CntPreYE R M (ctorEnv env d.fvarId r ci)
            ((d.fvarId, .ctor ci vs []) :: ρ) (d.fvarId :: O) V Yv Tx (B - 1) bs n regs m)) fun _ => ?_
        exact CTriple.conseq (ihk r) (fun _ _ _ _ h => h) (fun _ _ h => h)
      rintro n regs m ⟨qs, ⟨hle, hold, hag, P, hrP, hal⟩, Lxs, L', Bw, m₀, D, G, rfl, hnb, hLx, hLO,
        hV, hY, hv, hinv, hvs, hch, hcl, hbud, hBw⟩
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
      obtain ⟨hch', hcl', htot⟩ := CHeap.alloc hch hcl hN hws hcobj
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
        ⟨varState_let (x := d.fvarId) hvss.1 hnb hext hag' hrP' hrv, hvss.2.1.trans hext, hvss.2.2⟩
      refine ⟨ctorEnt m₁ ci (Lxs.map fun p => (⟨UInt64.ofNat p⟩ : Pointer)) P :: U, ⟨namesBelow_ctorEnv hnb (by omega : n₀ ≤ n + 1) (hold.mono (by omega)),
        P.address.toNat :: L', Bw, .cons ⟨r, by simp [ctorEnv], by rw [hrP']; simp, UInt64.toNat_lt _⟩
          (listRel_imp_mem hLO fun z hz p h => h.ctorEnv (hyO' z hz) hnb hag'),
        listRel_imp_mem hV fun z hz p h => h.ctorEnv (hyV' z hz) hnb hag',
        m₀', _, ctorEnt m₁ ci (Lxs.map fun p => (⟨UInt64.ofNat p⟩ : Pointer)) P :: G, hv'', hinv', hvsn,
        hch', hcl', ?_, ?_⟩, YOK.ctorEnv3 hY hyY hnb hag'⟩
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

/-- **The call rule with borrowed arguments and borrowed variables kept**: as `sim_callB_cnt`; a
    borrowed argument is an owned variable of the caller or one of its borrowed variables `Yv`;
    `Yv` stays accessible after the call (the callee releases none of the callers' references). -/
theorem sim_callB_cntY {R : RtCtx} {Pg : IProg} {M : MemoryState} {U : List CEnt} {env : Compiler.Env}
    {ρ : IEnv}
    {O V V' Yv : List FVarId} {Tx : List Nat} {B Bk : Nat} {Bf : List IVal → Nat} {d : LetDecl .impure}
    {k : Code .impure}
    {f : Name} {args : Array (Arg .impure)} {xs : List FVarId} {vs : List IVal} {fd : Decl .impure}
    {ps : List RTy} {fl : List Bool}
    (hprog : ctx.prog = Pg) (hloop : ctx.loop = none)
    (hval : d.value = .fap f args) (hty : rtyOf d.type = .ok .obj)
    (hargs : args.toList = xs.map Arg.fvar)
    (hxv : ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) xs vs)
    (hxo : ∀ x ∈ xs, ∃ q, env.vars[x]? = some (q, .obj))
    (hsig : SigT Pg f fd ps .obj) (hps : ∀ t ∈ ps, t = .obj) (hlen : xs.length = ps.length)
    (hfl : fl.length = ps.length)
    {Pre : List IVal → Prop} (hspec : CallSpecCB R Pg call f fl Bf Pre) (hpre : Pre vs)
    (hbor : ∀ x ∈ selF fl xs, x ∈ O ∨ x ∈ Yv) (hyY : d.fvarId ∉ Yv)
    (hV' : ∀ y ∈ V', y ∈ O) (hyO : d.fvarId ∉ O) (hyV : d.fvarId ∉ V') (hB : Bf vs + Bk ≤ B)
    {Qw : IVal → RuntimeValue → MemoryState → Prop}
    (ihk : ∀ r w, IVal.FirstClass w → CTriple ctx T call
      (genCode { env with vars := env.vars.insert d.fvarId (r, .obj) } k)
      (CntPreYE R M { env with vars := env.vars.insert d.fvarId (r, .obj) } ((d.fvarId, w) :: ρ)
        (d.fvarId :: O) V' Yv Tx Bk) (Qw w)) :
    CTriple ctx T call (genCode env (.let d k)) (CntPreY R M U env ρ (selT fl xs ++ O) V Yv Tx B)
      (fun rv m => ∃ w, (∃ n, callDecl Pg n f vs = .ok w) ∧ Qw w rv m) := by
  have hasz : args.size = ps.length := by
    rw [← Array.length_toList, hargs, List.length_map, hlen]
  obtain ⟨hxvl, hxvg⟩ := listRel_get hxv
  have hyO' : ∀ z ∈ O, z ≠ d.fvarId := fun z hz h => hyO (h ▸ hz)
  have hyV' : ∀ z ∈ V', z ≠ d.fvarId := fun z hz h => hyV (h ▸ hz)
  have hyY' : ∀ z ∈ Yv, z ≠ d.fvarId := fun z hz h => hyY (h ▸ hz)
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
        CntPreY R M U env ρ (selT fl xs ++ O) V Yv Tx B bs n r m)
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
        YOK env regs₀ Yv Tx ∧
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
      refine Triple.conseq (Triple.bind (Triple.frame
          (CntPreY R M U env ρ (selT fl xs ++ O) V Yv Tx B bs n₀ regs₀ m₁)
          (argsObj_spec (n₀ := n₀) (regs₀ := regs₀) (m₁ := m₁) xs ps hlen hps hxo)) fun names => ?_)
        (fun n r m ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2, h3⟩, by subst h1 h2 h3; exact h4⟩)
        (fun _ _ _ _ h => h)
      have hadd : ∀ Q : Unit → Nat → Regs → MemoryState → Prop,
          Triple ctx T call (addRef f) (Q ()) Q := fun Q => by
        unfold addRef; exact Triple.modifyMod _ Q
      refine Triple.conseq (Triple.bind (hadd _) fun _ => Triple.bind (Triple.fresh _) fun x =>
        Triple.bind (Triple.emit _ _) fun _ => Triple.pure x Mid) ?_ (fun _ _ _ _ h => h)
      rintro n regs m ⟨⟨rfl, rfl, rfl, qs, rfl, hqs⟩, ⟨hnb, L, Bw, hL, hV, m₀, D, G, hv, hinv, hvs, hch,
        hcl, hbud, hBw⟩, hY⟩
      obtain ⟨Lxs, L', rfl, hLx, hLO⟩ := listRel_append_split hL
      -- the addresses of all arguments
      obtain ⟨As, hAs⟩ := listRel_of_exists xs fun x hx => by
        rcases mem_selT_or_selF fl xs (by omega) x hx with h | h
        · obtain ⟨p, -, hp⟩ := forall₂_mem hL (List.mem_append_left _ h); exact ⟨p, hp⟩
        · rcases hbor x h with h' | h'
          · obtain ⟨p, -, hp⟩ := forall₂_mem hL (List.mem_append_right _ h'); exact ⟨p, hp⟩
          · obtain ⟨p, hp, -⟩ := hY x h'; exact ⟨p, hp⟩
      obtain ⟨hlx, hgx⟩ := listRel_get hAs
      have hsT : selT fl As = Lxs := listRel_varAddr_unique (listRel_selT fl hAs) hLx
      have hsF : ∀ a ∈ selF fl As, a % 2 = 1 ∨ a ∈ L' ++ Tx := by
        intro a ha
        obtain ⟨x, hx, hxa⟩ := listRel_mem_right (listRel_selF fl hAs) ha
        rcases hbor x hx with h' | h'
        · obtain ⟨p, hp, hxp⟩ := forall₂_mem hLO h'
          rw [hxa.unique hxp]; exact .inr (List.mem_append_left _ hp)
        · obtain ⟨p, hxp, hin⟩ := hY x h'
          rw [hxa.unique hxp]
          rcases hin with hin | hin
          · exact .inl hin
          · exact .inr (List.mem_append_right _ hin)
      obtain ⟨Bw', hV'r, hBw'⟩ := forall₂_sub hLO V' hV'
      have hm := regs_mapM_addr hqs hAs
      simp only [execOp, hm]
      have hLlt : ∀ p ∈ As, p < 2 ^ 64 := by
        intro p hp
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
        obtain ⟨q, -, -, hlt⟩ := hgx j (by omega) hj
        exact hlt
      have hrel : ∀ j (h1 : j < vs.length) (h2 : j < As.length), RObj R m₀ vs[j] As[j] := by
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
        have e : (UInt64.ofNat As[j]).toNat = As[j] := UInt64.toNat_ofNat_of_lt (show As[j] < 2 ^ 64 from hlt)
        have h0 : RObj R m₀ vs[j] (UInt64.ofNat As[j]).toNat := hrel'
        rwa [e] at h0
      refine (hspec.spec U G As (L' ++ Tx) vs Bk _ m₀ D hv hinv (hvs.2.2.ext hvs.2.1) (by omega) (by omega) hrel hLlt
        hsF
        (by rw [hsT]; rwa [List.append_assoc] at hch) (by rw [hsT]; rwa [List.append_assoc] at hcl)
        (by rw [hsT]; rw [List.append_assoc] at hbud; omega) hpre).bind
        fun res ⟨w, hcd, hfc, p, hr2, hplt, U', m₀', D', G', hv', hinv', hext, hrw, hch', hcl', hbud'⟩ => ?_
      obtain ⟨m', rs⟩ := res
      simp only at hr2
      subst hr2
      refine OkOrFail.ok ⟨by omega, oldName_new digitFree_v, AgreeBelow.set digitFree_v (Nat.le_refl _) _,
        hnb, w, p, L', Bw', m₀, m₀', U', D', G', hcd, hfc, Regs.set_same _ _ _, hplt, hLO, hV'r, hBw', hY, hvs,
        hext, hv', hinv', hrw, hch', hcl', hbud'⟩
    · rw [hval]
      dsimp only
      refine CTriple.of_forall (ι := {w : IVal // IVal.FirstClass w})
        (Pi := fun X bs n regs m => CntPreYE R M { env with vars := env.vars.insert d.fvarId (r, .obj) }
          ((d.fvarId, X.1) :: ρ) (d.fvarId :: O) V' Yv Tx Bk bs n regs m ∧
          (∃ kn, callDecl Pg kn f vs = .ok X.1))
        (Q := fun X rv m => Qw X.1 rv m ∧ (∃ kn, callDecl Pg kn f vs = .ok X.1))
        (fun X => CTriple.frameStatic _ (ihk r X.1 X.2)) ?_
      rintro bs n regs m ⟨hle, hold, hag, hnb, w, p, L', Bw, m₀, m₀', U', D', G', hcd, hfc, hr, hplt,
        hLO, hV'r, hBw, hY, hvs, hext, hv', hinv', hrw, hch', hcl', hbud'⟩
      obtain ⟨Ya, hYa, hYin⟩ := hY.listRel
      have hrv : Rv R m₀' .obj w (.addr (.val ⟨UInt64.ofNat p⟩)) := by
        change RObj R m₀' w (UInt64.ofNat p).toNat
        have e : (UInt64.ofNat p).toNat = p := UInt64.toNat_ofNat_of_lt (show p < 2 ^ 64 from hplt)
        rw [e]; exact hrw
      refine ⟨⟨w, hfc⟩, ⟨⟨U', ⟨namesBelow_let hnb hle hold, p :: L', Ya ++ Bw,
        .cons ⟨r, by simp, hr, hplt⟩ (listRel_imp_mem hLO fun z hz q h => h.let (hyO' z hz) hnb hag),
        listRel_append (listRel_imp_mem hYa fun z hz q h => h.let (hyY' z hz) hnb hag)
          (listRel_imp_mem hV'r fun z hz q h => h.let (hyV' z hz) hnb hag), m₀', D', G', hv', hinv',
        ⟨varState_let hvs.1 hnb hext hag hr hrv, hvs.2.1.trans hext, hvs.2.2⟩, hch', hcl', hbud', ?_⟩,
        hY.let hyY hnb hag⟩, hcd⟩, fun rv m' h => ⟨w, h.2, h.1⟩⟩
      intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · rcases hYin q hq with h | h
        · exact .inl h
        · exact .inr (List.mem_append_left _ (List.mem_append_right _ h))
      · exact .inr (List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ (hBw q hq))))

end PureVeir.Proof
