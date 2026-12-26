module

public import PureVeir.Proof.SimLinkCFG
import all Veir.Interpreter.Basic

/-!
# The multi-block link from a link per block

`FuncLinkCFG` (VeIR's `interpretSym` agrees with `runFuncCFG` on terminating runs) is reduced to
a statement about single blocks. `BlockLink call T bs ptr Rel`: every block `b` of `bs` with label
`l` has a VeIR block `ptr l`, and for register files related by `Rel` to VeIR interpreter states,
VeIR's `interpretBlock` on that block (arguments bound by `setArgumentValues?`) ends as the model
block does (`execOps` of its operations, then `termExit` of its terminator): with `return` of the
same value, or with a branch to the VeIR block of the model's target, with the same argument
values, related states and the same memory.

`interpretBlockCFG_of_runFrom`: by induction on the fuel of `runFrom`, unfolding VeIR's
`partial_fixpoint` `interpretBlockCFG` one block at a time (`interpretBlockCFG.eq_1`), a
terminating model run from a block is VeIR's run from the corresponding block.
`funcLinkCFG_of_blockLink`: with the entry of the function (`EntryLink`: VeIR's call of the
function is its body's first block run one frame deeper, from a state related to the empty
register file), `FuncLinkCFG` follows.

What remains open is `BlockLink` itself (the printer/parser correspondence for the operations
and terminators of one block, the straight-line simulation `FuncLink` step) and `EntryLink` (the unfolding of
`interpretSym` and `interpretFunction` for the parsed module).
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

/-- The exit of a block after its operations: the returned value, or the target label and its
    argument names. -/
def termExit (regs : Regs) : MTerm → Interp (RuntimeValue ⊕ (String × List MArg))
  | .ret (v, _) =>
    match regs v with
    | some rv => .ok (.inl rv)
    | none => .fail none
  | .br l args => .ok (.inr (l, args))
  | .condBr c t ta e ea =>
    match regs c with
    | some (.int 1 (.val b)) => .ok (.inr (if b = 1 then (t, ta) else (e, ea)))
    | some (.int 1 .poison) => .ub none
    | _ => .fail none
  | .switch v (.i w) d cases =>
    match regs.int v w with
    | some (.val x) => .ok (.inr ((((cases.find? fun c => BitVec.ofNat w c.1 == x).map (·.2)).getD d), []))
    | some .poison => .ub none
    | none => .fail none
  | .switch _ .ptr _ _ => .fail none
  | .unreachable => .ub none

/-- One step of `runFrom`: the operations, the exit, and the jump. -/
theorem runFrom_succ (T : MTy → TypeAttr) (call : CallOracle) (bs : List MBlock) (f : Nat)
    (ops : List MOp) (term : MTerm) (regs : Regs) (m : MemoryState) :
    runFrom T call bs (f + 1) ops term regs m = (execOps T call ops (regs, m) >>= fun s =>
      termExit s.1 term >>= fun e => match e with
        | .inl rv => .ok (rv, s.2)
        | .inr (l, args) =>
          match blockOf bs l, args.mapM (fun a => s.1 a.1) with
          | some b, some vs =>
            match bindInto s.1 b.args vs with
            | some regs' => runFrom T call bs f b.ops.toList b.term regs' s.2
            | none => .fail none
          | _, _ => .fail none) := by
  rw [runFrom]
  cases execOps T call ops (regs, m) with
  | fail _ => rfl
  | ub _ => rfl
  | ok s =>
    obtain ⟨r, m'⟩ := s
    simp only [Interp.bind_ok]
    cases term with
    | ret v =>
      obtain ⟨v, _⟩ := v
      simp only [termExit]
      cases hv : r v <;> simp only [hv] <;> rfl
    | br l args => rfl
    | condBr c t ta e ea =>
      simp only [termExit]
      split <;> rename_i hh <;> simp only [hh] <;> (try split) <;> rfl
    | switch v ty d cases =>
      cases ty with
      | i w =>
        simp only [termExit]
        split <;> rename_i hh <;> simp only [hh] <;> rfl
      | ptr => rfl
    | unreachable => rfl

/-- The values `vals` conform to the types of the arguments of the VeIR block `β`: what VeIR's
    `setArgumentValues?` checks and the model's `bindInto` does not. A branch of the emitted
    module passes register values whose types are those of the successor's arguments (VeIR's
    verifier enforces the agreement), so the condition travels along the branches: the link of a
    block assumes it for the values it is entered with, and the link of a terminator establishes
    it for the values the branch passes (`OpLink.lean`). -/
def ArgsFit {vctx : WfIRContext OpCode} (β : BlockPtr) (vals : List RuntimeValue) : Prop :=
  ∀ j (h : j < vals.length), (vals[j]).Conforms
    ((ValuePtr.blockArgument (β.getArgument j)).getType! vctx.raw)

/-- The link of single blocks: every block of `bs` has a VeIR block `ptr l`, and from related
    states and values that fit its arguments, VeIR's `interpretBlock` ends as the model block
    (operations, then `termExit`), with the values of a branch fitting the target block. -/
def BlockLink {vctx : WfIRContext OpCode} (call : CallOracle) (T : MTy → TypeAttr)
    (bs : List MBlock) (ptr : String → Option BlockPtr) (Rel : Regs → InterpreterState vctx → Prop) :
    Prop :=
  ∀ l b, blockOf bs l = some b → ∃ β, ptr l = some β ∧ ∃ hβ : β.InBounds vctx.raw,
    ∀ regs st vals regs', Rel regs st → ArgsFit (vctx := vctx) β vals →
    bindInto regs b.args vals = some regs' →
    ∀ regs1 m1, execOps T call b.ops.toList (regs', st.memory) = .ok (regs1, m1) →
    ∀ e, termExit regs1 b.term = .ok e →
      (∀ rv, e = .inl rv → ∃ st', interpretBlock β vals.toArray st hβ (some call) =
        .ok (st', .return #[rv]) ∧ st'.memory = m1) ∧
      (∀ l' args vs, e = .inr (l', args) → args.mapM (fun a => regs1 a.1) = some vs →
        ∃ st' β', ptr l' = some β' ∧ interpretBlock β vals.toArray st hβ (some call) =
          .ok (st', .branch vs.toArray β') ∧ st'.memory = m1 ∧ Rel regs1 st' ∧
          ArgsFit (vctx := vctx) β' vs)

/-- A terminating model run from a block is VeIR's run of the CFG from the corresponding block. -/
theorem interpretBlockCFG_of_runFrom {vctx : WfIRContext OpCode} {call : CallOracle}
    {T : MTy → TypeAttr} {bs : List MBlock} {ptr : String → Option BlockPtr}
    {Rel : Regs → InterpreterState vctx → Prop} (hbl : BlockLink call T bs ptr Rel) :
    ∀ (f : Nat) (l : String) (b : MBlock) (β : BlockPtr) (hβ : β.InBounds vctx.raw) (regs : Regs)
      (st : InterpreterState vctx) (vals : List RuntimeValue) (regs' : Regs)
      (r : RuntimeValue × MemoryState),
      blockOf bs l = some b → ptr l = some β → Rel regs st → ArgsFit (vctx := vctx) β vals →
      bindInto regs b.args vals = some regs' →
      runFrom T call bs f b.ops.toList b.term regs' st.memory = .ok r →
      ∃ st', interpretBlockCFG β vals.toArray st hβ (some call) = .ok (st', #[r.1]) ∧
        st'.memory = r.2
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h => by simp [runFrom] at h
  | f + 1, l, b, β, hβ, regs, st, vals, regs', r, hb, hp, hrel, hfit, hbind, h => by
    rw [runFrom_succ] at h
    obtain ⟨⟨regs1, m1⟩, hex, h⟩ := Interp.bind_eq_ok h
    obtain ⟨e, hte, h⟩ := Interp.bind_eq_ok h
    obtain ⟨β0, hp0, hβ0, hstep⟩ := hbl l b hb
    rw [hp] at hp0; cases hp0
    obtain ⟨hret, hjump⟩ := hstep regs st vals regs' hrel hfit hbind regs1 m1 hex e hte
    rw [interpretBlockCFG.eq_1]
    cases e with
    | inl rv =>
      cases h
      obtain ⟨st', hib, hm⟩ := hret rv rfl
      have hib' : interpretBlock β vals.toArray st hβ (some call) = .ok (st', .return #[rv]) := hib
      simp only [hib']
      exact ⟨st', rfl, hm⟩
    | inr p =>
      obtain ⟨l', args⟩ := p
      simp only at h
      cases hb' : blockOf bs l' with
      | none => rw [hb'] at h; cases h
      | some b' =>
        cases hvs : args.mapM (fun a => regs1 a.1) with
        | none => rw [hb', hvs] at h; cases h
        | some vs =>
          rw [hb', hvs] at h
          simp only at h
          cases hbind2 : bindInto regs1 b'.args vs with
          | none => rw [hbind2] at h; cases h
          | some regs2 =>
            rw [hbind2] at h
            simp only at h
            obtain ⟨st', β', hp', hib, hm, hrel', hfit'⟩ := hjump l' args vs rfl hvs
            obtain ⟨β'', hp'', hβ'', -⟩ := hbl l' b' hb'
            rw [hp'] at hp''; cases hp''
            have hib' : interpretBlock β vals.toArray st hβ (some call) =
                .ok (st', .branch vs.toArray β') := hib
            simp only [hib', dif_pos hβ'']
            exact interpretBlockCFG_of_runFrom hbl f l' b' β' hβ'' regs1 st' vs regs2 r hb' hp' hrel'
              hfit' hbind2 (by rw [hm]; exact h)

theorem bindArgs_eq_bindInto : ∀ (ps : List MArg) (vs : List RuntimeValue),
    bindArgs ps vs = bindInto (fun _ => none) ps vs
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | (s, _) :: ps, v :: vs => by simp only [bindArgs, bindInto, bindArgs_eq_bindInto ps vs]

/-- The entry of the function: VeIR's call of `fn` runs the CFG of its body from the VeIR block of
    the first model block, one frame deeper, from a state related to the empty register file, and
    pops the frame. -/
def EntryLink {vctx : WfIRContext OpCode} (M : ModuleEnv vctx) (T : MTy → TypeAttr) (fn : MFunc)
    (ptr : String → Option BlockPtr) (Rel : Regs → InterpreterState vctx → Prop) : Prop :=
  ∃ b0 more, fn.blocks = b0 :: more ∧ ∃ β0, ptr b0.label = some β0 ∧ ∃ h0 : β0.InBounds vctx.raw,
    ∀ args m, ArgsFitM T fn args → ArgsFit (vctx := vctx) β0 args.toList ∧
      ∃ st0 : InterpreterState vctx, st0.memory = { m with depth := m.depth + 1 } ∧
      Rel (fun _ => none) st0 ∧
      interpretSym M (sym fn.name) args m =
        (interpretBlockCFG β0 args st0 h0 (some (interpretSym M)) >>= fun r =>
          .ok (r.1.memory.popFrame m.depth, r.2))

/-- The multi-block link of a function from the link of its blocks and of its entry. -/
theorem funcLinkCFG_of_blockLink {vctx : WfIRContext OpCode} {M : ModuleEnv vctx}
    {T : MTy → TypeAttr} {fn : MFunc} {ptr : String → Option BlockPtr}
    {Rel : Regs → InterpreterState vctx → Prop}
    (hbl : BlockLink (interpretSym M) T fn.blocks ptr Rel) (hen : EntryLink M T fn ptr Rel) :
    FuncLinkCFG M T fn := by
  intro args m f r hfitm hrun
  obtain ⟨b0, more, hbs, β0, hp0, h0, hent⟩ := hen
  obtain ⟨hfit0, st0, hm0, hrel0, heq⟩ := hent args m hfitm
  unfold runFuncCFG at hrun
  rw [hbs] at hrun
  simp only at hrun
  cases hba : bindArgs b0.args args.toList with
  | none => rw [hba] at hrun; cases hrun
  | some regs =>
    rw [hba] at hrun
    simp only at hrun
    obtain ⟨⟨rv, m'⟩, hr, hret⟩ := Interp.bind_eq_ok hrun
    cases hret
    have hb0 : blockOf fn.blocks b0.label = some b0 := by
      rw [hbs]; simp [blockOf]
    rw [bindArgs_eq_bindInto] at hba
    obtain ⟨st', hcfg, hm'⟩ := interpretBlockCFG_of_runFrom hbl f b0.label b0 β0 h0 (fun _ => none) st0
      args.toList regs (rv, m') hb0 hp0 hrel0 hfit0 hba (by rw [hm0, hbs]; exact hr)
    rw [heq]
    simp only [Array.toArray_toList] at hcfg
    rw [hcfg]
    simp only [Interp.bind_ok]
    rw [hm']

/-! ## From operations to blocks -/

/-- The VeIR action of a model exit. -/
def TermLink {vctx : WfIRContext OpCode} (call : CallOracle) (ptr : String → Option BlockPtr)
    (Rel : Regs → InterpreterState vctx → Prop) (o : OperationPtr) (ho : o.InBounds vctx.raw)
    (term : MTerm) : Prop :=
  ∀ regs st e, Rel regs st → termExit regs term = .ok e →
    (∀ rv, e = .inl rv → ∃ st', interpretOpWith (some call) o st ho =
      .ok (st', some (.return #[rv])) ∧ st'.memory = st.memory) ∧
    (∀ l' args vs, e = .inr (l', args) → args.mapM (fun a => regs a.1) = some vs →
      ∃ st' β', ptr l' = some β' ∧ interpretOpWith (some call) o st ho =
        .ok (st', some (.branch vs.toArray β')) ∧ st'.memory = st.memory ∧ Rel regs st' ∧
        ArgsFit (vctx := vctx) β' vs)

/-- The chain of VeIR operations from `o` (linked by `getNextOp`) runs as the model operations
    `ops` (each without control-flow action, from related states to related states, with the
    memory of the model), then as the terminator `term`. -/
def OpChain {vctx : WfIRContext OpCode} (call : CallOracle) (T : MTy → TypeAttr)
    (ptr : String → Option BlockPtr) (Rel : Regs → InterpreterState vctx → Prop) :
    OperationPtr → List MOp → MTerm → Prop
  | o, [], term => ∃ ho : o.InBounds vctx.raw, TermLink call ptr Rel o ho term
  | o, mop :: ops, term => ∃ ho : o.InBounds vctx.raw,
      (∀ regs st regs1 m1, Rel regs st → execOp T call mop (regs, st.memory) = .ok (regs1, m1) →
        ∃ st', interpretOpWith (some call) o st ho = .ok (st', none) ∧ st'.memory = m1 ∧
          Rel regs1 st') ∧
      ∃ o', o.getNextOp vctx.raw ho = some o' ∧ OpChain call T ptr Rel o' ops term

theorem interpretOpChain_of_ops {vctx : WfIRContext OpCode} {call : CallOracle} {T : MTy → TypeAttr}
    {ptr : String → Option BlockPtr} {Rel : Regs → InterpreterState vctx → Prop} {term : MTerm} :
    ∀ (ops : List MOp) (o : OperationPtr) (ho : o.InBounds vctx.raw), OpChain call T ptr Rel o ops term →
    ∀ regs st regs1 m1, Rel regs st → execOps T call ops (regs, st.memory) = .ok (regs1, m1) →
    ∀ e, termExit regs1 term = .ok e →
      (∀ rv, e = .inl rv → ∃ st', interpretOpChain o st ho (some call) =
        .ok (st', .return #[rv]) ∧ st'.memory = m1) ∧
      (∀ l' args vs, e = .inr (l', args) → args.mapM (fun a => regs1 a.1) = some vs →
        ∃ st' β', ptr l' = some β' ∧ interpretOpChain o st ho (some call) =
          .ok (st', .branch vs.toArray β') ∧ st'.memory = m1 ∧ Rel regs1 st' ∧
          ArgsFit (vctx := vctx) β' vs)
  | [], o, ho, hc, regs, st, regs1, m1, hrel, hex, e, hte => by
    obtain ⟨ho', ht⟩ := hc
    rw [execOps_nil] at hex; cases hex
    obtain ⟨h1, h2⟩ := ht regs st e hrel hte
    refine ⟨fun rv he => ?_, fun l' args vs he hvs => ?_⟩
    · obtain ⟨st', hop, hm⟩ := h1 rv he
      refine ⟨st', ?_, hm⟩
      rw [interpretOpChain]
      have hop' : interpretOpWith (some call) o st ho = .ok (st', some (.return #[rv])) := hop
      simp only [hop', Interp.bind_ok]
      rfl
    · obtain ⟨st', β', hp, hop, hm, hr, hfit⟩ := h2 l' args vs he hvs
      refine ⟨st', β', hp, ?_, hm, hr, hfit⟩
      rw [interpretOpChain]
      have hop' : interpretOpWith (some call) o st ho = .ok (st', some (.branch vs.toArray β')) := hop
      simp only [hop', Interp.bind_ok]
      rfl
  | mop :: ops, o, ho, hc, regs, st, regs1, m1, hrel, hex, e, hte => by
    obtain ⟨ho', hstep, o', hnext, hc'⟩ := hc
    rw [execOps_cons] at hex
    obtain ⟨⟨regsA, mA⟩, hA, hex⟩ := Interp.bind_eq_ok hex
    obtain ⟨st', hop, hm, hr⟩ := hstep regs st regsA mA hrel hA
    have hop' : interpretOpWith (some call) o st ho = .ok (st', none) := hop
    have hnext' : o.getNextOp vctx.raw ho = some o' := hnext
    have ho'' : o'.InBounds vctx.raw := by
      cases ops with
      | nil => exact hc'.1
      | cons _ _ => exact hc'.1
    have ih := interpretOpChain_of_ops ops o' ho'' hc' regsA st' regs1 m1 hr (by rw [hm]; exact hex) e hte
    have hunf : interpretOpChain o st ho (some call) = interpretOpChain o' st' ho'' (some call) := by
      rw [interpretOpChain]
      simp only [hop', Interp.bind_ok]
      split
      · rename_i h; rw [hnext'] at h; cases h
      · rename_i n hn h; rw [hnext'] at h; cases h; rfl
    rw [hunf]
    exact ih

/-- The link of the blocks by their parts: the binding of the block arguments
    (`setArgumentValues?` from related states), the first operation, and the chain of
    operations (`OpChain`). -/
def BlockOpsLink {vctx : WfIRContext OpCode} (call : CallOracle) (T : MTy → TypeAttr)
    (bs : List MBlock) (ptr : String → Option BlockPtr) (Rel : Regs → InterpreterState vctx → Prop) :
    Prop :=
  ∀ l b, blockOf bs l = some b → ∃ β, ptr l = some β ∧ ∃ hβ : β.InBounds vctx.raw,
    (∀ regs st vals regs', Rel regs st → ArgsFit (vctx := vctx) β vals →
      bindInto regs b.args vals = some regs' →
      ∃ vars, st.variables.setArgumentValues? β vals.toArray hβ = some vars ∧
        Rel regs' ⟨vars, st.memory⟩) ∧
    ∃ o0, β.getFirstOp vctx.raw hβ = some o0 ∧ OpChain call T ptr Rel o0 b.ops.toList b.term

theorem OpChain.inBounds {vctx : WfIRContext OpCode} {call : CallOracle} {T : MTy → TypeAttr}
    {ptr : String → Option BlockPtr} {Rel : Regs → InterpreterState vctx → Prop} {o : OperationPtr}
    {ops : List MOp} {term : MTerm} (h : OpChain call T ptr Rel o ops term) : o.InBounds vctx.raw := by
  cases ops with
  | nil => exact h.1
  | cons _ _ => exact h.1

/-- `BlockLink` from the link of arguments and operations. -/
theorem blockLink_of_ops {vctx : WfIRContext OpCode} {call : CallOracle} {T : MTy → TypeAttr}
    {bs : List MBlock} {ptr : String → Option BlockPtr} {Rel : Regs → InterpreterState vctx → Prop}
    (h : BlockOpsLink call T bs ptr Rel) : BlockLink call T bs ptr Rel := by
  intro l b hb
  obtain ⟨β, hp, hβ, harg, o0, hfirst, hch⟩ := h l b hb
  refine ⟨β, hp, hβ, fun regs st vals regs' hrel hfit hbind regs1 m1 hex e hte => ?_⟩
  obtain ⟨vars, hset, hrel'⟩ := harg regs st vals regs' hrel hfit hbind
  have ho0 := hch.inBounds
  obtain ⟨h1, h2⟩ := interpretOpChain_of_ops _ o0 ho0 hch regs' ⟨vars, st.memory⟩ regs1 m1 hrel' hex e hte
  have hunf : interpretBlock β vals.toArray st hβ (some call) =
      interpretOpChain o0 ⟨vars, st.memory⟩ ho0 (some call) := by
    unfold interpretBlock
    simp only [hset]
    split
    · rename_i hh; rw [hfirst] at hh; cases hh
    · rename_i o hh; rw [hfirst] at hh; cases hh; rfl
  rw [hunf]
  exact ⟨h1, h2⟩

/-- The multi-block link of a function from the link of its block arguments, its operations and
    terminators, and its entry. -/
theorem funcLinkCFG_of_ops {vctx : WfIRContext OpCode} {M : ModuleEnv vctx}
    {T : MTy → TypeAttr} {fn : MFunc} {ptr : String → Option BlockPtr}
    {Rel : Regs → InterpreterState vctx → Prop}
    (hops : BlockOpsLink (interpretSym M) T fn.blocks ptr Rel) (hen : EntryLink M T fn ptr Rel) :
    FuncLinkCFG M T fn :=
  funcLinkCFG_of_blockLink (blockLink_of_ops hops) hen

/-- `EntryLink` from the structure of the parsed function: `fn`'s symbol names a function of the
    module with one region, the first block of its body is the VeIR block of the first model block,
    and the empty variable state one frame deeper is related to the empty register file. -/
theorem entryLink_of_function {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {fn : MFunc}
    {ptr : String → Option BlockPtr} {Rel : Regs → InterpreterState vctx → Prop}
    {f : {op : OperationPtr // op.InBounds vctx.raw ∧ (FunctionOp.of? op vctx.raw).isSome}}
    (hf : M.functions[sym fn.name]? = some f) (hreg : f.1.getNumRegions vctx.raw f.2.1 = 1)
    {b0 : MBlock} {more : List MBlock} (hbs : fn.blocks = b0 :: more) {β0 : BlockPtr}
    (hp0 : ptr b0.label = some β0) (h0 : β0.InBounds vctx.raw)
    (hfirst : ((ModuleEnv.funcOp f).getFunctionBody!).getFirstBlock! vctx.raw = some β0)
    (hrel0 : ∀ m : MemoryState, Rel (fun _ => none) ⟨VariableState.empty vctx, { m with depth := m.depth + 1 }⟩)
    {T : MTy → TypeAttr}
    (hfit0 : ∀ args : Array RuntimeValue, ArgsFitM T fn args →
      ArgsFit (vctx := vctx) β0 args.toList) :
    EntryLink M T fn ptr Rel := by
  refine ⟨b0, more, hbs, β0, hp0, h0, fun args m hfitm =>
    ⟨hfit0 args hfitm, ⟨VariableState.empty vctx, { m with depth := m.depth + 1 }⟩, rfl, hrel0 m,
      ?_⟩⟩
  rw [interpretSym_eq_function M hf]
  unfold interpretFunction
  rw [dif_neg (by rw [hreg]; decide)]
  unfold interpretRegion
  split
  · rename_i h
    rw [← RegionPtr.getFirstBlock!_eq_getFirstBlock, ← FunctionOp.getFunctionBody!_eq_getFunctionBody] at h
    rw [hfirst] at h; cases h
  · rename_i blk h
    rw [← RegionPtr.getFirstBlock!_eq_getFirstBlock, ← FunctionOp.getFunctionBody!_eq_getFunctionBody] at h
    rw [hfirst] at h; cases h
    dsimp only
    cases hI : interpretBlockCFG β0 args ⟨VariableState.empty vctx, { m with depth := m.depth + 1 }⟩ h0
        (some (interpretSym M)) with
    | ok r => rfl
    | ub op => rfl
    | fail op => rfl

/-- The multi-block link of a function from the link of its block arguments, operations and
    terminators (`BlockOpsLink`) and the structure of the parsed function. -/
theorem funcLinkCFG_of_structure {vctx : WfIRContext OpCode} {M : ModuleEnv vctx}
    {T : MTy → TypeAttr} {fn : MFunc} {ptr : String → Option BlockPtr}
    {Rel : Regs → InterpreterState vctx → Prop}
    (hops : BlockOpsLink (interpretSym M) T fn.blocks ptr Rel)
    {f : {op : OperationPtr // op.InBounds vctx.raw ∧ (FunctionOp.of? op vctx.raw).isSome}}
    (hf : M.functions[sym fn.name]? = some f) (hreg : f.1.getNumRegions vctx.raw f.2.1 = 1)
    {b0 : MBlock} {more : List MBlock} (hbs : fn.blocks = b0 :: more) {β0 : BlockPtr}
    (hp0 : ptr b0.label = some β0) (h0 : β0.InBounds vctx.raw)
    (hfirst : ((ModuleEnv.funcOp f).getFunctionBody!).getFirstBlock! vctx.raw = some β0)
    (hrel0 : ∀ m : MemoryState, Rel (fun _ => none) ⟨VariableState.empty vctx, { m with depth := m.depth + 1 }⟩)
    (hfit0 : ∀ args : Array RuntimeValue, ArgsFitM T fn args →
      ArgsFit (vctx := vctx) β0 args.toList) :
    FuncLinkCFG M T fn :=
  funcLinkCFG_of_ops hops (entryLink_of_function hf hreg hbs hp0 h0 hfirst hrel0 hfit0)

end PureVeir.Proof
