module

public import PureVeir.Proof.SimCfgCases.CompleteGlobals
public import PureVeir.Proof.PapMemOK
import all Veir.Interpreter.VariableState

/-!
# Completeness of the model at the calls of the module

The model `knotCall2SE T (interpretSym M) fns` checks, at a call of an emitted function `fn`,
the guard `GlobalsOK m ∧ ArgsFitM T fn a` and the result's conformance to `fn.ret`. This file
assembles `Complete.lean`, `CompleteOps.lean`, `CompleteOps2.lean` and `CompleteGlobals.lean`
into the completeness of the model for results at the calls that satisfy the guard (`KnotG`),
with the memory invariant `GlobalsOK` carried along VeIR's run (`RegsRelI GlobalsOK`):

* `FuncRevC`: the converse link of an emitted function (the entry facts of the parsed function and
  the converse link of its blocks, `BlockOpsRev`, for every oracle below VeIR's whose results the
  model reaches);
* `CompleteHyp`: the hypotheses at the module level, one structure: VeIR's `pg_alloc` is the
  external `pgAlloc`; the converse link of `pg_apply_1`; a symbol called that is neither emitted
  nor `pg_alloc`/`pg_apply_1` is a runtime entry point whose results conform to its type;
  `FuncRevC` for every emitted function;
* `reachOk_knot_of_hyp`: under `CompleteHyp`, a result of VeIR's `interpretSym M` at a call that
  satisfies `KnotG` is the model's result at some fuel;
* `funcRevC_of_shapedC`: `FuncRevC` from the shapes of the parsed function (`FuncShapedC`), for the
  constructs of `ProvedOp` (`const`, `addressof`, the direct call, `getelementptr`, the binary
  operations, `icmp`, the casts, `load`, `store`) and `ProvedTerm` (`return`, `br`, `cond_br`,
  `switch`), from structural facts of the parsed module that the checker `shapesB` does not record
  (the types of the operands of calls, `icmp`, casts, `switch` and `return`; the targets of
  branches are blocks of the function), the runtime entry points keeping the symbol table and the
  objects (`GPres`, so that the model keeps `GlobalsOK`, `knot_gpres`), and, for the remaining
  constructs (`unreachable`, whose VeIR operation `TermShaped` does not constrain, and the
  operations of `pg_apply_1`), the obligations `hoblO`/`hoblT`.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean.Order

variable {vctx : WfIRContext OpCode}

/-- The guard of the model at a call: the globals are well formed and the arguments of an emitted
function fit its parameters. -/
def KnotG (T : MTy → TypeAttr) (fns : List MFunc) (s : ByteArray) (a : Array RuntimeValue)
    (m : MemoryState) : Prop :=
  GlobalsOK m ∧ ∀ fn, fns.find? (fun fn => sym fn.name == s) = some fn → ArgsFitM T fn a

theorem globalsOK_depth {m : MemoryState} (h : GlobalsOK m) (d : Nat) :
    GlobalsOK { m with depth := d } := h

/-- **The converse link of an emitted function `fn`**. -/
def FuncRevC (M : ModuleEnv vctx) (T : MTy → TypeAttr) (fns : List MFunc) (fn : MFunc) : Prop :=
  ∃ (vm : VMap) (ptr : String → Option BlockPtr)
    (f : {op : OperationPtr // op.InBounds vctx.raw ∧ (FunctionOp.of? op vctx.raw).isSome})
    (b0 : MBlock) (more : List MBlock) (β0 : BlockPtr),
    M.functions[sym fn.name]? = some f ∧ f.1.getNumRegions vctx.raw f.2.1 = 1 ∧
    fn.blocks = b0 :: more ∧ ptr b0.label = some β0 ∧ ∃ h0 : β0.InBounds vctx.raw,
    ((ModuleEnv.funcOp f).getFunctionBody!).getFirstBlock! vctx.raw = some β0 ∧
    (∀ m : MemoryState, GlobalsOK m →
      RegsRelI GlobalsOK vm (fun _ => none) ⟨VariableState.empty vctx, { m with depth := m.depth + 1 }⟩) ∧
    (∀ args : Array RuntimeValue, ArgsFitM T fn args → ArgsFit (vctx := vctx) β0 args.toList) ∧
    ∀ g : CallOracle, (∀ s a m, g s a m ⊑ interpretSym M s a m) →
      ReachOk (KnotG T fns) (knotCall2SE T (interpretSym M) fns) g →
      BlockOpsRev (vctx := vctx) g (knotCall2SE T (interpretSym M) fns) T (RegsRelI GlobalsOK vm)
        fn.blocks ptr (fun rv => rv.Conforms (T fn.ret))

/-- **The hypotheses of completeness at the module level.** -/
structure CompleteHyp (M : ModuleEnv vctx) (T : MTy → TypeAttr) (fns : List MFunc) : Prop where
  /-- VeIR's `pg_alloc` is the external `pgAlloc`. -/
  alloc_fn : M.functions[sym "pg_alloc"]? = none
  alloc_ext : M.externals (sym "pg_alloc") = some pgAlloc
  /-- The converse link of `pg_apply_1`. -/
  apply : ∀ g : CallOracle, (∀ s a m, g s a m ⊑ interpretSym M s a m) →
    ReachOk (KnotG T fns) (knotCall2SE T (interpretSym M) fns) g →
    ∀ a m r, KnotG T fns (sym "pg_apply_1") a m → symStep M g (sym "pg_apply_1") a m = .ok r →
      ∃ k, RtHandlers.applyOneFnP (knotCall2SE T (interpretSym M) fns k) (T (.i 16)) (T .ptr) a m = .ok r ∧
        RsConform T .ptr r.2
  /-- A symbol called that is neither the allocator, `pg_apply_1` nor emitted is a runtime entry
  point, and VeIR's result there conforms to its type. -/
  rt : ∀ s a m r, s ≠ sym "pg_alloc" → s ≠ sym "pg_apply_1" →
    fns.find? (fun fn => sym fn.name == s) = none → KnotG T fns s a m →
    interpretSym M s a m = .ok r → ∃ t, rtTy s = some t ∧ RsConform T t r.2
  /-- The converse link of every emitted function. -/
  funcs : ∀ fn ∈ fns, sym fn.name ≠ sym "pg_alloc" → sym fn.name ≠ sym "pg_apply_1" →
    FuncRevC M T fns fn

theorem find?_sym {fns : List MFunc} {s : ByteArray} {fn : MFunc}
    (h : fns.find? (fun fn => sym fn.name == s) = some fn) : fn ∈ fns ∧ sym fn.name = s :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

/-- **Completeness of the model at the calls of the module.** -/
theorem reachOk_knot_of_hyp {M : ModuleEnv vctx} {T : MTy → TypeAttr} {fns : List MFunc}
    (H : CompleteHyp M T fns) :
    ReachOk (KnotG T fns) (knotCall2SE T (interpretSym M) fns) (interpretSym M) := by
  refine reachOk_knot fun g hle hR => ⟨?_, H.apply g hle hR, ?_, H.rt⟩
  · intro a m
    unfold symStep
    rw [H.alloc_fn, H.alloc_ext]
  · intro fn s a m r h1 h2 hf hG h
    obtain ⟨hmem, hs⟩ := find?_sym hf
    subst hs
    have hfit := hG.2 fn hf
    obtain ⟨vm, ptr, f, b0, more, β0, hfM, hreg, hbs, hp0, h0, hfirst, hrel0, hfit0, hblk⟩ :=
      H.funcs fn hmem h1 h2
    have h' : interpretFunction (ModuleEnv.funcOp f) a m f.2.1 (some g) = .ok r := by
      unfold symStep at h; rw [hfM] at h; exact h
    obtain ⟨⟨rv, hrv, hok⟩, i₀, f₀, hrun⟩ :=
      funcRev_of_blockRev (blockRev_of_ops (hblk g hle hR)) hreg hbs hp0 h0 hfirst
        (hrel0 m hG.1) hfit0 hfit h'
    refine ⟨⟨hG.1, hfit⟩, max i₀ f₀, hrun _ _ (Nat.le_max_left _ _) (Nat.le_max_right _ _), ?_⟩
    intro w hw
    rw [hrv] at hw
    simp at hw
    subst hw
    exact hok

/-! ## The converse link of a function from its shapes -/

/-- The constructs whose converse link `CompleteOps.lean` proves. -/
def ProvedOp : MOp → Prop
  | .const _ _ _ => True
  | .addressof _ _ => True
  | .call _ _ _ _ => True
  | .gep _ _ _ => True
  | .binop _ _ (.i _) _ _ => True
  | .icmp _ _ (.i _) _ _ => True
  | .cast _ _ _ _ _ => True
  | .load _ _ _ => True
  | .store _ _ _ => True
  | _ => False

/-- The terminators whose converse link `CompleteOps.lean` proves. -/
def ProvedTerm : MTerm → Prop
  | .ret _ => True
  | .br _ _ => True
  | .condBr _ _ [] _ [] => True
  | .switch _ (.i _) _ _ => True
  | _ => False

/-- **The converse link of a chain of shaped operations**, from the converse links of its
operations and of its terminator. -/
theorem opChainRev_of_shaped {g : CallOracle} {K : Nat → CallOracle} {T : MTy → TypeAttr}
    {c : CallOracle} {vm : VMap} {Rel : Regs → InterpreterState vctx → Prop} {bs : List MBlock}
    {ptr : String → Option BlockPtr} {retOK : RuntimeValue → Prop}
    (hop : ∀ o (ho : o.InBounds vctx.raw) mop, OpShaped (vctx := vctx) T c vm o mop →
      OpRev (vctx := vctx) g K T Rel o ho mop)
    (hterm : ∀ o (ho : o.InBounds vctx.raw) term, TermShaped (vctx := vctx) vm ptr o term →
      TermRev (vctx := vctx) g Rel bs ptr retOK o ho term) :
    ∀ (ops : List MOp) (o : OperationPtr) (term : MTerm),
      OpsShaped (vctx := vctx) T c vm ptr o ops term →
      OpChainRev (vctx := vctx) g K T Rel bs ptr retOK o ops term
  | [], o, term, h => by
    obtain ⟨ho, ht⟩ := h
    exact ⟨ho, hterm o ho term ht⟩
  | mop :: ops, o, term, h => by
    obtain ⟨ho, hs, o', hnext, hrest⟩ := h
    exact ⟨ho, hop o ho mop hs, o', hnext, opChainRev_of_shaped hop hterm ops o' term hrest⟩

/-- **The converse link of the blocks from their shapes** (`BlocksShapedA`), with the memory
invariant `GlobalsOK`. -/
theorem blockOpsRev_of_shapedA {g : CallOracle} {K : Nat → CallOracle} {T : MTy → TypeAttr}
    {c : CallOracle} {vm : VMap} (hinj : vm.Inj) {bs : List MBlock}
    {ptr : String → Option BlockPtr} {retOK : RuntimeValue → Prop}
    (h : BlocksShapedA (vctx := vctx) T c vm bs ptr)
    (hop : ∀ o (ho : o.InBounds vctx.raw) mop, OpShaped (vctx := vctx) T c vm o mop →
      OpRev (vctx := vctx) g K T (RegsRelI GlobalsOK vm) o ho mop)
    (hterm : ∀ o (ho : o.InBounds vctx.raw) (b : MBlock), b ∈ bs →
      TermShaped (vctx := vctx) vm ptr o b.term →
      TermRev (vctx := vctx) g (RegsRelI GlobalsOK vm) bs ptr retOK o ho b.term) :
    BlockOpsRev (vctx := vctx) g K T (RegsRelI GlobalsOK vm) bs ptr retOK := by
  intro l b hb
  obtain ⟨β, hp, hβ, hargs, hnd, o0, hfirst, hchain⟩ := h l b hb
  have hbmem : b ∈ bs := List.mem_of_find?_eq_some hb
  refine ⟨β, hp, hβ, fun regs st vals vars hB hfit hset => ?_, o0, hfirst, ?_⟩
  · obtain ⟨regs', hbind, hB'⟩ := argsRev_of_argsAre hinj hβ hargs hnd regs st vals vars hB.1
      hfit hset
    exact ⟨regs', hbind, hB', hB.2⟩
  · -- the terminator of the chain is `b.term`
    have key : ∀ (ops : List MOp) (o : OperationPtr),
        OpsShaped (vctx := vctx) T c vm ptr o ops b.term →
        OpChainRev (vctx := vctx) g K T (RegsRelI GlobalsOK vm) bs ptr retOK o ops b.term := by
      intro ops
      induction ops with
      | nil => intro o h; obtain ⟨ho, ht⟩ := h; exact ⟨ho, hterm o ho b hbmem ht⟩
      | cons mop ops ih =>
        intro o h
        obtain ⟨ho, hs, o', hnext, hrest⟩ := h
        exact ⟨ho, hop o ho mop hs, o', hnext, ih o' hrest⟩
    exact key _ _ hchain

/-- The converse link of a shaped operation, with the memory invariant, for the constructs of
`ProvedOp`, from the guard at direct calls; the other constructs are the premise `hobl`. -/
theorem opRev_of_shaped {M : ModuleEnv vctx} {T : MTy → TypeAttr} {fns : List MFunc}
    {g : CallOracle} (hR : ReachOk (KnotG T fns) (knotCall2SE T (interpretSym M) fns) g)
    (hInvK : ∀ k s a m r, GlobalsOK m → knotCall2SE T (interpretSym M) fns k s a m = .ok r →
      GlobalsOK r.1)
    {c : CallOracle} {vm : VMap} (hinj : vm.Inj)
    (hargs : ∀ (o : OperationPtr) r rty f args, OpShaped (vctx := vctx) T c vm o (.call r rty f args) →
      ∀ fn', fns.find? (fun fn => sym fn.name == sym f) = some fn' →
      ∀ (st : InterpreterState vctx) vals, st.variables.getOperandValues o = some vals →
        ArgsFitM T fn' vals)
    (hiw : ∀ w, IsIntTy (T (.i w)) w)
    (hicmp : ∀ (o : OperationPtr) r pred w a b,
      OpShaped (vctx := vctx) T c vm o (.icmp r pred (.i w) a b) →
      (∀ p, vm a = some p → p.getType! vctx.raw = T (.i w)) ∧
        ∀ p, vm b = some p → p.getType! vctx.raw = T (.i w))
    (hcast : ∀ (o : OperationPtr) r op src dst a,
      OpShaped (vctx := vctx) T c vm o (.cast r op src dst a) →
      ∀ p, vm a = some p → p.getType! vctx.raw = T src)
    (hobl : ∀ o (ho : o.InBounds vctx.raw) mop, OpShaped (vctx := vctx) T c vm o mop →
      (¬ ProvedOp mop ∨ ∀ regs m regs1 m1, execOp T c mop (regs, m) ≠ .ok (regs1, m1)) →
      OpRev (vctx := vctx) g (knotCall2SE T (interpretSym M) fns) T (RegsRelI GlobalsOK vm) o ho mop) :
    ∀ o (ho : o.InBounds vctx.raw) mop, OpShaped (vctx := vctx) T c vm o mop →
      OpRev (vctx := vctx) g (knotCall2SE T (interpretSym M) fns) T (RegsRelI GlobalsOK vm) o ho mop := by
  intro o ho mop h
  have keepG : ∀ (mop : MOp), (∀ c regs m regs1 m1, execOp T c mop (regs, m) = .ok (regs1, m1) →
        GlobalsOK m → GlobalsOK m1) →
      OpRev (vctx := vctx) g (knotCall2SE T (interpretSym M) fns) T (RegsRelB vm) o ho mop →
      OpRev (vctx := vctx) g (knotCall2SE T (interpretSym M) fns) T (RegsRelI GlobalsOK vm) o ho mop := by
    intro mop hm hr regs st st1 act hB hI
    obtain ⟨hact, regs1, ⟨k₀, hk⟩, hB1⟩ := hr regs st st1 act hB.1 hI
    exact ⟨hact, regs1, ⟨k₀, hk⟩, hB1, hm _ _ _ _ _ (hk k₀ (Nat.le_refl _)) hB.2⟩
  have keep : ∀ (mop : MOp), (∀ c regs m regs1 m1, execOp T c mop (regs, m) = .ok (regs1, m1) → m1 = m) →
      OpRev (vctx := vctx) g (knotCall2SE T (interpretSym M) fns) T (RegsRelB vm) o ho mop →
      OpRev (vctx := vctx) g (knotCall2SE T (interpretSym M) fns) T (RegsRelI GlobalsOK vm) o ho mop :=
    fun mop hm => keepG mop fun c regs m regs1 m1 h hg => by rw [hm c regs m regs1 m1 h]; exact hg
  cases h with
  | const hs =>
    exact keep _ (fun c regs m regs1 m1 h => by simp only [execOp, Interp.ok.injEq, Prod.mk.injEq] at h; exact h.2.symm)
      (opRev_const hinj ho hs)
  | addressof hty hres hop hrt hptr hsym =>
    refine keep _ (fun c regs m regs1 m1 h => ?_) (opRev_addressof hinj ho hty hres hop hrt hptr hsym)
    simp only [execOp] at h
    split at h
    · simp only [Interp.ok.injEq, Prod.mk.injEq] at h; exact h.2.symm
    · cases h
  | call hres hop hcal hrt hconf =>
    rename_i r f rty args
    refine opRev_call hR hinj ho hres hop hcal GlobalsOK hInvK fun st vals hInv hov => ⟨hInv, ?_⟩
    intro fn' hf
    exact hargs o r rty f args (.call hres hop hcal hrt hconf) fn' hf st vals hov
  | outside hfail => exact hobl o ho mop (.outside hfail) (.inr hfail)
  | binop hs =>
    refine keep _ (fun c regs m regs1 m1 h => ?_) (opRev_binop hinj ho hs)
    simp only [execOp] at h
    split at h
    · split at h
      · simp only [Interp.ok.injEq, Prod.mk.injEq] at h; exact h.2.symm
      · exact absurd h binopFail_ne_ok
    · cases h
  | icmp hs =>
    rename_i r pred w a b
    obtain ⟨hta, htb⟩ := hicmp o r pred w a b (.icmp hs)
    refine keep _ (fun c regs m regs1 m1 h => ?_) (opRev_icmp hinj ho hs (hiw w) hta htb)
    simp only [execOp] at h
    split at h
    · simp only [Interp.ok.injEq, Prod.mk.injEq] at h; exact h.2.symm
    · cases h
  | cast hres hop hrt hcase =>
    rename_i r op a src dst
    refine keep _ (fun c regs m regs1 m1 h => ?_)
      (opRev_cast hinj ho hres hop hrt hcase hiw (hcast o r op src dst a (.cast hres hop hrt hcase)))
    simp only [execOp] at h
    split at h
    · split at h
      · simp only [Interp.ok.injEq, Prod.mk.injEq] at h; exact h.2.symm
      · cases h
    · cases h
  | gep hty hres hop hrt hptr hel hidx hoff =>
    refine keep _ (fun c regs m regs1 m1 h => ?_) (opRev_gep hinj ho hty hres hop hrt hptr hel hidx hoff)
    simp only [execOp] at h
    split at h
    · simp only [Interp.ok.injEq, Prod.mk.injEq] at h; exact h.2.symm
    · cases h
  | load hty hres hop hrt hal hcon =>
    rename_i r pp ty w
    have hconf : ∀ (m : MemoryState) (q : Pointer) (v : RuntimeValue), m.llvmLoad q (T ty) = .ok v →
        v.Conforms (T ty) := by
      rcases hcon with ⟨sg, hsg⟩ | ⟨pa, hpa⟩
      · exact fun m q v hv => llvmLoad_conforms_int hsg hv
      · exact fun m q v hv => llvmLoad_conforms_ptr hpa hv
    refine keep _ (fun c regs m regs1 m1 h => ?_) (opRev_load hinj ho hty hres hop hrt hal hconf)
    simp only [execOp] at h
    split at h
    · obtain ⟨v, -, h⟩ := Interp.bind_eq_ok h
      simp only [Interp.pure_eq, Interp.ok.injEq, Prod.mk.injEq] at h; exact h.2.symm
    · cases h
    · cases h
  | store hty hnres hop hal =>
    refine keepG _ (fun c regs m regs1 m1 h hg => ?_) (opRev_store hinj ho hty hnres hop hal)
    simp only [execOp] at h
    split at h
    · obtain ⟨m2, hs, h⟩ := Interp.bind_eq_ok h
      simp only [Interp.pure_eq, Interp.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      obtain ⟨h1, h2, -⟩ := MemoryState.llvmStore_objects hs
      unfold GlobalsOK; rw [h1, h2]; exact hg
    · cases h
    · cases h
  | gepDyn a b c' d e f g' => exact hobl o ho _ (.gepDyn a b c' d e f g') (.inl id)
  | alloca a b c' d e f => exact hobl o ho _ (.alloca a b c' d e f) (.inl id)
  | memcpy a b c' => exact hobl o ho _ (.memcpy a b c') (.inl id)
  | callInd a b c' d e => exact hobl o ho _ (.callInd a b c' d e) (.inl id)

/-- The converse link of a shaped terminator, for `return` (its operand's type is the result
type) and `br` (to a block of the function); the other terminators are the premise `hobl`. -/
theorem termRev_of_shaped {g : CallOracle} {T : MTy → TypeAttr} {fn : MFunc} {vm : VMap}
    {ptr : String → Option BlockPtr}
    (hret : ∀ (o : OperationPtr) v ty, TermShaped (vctx := vctx) vm ptr o (.ret (v, ty)) →
      ∀ p, vm v = some p → p.getType! vctx.raw = T fn.ret)
    (hbr : ∀ (b : MBlock), b ∈ fn.blocks → ∀ l args, b.term = .br l args →
      ∃ b', blockOf fn.blocks l = some b')
    (hcb : ∀ (b : MBlock), b ∈ fn.blocks → ∀ c t f, b.term = .condBr c t [] f [] →
      (∃ b', blockOf fn.blocks t = some b') ∧ ∃ b', blockOf fn.blocks f = some b')
    (hiw : ∀ w, IsIntTy (T (.i w)) w)
    (hsw : ∀ (o : OperationPtr) (b : MBlock), b ∈ fn.blocks → ∀ v w d cs,
      b.term = .switch v (.i w) d cs → TermShaped (vctx := vctx) vm ptr o b.term →
      (∀ p, vm v = some p → p.getType! vctx.raw = T (.i w)) ∧
        (∃ b', blockOf fn.blocks d = some b') ∧ ∀ c ∈ cs, ∃ b', blockOf fn.blocks c.2 = some b')
    (hobl : ∀ o (ho : o.InBounds vctx.raw) (b : MBlock), b ∈ fn.blocks →
      TermShaped (vctx := vctx) vm ptr o b.term → ¬ ProvedTerm b.term →
      TermRev (vctx := vctx) g (RegsRelI GlobalsOK vm) fn.blocks ptr
        (fun rv => rv.Conforms (T fn.ret)) o ho b.term) :
    ∀ o (ho : o.InBounds vctx.raw) (b : MBlock), b ∈ fn.blocks →
      TermShaped (vctx := vctx) vm ptr o b.term →
      TermRev (vctx := vctx) g (RegsRelI GlobalsOK vm) fn.blocks ptr
        (fun rv => rv.Conforms (T fn.ret)) o ho b.term := by
  intro o ho b hb h
  cases ht : b.term with
  | ret vt =>
    obtain ⟨v, ty⟩ := vt
    rw [ht] at h
    obtain ⟨h1, h2, h3⟩ := h
    refine TermRev.inv (termRev_ret ho h1 h2 h3 fun p w hp hw => ?_) GlobalsOK
    rw [hret o v ty ⟨h1, h2, h3⟩ p hp] at hw; exact hw
  | br l args =>
    rw [ht] at h
    obtain ⟨h1, h2, h3, β, hs, hp, hty⟩ := h
    exact TermRev.inv (termRev_br ho h1 h2 h3 hs hp hty (hbr b hb l args ht)) GlobalsOK
  | condBr c t ta e ea =>
    rw [ht] at h
    match ta, ea, h with
    | [], [], h =>
      obtain ⟨h1, h2, h3, βt, βf, hs, hpt, hpf, hseg⟩ := h
      obtain ⟨hbt, hbf⟩ := hcb b hb c t e ht
      exact TermRev.inv (termRev_condBr ho h1 h2 h3 hs hpt hpf hseg hbt hbf) GlobalsOK
    | _ :: _, _, h => exact h.elim
    | [], _ :: _, h => exact h.elim
  | switch v ty d cs =>
    cases ty with
    | i w =>
      obtain ⟨htv, htd, htc⟩ := hsw o b hb v w d cs ht h
      rw [ht] at h
      obtain ⟨h1, h2, h3, βd, βs, hs, hpd, hlen, hps, hseg, hsegs, hcv, hkeys⟩ := h
      exact TermRev.inv (termRev_switch ho h1 h2 h3 hs hpd hlen hps hseg hsegs hcv hkeys (hiw w) htv
        ⟨htd, htc⟩) GlobalsOK
    | ptr => rw [ht] at h; exact h.elim
  | unreachable =>
    have := hobl o ho b hb h (by rw [ht]; exact id)
    rw [ht] at this; exact this

theorem empty_getVar? (p : ValuePtr) : (VariableState.empty vctx).getVar? p = none := by
  simp [VariableState.getVar?, VariableState.empty]

/-- **`FuncRevC` from the shapes of the parsed function** (`FuncShapedC`, which pure-veir's
checker `shapesB` gives), the types of the operands of direct calls and of `return`, the targets
of `br`, and the obligations of the constructs not in `ProvedOp`/`ProvedTerm`. -/
theorem funcRevC_of_shapedC {M : ModuleEnv vctx} {T : MTy → TypeAttr} {fns : List MFunc}
    {ty : ByteArray → Option MTy} {fn : MFunc} (hsh : FuncShapedC M T ty fn)
    (hrtG : ∀ s t a m r, rtTy s = some t → interpretSym M s a m = .ok r → GPres m r.1)
    (hargs : ∀ (c : CallOracle) (vm : VMap) (o : OperationPtr) r rty f args,
      OpShaped (vctx := vctx) T c vm o (.call r rty f args) →
      ∀ fn', fns.find? (fun fn => sym fn.name == sym f) = some fn' →
      ∀ (st : InterpreterState vctx) vals, st.variables.getOperandValues o = some vals →
        ArgsFitM T fn' vals)
    (hret : ∀ (vm : VMap) (ptr : String → Option BlockPtr) (o : OperationPtr) v ty',
      TermShaped (vctx := vctx) vm ptr o (.ret (v, ty')) →
      ∀ p, vm v = some p → p.getType! vctx.raw = T fn.ret)
    (hbr : ∀ (b : MBlock), b ∈ fn.blocks → ∀ l args, b.term = .br l args →
      ∃ b', blockOf fn.blocks l = some b')
    (hcb : ∀ (b : MBlock), b ∈ fn.blocks → ∀ c t f, b.term = .condBr c t [] f [] →
      (∃ b', blockOf fn.blocks t = some b') ∧ ∃ b', blockOf fn.blocks f = some b')
    (hiw : ∀ w, IsIntTy (T (.i w)) w)
    (hicmp : ∀ (c : CallOracle) (vm : VMap) (o : OperationPtr) r pred w a b,
      OpShaped (vctx := vctx) T c vm o (.icmp r pred (.i w) a b) →
      (∀ p, vm a = some p → p.getType! vctx.raw = T (.i w)) ∧
        ∀ p, vm b = some p → p.getType! vctx.raw = T (.i w))
    (hcast : ∀ (c : CallOracle) (vm : VMap) (o : OperationPtr) r op src dst a,
      OpShaped (vctx := vctx) T c vm o (.cast r op src dst a) →
      ∀ p, vm a = some p → p.getType! vctx.raw = T src)
    (hsw : ∀ (vm : VMap) (ptr : String → Option BlockPtr) (o : OperationPtr) (b : MBlock),
      b ∈ fn.blocks → ∀ v w d cs,
      b.term = .switch v (.i w) d cs → TermShaped (vctx := vctx) vm ptr o b.term →
      (∀ p, vm v = some p → p.getType! vctx.raw = T (.i w)) ∧
        (∃ b', blockOf fn.blocks d = some b') ∧ ∀ c ∈ cs, ∃ b', blockOf fn.blocks c.2 = some b')
    (hoblO : ∀ (g : CallOracle), (∀ s a m, g s a m ⊑ interpretSym M s a m) →
      ReachOk (KnotG T fns) (knotCall2SE T (interpretSym M) fns) g →
      ∀ (c : CallOracle) (vm : VMap), vm.Inj → ∀ o (ho : o.InBounds vctx.raw) mop,
      OpShaped (vctx := vctx) T c vm o mop →
      (¬ ProvedOp mop ∨ ∀ regs m regs1 m1, execOp T c mop (regs, m) ≠ .ok (regs1, m1)) →
      OpRev (vctx := vctx) g (knotCall2SE T (interpretSym M) fns) T (RegsRelI GlobalsOK vm) o ho mop)
    (hoblT : ∀ (g : CallOracle), (∀ s a m, g s a m ⊑ interpretSym M s a m) →
      ∀ (vm : VMap) (ptr : String → Option BlockPtr) o (ho : o.InBounds vctx.raw) (b : MBlock),
      b ∈ fn.blocks → TermShaped (vctx := vctx) vm ptr o b.term → ¬ ProvedTerm b.term →
      TermRev (vctx := vctx) g (RegsRelI GlobalsOK vm) fn.blocks ptr
        (fun rv => rv.Conforms (T fn.ret)) o ho b.term) :
    FuncRevC M T fns fn := by
  obtain ⟨vm, ptr, f, b0, more, β0, hinj, hbs, hf, hreg, hb, hp0, h0, hfirst, hrel0, hty⟩ := hsh
  refine ⟨vm, ptr, f, b0, more, β0, hf, hreg, hb, hp0, h0, hfirst, fun m hm => ?_,
    fun args hfit => argsFit_entry_of_types hty args hfit, fun g hle hR => ?_⟩
  · refine ⟨⟨hrel0 m, fun s p v _ hv => ?_⟩, hm⟩
    simp only [empty_getVar?] at hv
    cases hv
  · have hInvK : ∀ k s a m r, GlobalsOK m → knotCall2SE T (interpretSym M) fns k s a m = .ok r →
        GlobalsOK r.1 :=
      fun k s a m r hm h => globalsOK_of_gpres hm (knot_gpres hrtG k s a m r h)
    exact blockOpsRev_of_shapedA hinj (hbs _ (mask_conforms M T ty))
      (opRev_of_shaped hR hInvK hinj (hargs _ vm) hiw (hicmp _ vm) (hcast _ vm)
        (hoblO g hle hR _ vm hinj))
      (termRev_of_shaped (hret vm ptr) hbr hcb hiw (hsw vm ptr) (hoblT g hle vm ptr))

end PureVeir.Proof
