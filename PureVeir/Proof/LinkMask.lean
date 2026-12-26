module

public import PureVeir.Proof.LinkShaped
public import PureVeir.Proof.Knot
import all Veir.Interpreter.Memory.Allocation

/-!
# The link without the conformance of VeIR's call results

The control-flow simulation link (`FuncLinkCFG`, from `FuncShaped`) runs the model and VeIR with one oracle,
`interpretSym M`, and its `call` shape asks that the results of `interpretSym M` at the callee
conform to the declared result type: a property of VeIR's interpreter. Here the link is run with
the oracle `maskOracle M T ty`, which is `interpretSym M` except that a result not conforming to
the type `ty s` of the symbol becomes `ub none`. That oracle is below `interpretSym M` in VeIR's
order (`mask_le`), so a VeIR run with it that returns is VeIR's run with `interpretSym M`
(VeIR's `interpretBlockCFG_rel`), and its results conform by construction. The shapes are then
asked for every oracle whose results conform to `ty` (`FuncShapedC`): a statement about the
parsed module alone, which `#veir_shapes` checks together with the agreement of `ty` with the
result types of the call operations.

The model's oracle must then return only conforming results: `knotCallC` is `knotCall` with that
check on the results of the emitted functions (`pgAlloc` returns a pointer).
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

/-- The results `rs` conform to the type `t`. -/
def RsConform (T : MTy → TypeAttr) (t : MTy) (rs : Array RuntimeValue) : Prop :=
  ∀ rv ∈ rs.toList, rv.Conforms (T t)

/-- The results of `c` at the symbols that `ty` types conform to those types. -/
def OracleConforms (T : MTy → TypeAttr) (ty : ByteArray → Option MTy) (c : CallOracle) : Prop :=
  ∀ s t a m m' rs, ty s = some t → c s a m = .ok (m', rs) → RsConform T t rs

open Classical in
/-- `interpretSym M` with non-conforming results replaced by `ub none`. -/
noncomputable def maskOracle {vctx : WfIRContext OpCode} (M : ModuleEnv vctx) (T : MTy → TypeAttr)
    (ty : ByteArray → Option MTy) : CallOracle := fun s a m =>
  match interpretSym M s a m with
  | .ok (m', rs) => if ∀ t, ty s = some t → RsConform T t rs then .ok (m', rs) else .ub none
  | x => x

theorem mask_le {vctx : WfIRContext OpCode} (M : ModuleEnv vctx) (T : MTy → TypeAttr)
    (ty : ByteArray → Option MTy) :
    ∀ s a m, Lean.Order.PartialOrder.rel (maskOracle M T ty s a m) (interpretSym M s a m) := by
  intro s a m
  apply Interp.rel_iff.mpr
  unfold maskOracle
  cases hI : interpretSym M s a m with
  | ok v =>
    obtain ⟨m', rs⟩ := v
    simp only
    split
    · exact .inr rfl
    · exact .inl rfl
  | ub op => exact .inr rfl
  | fail op => exact .inr rfl

theorem mask_conforms {vctx : WfIRContext OpCode} (M : ModuleEnv vctx) (T : MTy → TypeAttr)
    (ty : ByteArray → Option MTy) : OracleConforms T ty (maskOracle M T ty) := by
  intro s t a m m' rs hty h
  unfold maskOracle at h
  cases hI : interpretSym M s a m with
  | ok v =>
    obtain ⟨m1, rs1⟩ := v
    rw [hI] at h
    simp only at h
    split at h
    · rename_i hc; cases h; exact hc t hty
    · cases h
  | ub op => rw [hI] at h; cases h
  | fail op => rw [hI] at h; cases h

/-- The shapes of the parsed function `fn`, for every oracle whose results conform to `ty`
    (the control-flow simulation `FuncShaped` with the oracle quantified). -/
def FuncShapedC {vctx : WfIRContext OpCode} (M : ModuleEnv vctx) (T : MTy → TypeAttr)
    (ty : ByteArray → Option MTy) (fn : MFunc) : Prop :=
  ∃ (vm : VMap) (ptr : String → Option BlockPtr)
    (f : {op : OperationPtr // op.InBounds vctx.raw ∧ (FunctionOp.of? op vctx.raw).isSome})
    (b0 : MBlock) (more : List MBlock) (β0 : BlockPtr),
    vm.Inj ∧ (∀ c, OracleConforms T ty c → BlocksShapedA (vctx := vctx) T c vm fn.blocks ptr) ∧
    M.functions[sym fn.name]? = some f ∧ f.1.getNumRegions vctx.raw f.2.1 = 1 ∧
    fn.blocks = b0 :: more ∧ ptr b0.label = some β0 ∧ β0.InBounds vctx.raw ∧
    ((ModuleEnv.funcOp f).getFunctionBody!).getFirstBlock! vctx.raw = some β0 ∧
    (∀ m : MemoryState,
      RegsRel vm (fun _ => none) ⟨VariableState.empty vctx, { m with depth := m.depth + 1 }⟩) ∧
    (∀ j (h : j < fn.params.length),
      (ValuePtr.blockArgument (β0.getArgument j)).getType! vctx.raw = T fn.params[j])

/-- The link of a function for model runs with the masked oracle. -/
def FuncLinkMask {vctx : WfIRContext OpCode} (M : ModuleEnv vctx) (T : MTy → TypeAttr)
    (ty : ByteArray → Option MTy) (fn : MFunc) : Prop :=
  ∀ args m f r, ArgsFitM T fn args → runFuncCFG T (maskOracle M T ty) f fn args m = .ok r →
    interpretSym M (sym fn.name) args m = .ok r

theorem funcLinkMask_of_shaped {vctx : WfIRContext OpCode} {M : ModuleEnv vctx}
    {T : MTy → TypeAttr} {ty : ByteArray → Option MTy} {fn : MFunc} (h : FuncShapedC M T ty fn) :
    FuncLinkMask M T ty fn := by
  obtain ⟨vm, ptr, f, b0, more, β0, hinj, hbs, hf, hreg, hb, hp0, h0, hfirst, hrel0, hty⟩ := h
  have hbl := blockLink_of_ops (blockOpsLink_of_shaped hinj
    (blocksShaped_of_argsAre hinj (hbs _ (mask_conforms M T ty))))
  have hen : EntryLink M T fn ptr (RegsRel vm) := entryLink_of_function hf hreg hb hp0 h0 hfirst
    hrel0 (fun args hfit => argsFit_entry_of_types hty args hfit)
  intro args m fu r hfitm hrun
  obtain ⟨b0', more', hbs', β0', hp0', h0', hent⟩ := hen
  obtain ⟨hfit0, st0, hm0, hrel0', heq⟩ := hent args m hfitm
  unfold runFuncCFG at hrun
  rw [hbs'] at hrun
  simp only at hrun
  cases hba : bindArgs b0'.args args.toList with
  | none => rw [hba] at hrun; cases hrun
  | some regs =>
    rw [hba] at hrun
    simp only at hrun
    obtain ⟨⟨rv, m'⟩, hr, hret⟩ := Interp.bind_eq_ok hrun
    cases hret
    have hb0 : blockOf fn.blocks b0'.label = some b0' := by
      rw [hbs']; simp [blockOf]
    rw [bindArgs_eq_bindInto] at hba
    obtain ⟨st', hcfg, hm'⟩ := interpretBlockCFG_of_runFrom hbl fu b0'.label b0' β0' h0' (fun _ => none) st0
      args.toList regs (rv, m') hb0 hp0' hrel0' hfit0 hba (by rw [hm0, hbs']; exact hr)
    simp only [Array.toArray_toList] at hcfg
    have hup := interpretBlockCFG_rel (mask_le M T ty) β0' args st0 h0'
    rw [hcfg] at hup
    rcases Interp.rel_iff.mp hup with hub | heq'
    · cases hub
    · rw [heq, ← heq']
      simp only [Interp.bind_ok]
      rw [hm']

/-! ## The model with checked results -/

/-- The result types the masked oracle checks: `pg_alloc` returns a pointer, an emitted function
    the result type it declares. -/
def tyOf (fns : List MFunc) (s : ByteArray) : Option MTy :=
  if s = sym "pg_alloc" then some .ptr else (fns.find? (fun fn => sym fn.name == s)).map (·.ret)

theorem pgAlloc_conforms {T : MTy → TypeAttr} {pa : LLVM.PointerType}
    (hT : (T .ptr).val = .llvmPointerType pa) {a : Array RuntimeValue} {m m' : MemoryState}
    {rs : Array RuntimeValue} (h : pgAlloc a m = .ok (m', rs)) : RsConform T .ptr rs := by
  unfold pgAlloc at h
  split at h
  · obtain ⟨⟨m1, p⟩, h1, h2⟩ := Interp.bind_eq_ok h
    cases h2
    intro rv hrv
    simp at hrv; subst hrv
    exact conforms_addrT hT _
  · cases h
  · cases h

open Classical in
/-- `knotCall` that returns the result of an emitted function only when it conforms to the
    function's result type. -/
noncomputable def knotCallC (T : MTy → TypeAttr) (R : RtCtx) (Pg : IProg) (fns : List MFunc) :
    Nat → CallOracle
  | 0 => fun s a m => if s = sym "pg_alloc" then pgAlloc a m else .fail none
  | k + 1 => fun s a m =>
    if s = sym "pg_alloc" then pgAlloc a m else
    match fns.find? (fun fn => sym fn.name == s) with
    | some fn =>
      if CallGuard T R Pg fn s a m then
        match runFuncCFG T (knotCallC T R Pg fns k) k fn a m with
        | .ok (m', rs) => if RsConform T fn.ret rs then .ok (m', rs) else .fail none
        | x => x
      else .fail none
    | none => .fail none

theorem knotCallC_alloc (T : MTy → TypeAttr) (R : RtCtx) (Pg : IProg) (fns : List MFunc)
    (k : Nat) : ∀ a m, knotCallC T R Pg fns k (sym "pg_alloc") a m = pgAlloc a m := by
  intro a m; cases k <;> simp [knotCallC]

/-- A result of `knotCallC` is a result of the masked oracle, given the masked link of each
    emitted function. -/
theorem knotCallC_le_mask {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {T : MTy → TypeAttr}
    {R : RtCtx} {Pg : IProg} {fns : List MFunc} {pa : LLVM.PointerType}
    (hT : (T .ptr).val = .llvmPointerType pa)
    (hcall : ∀ a m, interpretSym M (sym "pg_alloc") a m = pgAlloc a m)
    (hlink : ∀ fn ∈ fns, FuncLinkMask M T (tyOf fns) fn) :
    ∀ k, OracleLe (knotCallC T R Pg fns k) (maskOracle M T (tyOf fns)) := by
  have halloc : ∀ a m r, pgAlloc a m = .ok r → maskOracle M T (tyOf fns) (sym "pg_alloc") a m = .ok r := by
    intro a m r h
    obtain ⟨m', rs⟩ := r
    unfold maskOracle
    rw [hcall, h]
    simp only
    rw [if_pos]
    intro t ht
    simp only [tyOf, ite_true, Option.some.injEq] at ht
    subst ht
    exact pgAlloc_conforms hT h
  intro k
  induction k with
  | zero =>
    intro s a m r h
    simp only [knotCallC] at h
    split at h
    · rename_i hs; subst hs; exact halloc a m r h
    · cases h
  | succ k ih =>
    intro s a m r h
    simp only [knotCallC] at h
    split at h
    · rename_i hs; subst hs; exact halloc a m r h
    · rename_i hs
      split at h
      · rename_i fn hfn
        obtain ⟨hmem, hp⟩ := find?_some_mem hfn
        simp only [beq_iff_eq] at hp
        split at h
        · rename_i hg
          cases hrun : runFuncCFG T (knotCallC T R Pg fns k) k fn a m with
          | ok v =>
            obtain ⟨m', rs⟩ := v
            rw [hrun] at h
            simp only at h
            split at h
            · rename_i hc
              cases h
              have hI := hlink fn hmem a m k (m', rs) hg.2.1 (runFuncCFG_le ih k fn a m _ hrun)
              unfold maskOracle
              rw [← hp, hI]
              simp only
              rw [if_pos]
              intro t ht
              simp only [tyOf, hp, hs, ite_false, hfn, Option.map_some, Option.some.injEq] at ht
              subst ht; exact hc
            · cases h
          | ub op => rw [hrun] at h; cases h
          | fail op => rw [hrun] at h; cases h
        · cases h
      · cases h

end PureVeir.Proof
