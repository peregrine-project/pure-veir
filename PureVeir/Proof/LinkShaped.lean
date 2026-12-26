module

public import PureVeir.Proof.OpLink

/-!
# The link of an emitted function from its shapes

`FuncShaped M T fn` collects the premises of the control-flow simulation `funcLinkCFG_of_shaped` for one function:
an injective name-to-value map, the shapes of the blocks of the parsed function (`BlocksShapedA`:
the arguments of each block by their structural facts, the chain of operations and the
terminator), the function operation of the symbol, its body's first block, and the types of the
entry block's arguments. `funcLinkCFG_of_funcShaped` turns it into `FuncLinkCFG`, the hypothesis
`link` of `MainHyps`.

What `FuncShaped` asks of the parsed module is checked, function by function, by `#veir_shapes`
(the control-flow simulation development, extended in the whole-program development to require the attribute `alignment = 1`), with one exception: the `call`
clause of `OpShaped` asks that the results of the callee, as VeIR's `interpretSym` computes them,
conform to the declared result type. That is a property of VeIR's interpreter (a returned value
is the value of a `return` operand, which conforms to the function's result type by the
verifier and `VariableState.getVar?_conforms`), not of the printed text, and it is not proved
here.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

/-- The premises of `funcLinkCFG_of_shaped` for the function `fn`. -/
def FuncShaped {vctx : WfIRContext OpCode} (M : ModuleEnv vctx) (T : MTy → TypeAttr) (fn : MFunc) :
    Prop :=
  ∃ (vm : VMap) (ptr : String → Option BlockPtr)
    (f : {op : OperationPtr // op.InBounds vctx.raw ∧ (FunctionOp.of? op vctx.raw).isSome})
    (b0 : MBlock) (more : List MBlock) (β0 : BlockPtr),
    vm.Inj ∧ BlocksShapedA (vctx := vctx) T (interpretSym M) vm fn.blocks ptr ∧
    M.functions[sym fn.name]? = some f ∧ f.1.getNumRegions vctx.raw f.2.1 = 1 ∧
    fn.blocks = b0 :: more ∧ ptr b0.label = some β0 ∧ β0.InBounds vctx.raw ∧
    ((ModuleEnv.funcOp f).getFunctionBody!).getFirstBlock! vctx.raw = some β0 ∧
    (∀ m : MemoryState,
      RegsRel vm (fun _ => none) ⟨VariableState.empty vctx, { m with depth := m.depth + 1 }⟩) ∧
    (∀ j (h : j < fn.params.length),
      (ValuePtr.blockArgument (β0.getArgument j)).getType! vctx.raw = T fn.params[j])

/-- The link of a function from its shapes. -/
theorem funcLinkCFG_of_funcShaped {vctx : WfIRContext OpCode} {M : ModuleEnv vctx}
    {T : MTy → TypeAttr} {fn : MFunc} (h : FuncShaped M T fn) : FuncLinkCFG M T fn := by
  obtain ⟨vm, ptr, f, b0, more, β0, hinj, hbs, hf, hreg, hb, hp0, h0, hfirst, hrel0, hty⟩ := h
  exact funcLinkCFG_of_shaped hinj (blocksShaped_of_argsAre hinj hbs) hf hreg hb hp0 h0 hfirst hrel0
    (fun args hfit => argsFit_entry_of_types hty args hfit)

end PureVeir.Proof
