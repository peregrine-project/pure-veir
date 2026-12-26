module

public import PureVeir.Proof.RcFree.JointLink
import all Veir.Interpreter.Memory

/-!
# The counted emitter with VeIR's number runtime, for numbers of any size

The run theorems with the runtime of VeIR functions (`moduleFull M T F`): no hypothesis on
an entry point is left. Of the runtime they assume the computed shapes of its functions in `M`
(`runtimeShapesB`, `glShapesB`) and the arithmetic kernels (`KernelRuns`, `KernelNLA`), as
`Mpn.pure_veir_correctNSR_runtime` does. The start memory has no live object of a deeper frame (`NLA`);
the memory of a module has none (`nla_ofModule`).

`rcBig_link` is `RcMain.Free.big_link`, from the run theorem of `RcFree`; `rcBig_interp` and `rcBig_module`
follow from it. The runtime and the result `RunBig` are in `BigRt.lean`.
-/

@[expose] public section

namespace PureVeir.Proof.RcBig.RcLink

open PureVeir.Proof.RcLink PureVeir.Proof.Mpn
open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler Veir Veir.Data PureVeir.Proof
open PureVeir.Proof.RcMain PureVeir.Proof.RcBig.RcMain

variable {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {T : MTy → TypeAttr}
  {ds : List (Decl .impure)} {Cs Bs : List Name}

/-- **Every run of the emitted `root` with VeIR's runtime fails or returns the number `k`**, for `k` and
    all intermediate numbers of any size; a run that returns is the run of VeIR's interpreter. -/
theorem rcBig_link (hT : TOK T) (hM : RcHandlers M)
    (hrun : runtimeShapesB M T = true) (hglf : glShapesB M T = true)
    (hK : KernelRuns (interpretSym M)) (hKn : KernelNLA (interpretSym M))
    (h : rcFragB ds Cs Bs = true) (hcomp : compB ds = true) (htag : tagsNB ds = true)
    (hty : rcTypB ds Cs Bs = true) (hsh : rcShapesB M T ds Cs Bs = true) {root : Name}
    (hroot : root ∈ ds.map (·.name)) (har : arC ds root = 0) {n₀ k : Nat}
    (hev : callDecl (progC ds) n₀ root [] = .ok (.num k))
    (hcost : costF (progC ds) root [] < 2 ^ 32) {m : MemoryState} (hinv : HeapInv m)
    (hgl : GlobalsOK m) (hnla : NLA m) (F fi fuel n : Nat) :
    OkOrFail (knotBig M T F fi (fueled fuel (tableC ds Cs Bs)) n (sym (mangle (nameStr root))) #[] m)
      (RunBig k) ∧
    ∀ r, knotBig M T F fi (fueled fuel (tableC ds Cs Bs)) n (sym (mangle (nameStr root))) #[] m = .ok r →
      interpretSym M (sym (mangle (nameStr root))) #[] m = .ok r ∧ RunBig k r :=
  RcMain.Free.big_link hT hM hrun hglf hK hKn h hcomp htag hty hsh hroot har hev hcost hinv hgl hnla F fi fuel n

/-- **The run theorem for numbers of any size, on the interpreter**: VeIR's run of the parsed module
    returns the number `k`, or the model fails at every fuel and level. -/
theorem rcBig_interp (hT : TOK T) (hM : RcHandlers M)
    (hrun : runtimeShapesB M T = true) (hglf : glShapesB M T = true)
    (hK : KernelRuns (interpretSym M)) (hKn : KernelNLA (interpretSym M))
    (h : rcFragB ds Cs Bs = true) (hcomp : compB ds = true) (htag : tagsNB ds = true)
    (hty : rcTypB ds Cs Bs = true) (hsh : rcShapesB M T ds Cs Bs = true) {root : Name}
    (hroot : root ∈ ds.map (·.name)) (har : arC ds root = 0) {n₀ k : Nat}
    (hev : callDecl (progC ds) n₀ root [] = .ok (.num k))
    (hcost : costF (progC ds) root [] < 2 ^ 32) {m : MemoryState} (hinv : HeapInv m)
    (hgl : GlobalsOK m) (hnla : NLA m) :
    (∃ r, interpretSym M (sym (mangle (nameStr root))) #[] m = .ok r ∧ RunBig k r) ∨
    ∀ F fi fuel n, ∃ op, knotBig M T F fi (fueled fuel (tableC ds Cs Bs)) n
      (sym (mangle (nameStr root))) #[] m = .fail op := by
  have key := fun F fi fuel n => rcBig_link hT hM hrun hglf hK hKn h hcomp htag hty hsh hroot har hev
    hcost hinv hgl hnla F fi fuel n
  by_cases hex : ∃ F fi fuel n r, knotBig M T F fi (fueled fuel (tableC ds Cs Bs)) n
      (sym (mangle (nameStr root))) #[] m = .ok r
  · obtain ⟨F, fi, fuel, n, r, hr⟩ := hex
    exact .inl ⟨r, (key F fi fuel n).2 r hr⟩
  · refine .inr fun F fi fuel n => ?_
    rcases (key F fi fuel n).1 with hf | ⟨a, ha, -⟩
    · exact hf
    · exact absurd ⟨F, fi, fuel, n, a, ha⟩ hex

/-- **The run theorem for the module that `compileProgRC` emits**, linked with the runtime. -/
theorem rcBig_module (hT : TOK T) (hM : RcHandlers M)
    (hrun : runtimeShapesB M T = true) (hglf : glShapesB M T = true)
    (hK : KernelRuns (interpretSym M)) (hKn : KernelNLA (interpretSym M))
    (h : rcFragB ds Cs Bs = true) (hcomp : compB ds = true) (htag : tagsNB ds = true)
    (hty : rcTypB ds Cs Bs = true) {root : Name} {C : Compiled}
    (_hC : compileProgRC (progC ds) [root] = .ok C) (hmod : rcModB ds Cs Bs C = true)
    (hsh : modShapesB M T ds Cs Bs C = true)
    (hroot : root ∈ ds.map (·.name)) (har : arC ds root = 0) {n₀ k : Nat}
    (hev : callDecl (progC ds) n₀ root [] = .ok (.num k))
    (hcost : costF (progC ds) root [] < 2 ^ 32) {m : MemoryState} (hinv : HeapInv m)
    (hgl : GlobalsOK m) (hnla : NLA m) :
    (∃ r, interpretSym M (sym (mangle (nameStr root))) #[] m = .ok r ∧ RunBig k r) ∨
    ∀ F fi fuel n, ∃ op, knotBig M T F fi (fueled fuel (tableC ds Cs Bs)) n
      (sym (mangle (nameStr root))) #[] m = .fail op :=
  rcBig_interp hT hM hrun hglf hK hKn h hcomp htag hty (rcShapesB_of_module hmod hsh) hroot har hev
    hcost hinv hgl hnla

end PureVeir.Proof.RcBig.RcLink
