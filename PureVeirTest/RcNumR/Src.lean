import PureVeirTest.RcRlink.CntTerm
import PureVeirTest.Harness

/-!
# The command `lcnf_of`

The same as `decls_of` of `PureVeirTest/RcNumAlloc/Hash.lean`, without the imports of that file, which need
`PureVeirTest/RcEval/Ex.lean`.
-/

open Lean Meta Elab Command Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler
open PureVeirTest.RcMain

namespace PureVeirTest.RcNumR

/-- `lcnf_of f x`: `x` is the λpure of `f` and the declarations it uses, by a replay of Lean's compiler. It fails if
    a declaration is not replayed. -/
elab "lcnf_of " n:ident x:ident : command => liftTermElabM do
  let (ds, m, bad) ← lambdaPureOf (← realizeGlobalConstNoOverload n)
  let miss := m.foldl (fun l k _ => if ds.any (·.name == k) then l else k :: l) []
  unless bad.isEmpty && miss.isEmpty do throwError "missing declarations: {miss}, {bad.size}"
  match PureVeirTest.RcRlink.Term.srcE (ds.toList.map fun d => { d with levelParams := [], inlineAttr? := none }) with
  | .ok e =>
    let ty := mkApp (.const ``List [.zero]) (mkApp (.const ``Decl []) (.const ``Purity.impure []))
    let nm := (← getCurrNamespace) ++ x.getId
    addAndCompile (.defnDecl (mkDefinitionValEx nm [] ty e (.regular 0) .safe [nm]))
  | .error e => throwError e

end PureVeirTest.RcNumR
