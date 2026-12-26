module

public import PureVeir.Proof.SimDeclCfgT
public import PureVeir.Proof.RCView

/-!
# A declaration with `inc`/`dec` on the persistent route

`compileDecl_rc_correct`: the control-flow simulation per-declaration theorem (`compileDecl_cfg_correctT`) for a body
in the fragment with `inc`/`dec` (`CodeOKB true`), for an oracle that runs the emitted `pg_inc` and
`pg_dec` (`incFnLit`, `decFnLit`) at their symbols, without runtime number objects. The premise
`RCNop` of the simulation is discharged by `rcNop_of_lits`. The declarations of the pass's output
satisfy the fragment premises (`PureVeirTest/RCNonVacuity.lean`, `rec_rc_codeOK`), and the pass
changes no value (`RCPass.evalDecl_rcProg`).
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {T : MTy → TypeAttr} {call : CallOracle}

theorem compileDecl_rc_correct {N : Bool} {R : RtCtx} [NoKinds R] {Pg : IProg} {pa : LLVM.PointerType}
    (hT : (T .ptr).val = .llvmPointerType pa)
    (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m)
    (hnat : R.nat = NatRep.none) (fi : Nat)
    (hinc : ∀ a m, call (sym "pg_inc") a m = runFuncCFG T call (fi + 4) incFnLit a m)
    (hdec : ∀ a m, call (sym "pg_dec") a m = runFuncCFG T call (fi + 4) decFnLit a m)
    {sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg⟩)
    {sg64 : IntegerType.Signedness} (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {sg32 : IntegerType.Signedness} (hT32 : (T (.i 32)).val = .integerType ⟨32, sg32⟩)
    {ms ms' : ModState} {d : Decl .impure} {fn : MFunc} {body : Code .impure}
    (hbody : d.value = .code body) {Γ : Ctx} {rt : RTy} {Δ : FVarId → Option (List RTy)}
    (hC : CodeOKB true R Pg none Δ rt Γ body) {tys : List RTy}
    (hΓp : ∀ j (h1 : j < d.params.size) (h2 : j < tys.length), Γ d.params[j].fvarId = some tys[j])
    (hself : hasSelfTail d.name body = false)
    (htys : d.params.toList.mapM (fun p => rtyOf p.type) = .ok tys) (hr : rtyOf d.type = .ok rt)
    (hc : Compiler.compileDecl Pg ms d N = .ok (fn, ms'))
    {vs : List IVal} {args : List RuntimeValue} {m : MemoryState} {w : IVal} {kf : Nat}
    (hlen : vs.length = d.params.size) (hargs : args.length = d.params.size)
    (hrel : ∀ j (h1 : j < vs.length) (h2 : j < args.length) (h3 : j < tys.length),
      Rv R m tys[j] vs[j] args[j])
    (hinv : HeapInv m)
    (hsrc : evalCode Pg kf (bindParams [] (declParams d) vs) body = .ok w)
    (hsok : SrcOK R Pg d.name kf (bindParams [] (declParams d) vs) body)
    (hcs : ∀ g d, ObjSig Pg g d → ∀ k, k < kf → CallSpec R Pg call g k)
    (hcsT : ∀ g d ps rt', FSig Pg g d ps rt' → ∀ k, k < kf → CallSpecT R Pg call g ps rt' k)
    (hap : ∀ k, k < kf → ApplySpecM N R Pg call k)
    (hRar : ∀ g ar, Pg.arity? g = some ar → R.arity g = ar)
    (hRclo : ∀ f d, ObjSig Pg f d → R.cloSym f = sym (mangle (nameStr f) ++ "._clo"))
    (har16 : ∀ f d, ObjSig Pg f d → R.arity f < 2 ^ 16) (hpm : PapMem R Pg m) (f : Nat) :
    OkOrFail (runFuncCFG T call f fn args.toArray m)
      fun r => Extends m r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv R r.1 rt w rv :=
  compileDecl_cfg_correctT hT hcall hT8 hT64 hT16 hT32 hbody hC hΓp hself htys hr
    (by rw [NoKinds.bit (R := R)]; exact hc) hlen hargs hrel hinv hsrc hsok hcs hcsT hap hRar hRclo har16 hpm f
    (fun _ => rcNop_of_lits hT32 hnat fi hinc hdec)

end PureVeir.Proof
