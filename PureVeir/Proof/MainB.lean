module

public import PureVeir.Proof.MainC2
public import PureVeir.Proof.ShapesB
public import PureVeir.Proof.ShapesA

/-!
# The main theorem with the shape hypothesis as a `Bool`

`pure_veir_correctC_ds` and `pure_veir_correct2C_ds` with the module-side hypothesis
`∀ fn ∈ fns, FuncShapedC M T ty fn` replaced by the check `shapesB M T ty fns = true`
(`shapesB_sound`).
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

/-- **The main theorem, no closures applied, with decidable hypotheses on the program and on the
    parsed module.** -/
theorem pure_veir_correctB {vctx : WfIRContext OpCode} {M : ModuleEnv vctx}
    {T : MTy → TypeAttr} {ds : List (Decl .impure)} {ns : List Name}
    {widths : List ((Name × Nat) × Nat)} {m₀ : MemoryState}
    (hfrag : InFragment (rtOf ds widths) (IProg.ofDecls ds) ds = true)
    (hnames : namesB ds = true) (har : arB ds = true)
    (hptr : ∃ pa : LLVM.PointerType, (T .ptr).val = .llvmPointerType pa)
    (hint : ∀ w, ∃ sg : IntegerType.Signedness, (T (.i w)).val = .integerType ⟨w, sg⟩)
    (hsh : shapesB M T (tyOf (declFns (IProg.ofDecls ds) ds ns))
      (declFns (IProg.ofDecls ds) ds ns) = true)
    (halloc : ∀ a m, interpretSym M (sym "pg_alloc") a m = pgAlloc a m)
    (hheap : HeapInv m₀) (hglob : GlobalsOK m₀)
    {main : Name} {d : Decl .impure} {rt : RTy} (hsig : SigT (IProg.ofDecls ds) main d [] rt)
    {n : Nat} {v : IVal} (h : evalDecl (IProg.ofDecls ds) n main = .ok v) :
    (∀ k, OkOrFail (knotCallC T (rtOf ds widths) (IProg.ofDecls ds) (declFns (IProg.ofDecls ds) ds ns) k
        (sym (mangle (nameStr main))) #[] m₀)
      fun r => Extends m₀ r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv (rtOf ds widths) r.1 rt v rv) ∧
    (∀ k r, knotCallC T (rtOf ds widths) (IProg.ofDecls ds) (declFns (IProg.ofDecls ds) ds ns) k
        (sym (mangle (nameStr main))) #[] m₀ = .ok r →
      interpretSym M (sym (mangle (nameStr main))) #[] m₀ = .ok r ∧
      Extends m₀ r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv (rtOf ds widths) r.1 rt v rv) :=
  pure_veir_correctC_ds hfrag hnames har hptr hint (shapesB_sound hsh) halloc hheap hglob hsig h

/-- **The main theorem with closures, with decidable hypotheses on the program and on the parsed
    module**, and `ApplyLinkC` for `pg_apply_1`. -/
theorem pure_veir_correct2B {vctx : WfIRContext OpCode} {M : ModuleEnv vctx}
    {T : MTy → TypeAttr} {ds : List (Decl .impure)} {ns cs : List Name}
    {widths : List ((Name × Nat) × Nat)} {m₀ : MemoryState}
    (hfrag : InFragment (rtOf ds widths) (IProg.ofDecls ds) ds = true)
    (hnames : namesB2 ds = true) (hcs : closB ds cs = true) (har : arB ds = true)
    (hptr : ∃ pa : LLVM.PointerType, (T .ptr).val = .llvmPointerType pa)
    (hint : ∀ w, ∃ sg : IntegerType.Signedness, (T (.i w)).val = .integerType ⟨w, sg⟩)
    (hsh : shapesB M T (tyOf2 (fns2 (IProg.ofDecls ds) ds ns cs))
      (fns2 (IProg.ofDecls ds) ds ns cs) = true)
    (happ : ApplyLinkC M T)
    (halloc : ∀ a m, interpretSym M (sym "pg_alloc") a m = pgAlloc a m)
    (hheap : HeapInv m₀) (hglob : GlobalsOK m₀)
    {main : Name} {d : Decl .impure} {rt : RTy} (hsig : SigT (IProg.ofDecls ds) main d [] rt)
    {n : Nat} {v : IVal} (h : evalDecl (IProg.ofDecls ds) n main = .ok v) :
    (∀ k, OkOrFail (knotCall2C T (rtOf ds widths) (IProg.ofDecls ds) (fns2 (IProg.ofDecls ds) ds ns cs) k
        (sym (mangle (nameStr main))) #[] m₀)
      fun r => Extends m₀ r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv (rtOf ds widths) r.1 rt v rv) ∧
    (∀ k r, knotCall2C T (rtOf ds widths) (IProg.ofDecls ds) (fns2 (IProg.ofDecls ds) ds ns cs) k
        (sym (mangle (nameStr main))) #[] m₀ = .ok r →
      interpretSym M (sym (mangle (nameStr main))) #[] m₀ = .ok r ∧
      Extends m₀ r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv (rtOf ds widths) r.1 rt v rv) :=
  pure_veir_correct2C_ds hfrag hnames hcs har hptr hint (shapesB_sound hsh) happ halloc hheap
    hglob hsig h

/-! ## `ApplyLinkC` from the shapes of `pg_apply_1`

The masked link of the parsed `pg_apply_1` follows from its shapes (`funcLinkMask_of_shapedA`,
a `Bool`). What remains of `ApplyLinkC` is a statement about the model alone: a run of the run-time model
`applyOneFn` with a pointer result is a run of the model of the emitted function (`ApplyAgree`).
-/

/-- The model of the emitted `pg_apply_1` agrees with the run-time model `applyOneFn` on runs with a pointer
    result (open). -/
def ApplyAgree {vctx : WfIRContext OpCode} (M : ModuleEnv vctx) (T : MTy → TypeAttr)
    (fnA : MFunc) : Prop :=
  ∀ args m r, applyOneFn (interpretSym M) (T (.i 16)) (T .ptr) args m = .ok r →
    (∀ rv ∈ r.2.toList, rv.Conforms (T .ptr)) →
    ∃ fuel, ArgsFitM T fnA args ∧ runFuncCFG T (maskOracle M T tyPtrAll) fuel fnA args m = .ok r

theorem applyLinkC_of_shapes {vctx : WfIRContext OpCode} {M : ModuleEnv vctx}
    {T : MTy → TypeAttr} {fnA : MFunc} {L : List (String × ValuePtr)}
    {P : List (String × BlockPtr)} (hname : fnA.name = "pg_apply_1")
    (hsh : funcShapedA M T tyPtrAll fnA L P = true) (hag : ApplyAgree M T fnA) :
    ApplyLinkC M T := by
  intro args m r h1 h2
  obtain ⟨fuel, hfit, hrun⟩ := hag args m r h1 h2
  have := funcLinkMask_of_shapedA hsh args m fuel r hfit hrun
  rwa [hname] at this

end PureVeir.Proof
