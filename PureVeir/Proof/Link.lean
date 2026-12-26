module

public import PureVeir.Proof.NoUB
public import PureVeir.Proof.SimCtor
public import Veir.Interpreter.Calls

/-!
# The open hypotheses of the run-time model development, as one structure

The runtime lemmas of this file are stated over functions on VeIR's memory that follow the
operations the emitter generates (`allocCtor`, `allocPap`, `applyOneFn`). That VeIR's
interpretation of the compiled module computes these functions is not proved here. For the
helper `pg_apply_1` and the external `pg_alloc`, which are functions of the module, the
hypotheses are the fields of `RuntimeLink`; `pg_apply_1_interp` restates it through
`interpretSym`. The constructor and closure allocations are operation sequences inside function
bodies; their link to `allocCtor`/`allocPap` belongs to the block-level simulation.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean.Compiler.LCNF

/-- Two outcomes agree: the same result, or both UB, or both failures (the operation blamed may
    differ: VeIR's interpreter blames operations, the models of this file do not). -/
def Interp.Agree {α : Type} : Interp α → Interp α → Prop
  | .ok a, .ok b => a = b
  | .ub _, .ub _ => True
  | .fail _, .fail _ => True
  | _, _ => False

/-- The open hypotheses: in the module environment `M` (of the compiled program), the function
    `@"pg_apply_1"`, called on two pointers, has the outcome of `applyOneFn` with the module's
    oracle, and `@"pg_alloc"` is the external `pgAlloc`. `ty16` and `tyPtr` are the types `i16`
    and `!llvm.ptr` of the module. -/
structure RuntimeLink {ctx : WfIRContext OpCode} (M : ModuleEnv ctx) (ty16 tyPtr : TypeAttr) :
    Prop where
  apply_one : ∀ (c x : Pointer) m,
    Interp.Agree (interpretSym M (sym "pg_apply_1") #[.addr (.val c), .addr (.val x)] m)
      (applyOneFn (interpretSym M) ty16 tyPtr #[.addr (.val c), .addr (.val x)] m)
  pg_alloc_fun : M.functions[sym "pg_alloc"]? = none
  pg_alloc_ext : M.externals (sym "pg_alloc") = some pgAlloc

/-- The external `pg_alloc` of a linked module is `pgAlloc`. -/
theorem RuntimeLink.interpretSym_pg_alloc {ctx : WfIRContext OpCode} {M : ModuleEnv ctx}
    {ty16 tyPtr : TypeAttr} (L : RuntimeLink M ty16 tyPtr) (args : Array RuntimeValue)
    (m : MemoryState) : interpretSym M (sym "pg_alloc") args m = pgAlloc args m :=
  interpretSym_eq_external M L.pg_alloc_fun L.pg_alloc_ext args m

/-- The same through `interpretSym`: in a module satisfying `RuntimeLink`, a call of `pg_apply_1`
    on a closure realising `pap f us` and an argument realising `v` fails or returns one pointer
    realising `applyVal P (n + 1) (pap f us) [v]`, given the specification of the companion of
    `f` at fuel `n` for the module's oracle. -/
theorem pg_apply_1_interp {ctx : WfIRContext OpCode} {M : ModuleEnv ctx} {R : RtCtx} {P : IProg}
    {n : Nat} {ty16 tyPtr : TypeAttr} {sg : IntegerType.Signedness} {pa : LLVM.PointerType}
    (L : RuntimeLink M ty16 tyPtr)
    (h16 : ty16.val = .integerType ⟨16, sg⟩) (hptr : tyPtr.val = .llvmPointerType pa)
    {m : MemoryState} {f : Lean.Name} {us : List IVal} {v w : IVal} {c x : Pointer}
    (hinv : HeapInv m) (hc : RObj R m (.pap f us) c.address.toNat)
    (hx : RObj R m v x.address.toNat)
    (hlt : us.length < R.arity f) (har : R.arity f < 2 ^ 16)
    (hP : P.arity? f = some (R.arity f)) (hspec : CloSpecT R P (interpretSym M) f n)
    (hsrc : applyVal P (n + 1) (.pap f us) [v] = .ok w) :
    OkOrFail (interpretSym M (sym "pg_apply_1") #[.addr (.val c), .addr (.val x)] m)
      fun (m', rs) => Extends m m' ∧ HeapInv m' ∧
        ∃ r, rs = #[.addr (.val r)] ∧ RObj R m' w r.address.toNat := by
  have hag := L.apply_one c x m
  rcases pg_apply_1_total h16 hptr hinv hc hx hlt har hP hspec hsrc with ⟨op, hf⟩ | ⟨a, ha, hq⟩
  · rw [hf] at hag
    cases h : interpretSym M (sym "pg_apply_1") #[.addr (.val c), .addr (.val x)] m with
    | fail op' => exact .inl ⟨op', rfl⟩
    | ub _ => rw [h] at hag; exact hag.elim
    | ok _ => rw [h] at hag; exact hag.elim
  · rw [ha] at hag
    cases h : interpretSym M (sym "pg_apply_1") #[.addr (.val c), .addr (.val x)] m with
    | ok b =>
      rw [h] at hag
      have hab : b = a := hag
      exact .inr ⟨b, rfl, hab ▸ hq⟩
    | ub _ => rw [h] at hag; exact hag.elim
    | fail _ => rw [h] at hag; exact hag.elim

end PureVeir.Proof
