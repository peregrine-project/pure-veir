module

public import PureVeir.Proof.Knot

/-!
# The main theorem

`pure_veir_correct`: for a program `Pg` whose declarations are in the covered fragment, compiled
to a module whose functions `fns` are linked to VeIR's parsed module `M`, and a closed
declaration `main` whose λpure run at fuel `n` returns `v`:

(i) every run of the model of the emitted program (`knotCall`, at every nesting bound) fails or
    returns a result related to `v` (no UB), and
(ii) every terminating run of the model is VeIR's run: `interpretSym M` of the symbol of `main`
    returns the same memory and value, and the value realises `v`.

Changes against the design note (section 3.5), and why:

* The design states (i) as a `Refines` of `runMain M L` (VeIR) against `evalDeclRes`, which
  implies that VeIR's run never reaches UB. VeIR's `interpretBlockCFG` is a `partial_fixpoint`
  whose least element is `ub none`, so a diverging run is UB; (i) for VeIR therefore includes
  the termination of the target, which this file leaves out of scope. (i) is stated for the
  model (`runFuncCFG` per function, fuel `k`), where running out of fuel is `fail`.
* The design's (ii) (a large enough heap limit gives a related result) is again termination of
  the target. What is proved instead is the transfer of every terminating model run to
  `interpretSym` (the link `FuncLinkCFG` relates terminating runs only).
* `Rv` at the representation `rt` of `main`'s result replaces `Rv m .tobj v rv`, the heap
  invariant `HeapInv` and `Extends` (the start memory's objects are kept) are part of the result,
  and the start memory is any memory with `HeapInv` and `GlobalsOK`.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

/-- The hypotheses of the main theorem. Each is a property of the program `Pg`, of the module
    (the emitted functions `fns`, VeIR's module environment `M`, the types `T`), or of the start
    memory; the report pairs each with the check that discharges it. -/
structure MainHyps {vctx : WfIRContext OpCode} (M : ModuleEnv vctx) (T : MTy → TypeAttr)
    (R : RtCtx) (Pg : IProg) (fns : List MFunc) (m₀ : MemoryState) : Prop where
  /-- The VeIR types of the model types. -/
  tptr : ∃ pa : LLVM.PointerType, (T .ptr).val = .llvmPointerType pa
  tint : ∀ w, ∃ sg : IntegerType.Signedness, (T (.i w)).val = .integerType ⟨w, sg⟩
  /-- The runtime context agrees with the program (arities, companion symbols). -/
  rar : ∀ g ar, Pg.arity? g = some ar → R.arity g = ar
  rclo : ∀ f d, ObjSig Pg f d → R.cloSym f = sym (mangle (nameStr f) ++ "._clo")
  ar16 : ∀ f d, ObjSig Pg f d → R.arity f < 2 ^ 16
  /-- The emitted functions are the compiled declarations of the fragment. -/
  linked : KnotLinked R Pg fns
  /-- The link of each emitted function with VeIR's parsed module (`FuncLinkCFG`, from the
      shapes of the parsed operations: `funcLinkCFG_of_shaped`). -/
  link : ∀ fn ∈ fns, FuncLinkCFG M T fn
  /-- The external `pg_alloc` of the module environment. -/
  alloc : ∀ a m, interpretSym M (sym "pg_alloc") a m = pgAlloc a m
  /-- The start memory. -/
  heap : HeapInv m₀
  globals : GlobalsOK m₀

/-- A closed declaration's λpure run at fuel `n` is the call at fuel `n + 1` without arguments. -/
theorem callDecl_of_evalDecl {Pg : IProg} {n : Nat} {main : Name} {d : Decl .impure}
    {body : Code .impure} {v : IVal} (hd : Pg.decl? main = some d) (hb : d.value = .code body)
    (hp : d.params.size = 0) (h : evalDecl Pg n main = .ok v) :
    callDecl Pg (n + 1) main [] = .ok v := by
  simp only [evalDecl, hd, hb] at h
  have hp' : d.params.isEmpty = true := by simp [Array.isEmpty, hp]
  simp only [hp', ite_true] at h
  simp only [callDecl, hd, hb, hp]
  simp only [List.length_nil, beq_self_eq_true, ite_true]
  have : bindParams [] (declParams d) [] = [] := by
    simp [bindParams, declParams, Array.size_eq_zero_iff.mp hp]
  rw [this]; exact h

/-- **The main theorem.** -/
theorem pure_veir_correct {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {T : MTy → TypeAttr}
    {R : RtCtx} {Pg : IProg} {fns : List MFunc} {m₀ : MemoryState}
    (H : MainHyps M T R Pg fns m₀)
    {main : Name} {d : Decl .impure} {rt : RTy} (hsig : SigT Pg main d [] rt)
    {n : Nat} {v : IVal} (h : evalDecl Pg n main = .ok v) :
    -- (i) every run of the model fails or returns a related result
    (∀ k, OkOrFail (knotCall T R Pg fns k (sym (mangle (nameStr main))) #[] m₀)
      fun r => Extends m₀ r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv R r.1 rt v rv) ∧
    -- (ii) every terminating run of the model is VeIR's run
    (∀ k r, knotCall T R Pg fns k (sym (mangle (nameStr main))) #[] m₀ = .ok r →
      interpretSym M (sym (mangle (nameStr main))) #[] m₀ = .ok r ∧
      Extends m₀ r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv R r.1 rt v rv) := by
  obtain ⟨pa, hT⟩ := H.tptr
  obtain ⟨sg8, hT8⟩ := H.tint 8
  obtain ⟨sg16, hT16⟩ := H.tint 16
  obtain ⟨sg32, hT32⟩ := H.tint 32
  obtain ⟨sg64, hT64⟩ := H.tint 64
  have hcd : callDecl Pg (n + 1) main [] = .ok v := by
    obtain ⟨hd, ⟨b, hb⟩, hps, -⟩ := hsig
    have hp : d.params.size = 0 := by
      have := mapM_rtyOf_length _ _ hps; simp at this; exact this.symm
    exact callDecl_of_evalDecl hd hb hp h
  have hrl : RvListT R m₀ [] [] [] := ⟨rfl, rfl, fun j h1 => absurd h1 (Nat.not_lt_zero _)⟩
  have hspec : ∀ k, OkOrFail (knotCall T R Pg fns k (sym (mangle (nameStr main))) #[] m₀)
      fun r => Extends m₀ r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv R r.1 rt v rv := fun k =>
    knot hT hT8 hT64 hT16 hT32 H.rar H.rclo H.ar16 H.linked (n + 1) k main d [] rt hsig m₀ [] []
      v H.heap hrl hcd
  refine ⟨hspec, fun k r hr => ⟨knotCall_le H.alloc H.link k _ _ _ _ hr, ?_⟩⟩
  rcases hspec k with ⟨op, hf⟩ | ⟨a, ha, hq⟩
  · rw [hr] at hf; cases hf
  · rw [hr] at ha; cases ha; exact hq

end PureVeir.Proof
