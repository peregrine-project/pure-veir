module

public import PureVeir.Proof.SimDecl
public import PureVeir.Proof.Link

/-!
# Through `interpretSym`, and the knot for straight-line programs

`FuncLink M T fn`: VeIR's interpretation of the function `fn` of the compiled module (by its
symbol `@"name"`, with calls resolved by `interpretSym M`) has the outcome of `runFunc`
(`Interp.Agree`: the same result, or both UB, or both failures). This is the open step between
the emitter's syntax (`MModule`, printed and parsed by VeIR) and the parsed module; it is stated
per function and is not proved here.

`compileDecl_interp`: the theorem through `interpretSym`. `straight_knot`: for a program whose
declarations are all straight-line with object signatures (`StraightProg`), and a module in which
each of them is compiled and linked, every declaration satisfies its specification `CallSpec` at
every fuel, by induction on the fuel with `compileDecl_correct` at each step: this is the whole-program knot
in the straight-line case.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

/-- The open link of one function of the compiled module. -/
def FuncLink {ctx : WfIRContext OpCode} (M : ModuleEnv ctx) (T : MTy → TypeAttr) (fn : MFunc) :
    Prop :=
  ∀ args m, Interp.Agree (interpretSym M (sym fn.name) args m) (runFunc T (interpretSym M) fn args m)

theorem OkOrFail.of_agree {α : Type} {x y : Interp α} {Q : α → Prop} (h : Interp.Agree x y)
    (hy : OkOrFail y Q) : OkOrFail x Q := by
  rcases hy with ⟨op, rfl⟩ | ⟨a, rfl, ha⟩
  · cases x with
    | ok a => cases h
    | ub op' => cases h
    | fail op' => exact .inl ⟨op', rfl⟩
  · cases x with
    | ok b =>
      have : b = a := h
      subst this; exact .inr ⟨b, rfl, ha⟩
    | ub op' => cases h
    | fail op' => cases h

theorem compileDecl_name {N bit : Bool} {Pg : IProg} {ms ms' : ModState} {d : Decl .impure}
    {fn : MFunc} (h : Compiler.compileDecl Pg ms d N bit = .ok (fn, ms')) : fn.name = mangle (nameStr d.name) := by
  unfold Compiler.compileDecl at h
  split at h
  · rename_i body hb
    simp only [bind, Except.bind, pure, Except.pure] at h
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · cases h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    rfl
  · cases h

/-- Through VeIR's `interpretSym`. -/
theorem compileDecl_interp {vctx : WfIRContext OpCode} {M : ModuleEnv vctx}
    {T : MTy → TypeAttr} {R : RtCtx} [NoKinds R] {Pg : IProg} {pa : LLVM.PointerType}
    (hT : (T .ptr).val = .llvmPointerType pa)
    (hcall : ∀ a m, interpretSym M (sym "pg_alloc") a m = pgAlloc a m)
    {ms ms' : ModState} {d : Decl .impure} {fn : MFunc} {body : Code .impure}
    (hbody : d.value = .code body) (hS : Straight Pg body) (hself : hasSelfTail d.name body = false)
    (hps : ∀ p ∈ d.params.toList, rtyOf p.type = .ok .obj) (hr : rtyOf d.type = .ok .obj)
    (hc : Compiler.compileDecl Pg ms d = .ok (fn, ms')) (hlink : FuncLink M T fn)
    {vs : List IVal} {args : List RuntimeValue} {m : MemoryState} {w : IVal} {kf : Nat}
    (hlen : vs.length = d.params.size) (hargs : args.length = d.params.size)
    (hrel : ∀ j (h1 : j < vs.length) (h2 : j < args.length), Rv R m .obj vs[j] args[j])
    (hinv : HeapInv m)
    (hsrc : evalCode Pg kf (bindParams [] (declParams d) vs) body = .ok w)
    (hcs : ∀ g d, ObjSig Pg g d → ∀ k, k < kf → CallSpec R Pg (interpretSym M) g k) :
    OkOrFail (interpretSym M (sym (mangle (nameStr d.name))) args.toArray m)
      fun r => Extends m r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv R r.1 .obj w rv := by
  rw [← compileDecl_name hc]
  exact OkOrFail.of_agree (hlink args.toArray m)
    (compileDecl_correct hT hcall hbody hS hself hps hr hc hlen hargs hrel hinv hsrc hcs)

/-- All declarations of the program are straight-line with object signatures. -/
structure StraightProg (Pg : IProg) : Prop where
  name : ∀ f d, Pg.decl? f = some d → d.name = f
  body : ∀ f d, Pg.decl? f = some d →
    ∃ b, d.value = .code b ∧ Straight Pg b ∧ hasSelfTail d.name b = false
  params : ∀ f d, Pg.decl? f = some d → ∀ p ∈ d.params.toList, rtyOf p.type = .ok .obj
  ret : ∀ f d, Pg.decl? f = some d → rtyOf d.type = .ok .obj
  /-- No declaration has the symbol of the runtime's allocator. -/
  notAlloc : ∀ f d, Pg.decl? f = some d → mangle (nameStr f) ≠ "pg_alloc"

/-- Every declaration of the program is compiled to a function of the module, linked by
    `FuncLink` (open). -/
def ModuleLinked {vctx : WfIRContext OpCode} (M : ModuleEnv vctx) (T : MTy → TypeAttr)
    (Pg : IProg) : Prop :=
  ∀ f d, Pg.decl? f = some d →
    ∃ ms fn ms', Compiler.compileDecl Pg ms d = .ok (fn, ms') ∧ FuncLink M T fn

theorem callDecl_inv {Pg : IProg} {n : Nat} {f : Name} {d : Decl .impure} {b : Code .impure}
    {vs : List IVal} {w : IVal} (hd : Pg.decl? f = some d) (hb : d.value = .code b)
    (h : callDecl Pg (n + 1) f vs = .ok w) :
    d.params.size = vs.length ∧ evalCode Pg n (bindParams [] (declParams d) vs) b = .ok w := by
  simp only [callDecl, hd, hb] at h
  by_cases hl : d.params.size = vs.length
  · simp only [hl, beq_self_eq_true, ite_true] at h; exact ⟨hl, h⟩
  · simp only [beq_iff_eq, hl, ite_false] at h; cases h

/-- The knot for straight-line programs: every declaration satisfies `CallSpec` at every fuel. -/
theorem straight_knot {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {T : MTy → TypeAttr}
    {R : RtCtx} [NoKinds R] {Pg : IProg} {pa : LLVM.PointerType}
    (hT : (T .ptr).val = .llvmPointerType pa)
    (hcall : ∀ a m, interpretSym M (sym "pg_alloc") a m = pgAlloc a m)
    (hSP : StraightProg Pg) (hML : ModuleLinked M T Pg) :
    ∀ n f d, ObjSig Pg f d → CallSpec R Pg (interpretSym M) f n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro f d hsig m vs args w hinv hrl hcd
    obtain ⟨hd, -, -, -⟩ := hsig
    match n, ih, hcd with
    | 0, _, hcd => simp [callDecl] at hcd
    | n + 1, ih, hcd =>
      obtain ⟨b, hb, hS, hself⟩ := hSP.body f d hd
      obtain ⟨hpl, hsrc⟩ := callDecl_inv hd hb hcd
      obtain ⟨ms, fn, ms', hc, hlink⟩ := hML f d hd
      have hname := hSP.name f d hd
      rw [← hname]
      exact compileDecl_interp hT hcall hb hS hself (hSP.params f d hd) (hSP.ret f d hd) hc hlink
        hpl.symm (by rw [← hrl.1]; exact hpl.symm) hrl.2 hinv hsrc
        (fun g d' hd' k hk => ih k (by omega) g d' hd')


/-! ## The knot over the semantics of the emitted functions

`mirrorCall T fns k`: the call oracle that runs the emitted functions `fns` themselves by
`runFunc`, with `k` nested calls at most, and `pgAlloc` at `@"pg_alloc"`. For it, the link
`FuncLink` holds by definition, and the knot gives the specification of every declaration with
every hypothesis discharged (used by the non-vacuity check). -/

def mirrorCall (T : MTy → TypeAttr) (fns : List MFunc) : Nat → CallOracle
  | 0 => fun s args m => if s = sym "pg_alloc" then pgAlloc args m else .fail none
  | k + 1 => fun s args m =>
    if s = sym "pg_alloc" then pgAlloc args m else
    match fns.find? (fun fn => sym fn.name == s) with
    | some fn => runFunc T (mirrorCall T fns k) fn args m
    | none => .fail none

theorem sym_inj {a b : String} (h : sym a = sym b) : a = b :=
  String.toByteArray_inj.mp h

/-- Symbols are equal when their names are: for `simp`, instead of computing the bytes. -/
theorem sym_eq_sym {a b : String} : sym a = sym b ↔ a = b := ⟨sym_inj, fun h => h ▸ rfl⟩

theorem sym_beq_sym (a b : String) : (sym a == sym b) = (a == b) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, sym_eq_sym]

theorem mirrorCall_alloc (T : MTy → TypeAttr) (fns : List MFunc) (k : Nat) :
    ∀ a m, mirrorCall T fns k (sym "pg_alloc") a m = pgAlloc a m := by
  intro a m; cases k <;> simp [mirrorCall]

/-- Every declaration is compiled to the function of `fns` with its symbol. -/
def MirrorLinked (fns : List MFunc) (Pg : IProg) : Prop :=
  ∀ f d, Pg.decl? f = some d →
    ∃ ms fn ms', Compiler.compileDecl Pg ms d = .ok (fn, ms') ∧
      fns.find? (fun fn => sym fn.name == sym (mangle (nameStr f))) = some fn

/-- The knot over the emitted functions: every declaration of a straight-line program satisfies
    `CallSpec` for the oracle `mirrorCall T fns k`, at every fuel and every nesting bound. -/
theorem mirror_knot {T : MTy → TypeAttr} {fns : List MFunc} {R : RtCtx} [NoKinds R] {Pg : IProg}
    {pa : LLVM.PointerType} (hT : (T .ptr).val = .llvmPointerType pa)
    (hSP : StraightProg Pg) (hML : MirrorLinked fns Pg) :
    ∀ n k f d, ObjSig Pg f d → CallSpec R Pg (mirrorCall T fns k) f n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro k f d hsig m vs args w hinv hrl hcd
    obtain ⟨hd, -, -, -⟩ := hsig
    match n, ih, hcd with
    | 0, _, hcd => simp [callDecl] at hcd
    | n + 1, ih, hcd =>
      obtain ⟨b, hb, hS, hself⟩ := hSP.body f d hd
      obtain ⟨hpl, hsrc⟩ := callDecl_inv hd hb hcd
      obtain ⟨ms, fn, ms', hc, hfind⟩ := hML f d hd
      cases k with
      | zero =>
        have hne : sym (mangle (nameStr f)) ≠ sym "pg_alloc" := fun h =>
          hSP.notAlloc f d hd (sym_inj h)
        simp only [mirrorCall, hne, ite_false]
        exact .inl ⟨none, rfl⟩
      | succ k =>
        have hne : sym (mangle (nameStr f)) ≠ sym "pg_alloc" := fun h =>
          hSP.notAlloc f d hd (sym_inj h)
        simp only [mirrorCall, hne, ite_false, hfind]
        exact compileDecl_correct hT (mirrorCall_alloc T fns k) hb hS hself (hSP.params f d hd)
          (hSP.ret f d hd) hc hpl.symm (by rw [← hrl.1]; exact hpl.symm) hrl.2 hinv hsrc
          (fun g d' hd' j hj => ih j (by omega) k g d' hd')

end PureVeir.Proof
