module

public import PureVeir.Proof.Main
public import PureVeir.Proof.Fragment

/-!
# The main theorem for a program given by its declarations

`IProg.ofDecls ds`: the program of the declarations `ds` (no builtins: `InFragment` excludes
them). For it, every hypothesis of `MainHyps` that concerns the program is discharged by a
`Bool` computed from `ds` and the emitted module:

* `InFragment R Pg ds` (`Fragment.lean`): every declaration is in the covered fragment;
* `linkB Pg ds fns`: the function that the symbol of each declaration finds among the emitted
  functions is the compilation of that declaration, no declaration takes the symbol `pg_alloc`;
* `arB ds`: arities fit in 16 bits;

and the runtime context `rtOf ds widths` agrees with the program by definition. What remains
are the hypotheses on VeIR's module environment (the link of each emitted function,
`FuncLinkCFG`, which `funcLinkCFG_of_shaped` reduces to the shapes `#veir_shapes` checks; the
external `pg_alloc`) and on the start memory (`HeapInv`, `GlobalsOK`).
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

/-- The program of a list of declarations. -/
def IProg.ofDecls (ds : List (Decl .impure)) : IProg :=
  { decl? := fun n => ds.find? (fun d => d.name == n), prim? := fun _ => none }

theorem IProg.ofDecls_decl {ds : List (Decl .impure)} {g : Name} {d : Decl .impure}
    (h : (IProg.ofDecls ds).decl? g = some d) : d ∈ ds ∧ d.name = g := by
  have h' : ds.find? (fun d => d.name == g) = some d := h
  exact ⟨List.mem_of_find?_eq_some h', by simpa using List.find?_some h'⟩

/-- The runtime context of a program: arities and companion symbols from the program, the
    widths of the scalar fields from the emitter; `bit` is the emitter's flag for the test of the
    low bit of the pointer. -/
def rtOf (ds : List (Decl .impure)) (widths : List ((Name × Nat) × Nat))
    (bit : Bool := false) : RtCtx :=
  { width := fun n key => (widths.lookup (n, key)).getD 0
    cloSym := fun f => sym (mangle (nameStr f) ++ "._clo")
    arity := fun g => ((IProg.ofDecls ds).arity? g).getD 0
    bitTag := bit }

instance (ds : List (Decl .impure)) (widths : List ((Name × Nat) × Nat)) :
    NoKinds (rtOf ds widths) := ⟨rfl, rfl⟩

/-- The emitted functions the knot runs: all but `pg_apply_1`. -/
def knotFns (C : Compiled) : List MFunc :=
  C.module.funcs.filter fun fn => decide (fn.name ≠ "pg_apply_1")

/-- The link check: for each declaration, the emitted function of its symbol is its compilation,
    and its symbol is not `pg_alloc`. -/
def linkB (Pg : IProg) (ds : List (Decl .impure)) (fns : List MFunc)
    (bit : Bool := false) : Bool :=
  ds.all fun d =>
    decide (mangle (nameStr d.name) ≠ "pg_alloc") &&
      match fns.find? (fun fn => sym fn.name == sym (mangle (nameStr d.name))) with
      | some fn =>
        match Compiler.compileDecl Pg {} d false bit with
        | .ok (fn', _) => decide (fn' = fn)
        | .error _ => false
      | none => true

/-- Arities fit in 16 bits. -/
def arB (ds : List (Decl .impure)) : Bool := ds.all fun d => decide (d.params.size < 2 ^ 16)

theorem knotLinked_of_checks {ds : List (Decl .impure)} {R : RtCtx} {C : Compiled}
    (hfrag : InFragment R (IProg.ofDecls ds) ds = true)
    (hlink : linkB (IProg.ofDecls ds) ds (knotFns C) R.bitTag = true) :
    KnotLinked R (IProg.ofDecls ds) (knotFns C) where
  find := by
    intro g d fn hd hfn
    obtain ⟨hmem, rfl⟩ := IProg.ofDecls_decl hd
    refine ⟨rfl, InFragment.sound hfrag d hmem, ?_⟩
    simp only [linkB, List.all_eq_true, Bool.and_eq_true] at hlink
    have hl := (hlink d hmem).2
    rw [hfn] at hl
    dsimp only at hl
    split at hl
    · rename_i fn' ms' hc
      simp only [decide_eq_true_eq] at hl
      subst hl
      exact ⟨{}, ms', hc⟩
    · cases hl
  notAlloc := by
    intro g d hd
    obtain ⟨hmem, rfl⟩ := IProg.ofDecls_decl hd
    simp only [linkB, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hlink
    exact (hlink d hmem).1
  notApply := by
    intro fn hfn
    simp only [knotFns, List.mem_filter, decide_eq_true_eq] at hfn
    exact hfn.2
  noPrim := fun _ _ => rfl

theorem rtOf_rar (ds : List (Decl .impure)) (widths : List ((Name × Nat) × Nat)) {bit : Bool} :
    ∀ g ar, (IProg.ofDecls ds).arity? g = some ar → (rtOf ds widths bit).arity g = ar := by
  intro g ar h; simp [rtOf, h]

theorem rtOf_ar16 {ds : List (Decl .impure)} {widths : List ((Name × Nat) × Nat)}
    {bit : Bool} (h : arB ds = true) :
    ∀ f d, ObjSig (IProg.ofDecls ds) f d → (rtOf ds widths bit).arity f < 2 ^ 16 := by
  intro f d hs
  obtain ⟨hd, -⟩ := hs
  obtain ⟨hmem, rfl⟩ := IProg.ofDecls_decl hd
  simp only [arB, List.all_eq_true, decide_eq_true_eq] at h
  simp only [rtOf, IProg.arity?, hd, Option.getD_some]
  exact h d hmem

/-- **The main theorem for a program given by its declarations**: the program-side hypotheses
    are the three checks; the others concern VeIR's module environment and the start memory. -/
theorem pure_veir_correct_decls {vctx : WfIRContext OpCode} {M : ModuleEnv vctx}
    {T : MTy → TypeAttr} {ds : List (Decl .impure)} {C : Compiled} {bit : Bool} {m₀ : MemoryState}
    (hfrag : InFragment (rtOf ds C.widths bit) (IProg.ofDecls ds) ds = true)
    (hlink : linkB (IProg.ofDecls ds) ds (knotFns C) bit = true) (har : arB ds = true)
    (hptr : ∃ pa : LLVM.PointerType, (T .ptr).val = .llvmPointerType pa)
    (hint : ∀ w, ∃ sg : IntegerType.Signedness, (T (.i w)).val = .integerType ⟨w, sg⟩)
    (hfl : ∀ fn ∈ knotFns C, FuncLinkCFG M T fn)
    (halloc : ∀ a m, interpretSym M (sym "pg_alloc") a m = pgAlloc a m)
    (hheap : HeapInv m₀) (hglob : GlobalsOK m₀)
    {main : Name} {d : Decl .impure} {rt : RTy} (hsig : SigT (IProg.ofDecls ds) main d [] rt)
    {n : Nat} {v : IVal} (h : evalDecl (IProg.ofDecls ds) n main = .ok v) :
    (∀ k, OkOrFail (knotCall T (rtOf ds C.widths bit) (IProg.ofDecls ds) (knotFns C) k
        (sym (mangle (nameStr main))) #[] m₀)
      fun r => Extends m₀ r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv (rtOf ds C.widths bit) r.1 rt v rv) ∧
    (∀ k r, knotCall T (rtOf ds C.widths bit) (IProg.ofDecls ds) (knotFns C) k
        (sym (mangle (nameStr main))) #[] m₀ = .ok r →
      interpretSym M (sym (mangle (nameStr main))) #[] m₀ = .ok r ∧
      Extends m₀ r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv (rtOf ds C.widths bit) r.1 rt v rv) :=
  pure_veir_correct
    { tptr := hptr, tint := hint, rar := rtOf_rar ds C.widths, rclo := fun _ _ _ => rfl,
      ar16 := rtOf_ar16 har, linked := knotLinked_of_checks hfrag hlink, link := hfl,
      alloc := halloc, heap := hheap, globals := hglob } hsig h

/-! ## The functions of the declarations themselves

`declFns Pg ds`: the compilation of each declaration (with the empty module state). With these
as the functions of the knot, the link check reduces to a check on names (`namesB`: the symbols
of the declarations are distinct, and neither `pg_alloc` nor `pg_apply_1`), which the kernel
evaluates without running the emitter. That `compileProg` emits these same functions is
`linkB` (evaluated by `#eval` on the instances). -/

def declFns (Pg : IProg) (ds : List (Decl .impure)) (ns : List Name) (N : Bool := false)
    (bit : Bool := false) : List MFunc :=
  (ds.filter fun d => ns.contains d.name).filterMap fun d =>
    match Compiler.compileDecl Pg {} d N bit with
    | .ok (fn, _) => some fn
    | .error _ => none

def namesB (ds : List (Decl .impure)) : Bool :=
  decide ((ds.map fun d => mangle (nameStr d.name)).Nodup) &&
    ds.all fun d => decide (mangle (nameStr d.name) ≠ "pg_alloc") &&
      decide (mangle (nameStr d.name) ≠ "pg_apply_1")

theorem nodup_map_inj {α β : Type} {f : α → β} :
    ∀ {l : List α}, (l.map f).Nodup → ∀ {a b : α}, a ∈ l → b ∈ l → f a = f b → a = b
  | [], _, _, _, ha, _, _ => by cases ha
  | x :: l, h, a, b, ha, hb, hab => by
    rw [List.map_cons, List.nodup_cons] at h
    obtain ⟨hx, hl⟩ := h
    have ha' := List.mem_cons.mp ha
    have hb' := List.mem_cons.mp hb
    rcases ha' with ha1 | ha1
    · rcases hb' with hb1 | hb1
      · rw [ha1, hb1]
      · subst ha1
        exact absurd (hab ▸ List.mem_map_of_mem (f := f) hb1) hx
    · rcases hb' with hb1 | hb1
      · subst hb1
        exact absurd (hab.symm ▸ List.mem_map_of_mem (f := f) ha1) hx
      · exact nodup_map_inj hl ha1 hb1 hab

theorem mem_declFns {Pg : IProg} {ds : List (Decl .impure)} {ns : List Name} {N bit : Bool}
    {fn : MFunc} (h : fn ∈ declFns Pg ds ns N bit) :
    ∃ d ∈ ds, ∃ ms', Compiler.compileDecl Pg {} d N bit = .ok (fn, ms') := by
  simp only [declFns, List.mem_filterMap] at h
  obtain ⟨d, hd, hc⟩ := h
  have hd := (List.mem_filter.mp hd).1
  split at hc
  · rename_i fn' ms' heq
    cases hc; exact ⟨d, hd, ms', heq⟩
  · cases hc

theorem knotLinked_declFns {ds : List (Decl .impure)} {ns : List Name} {R : RtCtx}
    (hfrag : InFragment R (IProg.ofDecls ds) ds = true) (hnames : namesB ds = true) :
    KnotLinked R (IProg.ofDecls ds) (declFns (IProg.ofDecls ds) ds ns false R.bitTag) where
  find := by
    intro g d fn hd hfn
    obtain ⟨hmem, rfl⟩ := IProg.ofDecls_decl hd
    obtain ⟨hfm, hp⟩ := find?_some_mem hfn
    obtain ⟨d', hd', ms', hc⟩ := mem_declFns hfm
    simp only [beq_iff_eq] at hp
    have hn : mangle (nameStr d'.name) = mangle (nameStr d.name) := by
      rw [← compileDecl_name hc]; exact sym_inj hp
    simp only [namesB, Bool.and_eq_true, decide_eq_true_eq] at hnames
    have hdd : d' = d := nodup_map_inj hnames.1 hd' hmem hn
    subst hdd
    exact ⟨rfl, InFragment.sound hfrag d' hmem, {}, ms', hc⟩
  notAlloc := by
    intro g d hd
    obtain ⟨hmem, rfl⟩ := IProg.ofDecls_decl hd
    simp only [namesB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hnames
    exact (hnames.2 d hmem).1
  notApply := by
    intro fn hfn
    obtain ⟨d', hd', ms', hc⟩ := mem_declFns hfn
    simp only [namesB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hnames
    rw [compileDecl_name hc]
    exact (hnames.2 d' hd').2
  noPrim := fun _ _ => rfl

/-- **The main theorem for a program given by its declarations**, with the declarations' own
    compilations as the functions of the knot: the program-side hypotheses are three `Bool`s that
    the kernel evaluates (`InFragment`, `namesB`, `arB`). For either value of the emitter's flag
    `bit`: with `bit = true` the `cases` that satisfy `bitPlan` test the low bit of the pointer,
    and the typing fact this needs is the first clause of `SrcOK` at `.cases`. -/
theorem pure_veir_correct_ds {vctx : WfIRContext OpCode} {M : ModuleEnv vctx}
    {T : MTy → TypeAttr} {ds : List (Decl .impure)} {ns : List Name}
    {widths : List ((Name × Nat) × Nat)} {bit : Bool} {m₀ : MemoryState}
    (hfrag : InFragment (rtOf ds widths bit) (IProg.ofDecls ds) ds = true)
    (hnames : namesB ds = true) (har : arB ds = true)
    (hptr : ∃ pa : LLVM.PointerType, (T .ptr).val = .llvmPointerType pa)
    (hint : ∀ w, ∃ sg : IntegerType.Signedness, (T (.i w)).val = .integerType ⟨w, sg⟩)
    (hfl : ∀ fn ∈ declFns (IProg.ofDecls ds) ds ns false bit, FuncLinkCFG M T fn)
    (halloc : ∀ a m, interpretSym M (sym "pg_alloc") a m = pgAlloc a m)
    (hheap : HeapInv m₀) (hglob : GlobalsOK m₀)
    {main : Name} {d : Decl .impure} {rt : RTy} (hsig : SigT (IProg.ofDecls ds) main d [] rt)
    {n : Nat} {v : IVal} (h : evalDecl (IProg.ofDecls ds) n main = .ok v) :
    (∀ k, OkOrFail (knotCall T (rtOf ds widths bit) (IProg.ofDecls ds)
        (declFns (IProg.ofDecls ds) ds ns false bit) k
        (sym (mangle (nameStr main))) #[] m₀)
      fun r => Extends m₀ r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv (rtOf ds widths bit) r.1 rt v rv) ∧
    (∀ k r, knotCall T (rtOf ds widths bit) (IProg.ofDecls ds)
        (declFns (IProg.ofDecls ds) ds ns false bit) k
        (sym (mangle (nameStr main))) #[] m₀ = .ok r →
      interpretSym M (sym (mangle (nameStr main))) #[] m₀ = .ok r ∧
      Extends m₀ r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv (rtOf ds widths bit) r.1 rt v rv) :=
  pure_veir_correct
    { tptr := hptr, tint := hint, rar := rtOf_rar ds widths, rclo := fun _ _ _ => rfl,
      ar16 := rtOf_ar16 har, linked := knotLinked_declFns hfrag hnames, link := hfl,
      alloc := halloc, heap := hheap, globals := hglob } hsig h

end PureVeir.Proof
