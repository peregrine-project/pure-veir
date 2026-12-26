module

public import PureVeir.Proof.SrcCheck
public import PureVeir.Proof.MainB
public import PureVeir.Proof.ApplyAgree

/-!
# The model's guard for programs that pass the check

`srcProgB ds`: every declaration body of `ds` passes `srcB` (`SrcCheck.lean`). For such a
program the semantic conjunct of `CallGuard` holds at every memory and for all arguments
(`guard_srcOK`), so the guard is `GlobalsOK m ∧ ArgsFitM T fn a` (`callGuard_iff`), and the
models `knotCallC` and `knotCall2C` are the models `knotCallS` and `knotCall2S` whose guard is
just that (`knotCallC_eq_S`, `knotCall2C_eq_S`). `pure_veir_correctS` and `pure_veir_correct2S`
state the main theorems for these models.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF SrcCheck

/-- Every declaration body passes `srcB` with no join point in scope. -/
def srcProgB (ds : List (Decl .impure)) : Bool :=
  ds.all fun d => match d.value with
    | .code b => srcB [] b
    | .extern _ => true

theorem progOK_of_srcProgB {ds : List (Decl .impure)} (h : srcProgB ds = true) :
    ProgOK (IProg.ofDecls ds) := by
  intro g d body hd hb
  obtain ⟨hmem, -⟩ := IProg.ofDecls_decl hd
  have := List.all_eq_true.mp h d hmem
  simp only [hb] at this
  exact this

theorem ofDecls_prim (ds : List (Decl .impure)) : ∀ g, (IProg.ofDecls ds).prim? g = none :=
  fun _ => rfl

theorem arOK_rtOf (ds : List (Decl .impure)) (widths : List ((Name × Nat) × Nat)) :
    ArOK (rtOf ds widths) (IProg.ofDecls ds) := by
  intro g ar h
  show ((IProg.ofDecls ds).arity? g).getD 0 = ar
  rw [h]; rfl

/-- The semantic conjunct of `CallGuard` holds for programs that pass the check. -/
theorem guard_srcOK {ds : List (Decl .impure)} {widths : List ((Name × Nat) × Nat)}
    (hsrc : srcProgB ds = true) (s : ByteArray) (args : Array RuntimeValue) (m : MemoryState) :
    ∀ (g : Name) (d : Decl .impure) (body : Code .impure) (ps : List RTy) (rt : RTy) (n : Nat)
      (vs : List IVal) (w : IVal), SigT (IProg.ofDecls ds) g d ps rt → sym (mangle (nameStr g)) = s →
      d.value = .code body → RvListT (rtOf ds widths) m ps vs args.toList →
      callDecl (IProg.ofDecls ds) n g vs = .ok w →
      SrcOK (rtOf ds widths) (IProg.ofDecls ds) g n (bindParams [] (declParams d) vs) body := by
  intro g d body ps rt n vs w hsig _ hb hrl _
  exact srcOK_decl (progOK_of_srcProgB hsrc) (ofDecls_prim ds) hsig.1 hb
    (rvListT_deepOK (arOK_rtOf ds widths) hrl) n

/-- **The guard of the model reduces to the global objects and the conformance of the
    arguments** for every program that passes the check. -/
theorem callGuard_iff {T : MTy → TypeAttr} {ds : List (Decl .impure)}
    {widths : List ((Name × Nat) × Nat)} (hsrc : srcProgB ds = true) (fn : MFunc) (s : ByteArray)
    (a : Array RuntimeValue) (m : MemoryState) :
    CallGuard T (rtOf ds widths) (IProg.ofDecls ds) fn s a m ↔ GlobalsOK m ∧ ArgsFitM T fn a := by
  constructor
  · exact fun h => ⟨h.1, h.2.1⟩
  · exact fun h => ⟨h.1, h.2, guard_srcOK hsrc s a m⟩

open Classical in
/-- `knotCallC` with the guard `GlobalsOK m ∧ ArgsFitM T fn a`. -/
noncomputable def knotCallS (T : MTy → TypeAttr) (fns : List MFunc) : Nat → CallOracle
  | 0 => fun s a m => if s = sym "pg_alloc" then pgAlloc a m else .fail none
  | k + 1 => fun s a m =>
    if s = sym "pg_alloc" then pgAlloc a m else
    match fns.find? (fun fn => sym fn.name == s) with
    | some fn =>
      if GlobalsOK m ∧ ArgsFitM T fn a then
        match runFuncCFG T (knotCallS T fns k) k fn a m with
        | .ok (m', rs) => if RsConform T fn.ret rs then .ok (m', rs) else .fail none
        | x => x
      else .fail none
    | none => .fail none

theorem knotCallC_eq_S {T : MTy → TypeAttr} {ds : List (Decl .impure)}
    {widths : List ((Name × Nat) × Nat)} (hsrc : srcProgB ds = true) (fns : List MFunc) :
    ∀ k, knotCallC T (rtOf ds widths) (IProg.ofDecls ds) fns k = knotCallS T fns k
  | 0 => by funext s a m; simp [knotCallC, knotCallS]
  | k + 1 => by
    funext s a m
    have ih := knotCallC_eq_S (T := T) (widths := widths) hsrc fns k
    simp only [knotCallC, knotCallS, ih]
    by_cases hs : s = sym "pg_alloc"
    · simp [hs]
    · simp only [hs, ite_false]
      cases hf : fns.find? (fun fn => sym fn.name == s) with
      | none => rfl
      | some fn =>
        have hg := callGuard_iff (T := T) (widths := widths) hsrc fn s a m
        by_cases hc : GlobalsOK m ∧ ArgsFitM T fn a
        · simp only [hc, hg.mpr hc, and_self, ite_true] <;> rfl
        · have hc' : ¬ CallGuard T (rtOf ds widths) (IProg.ofDecls ds) fn s a m := fun h => hc (hg.mp h)
          simp only [hc, hc', ite_false]

open Classical in
/-- `knotCall2C` with the guard `GlobalsOK m ∧ ArgsFitM T fn a`. -/
noncomputable def knotCall2S (T : MTy → TypeAttr) (fns : List MFunc) : Nat → CallOracle
  | 0 => fun s a m => if s = sym "pg_alloc" then pgAlloc a m else .fail none
  | k + 1 => fun s a m =>
    if s = sym "pg_alloc" then pgAlloc a m
    else if s = sym "pg_apply_1" then
      match applyOneFn (knotCall2S T fns k) (T (.i 16)) (T .ptr) a m with
      | .ok (m', rs) => if RsConform T .ptr rs then .ok (m', rs) else .fail none
      | x => x
    else match fns.find? (fun fn => sym fn.name == s) with
      | some fn =>
        if GlobalsOK m ∧ ArgsFitM T fn a then
          match runFuncCFG T (knotCall2S T fns k) k fn a m with
          | .ok (m', rs) => if RsConform T fn.ret rs then .ok (m', rs) else .fail none
          | x => x
        else .fail none
      | none => .fail none

theorem knotCall2C_eq_S {T : MTy → TypeAttr} {ds : List (Decl .impure)}
    {widths : List ((Name × Nat) × Nat)} (hsrc : srcProgB ds = true) (fns : List MFunc) :
    ∀ k, knotCall2C T (rtOf ds widths) (IProg.ofDecls ds) fns k = knotCall2S T fns k
  | 0 => by funext s a m; simp [knotCall2C, knotCall2S]
  | k + 1 => by
    funext s a m
    have ih := knotCall2C_eq_S (T := T) (widths := widths) hsrc fns k
    simp only [knotCall2C, knotCall2S, ih]
    by_cases hs : s = sym "pg_alloc"
    · simp [hs]
    · by_cases hs2 : s = sym "pg_apply_1"
      · subst hs2; simp only [if_neg hs, ite_true]; rfl
      · simp only [hs, hs2, ite_false]
        cases hf : fns.find? (fun fn => sym fn.name == s) with
        | none => rfl
        | some fn =>
          have hg := callGuard_iff (T := T) (widths := widths) hsrc fn s a m
          by_cases hc : GlobalsOK m ∧ ArgsFitM T fn a
          · simp only [hc, hg.mpr hc, and_self, ite_true] <;> rfl
          · have hc' : ¬ CallGuard T (rtOf ds widths) (IProg.ofDecls ds) fn s a m := fun h => hc (hg.mp h)
            simp only [hc, hc', ite_false]

/-- **The main theorem (no closures applied), with the model whose guard is the global objects
    and the conformance of the arguments.** Hypotheses: `Bool` checks on the program
    (`InFragment`, `srcProgB`, `namesB`, `arB`) and on the parsed module (`shapesB`), the external
    `pg_alloc`, and the start memory. -/
theorem pure_veir_correctS {vctx : WfIRContext OpCode} {M : ModuleEnv vctx}
    {T : MTy → TypeAttr} {ds : List (Decl .impure)} {ns : List Name}
    {widths : List ((Name × Nat) × Nat)} {m₀ : MemoryState}
    (hfrag : InFragment (rtOf ds widths) (IProg.ofDecls ds) ds = true)
    (hsrc : srcProgB ds = true)
    (hnames : namesB ds = true) (har : arB ds = true)
    (hptr : ∃ pa : LLVM.PointerType, (T .ptr).val = .llvmPointerType pa)
    (hint : ∀ w, ∃ sg : IntegerType.Signedness, (T (.i w)).val = .integerType ⟨w, sg⟩)
    (hsh : shapesB M T (tyOf (declFns (IProg.ofDecls ds) ds ns))
      (declFns (IProg.ofDecls ds) ds ns) = true)
    (halloc : ∀ a m, interpretSym M (sym "pg_alloc") a m = pgAlloc a m)
    (hheap : HeapInv m₀) (hglob : GlobalsOK m₀)
    {main : Name} {d : Decl .impure} {rt : RTy} (hsig : SigT (IProg.ofDecls ds) main d [] rt)
    {n : Nat} {v : IVal} (h : evalDecl (IProg.ofDecls ds) n main = .ok v) :
    (∀ k, OkOrFail (knotCallS T (declFns (IProg.ofDecls ds) ds ns) k (sym (mangle (nameStr main))) #[] m₀)
      fun r => Extends m₀ r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv (rtOf ds widths) r.1 rt v rv) ∧
    (∀ k r, knotCallS T (declFns (IProg.ofDecls ds) ds ns) k (sym (mangle (nameStr main))) #[] m₀ = .ok r →
      interpretSym M (sym (mangle (nameStr main))) #[] m₀ = .ok r ∧
      Extends m₀ r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv (rtOf ds widths) r.1 rt v rv) := by
  have e := knotCallC_eq_S (T := T) (widths := widths) hsrc (declFns (IProg.ofDecls ds) ds ns)
  have := pure_veir_correctB (M := M) hfrag hnames har hptr hint hsh halloc hheap hglob hsig h
  simp only [e] at this
  exact this

/-- **The main theorem with closures**, with the model `knotCall2S`; hypotheses as
    `pure_veir_correct2D` and `srcProgB`. -/
theorem pure_veir_correct2S {vctx : WfIRContext OpCode} {M : ModuleEnv vctx}
    {T : MTy → TypeAttr} {ds : List (Decl .impure)} {ns cs : List Name}
    {widths : List ((Name × Nat) × Nat)} {m₀ : MemoryState}
    (hfrag : InFragment (rtOf ds widths) (IProg.ofDecls ds) ds = true)
    (hsrc : srcProgB ds = true)
    (hnames : namesB2 ds = true) (hcs : closB ds cs = true) (har : arB ds = true)
    (hptr : ∃ pa : LLVM.PointerType, (T .ptr).val = .llvmPointerType pa)
    (hint : ∀ w, ∃ sg : IntegerType.Signedness, (T (.i w)).val = .integerType ⟨w, sg⟩)
    (hsh : shapesB M T (tyOf2 (fns2 (IProg.ofDecls ds) ds ns cs))
      (fns2 (IProg.ofDecls ds) ds ns cs) = true)
    (hshA : funcShapedA M T tyPtrAll applyFnLit (vmList M applyFnLit) (ptrList M applyFnLit) = true)
    (halloc : ∀ a m, interpretSym M (sym "pg_alloc") a m = pgAlloc a m)
    (hheap : HeapInv m₀) (hglob : GlobalsOK m₀)
    {main : Name} {d : Decl .impure} {rt : RTy} (hsig : SigT (IProg.ofDecls ds) main d [] rt)
    {n : Nat} {v : IVal} (h : evalDecl (IProg.ofDecls ds) n main = .ok v) :
    (∀ k, OkOrFail (knotCall2S T (fns2 (IProg.ofDecls ds) ds ns cs) k (sym (mangle (nameStr main))) #[] m₀)
      fun r => Extends m₀ r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv (rtOf ds widths) r.1 rt v rv) ∧
    (∀ k r, knotCall2S T (fns2 (IProg.ofDecls ds) ds ns cs) k (sym (mangle (nameStr main))) #[] m₀ = .ok r →
      interpretSym M (sym (mangle (nameStr main))) #[] m₀ = .ok r ∧
      Extends m₀ r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv (rtOf ds widths) r.1 rt v rv) := by
  have e := knotCall2C_eq_S (T := T) (widths := widths) hsrc (fns2 (IProg.ofDecls ds) ds ns cs)
  have := pure_veir_correct2D (M := M) hfrag hnames hcs har hptr hint hsh hshA halloc hheap hglob hsig h
  simp only [e] at this
  exact this

end PureVeir.Proof
