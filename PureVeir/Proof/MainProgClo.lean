module

public import PureVeir.Proof.KnotClo
public import PureVeir.Proof.MainProg

/-!
# The main theorem with closures, for a program given by its declarations

The functions of the knot are the compilations of the declarations (`declFns`) and the
companions of the declarations with object signatures (`cloFns`). The program-side hypotheses
are `InFragment`, `arB` and the names check `namesB2` (the symbols of the declarations and of
their companions are distinct and are neither `pg_alloc` nor `pg_apply_1`).
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

theorem compileClo_name {Pg : IProg} {ms ms' : ModState} {f : Name} {fn : MFunc}
    (h : Compiler.compileClo Pg ms f = .ok (fn, ms')) : fn.name = mangle (nameStr f) ++ "._clo" := by
  unfold Compiler.compileClo at h
  simp only [runFn, bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  · simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    rfl

def cloFns (Pg : IProg) (cs : List Name) : List MFunc :=
  cs.filterMap fun f => match objSigB Pg f with
    | some _ =>
      match Compiler.compileClo Pg {} f with
      | .ok (fn, _) => some fn
      | .error _ => none
    | none => none

def fns2 (Pg : IProg) (ds : List (Decl .impure)) (ns cs : List Name) (N : Bool := false) : List MFunc :=
  declFns Pg ds ns N ++ cloFns Pg cs

/-- Every companion target is a declaration of the list. -/
def closB (ds : List (Decl .impure)) (cs : List Name) : Bool :=
  cs.all fun c => ds.any fun d => decide (d.name = c)

def namesB2 (ds : List (Decl .impure)) : Bool :=
  decide ((ds.map (fun d => mangle (nameStr d.name)) ++
    ds.map (fun d => mangle (nameStr d.name) ++ "._clo")).Nodup) &&
  ds.all fun d => decide (mangle (nameStr d.name) ≠ "pg_alloc") &&
    decide (mangle (nameStr d.name) ≠ "pg_apply_1") &&
    decide (mangle (nameStr d.name) ++ "._clo" ≠ "pg_alloc") &&
    decide (mangle (nameStr d.name) ++ "._clo" ≠ "pg_apply_1")

theorem mem_cloFns {Pg : IProg} {ds : List (Decl .impure)} {cs : List Name} {fn : MFunc}
    (hcs : closB ds cs = true)
    (h : fn ∈ cloFns Pg cs) : ∃ d ∈ ds, ∃ dd, objSigB Pg d.name = some dd ∧
      ∃ ms', Compiler.compileClo Pg {} d.name = .ok (fn, ms') := by
  simp only [cloFns, List.mem_filterMap] at h
  obtain ⟨f, hf, hc⟩ := h
  simp only [closB, List.all_eq_true, List.any_eq_true, decide_eq_true_eq] at hcs
  obtain ⟨d, hd, rfl⟩ := hcs f hf
  split at hc
  · rename_i dd hdd
    split at hc
    · rename_i fn' ms' heq
      cases hc; exact ⟨d, hd, dd, hdd, ms', heq⟩
    · cases hc
  · cases hc

theorem knotLinked2_of_checks {ds : List (Decl .impure)} {ns cs : List Name} {R : RtCtx}
    [NoKinds R] (hfrag : InFragment R (IProg.ofDecls ds) ds = true) (hnames : namesB2 ds = true)
    (hcs : closB ds cs = true)
    (hrclo : ∀ f, R.cloSym f = sym (mangle (nameStr f) ++ "._clo")) :
    KnotLinked2 R (IProg.ofDecls ds) (fns2 (IProg.ofDecls ds) ds ns cs) := by
  simp only [namesB2, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hnames
  obtain ⟨hnd, hall⟩ := hnames
  rw [List.nodup_append] at hnd
  obtain ⟨hnd1, hnd2, hdisj⟩ := hnd
  refine ⟨?_, ?_, ?_, ?_, fun _ => rfl⟩
  · intro g d fn hd hfn
    obtain ⟨hmem, rfl⟩ := IProg.ofDecls_decl hd
    obtain ⟨hfm, hp⟩ := find?_some_mem hfn
    simp only [beq_iff_eq] at hp
    have hname := sym_inj hp
    rcases List.mem_append.mp hfm with h1 | h1
    · obtain ⟨d', hd', ms', hc⟩ := mem_declFns h1
      have hn : mangle (nameStr d'.name) = mangle (nameStr d.name) := by
        rw [← compileDecl_name hc]; exact hname
      have hdd : d' = d := nodup_map_inj hnd1 hd' hmem hn
      subst hdd
      exact ⟨rfl, InFragment.sound hfrag d' hmem, {}, ms', by rw [NoKinds.bit (R := R)]; exact hc⟩
    · obtain ⟨d', hd', dd, -, ms', hc⟩ := mem_cloFns hcs h1
      exfalso
      refine hdisj (mangle (nameStr d.name)) (List.mem_map_of_mem hmem)
        (mangle (nameStr d'.name) ++ "._clo") (List.mem_map.mpr ⟨d', hd', rfl⟩) ?_
      rw [← hname, compileClo_name hc]
  · intro f d fn hd hfn
    obtain ⟨hmem, rfl⟩ := IProg.ofDecls_decl hd
    obtain ⟨hfm, hp⟩ := find?_some_mem hfn
    simp only [beq_iff_eq, hrclo] at hp
    have hname := sym_inj hp
    rcases List.mem_append.mp hfm with h1 | h1
    · obtain ⟨d', hd', ms', hc⟩ := mem_declFns h1
      exfalso
      refine hdisj (mangle (nameStr d'.name)) (List.mem_map_of_mem hd')
        (mangle (nameStr d.name) ++ "._clo") (List.mem_map.mpr ⟨d, hmem, rfl⟩) ?_
      rw [← hname, compileDecl_name hc]
    · obtain ⟨d', hd', dd, hdd, ms', hc⟩ := mem_cloFns hcs h1
      have hn : mangle (nameStr d'.name) ++ "._clo" = mangle (nameStr d.name) ++ "._clo" := by
        rw [← compileClo_name hc]; exact hname
      have he : d' = d := nodup_map_inj (f := fun d => mangle (nameStr d.name) ++ "._clo") hnd2 hd' hmem hn
      subst he
      have hsig := objSigB_sound hdd
      have : dd = d' := by
        have h2 := hsig.1; rw [hd] at h2; exact (Option.some.inj h2).symm
      subst this
      exact ⟨hsig, {}, ms', hc⟩
  · intro g d hd
    obtain ⟨hmem, rfl⟩ := IProg.ofDecls_decl hd
    exact ⟨(hall d hmem).1.1.1, (hall d hmem).1.1.2⟩
  · intro f d hd
    obtain ⟨hmem, rfl⟩ := IProg.ofDecls_decl hd
    rw [hrclo]
    exact ⟨fun h => (hall d hmem).1.2 (sym_inj h), fun h => (hall d hmem).2 (sym_inj h)⟩

theorem rtOf_arAll {ds : List (Decl .impure)} (h : arB ds = true) :
    ∀ g ar, (IProg.ofDecls ds).arity? g = some ar → ar < 2 ^ 16 := by
  intro g ar hg
  simp only [IProg.arity?] at hg
  split at hg
  · rename_i d hd
    cases hg
    obtain ⟨hmem, -⟩ := IProg.ofDecls_decl hd
    simp only [arB, List.all_eq_true, decide_eq_true_eq] at h
    exact h d hmem
  · simp [IProg.ofDecls] at hg

/-- **The main theorem with closures for a program given by its declarations.** -/
theorem pure_veir_correct2_ds {vctx : WfIRContext OpCode} {M : ModuleEnv vctx}
    {T : MTy → TypeAttr} {ds : List (Decl .impure)} {ns cs : List Name}
    {widths : List ((Name × Nat) × Nat)} {m₀ : MemoryState}
    (hfrag : InFragment (rtOf ds widths) (IProg.ofDecls ds) ds = true)
    (hnames : namesB2 ds = true) (hcs : closB ds cs = true) (har : arB ds = true)
    (hptr : ∃ pa : LLVM.PointerType, (T .ptr).val = .llvmPointerType pa)
    (hint : ∀ w, ∃ sg : IntegerType.Signedness, (T (.i w)).val = .integerType ⟨w, sg⟩)
    (hfl : ∀ fn ∈ fns2 (IProg.ofDecls ds) ds ns cs, FuncLinkCFG M T fn)
    (happ : ApplyLink M T)
    (halloc : ∀ a m, interpretSym M (sym "pg_alloc") a m = pgAlloc a m)
    (hheap : HeapInv m₀) (hglob : GlobalsOK m₀)
    {main : Name} {d : Decl .impure} {rt : RTy} (hsig : SigT (IProg.ofDecls ds) main d [] rt)
    {n : Nat} {v : IVal} (h : evalDecl (IProg.ofDecls ds) n main = .ok v) :
    (∀ k, OkOrFail (knotCall2 T (rtOf ds widths) (IProg.ofDecls ds) (fns2 (IProg.ofDecls ds) ds ns cs) k
        (sym (mangle (nameStr main))) #[] m₀)
      fun r => Extends m₀ r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv (rtOf ds widths) r.1 rt v rv) ∧
    (∀ k r, knotCall2 T (rtOf ds widths) (IProg.ofDecls ds) (fns2 (IProg.ofDecls ds) ds ns cs) k
        (sym (mangle (nameStr main))) #[] m₀ = .ok r →
      interpretSym M (sym (mangle (nameStr main))) #[] m₀ = .ok r ∧
      Extends m₀ r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv (rtOf ds widths) r.1 rt v rv) :=
  pure_veir_correct2
    { tptr := hptr, tint := hint, rar := rtOf_rar ds widths, rclo := fun _ _ _ => rfl,
      arAll := rtOf_arAll har, linked := knotLinked2_of_checks hfrag hnames hcs (fun _ => rfl),
      link := hfl, apply := happ, alloc := halloc, heap := hheap, globals := hglob } hsig h

end PureVeir.Proof
