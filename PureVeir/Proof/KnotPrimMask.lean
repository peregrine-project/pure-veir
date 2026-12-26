module

public import PureVeir.Proof.KnotPrim

/-!
# The link with builtins

The emitted builtins call `pg_unsupported`, so the shape check of their `call` operations needs a
result type for that symbol: `tyOfP fns` types it as a pointer (its declaration in the module),
and is `tyOf fns` elsewhere. No function of the knot has that name, so the model fails there
and the masked link goes through as for `tyOf` (`knotCallC_le_maskP`).
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

/-- The result type of a runtime entry point (`rtExterns`, the Lean-runtime development). -/
def rtTy (s : ByteArray) : Option MTy :=
  (rtExterns.find? (fun e => sym e.name == s)).map (·.ret)

/-- The result types the masked oracle checks, with `pg_unsupported` (a pointer) and the runtime
    entry points. -/
def tyOfP (fns : List MFunc) (s : ByteArray) : Option MTy :=
  if s = sym "pg_unsupported" then some .ptr else
  match rtTy s with
  | some t => some t
  | none => tyOf fns s

theorem rtTy_none {s : ByteArray} (h : ∀ n ∈ rtNames, s ≠ sym n) : rtTy s = none := by
  unfold rtTy
  rw [Option.map_eq_none_iff, List.find?_eq_none]
  intro e he hs
  simp only [beq_iff_eq] at hs
  exact h e.name (List.mem_map_of_mem he) hs.symm

theorem sym_ne {a b : String} (h : a ≠ b) : sym a ≠ sym b := fun e => h (sym_inj e)

/-- A result of `knotCallC` is a result of the masked oracle for `tyOfP`. -/
theorem knotCallC_le_maskP {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {T : MTy → TypeAttr}
    {R : RtCtx} {Pg : IProg} {fns : List MFunc} {pa : LLVM.PointerType}
    (hT : (T .ptr).val = .llvmPointerType pa)
    (hcall : ∀ a m, interpretSym M (sym "pg_alloc") a m = pgAlloc a m)
    (hnu : ∀ fn ∈ fns, fn.name ≠ "pg_unsupported")
    (hnr : ∀ fn ∈ fns, fn.name ∉ rtNames)
    (hlink : ∀ fn ∈ fns, FuncLinkMask M T (tyOfP fns) fn) :
    ∀ k, OracleLe (knotCallC T R Pg fns k) (maskOracle M T (tyOfP fns)) := by
  have hau : sym "pg_alloc" ≠ sym "pg_unsupported" := sym_ne (by decide)
  have halloc : ∀ a m r, pgAlloc a m = .ok r →
      maskOracle M T (tyOfP fns) (sym "pg_alloc") a m = .ok r := by
    intro a m r h
    obtain ⟨m', rs⟩ := r
    unfold maskOracle
    rw [hcall, h]
    simp only
    rw [if_pos]
    intro t ht
    have hrn : rtTy (sym "pg_alloc") = none := rtTy_none fun n hn h => by
      have := sym_inj h; subst this; simp [rtNames, rtExterns] at hn
    simp only [tyOfP, hau, hrn, tyOf, ite_true, ite_false, Option.some.injEq] at ht
    subst ht
    exact pgAlloc_conforms hT h
  intro k
  induction k with
  | zero =>
    intro s a m r h
    simp only [knotCallC] at h
    split at h
    · rename_i hs; subst hs; exact halloc a m r h
    · cases h
  | succ k ih =>
    intro s a m r h
    simp only [knotCallC] at h
    split at h
    · rename_i hs; subst hs; exact halloc a m r h
    · rename_i hs
      split at h
      · rename_i fn hfn
        obtain ⟨hmem, hp⟩ := find?_some_mem hfn
        simp only [beq_iff_eq] at hp
        have hsu : s ≠ sym "pg_unsupported" := by rw [← hp]; exact sym_ne (hnu fn hmem)
        have hrn : rtTy s = none := rtTy_none fun n hn h => by
          rw [← hp] at h; exact hnr fn hmem (by rw [sym_inj h]; exact hn)
        split at h
        · rename_i hg
          cases hrun : runFuncCFG T (knotCallC T R Pg fns k) k fn a m with
          | ok v =>
            obtain ⟨m', rs⟩ := v
            rw [hrun] at h
            simp only at h
            split at h
            · rename_i hc
              cases h
              have hI := hlink fn hmem a m k (m', rs) hg.2.1 (runFuncCFG_le ih k fn a m _ hrun)
              unfold maskOracle
              rw [← hp, hI]
              simp only
              rw [if_pos]
              intro t ht
              rw [hp] at ht
              simp only [tyOfP, hsu, hrn, tyOf, hs, ite_false, hfn, Option.map_some,
                Option.some.injEq] at ht
              subst ht; exact hc
            · cases h
          | ub op => rw [hrun] at h; cases h
          | fail op => rw [hrun] at h; cases h
        · cases h
      · cases h

/-! ## The main theorem with builtins -/

/-- **The main theorem with builtins, for the model `knotCallC`.** As `pure_veir_correctC`, with
    the functions of the knot linked by `KnotLinkedP` (builtins included) and their shapes checked
    against `tyOfP`. -/
theorem pure_veir_correctCP {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {T : MTy → TypeAttr}
    {R : RtCtx} {Pg : IProg} {fns : List MFunc} {m₀ : MemoryState}
    (hptr : ∃ pa : LLVM.PointerType, (T .ptr).val = .llvmPointerType pa)
    (hint : ∀ w, ∃ sg : IntegerType.Signedness, (T (.i w)).val = .integerType ⟨w, sg⟩)
    (hrar : ∀ g ar, Pg.arity? g = some ar → R.arity g = ar)
    (hrclo : ∀ f d, ObjSig Pg f d → R.cloSym f = sym (mangle (nameStr f) ++ "._clo"))
    (har16 : ∀ f d, ObjSig Pg f d → R.arity f < 2 ^ 16)
    (hL : KnotLinkedP R Pg fns)
    (hsh : ∀ fn ∈ fns, FuncShapedC M T (tyOfP fns) fn)
    (halloc : ∀ a m, interpretSym M (sym "pg_alloc") a m = pgAlloc a m)
    (hheap : HeapInv m₀)
    {main : Name} {d : Decl .impure} {rt : RTy} (hsig : SigT Pg main d [] rt)
    {n : Nat} {v : IVal} (h : evalDecl Pg n main = .ok v) :
    (∀ k, OkOrFail (knotCallC T R Pg fns k (sym (mangle (nameStr main))) #[] m₀)
      fun r => Extends m₀ r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv R r.1 rt v rv) ∧
    (∀ k r, knotCallC T R Pg fns k (sym (mangle (nameStr main))) #[] m₀ = .ok r →
      interpretSym M (sym (mangle (nameStr main))) #[] m₀ = .ok r ∧
      Extends m₀ r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv R r.1 rt v rv) := by
  obtain ⟨pa, hT⟩ := hptr
  have hcd : callDecl Pg (n + 1) main [] = .ok v := by
    obtain ⟨hd, ⟨b, hb⟩, hps, -⟩ := hsig
    have hp : d.params.size = 0 := by
      have := mapM_rtyOf_length _ _ hps; simp at this; exact this.symm
    exact callDecl_of_evalDecl hd hb hp h
  have hrl : RvListT R m₀ [] [] [] := ⟨rfl, rfl, fun j h1 => absurd h1 (Nat.not_lt_zero _)⟩
  have hspec : ∀ k, OkOrFail (knotCallC T R Pg fns k (sym (mangle (nameStr main))) #[] m₀)
      fun r => Extends m₀ r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv R r.1 rt v rv := fun k =>
    knotCP hT hint hrar hrclo har16 hL (n + 1) k main d [] rt hsig m₀ [] [] v hheap hrl hcd
  have hle := knotCallC_le_maskP (R := R) (Pg := Pg) hT halloc hL.notUnsupported hL.notRt
    (fun fn h => funcLinkMask_of_shaped (hsh fn h))
  refine ⟨hspec, fun k r hr => ⟨?_, ?_⟩⟩
  · have hm := hle (k) _ _ _ _ hr
    have := mask_le M T (tyOfP fns) (sym (mangle (nameStr main))) #[] m₀
    rw [hm] at this
    rcases Interp.rel_iff.mp this with h1 | h1
    · cases h1
    · exact h1.symm
  · rcases hspec k with ⟨op, hf⟩ | ⟨a, ha, hq⟩
    · rw [hr] at hf; cases hf
    · rw [hr] at ha; cases ha; exact hq

/-- **The main theorem with builtins (no closures applied)**, for a program given by its
    declarations with the builtins of `specPrims`, and the model `knotCallS` run on the emitted
    declarations and the emitted builtins `ps`. The hypotheses are those of `pure_veir_correctS`
    (with `namesP` for `namesB`, and the shapes of the emitted builtins in `shapesB`) and
    the platform part of `RuntimeSpec` (`PlatformSpec`). In this model the runtime entry points
    fail; `pure_veir_correctSR` (`KnotRt.lean`) runs them. -/
theorem pure_veir_correctSP {vctx : WfIRContext OpCode} {M : ModuleEnv vctx}
    {T : MTy → TypeAttr} {ds : List (Decl .impure)} {ns ps : List Name}
    {widths : List ((Name × Nat) × Nat)} {m₀ : MemoryState}
    (hrt : PlatformSpec ps)
    (hfrag : InFragment (rtOfP ds widths) (IProg.ofDeclsP ds) ds = true)
    (hsrc : srcProgB ds = true)
    (hnames : namesP ds = true) (har : arB ds = true)
    (hptr : ∃ pa : LLVM.PointerType, (T .ptr).val = .llvmPointerType pa)
    (hint : ∀ w, ∃ sg : IntegerType.Signedness, (T (.i w)).val = .integerType ⟨w, sg⟩)
    (hsh : shapesB M T (tyOfP (fnsP (IProg.ofDeclsP ds) ds ns ps))
      (fnsP (IProg.ofDeclsP ds) ds ns ps) = true)
    (halloc : ∀ a m, interpretSym M (sym "pg_alloc") a m = pgAlloc a m)
    (hheap : HeapInv m₀)
    {main : Name} {d : Decl .impure} {rt : RTy} (hsig : SigT (IProg.ofDeclsP ds) main d [] rt)
    {n : Nat} {v : IVal} (h : evalDecl (IProg.ofDeclsP ds) n main = .ok v) :
    (∀ k, OkOrFail (knotCallS T (fnsP (IProg.ofDeclsP ds) ds ns ps) k (sym (mangle (nameStr main))) #[] m₀)
      fun r => Extends m₀ r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv (rtOfP ds widths) r.1 rt v rv) ∧
    (∀ k r, knotCallS T (fnsP (IProg.ofDeclsP ds) ds ns ps) k (sym (mangle (nameStr main))) #[] m₀ = .ok r →
      interpretSym M (sym (mangle (nameStr main))) #[] m₀ = .ok r ∧
      Extends m₀ r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv (rtOfP ds widths) r.1 rt v rv) := by
  have e := knotCallC_eq_SP (T := T) (widths := widths) (N := NatRep.none) hsrc (fnsP (IProg.ofDeclsP ds) ds ns ps)
  have := pure_veir_correctCP (M := M) (m₀ := m₀) hptr hint (rtOfP_rar ds widths)
    (fun _ _ _ => rfl) (rtOfP_ar16 har) (knotLinkedP_ds hrt rfl hfrag hnames) (shapesB_sound hsh)
    halloc hheap hsig h
  simp only [e] at this
  exact this

end PureVeir.Proof
