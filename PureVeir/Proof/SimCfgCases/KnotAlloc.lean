module

public import PureVeir.Proof.KnotRt
public import PureVeir.Proof.SimCfgCases.AllocClause

/-!
# The knot with the allocator as a parameter

pure-veir's knot oracle `knotCall2CE` (`KnotRt.lean`) runs VeIR's allocation `pgAlloc` at
`pg_alloc`. `knotCall2CEA T R Pg E A fns` is the same oracle with an allocator `A` there; it is
`knotCall2CE` at `A := pgAlloc` (`knotCall2CEA_pgAlloc`). Its lemmas for the knot's cases:
`knotCall2CEA_alloc` (the oracle's `pg_alloc` is `A`, so it meets the allocation clause
`AllocSpecN` when `A` does, `knotCall2CEA_allocSpecN`), `knotCall2CEA_unsupported`,
`knotCall2CEA_models`, `knotCall2CEA_prim` (`knotCall2CE_*` with `A`). With them the main
simulation (lean-to-lambdabox `Middle/Contract/SimKnotA.lean`) is proved for every allocator
meeting the clause, CertiRocq's form with the collector `gc` a variable of the section.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

open Classical in
/-- **The knot oracle with the allocator `A` at `pg_alloc`** (`knotCall2CE` with `A` for
`pgAlloc`). -/
noncomputable def knotCall2CEA (T : MTy → TypeAttr) (R : RtCtx) (Pg : IProg) (E : CallOracle)
    (A : Array RuntimeValue → MemoryState → Interp (MemoryState × Array RuntimeValue))
    (fns : List MFunc) : Nat → CallOracle
  | 0 => fun s a m => if s = sym "pg_alloc" then A a m else .fail none
  | k + 1 => fun s a m =>
    if s = sym "pg_alloc" then A a m
    else if s = sym "pg_apply_1" then
      match RtHandlers.applyOneFnP (knotCall2CEA T R Pg E A fns k) (T (.i 16)) (T .ptr) a m with
      | .ok (m', rs) => if RsConform T .ptr rs then .ok (m', rs) else .fail none
      | x => x
    else match fns.find? (fun fn => sym fn.name == s) with
      | some fn =>
        if CallGuard T R Pg fn s a m then
          match runFuncCFG T (knotCall2CEA T R Pg E A fns k) k fn a m with
          | .ok (m', rs) => if RsConform T fn.ret rs then .ok (m', rs) else .fail none
          | x => x
        else .fail none
      | none => rtCall T E s a m

theorem knotCall2CEA_alloc (T : MTy → TypeAttr) (R : RtCtx) (Pg : IProg) (E : CallOracle)
    (A : Array RuntimeValue → MemoryState → Interp (MemoryState × Array RuntimeValue))
    (fns : List MFunc) (k : Nat) :
    ∀ a m, knotCall2CEA T R Pg E A fns k (sym "pg_alloc") a m = A a m := by
  intro a m; cases k <;> simp [knotCall2CEA]

/-- The knot's `pg_alloc` meets the allocation clause when the allocator does. -/
theorem knotCall2CEA_allocSpecN {T : MTy → TypeAttr} {R : RtCtx} {Pg : IProg} {E : CallOracle}
    {A : Array RuntimeValue → MemoryState → Interp (MemoryState × Array RuntimeValue)}
    {fns : List MFunc} (hA : AllocSpecN A) (k : Nat) :
    AllocSpecN (knotCall2CEA T R Pg E A fns k (sym "pg_alloc")) :=
  allocSpecN_of_eqA (knotCall2CEA_alloc T R Pg E A fns k) hA

/-- **At VeIR's allocation the oracle is pure-veir's knot oracle.** -/
theorem knotCall2CEA_pgAlloc (T : MTy → TypeAttr) (R : RtCtx) (Pg : IProg) (E : CallOracle)
    (fns : List MFunc) : ∀ k, knotCall2CEA T R Pg E pgAlloc fns k = knotCall2CE T R Pg E fns k
  | 0 => by funext s a m; simp [knotCall2CEA, knotCall2CE]
  | k + 1 => by
    have ih := knotCall2CEA_pgAlloc T R Pg E fns k
    funext s a m
    simp only [knotCall2CEA, knotCall2CE, ih]
    rfl

theorem knotCall2CEA_unsupported {T : MTy → TypeAttr} {R : RtCtx} {Pg : IProg} {E : CallOracle} {A : Array RuntimeValue → MemoryState → Interp (MemoryState × Array RuntimeValue)}
    {fns : List MFunc} (hnu : ∀ fn ∈ fns, fn.name ≠ "pg_unsupported") (k : Nat)
    (a : Array RuntimeValue) (m : MemoryState) :
    ∃ op, knotCall2CEA T R Pg E A fns k (sym "pg_unsupported") a m = .fail op := by
  have hne : sym "pg_unsupported" ≠ sym "pg_alloc" := sym_ne (by decide)
  have hne2 : sym "pg_unsupported" ≠ sym "pg_apply_1" := sym_ne (by decide)
  cases k with
  | zero => exact ⟨none, by simp [knotCall2CEA, hne]⟩
  | succ k =>
    simp only [knotCall2CEA, hne, hne2, ite_false]
    split
    · rename_i fn hfn
      obtain ⟨hmem, hp⟩ := find?_some_mem hfn
      simp only [beq_iff_eq] at hp
      exact absurd (sym_inj hp) (hnu fn hmem)
    · exact ⟨none, rtCall_none (rtTy_sym (by simp [rtNames, rtExterns]))⟩

theorem knotCall2CEA_models {T : MTy → TypeAttr} {R : RtCtx} {Pg : IProg} {E : CallOracle} {A : Array RuntimeValue → MemoryState → Interp (MemoryState × Array RuntimeValue)}
    {fns : List MFunc} {N : NatRep} (hm : RtModels N E) (hnr : ∀ fn ∈ fns, fn.name ∉ rtNames)
    (k : Nat) : RtModels N (knotCall2CEA T R Pg E A fns k) := by
  cases k with
  | zero =>
    refine RtModels.ofFailRt N fun s hs a m => ⟨none, ?_⟩
    have hne : sym s ≠ sym "pg_alloc" := fun h => by
      have := sym_inj h; subst this; simp [rtNames, rtExterns] at hs
    simp [knotCall2CEA, hne]
  | succ k =>
    refine hm.of_okOrFail fun s hs a m Q h => ?_
    have hne : sym s ≠ sym "pg_alloc" := fun h => by
      have := sym_inj h; subst this; simp [rtNames, rtExterns] at hs
    have hne2 : sym s ≠ sym "pg_apply_1" := fun h => by
      have := sym_inj h; subst this; simp [rtNames, rtExterns] at hs
    simp only [knotCall2CEA, hne, hne2, ite_false, notRt_find hnr hs]
    exact rtCall_okOrFail h

theorem knotCall2CEA_prim {T : MTy → TypeAttr} {R : RtCtx} {Pg : IProg} {fns : List MFunc}
    {pa : LLVM.PointerType} (hT : (T .ptr).val = .llvmPointerType pa)
    (hTi : ∀ w, ∃ sg : IntegerType.Signedness, (T (.i w)).val = .integerType ⟨w, sg⟩)
    (hL : KnotLinked2P R Pg fns) (hN : RtNamesOK R Pg) {E : CallOracle} {A : Array RuntimeValue → MemoryState → Interp (MemoryState × Array RuntimeValue)} (hm : RtModels R.nat E) {g : Name} {ps : List RTy} {rt : RTy} (hp : PrimSig Pg g ps rt)
    (j k : Nat) : CallSpecT R Pg (knotCall2CEA T R Pg E A fns k) g ps rt j := by
  intro m vs args w hinv hrl hcd
  obtain ⟨hpp, hna, hna2, hfn⟩ := hL.prim g ps rt hp
  have hres := callDecl_prim hp.1 hpp hcd
  have hne : sym (mangle (nameStr g)) ≠ sym "pg_alloc" := sym_ne hna
  have hne2 : sym (mangle (nameStr g)) ≠ sym "pg_apply_1" := sym_ne hna2
  cases k with
  | zero => exact .inl ⟨none, by simp [knotCall2CEA, hne]⟩
  | succ k =>
    simp only [knotCall2CEA, hne, hne2, ite_false]
    split
    · rename_i fn hf
      obtain ⟨hret, hspec⟩ := hfn fn hf
      split
      · have hP : ∀ r : MemoryState × Array RuntimeValue,
            (Extends m r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv R r.1 rt w rv) →
            RsConform T fn.ret r.2 := by
          rintro ⟨m', rs⟩ ⟨-, -, rv, hrs, hrv⟩ x hx
          simp only at hrs; subst hrs
          simp at hx; subst hx
          rw [hret]; exact rv_conforms hT hTi hrv
        refine OkOrFail.check ?_ hP
        exact hspec T hTi _ (knotCall2CEA_unsupported hL.notUnsupported k)
          (knotCall2CEA_models hm hL.notRt k) k m vs args w hinv hrl hres
      · exact .inl ⟨none, rfl⟩
    · exact .inl ⟨none, rtCall_none (rtTy_sym (hN.prim g ps rt hp))⟩

end PureVeir.Proof
