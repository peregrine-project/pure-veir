module

public import PureVeir.Proof.SimCfgCases.KnotAllocO
public import PureVeir.Proof.ApplyAgree
public import PureVeir.Proof.ShapesA
import all Veir.Interpreter.Memory.Allocation
import all Veir.Data.LLVM.Int.Basic

/-!
# The link of `pg_apply_1` allocating through the oracle to VeIR

The whole-program link of the model of `pg_apply_1` to VeIR's run of the emitted `pg_apply_1`
(`applyLinkC_lit`, `ApplyAgree.lean`) holds only at VeIR's allocator: the model `applyOneFn`
allocates with VeIR's `MemoryState.alloc`, the emitted function calls `pg_alloc`. With the model
allocating through the oracle (`applyOneFnO`, `ApplyAlloc.lean`) both call the module's
`pg_alloc`, so the link holds for every allocator:

* `applyOneFnO_runs_lit`: a run of `applyOneFnO` with VeIR's oracle and a pointer result is the
  model's run of `applyFnLit` with the masked oracle (the whole-program `applyOneFn_runs_lit` without the
  hypothesis that `pg_alloc` is `pgAlloc`);
* `ApplyLinkCO`, `applyLinkCO_lit`: the link of `pg_apply_1` from the shapes of the parsed
  `pg_apply_1`, for every module;
* `applyOneBodyO_le`, `applyOneFnO_le`: monotone in the oracle;
* `knotCall2CEAO_le_mask`: the model with the allocator `A` at `pg_alloc` is below VeIR's masked
  oracle, when VeIR's `pg_alloc` is `A` and `A`'s results are pointers.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure

theorem size_partialB (nf : BitVec 16) :
    BitVec.setWidth 64 nf * 8#64 + 24#64 + 8#64 = BitVec.ofNat 64 (cloObjOff nf.toNat + 8) := by
  apply BitVec.eq_of_toNat_eq
  have := nf.isLt
  simp only [cloObjOff, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

set_option maxRecDepth 200000 in
/-- A run of the run-time model `applyOneFn` with a pointer result is a run of the model of `applyFnLit`
    (two blocks: the entry and one branch), with the oracle that masks non-pointer results. -/
theorem applyOneFnO_runs_lit {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {T : MTy → TypeAttr}
    {pa : LLVM.PointerType} (hT : (T .ptr).val = .llvmPointerType pa)
    (c : Pointer) (x : LLVM.Ptr) (m : MemoryState) (r : MemoryState × Array RuntimeValue)
    (h : applyOneFnO (interpretSym M) (T (.i 16)) (T .ptr) #[.addr (.val c), .addr x] m = .ok r)
    (hconf : ∀ rv ∈ r.2.toList, rv.Conforms (T .ptr)) :
    runFuncCFG T (maskOracle M T tyPtrAll) 2 applyFnLit #[.addr (.val c), .addr x] m = .ok r := by
  simp only [applyOneFnO] at h
  obtain ⟨⟨mb, rv⟩, hb, h⟩ := Interp.bind_eq_ok h
  simp only [Interp.pure_eq, Interp.ok.injEq] at h
  subst h
  generalize hmd : ({ m with depth := m.depth + 1 } : MemoryState) = md at hb
  simp only [applyOneBodyO] at hb
  obtain ⟨v1, hl1, hb⟩ := Interp.bind_eq_ok hb
  split at hb
  rotate_left
  · cases hb
  rename_i ar
  obtain ⟨v2, hl2, hb⟩ := Interp.bind_eq_ok hb
  split at hb
  rotate_left
  · cases hb
  rename_i nf
  simp only [runFuncCFG, applyFnLit, bindArgs, Option.map_some, Option.map]
  rw [hmd]
  simp only [cloArityOff, cloNumFixedOff] at hl1 hl2
  simp [runFrom, execOps, execOp, regs_set_apply, gepSem_lit, Interp.bind_ok, hl1, hl2, castSem,
    binopSem, Regs.int, LLVM.Int.zext, LLVM.Int.add, LLVM.Int.mul, LLVM.Int.icmp,
    LLVM.IntPred.fromNat, blockOf, bindInto, Id.run, LLVM.IntPred.eval, ult_cond]
  by_cases hcase : nf.toNat + 1 < ar.toNat
  · simp only [hcase, ite_true] at hb ⊢
    obtain ⟨⟨m1, d⟩, ha, hb⟩ := Interp.bind_eq_ok hb
    obtain ⟨m2, hm, hb⟩ := Interp.bind_eq_ok hb
    obtain ⟨m3, hs3, hb⟩ := Interp.bind_eq_ok hb
    obtain ⟨m4, hs4, hb⟩ := Interp.bind_eq_ok hb
    simp only [Interp.pure_eq, Interp.ok.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    have hpa : maskOracle M T tyPtrAll (sym "pg_alloc")
        #[.int 64 (.val (BitVec.setWidth 64 nf * 8#64 + 24#64 + 8#64))] md =
          .ok (m1, #[.addr (.val d)]) := by
      unfold allocVia at ha
      obtain ⟨⟨m1', rs⟩, hc0, ha⟩ := Interp.bind_eq_ok ha
      have hrs : rs = #[.addr (.val d)] ∧ m1' = m1 := by
        dsimp only at ha
        cases hl : rs.toList with
        | nil => rw [hl] at ha; cases ha
        | cons v t =>
          cases t with
          | cons _ _ => rw [hl] at ha; split at ha <;> simp_all
          | nil =>
            rw [hl] at ha
            split at ha
            · rename_i d' hd'
              simp only [Interp.pure_eq, Interp.ok.injEq, Prod.mk.injEq] at ha
              obtain ⟨rfl, rfl⟩ := ha
              simp only [List.cons.injEq, and_true] at hd'
              subst hd'
              exact ⟨Array.ext' (by simpa using hl), rfl⟩
            · cases ha
      obtain ⟨rfl, rfl⟩ := hrs
      rw [size_partialB nf]
      refine mask_ok hc0 fun rv hrv => ?_
      simp at hrv; subst hrv; exact conforms_addr ⟨pa, hT⟩ _
    have hnf := nf.isLt
    have hmod : (nf.toNat * 8 + 24) % 18446744073709551616 = 24 + 8 * nf.toNat := by omega
    have hne : ¬ (24 + 8 * nf.toNat = 0) := by omega
    simp only [cloNumFixedOff] at hs3
    have hne' : ¬ (cloObjOff nf.toNat = 0) := by simp [cloObjOff]
    simp only [hpa, Interp.bind_ok, regs_set_apply, String.reduceEq, ite_true, ite_false,
      ↓reduceIte, List.toList_toArray, Array.toList, execOps, execOp, Option.some.injEq,
      len_partial, hne', hm, castSem, LLVM.Int.trunc, Id.run, trunc_partial, gepSem_lit, hs3,
      toInt_partial, gepDyn_addr, hs4, Bool.false_and, Bool.false_eq_true, ↓reduceDIte, Nat.reduceLT,
      true_and, and_true, and_self, dite_true, ofInt_add_addr]
  · simp only [hcase, ite_false] at hb ⊢
    obtain ⟨⟨m1, arr⟩, ha, hb⟩ := Interp.bind_eq_ok hb
    obtain ⟨m2, hm, hb⟩ := Interp.bind_eq_ok hb
    obtain ⟨m3, hs3, hb⟩ := Interp.bind_eq_ok hb
    obtain ⟨vf, hlf, hb⟩ := Interp.bind_eq_ok hb
    split at hb
    rotate_left
    · cases hb
    rename_i fp
    split at hb
    rotate_left
    · cases hb
    rename_i sf hsf
    obtain ⟨⟨m4, rs⟩, hcall, hb⟩ := Interp.bind_eq_ok hb
    split at hb
    rotate_left
    · cases hb
    rename_i r4 hr4
    simp only [Interp.pure_eq, Interp.ok.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    have hrs : rs = #[r4] := by apply Array.ext'; simpa using hr4
    subst hrs
    have hc4 : ∀ rv ∈ (#[r4] : Array RuntimeValue).toList, rv.Conforms (T .ptr) := by
      intro rv hrv; exact hconf rv (by simpa using hrv)
    have hmc := mask_ok hcall hc4
    have hnf := nf.isLt
    simp only [cloObjOff, cloFunOff, Nat.mul_zero, Nat.add_zero] at hm hlf
    simp only at hs3 hcall hmc
    have hal : md.alloc ((⟨BitVec.setWidth 64 ar⟩ : UInt64) * OfNat.ofNat 8) (some md.depth) =
        .ok (m1, arr) := by
      rw [size_full']; exact ha
    by_cases h0 : 8 * nf.toNat = 0
    · have hm2 : m2 = m1 := by rw [h0, memcpy_zero] at hm; cases hm; rfl
      subst hm2
      rw [h0, Nat.add_zero] at hs3
      have h0' : nf.toNat * 8 % 18446744073709551616 = 0 := by omega
      simp only [Interp.bind_ok, h0', regs_set_apply, String.reduceEq, ite_true, ite_false,
        ↓reduceIte, execOps, execOp, Option.some.injEq, Id.run, gepSem_lit, hal, len_full, h0,
        toInt_full, ofInt_add_addr, hs3, hlf, hsf, hmc, binopSem, Regs.int, LLVM.Int.mul,
        ↓reduceDIte, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind, Option.bind_some,
        List.toArray, Nat.add_zero]
    · have hmod2 : nf.toNat * 8 % 18446744073709551616 = 8 * nf.toNat := by omega
      have hne2 : ¬ (8 * nf.toNat = 0) := h0
      simp only [Interp.bind_ok, hmod2, hne2, regs_set_apply, String.reduceEq, ite_true, ite_false,
        ↓reduceIte, execOps, execOp, Option.some.injEq, Id.run, gepSem_lit, hal, len_full,
        toInt_full, ofInt_add_addr, hm, hs3, hlf, hsf, hmc, binopSem, Regs.int, LLVM.Int.mul,
        ↓reduceDIte, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind, Option.bind_some,
        List.toArray, Nat.add_zero]


/-- **The link of `pg_apply_1` allocating through the oracle**: a result of the model with VeIR's
oracle, a pointer, is VeIR's result. -/
def ApplyLinkCO {vctx : WfIRContext OpCode} (M : ModuleEnv vctx) (T : MTy → TypeAttr) : Prop :=
  ∀ args m r, applyOneFnO (interpretSym M) (T (.i 16)) (T .ptr) args m = .ok r →
    (∀ rv ∈ r.2.toList, rv.Conforms (T .ptr)) →
    interpretSym M (sym "pg_apply_1") args m = .ok r

/-- **`ApplyLinkCO` from the shapes of the parsed `pg_apply_1`**, for every module (no hypothesis on
its `pg_alloc`). -/
theorem applyLinkCO_lit {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {T : MTy → TypeAttr}
    {pa : LLVM.PointerType} (hT : (T .ptr).val = .llvmPointerType pa)
    {L : List (String × ValuePtr)} {P : List (String × BlockPtr)}
    (hsh : funcShapedA M T tyPtrAll applyFnLit L P = true) : ApplyLinkCO M T := by
  intro args m r h hconf
  have hargs : ∃ (c : Pointer) (x : LLVM.Ptr), args = #[.addr (.val c), .addr x] := by
    unfold applyOneFnO at h
    split at h
    · rename_i c x hl
      exact ⟨c, x, Array.ext' (by simpa using hl)⟩
    all_goals cases h
  obtain ⟨c, x, rfl⟩ := hargs
  have hfit : ArgsFitM T applyFnLit #[.addr (.val c), .addr x] := ⟨rfl, fun j h1 h2 => by
    match j, h1 with
    | 0, _ => exact conforms_addr ⟨pa, hT⟩ _
    | 1, _ => exact conforms_addr ⟨pa, hT⟩ _⟩
  exact funcLinkMask_of_shapedA hsh _ m 2 r hfit (applyOneFnO_runs_lit hT c x m r h hconf)

theorem allocVia_le {c₁ c₂ : CallOracle} (hle : OracleLe c₁ c₂) {n : Nat} {m : MemoryState}
    {r : MemoryState × Pointer} (h : allocVia c₁ n m = .ok r) : allocVia c₂ n m = .ok r := by
  unfold allocVia at h ⊢
  obtain ⟨v, h1, h⟩ := Interp.bind_eq_ok h
  rw [hle _ _ _ _ h1, Interp.bind_ok]
  exact h

theorem applyOneBodyO_le {c₁ c₂ : CallOracle} (hle : OracleLe c₁ c₂) (ty16 tyPtr : TypeAttr)
    (c : Pointer) (x : LLVM.Ptr) (m : MemoryState) (r : MemoryState × RuntimeValue)
    (h : applyOneBodyO c₁ ty16 tyPtr c x m = .ok r) : applyOneBodyO c₂ ty16 tyPtr c x m = .ok r := by
  unfold applyOneBodyO at h ⊢
  obtain ⟨v1, h1, h⟩ := Interp.bind_eq_ok h
  rw [h1, Interp.bind_ok]
  split at h <;> try cases h
  obtain ⟨v2, h2, h⟩ := Interp.bind_eq_ok h
  rw [h2, Interp.bind_ok]
  split at h <;> try cases h
  split at h
  · rename_i hlt; rw [if_pos hlt]
    obtain ⟨⟨m1, d⟩, ha, h⟩ := Interp.bind_eq_ok h
    rw [allocVia_le hle ha, Interp.bind_ok]
    exact h
  · rename_i hlt; rw [if_neg hlt]
    obtain ⟨⟨m3, arr⟩, h3, h⟩ := Interp.bind_eq_ok h
    rw [h3, Interp.bind_ok]
    dsimp only at h ⊢
    obtain ⟨v4, h4, h⟩ := Interp.bind_eq_ok h
    rw [h4, Interp.bind_ok]
    obtain ⟨v5, h5, h⟩ := Interp.bind_eq_ok h
    rw [h5, Interp.bind_ok]
    obtain ⟨v6, h6, h⟩ := Interp.bind_eq_ok h
    rw [h6, Interp.bind_ok]
    split at h <;> try cases h
    split at h <;> try cases h
    obtain ⟨⟨m7, rs⟩, h7, h⟩ := Interp.bind_eq_ok h
    rw [hle _ _ _ _ h7, Interp.bind_ok]
    exact h

theorem applyOneFnO_le {c₁ c₂ : CallOracle} (hle : OracleLe c₁ c₂) (ty16 tyPtr : TypeAttr)
    (args : Array RuntimeValue) (m : MemoryState) (r : MemoryState × Array RuntimeValue)
    (h : applyOneFnO c₁ ty16 tyPtr args m = .ok r) : applyOneFnO c₂ ty16 tyPtr args m = .ok r := by
  unfold applyOneFnO at h ⊢
  split at h
  · rename_i c x hargs
    obtain ⟨v, h1, h⟩ := Interp.bind_eq_ok h
    rw [applyOneBodyO_le hle _ _ _ _ _ _ h1, Interp.bind_ok]
    exact h
  all_goals cases h

/-- **The model with the allocator `A` is below VeIR's masked oracle**, when VeIR's `pg_alloc` is
`A` and `A` returns pointers (`knotCall2CE_le_mask` for every such allocator). -/
theorem knotCall2CEAO_le_mask {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {T : MTy → TypeAttr}
    {R : RtCtx} {Pg : IProg} {fns : List MFunc} {pa : LLVM.PointerType}
    (hT : (T .ptr).val = .llvmPointerType pa)
    {A : Array RuntimeValue → MemoryState → Interp (MemoryState × Array RuntimeValue)}
    (hcall : ∀ a m, interpretSym M (sym "pg_alloc") a m = A a m)
    (hAc : ∀ a m m' rs, A a m = .ok (m', rs) → RsConform T .ptr rs)
    (happ : ApplyLinkCO M T) (hnu : ∀ fn ∈ fns, fn.name ≠ "pg_unsupported")
    (hnr : ∀ fn ∈ fns, fn.name ∉ rtNames)
    (hlink : ∀ fn ∈ fns, FuncLinkMask M T (tyOf2P fns) fn) :
    ∀ k, OracleLe (knotCall2CEAO T R Pg (interpretSym M) A fns k) (maskOracle M T (tyOf2P fns)) := by
  have hau : sym "pg_alloc" ≠ sym "pg_unsupported" := sym_ne (by decide)
  have hpu : sym "pg_apply_1" ≠ sym "pg_unsupported" := sym_ne (by decide)
  have hra : rtTy (sym "pg_alloc") = none := rtTy_none fun n hn h => by
    have := sym_inj h; subst this; simp [rtNames, rtExterns] at hn
  have hrp : rtTy (sym "pg_apply_1") = none := rtTy_none fun n hn h => by
    have := sym_inj h; subst this; simp [rtNames, rtExterns] at hn
  have hmask : ∀ s a m m' rs, interpretSym M s a m = .ok (m', rs) →
      (∀ t, tyOf2P fns s = some t → RsConform T t rs) →
      maskOracle M T (tyOf2P fns) s a m = .ok (m', rs) := by
    intro s a m m' rs hI hc
    unfold maskOracle; rw [hI]; simp only; rw [if_pos hc]
  have halloc : ∀ a m r, A a m = .ok r →
      maskOracle M T (tyOf2P fns) (sym "pg_alloc") a m = .ok r := by
    intro a m r h
    obtain ⟨m', rs⟩ := r
    refine hmask _ a m m' rs (by rw [hcall, h]) fun t ht => ?_
    simp only [tyOf2P, hau, hra, tyOf2, true_or, ite_true, ite_false, Option.some.injEq] at ht
    subst ht; exact hAc a m m' rs h
  intro k
  induction k with
  | zero =>
    intro s a m r h
    simp only [knotCall2CEAO] at h
    split at h
    · rename_i hs; subst hs; exact halloc a m r h
    · cases h
  | succ k ih =>
    intro s a m r h
    simp only [knotCall2CEAO] at h
    split at h
    · rename_i hs; subst hs; exact halloc a m r h
    · rename_i hs0
      split at h
      · rename_i hs; subst hs
        cases hrun : applyOneFnO (knotCall2CEAO T R Pg (interpretSym M) A fns k) (T (.i 16)) (T .ptr) a m with
        | ok v =>
          obtain ⟨m', rs⟩ := v
          rw [hrun] at h
          simp only at h
          split at h
          · rename_i hc
            cases h
            have h1 := applyOneFnO_le (mask_oracleLe M T _) _ _ a m _ (applyOneFnO_le ih _ _ a m _ hrun)
            refine hmask _ a m m' rs (happ a m _ h1 hc) fun t ht => ?_
            simp only [tyOf2P, hpu, hrp, tyOf2, or_true, ite_true, ite_false, Option.some.injEq] at ht
            subst ht; exact hc
          · cases h
        | ub op => rw [hrun] at h; cases h
        | fail op => rw [hrun] at h; cases h
      · rename_i hs1
        split at h
        · rename_i fn hfn
          obtain ⟨hmem, hp⟩ := find?_some_mem hfn
          simp only [beq_iff_eq] at hp
          have hsu : s ≠ sym "pg_unsupported" := by rw [← hp]; exact sym_ne (hnu fn hmem)
          have hrn : rtTy s = none := rtTy_none fun n hn h => by
            rw [← hp] at h; exact hnr fn hmem (by rw [sym_inj h]; exact hn)
          split at h
          · rename_i hg
            cases hrun : runFuncCFG T (knotCall2CEAO T R Pg (interpretSym M) A fns k) k fn a m with
            | ok v =>
              obtain ⟨m', rs⟩ := v
              rw [hrun] at h
              simp only at h
              split at h
              · rename_i hc
                cases h
                have hI := hlink fn hmem a m k (m', rs) hg.2.1 (runFuncCFG_le ih k fn a m _ hrun)
                rw [← hp]
                refine hmask _ a m m' rs hI fun t ht => ?_
                have hn : ¬ (s = sym "pg_alloc" ∨ s = sym "pg_apply_1") := fun h => h.elim hs0 hs1
                rw [hp] at ht
                simp only [tyOf2P, hsu, hrn, tyOf2, hn, ite_false, hfn, Option.map_some,
                  Option.some.injEq] at ht
                subst ht; exact hc
              · cases h
            | ub op => rw [hrun] at h; cases h
            | fail op => rw [hrun] at h; cases h
          · cases h
        · exact rtCall_le_mask2 h


end PureVeir.Proof
