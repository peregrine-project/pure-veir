module

public import PureVeir.RtHandlers.ApplyRevModel
import all Veir.Interpreter.Memory.Allocation
import all Veir.Data.LLVM.Int.Basic

/-!
# The model of `applyFnLit` against the repaired model of `pg_apply_1`, for UB

The UB counterpart of the handler `applyOneFnP_of_runFuncCFG`: where the model of the emitted
`pg_apply_1`'s control-flow graph (`applyFnLit`) is UB, so is the repaired model `applyOneFnP`
(`applyOneFnP_ub_of_runFuncCFG`), a piece of the converse link for UB of `pg_apply_1`.
-/

@[expose] public section

namespace PureVeir.RtHandlers

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof

theorem isUB_bind_of {α β : Type} (x : Interp α) (k : α → Interp β)
    (hk : ∀ a, (k a).isUB = false) : (x >>= k).isUB = x.isUB := by
  cases x with
  | ub e => rfl
  | fail e => rfl
  | «ok» a => exact hk a

theorem isUB_bind_congr {α β : Type} (x : Interp α) (k k' : α → Interp β)
    (hk : ∀ a, (k a).isUB = (k' a).isUB) : (x >>= k).isUB = (x >>= k').isUB := by
  cases x with
  | ub e => rfl
  | fail e => rfl
  | «ok» a => exact hk a

set_option maxRecDepth 200000 in
/-- **Where the model of `applyFnLit` is UB, so is `applyOneFnP`.** -/
theorem applyOneFnP_ub_of_runFuncCFG {T : MTy → TypeAttr} {call : CallOracle}
    (hA : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m) (h16 : IsIntTy (T (.i 16)) 16)
    (fu : Nat) (c : Pointer) (x : LLVM.Ptr) (m : MemoryState)
    (h : (runFuncCFG T call fu applyFnLit #[.addr (.val c), .addr x] m).isUB = true) :
    (applyOneFnP call (T (.i 16)) (T .ptr) #[.addr (.val c), .addr x] m).isUB = true := by
  simp only [runFuncCFG, applyFnLit, bindArgs, Option.map] at h
  rw [isUB_bind_of _ _ (fun _ => rfl)] at h
  generalize hmd : ({ m with depth := m.depth + 1 } : MemoryState) = md at h
  suffices hb : (applyOneBodyP call (T (.i 16)) (T .ptr) c x md).isUB = true by
    simp only [applyOneFnP, List.toList_toArray]
    rw [← hmd] at hb
    rw [isUB_bind_of _ _ (fun _ => rfl)]
    exact hb
  cases fu with
  | zero => simp [runFrom, Interp.isUB] at h
  | succ f =>
  cases hl1 : md.llvmLoad (ptrAt (c.address.toNat + cloArityOff)) (T (.i 16)) with
  | fail e =>
    simp only [cloArityOff] at hl1
    simp [runFrom, execOps, execOp, regs_set_apply, gepSem_lit, Interp.bind_ok, hl1, Interp.isUB] at h
  | ub e =>
    simp [applyOneBodyP, hl1, Interp.isUB]
  | «ok» v1 =>
  obtain ⟨sg, hsg⟩ := h16
  obtain ⟨y1, rfl⟩ := conforms_int_inv ⟨sg, hsg⟩ (llvmLoad_conforms_int hsg hl1)
  cases y1 with
  | poison => simp [applyOneBodyP, cloArityOff] at hl1 ⊢; simp [hl1, Interp.isUB]
  | val ar =>
  cases hl2 : md.llvmLoad (ptrAt (c.address.toNat + cloNumFixedOff)) (T (.i 16)) with
  | fail e =>
    simp only [cloArityOff, cloNumFixedOff] at hl1 hl2
    simp [runFrom, execOps, execOp, regs_set_apply, gepSem_lit, Interp.bind_ok, hl1, hl2,
      Interp.isUB] at h
  | ub e =>
    simp [applyOneBodyP, cloArityOff, cloNumFixedOff] at hl1 hl2 ⊢
    simp [hl1, hl2, Interp.isUB]
  | «ok» v2 =>
  simp only [cloArityOff, cloNumFixedOff] at hl1 hl2
  obtain ⟨y2, rfl⟩ := conforms_int_inv ⟨sg, hsg⟩ (llvmLoad_conforms_int hsg hl2)
  cases y2 with
  | poison => simp [applyOneBodyP, cloArityOff, cloNumFixedOff, hl1, hl2, Interp.isUB]
  | val nf =>
  simp [runFrom, execOps, execOp, regs_set_apply, gepSem_lit, Interp.bind_ok, hl1,
    hl2, castSem, binopSem, Regs.int, LLVM.Int.zext, LLVM.Int.add, LLVM.Int.mul, LLVM.Int.icmp,
    LLVM.IntPred.fromNat, blockOf, bindInto, Id.run, LLVM.IntPred.eval, ult_cond] at h
  by_cases hcase : nf.toNat + 1 < ar.toNat
  · simp only [hcase, ite_true] at h
    simp only [applyOneBodyP, cloArityOff, cloNumFixedOff, hl1, hl2, Interp.bind_ok, hcase,
      ite_true]
    cases f with
    | zero => simp [runFrom, Interp.isUB] at h
    | succ f =>
    have hnf := nf.isLt
    have hmod : (nf.toNat * 8 + 24) % 18446744073709551616 = 24 + 8 * nf.toNat := by omega
    have hne : ¬ (24 + 8 * nf.toNat = 0) := by omega
    have hcall : call (sym "pg_alloc") #[.int 64 (.val (BitVec.setWidth 64 nf * 8#64 + 24#64 + 8#64))] md =
        (do let (m, p) ← md.alloc (UInt64.ofNat (cloObjOff nf.toNat + 8)) none
            return (m, #[.addr (.val p)])) := by
      rw [hA, pgAlloc_bv, size_partial]
    cases hal : md.alloc (UInt64.ofNat (cloObjOff nf.toNat + 8)) none with
    | fail e =>
      rw [hal] at hcall
      simp [runFrom, execOps, execOp, regs_set_apply, hcall, binopSem, Regs.int, LLVM.Int.add,
        LLVM.Int.mul, Interp.bind_ok, Id.run, Interp.isUB] at h
    | ub e => simp [Interp.isUB, Interp.bind_def]
    | «ok» y =>
      obtain ⟨m1, d⟩ := y
      rw [hal] at hcall
      simp only [Interp.bind_ok]
      simp [runFrom, execOps, execOp, regs_set_apply, hcall, binopSem, Regs.int, LLVM.Int.add,
        LLVM.Int.mul, Interp.bind_ok, Id.run, hmod, hne, castSem, LLVM.Int.trunc, trunc_partial,
        gepSem_lit, toInt_partial, gepDyn_addr, ofInt_add_addr, len_partial] at h
      have hcl : cloObjOff nf.toNat = 24 + 8 * nf.toNat := by simp [cloObjOff]
      have hbm : ((nf.toNat : Int) * 8 + 24).bmod 18446744073709551616 =
          ((24 + 8 * nf.toNat : Nat) : Int) := by
        have h1 : ((nf.toNat : Int) * 8 + 24) % ((18446744073709551616 : Nat) : Int) =
            (nf.toNat : Int) * 8 + 24 := Int.emod_eq_of_lt (by omega) (by omega)
        rw [Int.bmod_def, h1, if_pos (by omega)]
        push_cast; omega
      have hadr : ({ address := UInt64.ofInt (d.address.toNat : Int) +
          UInt64.ofInt (((nf.toNat : Int) * 8 + 24).bmod 18446744073709551616) } : Pointer) =
          ptrAt (d.address.toNat + cloObjOff nf.toNat) := by
        rw [hbm, ofInt_add_addr, hcl]
      rw [hadr] at h
      rw [hcl] at h ⊢
      revert h
      generalize m1.memcpy d c (24 + 8 * nf.toNat) = A
      intro h
      cases A with
      | ub e => rfl
      | fail e => exact absurd h (by simp [Interp.bind_def])
      | «ok» m2 =>
      simp only [Interp.bind_ok] at h ⊢
      revert h
      generalize m2.llvmStore _ _ = B
      intro h
      cases B with
      | ub e => rfl
      | fail e => exact absurd h (by simp [Interp.bind_def])
      | «ok» m3 =>
      simp only [Interp.bind_ok] at h ⊢
      revert h
      generalize m3.llvmStore _ _ = C
      intro h
      cases C with
      | ub e => rfl
      | fail e => exact absurd h (by simp [Interp.bind_def])
      | «ok» m4 => exact absurd h (by simp [Interp.bind_def])
  · simp only [hcase, ite_false] at h
    simp only [applyOneBodyP, cloArityOff, cloNumFixedOff, hl1, hl2, Interp.bind_ok, hcase,
      ite_false]
    cases f with
    | zero => simp [runFrom, Interp.isUB] at h
    | succ f =>
    have hnf := nf.isLt
    have har := ar.isLt
    have hsz := size_full ar
    have h8 : (8 * UInt64.ofNat ar.toNat : UInt64) = UInt64.ofNat (8 * ar.toNat) :=
      (UInt64.ofNat_mul 8 ar.toNat).symm
    cases hal : md.alloc (UInt64.ofNat (8 * ar.toNat)) (some md.depth) with
    | fail e =>
      have hal8 := hal; rw [← h8] at hal8
      simp [runFrom, execOps, execOp, regs_set_apply, binopSem, Regs.int, LLVM.Int.mul,
        Interp.bind_ok, Id.run, hsz, hal8, Interp.isUB] at h
    | ub e => simp [Interp.isUB, Interp.bind_def]
    | «ok» y =>
      obtain ⟨m1, arr⟩ := y
      have hal8 := hal; rw [← h8] at hal8
      simp only [Interp.bind_ok]
      simp [-Interp.isUB, runFrom, execOps, execOp, regs_set_apply, binopSem, Regs.int,
        LLVM.Int.mul, Interp.bind_ok, Id.run, hsz, hal8, gepSem_lit, len_full, toInt_full,
        gepDyn_addr, ofInt_add_addr] at h
      have hmod2 : nf.toNat * 8 % 18446744073709551616 = 8 * nf.toNat := by omega
      rw [hmod2] at h
      simp only [cloObjOff, cloFunOff, Nat.mul_zero, Nat.add_zero]
      have hbm2 : ((nf.toNat : Int) * 8).bmod 18446744073709551616 = ((8 * nf.toNat : Nat) : Int) := by
        have h1 : ((nf.toNat : Int) * 8) % ((18446744073709551616 : Nat) : Int) =
            (nf.toNat : Int) * 8 := Int.emod_eq_of_lt (by omega) (by omega)
        rw [Int.bmod_def, h1, if_pos (by omega)]
        push_cast; omega
      have hadr2 : ({ address := UInt64.ofInt (arr.address.toNat : Int) +
          UInt64.ofInt (((nf.toNat : Int) * 8).bmod 18446744073709551616) } : Pointer) =
          ptrAt (arr.address.toNat + 8 * nf.toNat) := by
        rw [hbm2, ofInt_add_addr]
      by_cases h0 : 8 * nf.toNat = 0
      · simp only [h0, ite_true] at h
        rw [h0, memcpy_zero, Interp.bind_ok]
        simp [-Interp.isUB, regs_set_apply, gepSem_lit, toInt_full, gepDyn_addr, ofInt_add_addr, h0,
          Interp.bind_ok] at h
        rw [hadr2] at h
        rw [show ptrAt (arr.address.toNat + 0) = ptrAt (arr.address.toNat + 8 * nf.toNat) by rw [h0]]
        revert h
        generalize m1.llvmStore (ptrAt (arr.address.toNat + 8 * nf.toNat)) (.addr x) = A
        intro h
        cases A with
        | ub e => rfl
        | fail e => exact absurd h (by simp [Interp.bind_def])
        | «ok» m3 =>
        simp only [Interp.bind_ok] at h ⊢
        revert h
        generalize m3.llvmLoad (ptrAt (c.address.toNat + 8)) (T .ptr) = B
        intro h
        cases B with
        | ub e => rfl
        | fail e => exact absurd h (by simp [Interp.bind_def])
        | «ok» v =>
        simp only [Interp.bind_ok] at h ⊢
        cases v with
        | addr p =>
          cases p with
          | val fp =>
            cases hg : m3.globalAt? fp with
            | none => simp [hg, Interp.isUB]
            | some sy =>
              simp only [hg] at h ⊢
              revert h
              generalize call sy #[RuntimeValue.addr (LLVM.Ptr.val arr)] m3 = C
              intro h
              cases C with
              | ub e => rfl
              | fail e => exact absurd h (by simp [Interp.bind_def])
              | «ok» y =>
                obtain ⟨m4, rs⟩ := y
                exfalso
                simp only [Interp.bind_ok] at h
                revert h
                cases rs.toList with
                | nil => simp [Interp.bind_def]
                | cons r t => cases t <;> simp [Interp.bind_def]
          | poison => rfl
        | _ => rfl
      · simp only [h0, ite_false] at h
        cases hm : m1.memcpy arr (ptrAt (c.address.toNat + 24)) (8 * nf.toNat) with
        | fail e => simp [-Interp.isUB, hm, Interp.bind_def] at h
        | ub e => simp [hm, Interp.isUB, Interp.bind_def]
        | «ok» m2 =>
        simp only [hm, Interp.bind_ok]
        simp [-Interp.isUB, hm, regs_set_apply, gepSem_lit, toInt_full, gepDyn_addr, ofInt_add_addr,
          h0, Interp.bind_ok] at h
        rw [hadr2] at h
        revert h
        generalize m2.llvmStore (ptrAt (arr.address.toNat + 8 * nf.toNat)) (.addr x) = A
        intro h
        cases A with
        | ub e => rfl
        | fail e => exact absurd h (by simp [Interp.bind_def])
        | «ok» m3 =>
        simp only [Interp.bind_ok] at h ⊢
        revert h
        generalize m3.llvmLoad (ptrAt (c.address.toNat + 8)) (T .ptr) = B
        intro h
        cases B with
        | ub e => rfl
        | fail e => exact absurd h (by simp [Interp.bind_def])
        | «ok» v =>
        simp only [Interp.bind_ok] at h ⊢
        cases v with
        | addr p =>
          cases p with
          | val fp =>
            cases hg : m3.globalAt? fp with
            | none => simp [hg, Interp.isUB]
            | some sy =>
              simp only [hg] at h ⊢
              revert h
              generalize call sy #[RuntimeValue.addr (LLVM.Ptr.val arr)] m3 = C
              intro h
              cases C with
              | ub e => rfl
              | fail e => exact absurd h (by simp [Interp.bind_def])
              | «ok» y =>
                obtain ⟨m4, rs⟩ := y
                exfalso
                simp only [Interp.bind_ok] at h
                revert h
                cases rs.toList with
                | nil => simp [Interp.bind_def]
                | cons r t => cases t <;> simp [Interp.bind_def]
          | poison => rfl
        | _ => rfl


end PureVeir.RtHandlers
