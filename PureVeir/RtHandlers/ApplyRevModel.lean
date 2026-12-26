module

public import PureVeir.RtHandlers.ApplyModel
public import PureVeir.Proof.SimCfgCases.CompleteOps2
import all Veir.Interpreter.Memory.Allocation
import all Veir.Data.LLVM.Int.Basic

/-!
# The model of `applyFnLit` against the repaired model of `pg_apply_1`

`applyOneFnP_runs_lit` (`ApplyModel.lean`) runs the repaired model `applyOneFnP` as the model of
the emitted `pg_apply_1`'s control-flow graph (`applyFnLit`). This file gives the converse: a
result of the model of `applyFnLit`, at any oracle whose `pg_alloc` is `pgAlloc`, on a closure
pointer and a pointer value of any kind, is a result of `applyOneFnP` at that oracle
(`applyOneFnP_of_runFuncCFG`).
-/

@[expose] public section

namespace PureVeir.RtHandlers

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof

theorem pgAlloc_bv (m : MemoryState) (n : BitVec 64) :
    pgAlloc #[.int 64 (.val n)] m = (do
      let (m, p) ← m.alloc (UInt64.ofBitVec n) none
      return (m, #[.addr (.val p)])) := by
  have h := pgAlloc_eq m n.toNat
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at h
  have hu : UInt64.ofNat n.toNat = UInt64.ofBitVec n := by
    apply UInt64.toBitVec_inj.mp; simp
  rw [h, hu]

set_option maxRecDepth 200000 in
/-- **A run of the model of `applyFnLit` is a run of `applyOneFnP`.** -/
theorem applyOneFnP_of_runFuncCFG {T : MTy → TypeAttr} {call : CallOracle}
    (hA : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m) (h16 : IsIntTy (T (.i 16)) 16)
    (fu : Nat) (c : Pointer)
    (x : LLVM.Ptr) (m : MemoryState) (r : MemoryState × Array RuntimeValue)
    (h : runFuncCFG T call fu applyFnLit #[.addr (.val c), .addr x] m = .ok r) :
    applyOneFnP call (T (.i 16)) (T .ptr) #[.addr (.val c), .addr x] m = .ok r := by
  simp only [runFuncCFG, applyFnLit, bindArgs, Option.map_some, Option.map] at h
  obtain ⟨⟨rv, m'⟩, hrun, h⟩ := Interp.bind_eq_ok h
  simp only [Interp.pure_eq, Interp.ok.injEq] at h
  subst h
  generalize hmd : ({ m with depth := m.depth + 1 } : MemoryState) = md at hrun
  suffices hb : applyOneBodyP call (T (.i 16)) (T .ptr) c x md = .ok (m', rv) by
    simp only [applyOneFnP, List.toList_toArray]
    rw [← hmd] at hb
    rw [hb]
    rfl
  cases fu with
  | zero => simp [runFrom] at hrun
  | succ f =>
  cases hl1 : md.llvmLoad (ptrAt (c.address.toNat + cloArityOff)) (T (.i 16)) with
  | fail e =>
    simp only [cloArityOff] at hl1
    simp [runFrom, execOps, execOp, regs_set_apply, gepSem_lit, Interp.bind_ok, hl1] at hrun
  | ub e =>
    simp only [cloArityOff] at hl1
    simp [runFrom, execOps, execOp, regs_set_apply, gepSem_lit, Interp.bind_ok, hl1] at hrun
  | ok v1 =>
  cases hl2 : md.llvmLoad (ptrAt (c.address.toNat + cloNumFixedOff)) (T (.i 16)) with
  | fail e =>
    simp only [cloArityOff, cloNumFixedOff] at hl1 hl2
    simp [runFrom, execOps, execOp, regs_set_apply, gepSem_lit, Interp.bind_ok, hl1, hl2] at hrun
  | ub e =>
    simp only [cloArityOff, cloNumFixedOff] at hl1 hl2
    simp [runFrom, execOps, execOp, regs_set_apply, gepSem_lit, Interp.bind_ok, hl1, hl2] at hrun
  | ok v2 =>
  simp only [cloArityOff, cloNumFixedOff] at hl1 hl2
  obtain ⟨sg, hsg⟩ := h16
  obtain ⟨y1, rfl⟩ := conforms_int_inv ⟨sg, hsg⟩ (llvmLoad_conforms_int hsg hl1)
  obtain ⟨y2, rfl⟩ := conforms_int_inv ⟨sg, hsg⟩ (llvmLoad_conforms_int hsg hl2)
  cases y1 with
  | poison =>
    cases y2 <;> simp [runFrom, execOps, execOp, regs_set_apply, gepSem_lit, Interp.bind_ok, hl1,
      hl2, castSem, binopSem, Regs.int, LLVM.Int.zext, LLVM.Int.add, LLVM.Int.mul, LLVM.Int.icmp,
      LLVM.IntPred.fromNat, blockOf, bindInto, Id.run, LLVM.IntPred.eval, termExit] at hrun
  | val ar =>
  cases y2 with
  | poison =>
    simp [runFrom, execOps, execOp, regs_set_apply, gepSem_lit, Interp.bind_ok, hl1,
      hl2, castSem, binopSem, Regs.int, LLVM.Int.zext, LLVM.Int.add, LLVM.Int.mul, LLVM.Int.icmp,
      LLVM.IntPred.fromNat, blockOf, bindInto, Id.run, LLVM.IntPred.eval, termExit] at hrun
  | val nf =>
  simp [runFrom, execOps, execOp, regs_set_apply, gepSem_lit, Interp.bind_ok, hl1,
    hl2, castSem, binopSem, Regs.int, LLVM.Int.zext, LLVM.Int.add, LLVM.Int.mul, LLVM.Int.icmp,
    LLVM.IntPred.fromNat, blockOf, bindInto, Id.run, LLVM.IntPred.eval, ult_cond] at hrun
  by_cases hcase : nf.toNat + 1 < ar.toNat
  · simp only [hcase, ite_true] at hrun
    simp only [applyOneBodyP, cloArityOff, cloNumFixedOff, hl1, hl2, Interp.bind_ok, hcase,
      ite_true]
    cases f with
    | zero => simp [runFrom] at hrun
    | succ f =>
    have hnf := nf.isLt
    have hmod : (nf.toNat * 8 + 24) % 18446744073709551616 = 24 + 8 * nf.toNat := by omega
    have hne : ¬ (24 + 8 * nf.toNat = 0) := by omega
    have hne' : ¬ (cloObjOff nf.toNat = 0) := by simp [cloObjOff]
    have hcall : call (sym "pg_alloc") #[.int 64 (.val (BitVec.setWidth 64 nf * 8#64 + 24#64 + 8#64))] md =
        (do let (m, p) ← md.alloc (UInt64.ofNat (cloObjOff nf.toNat + 8)) none
            return (m, #[.addr (.val p)])) := by
      rw [hA, pgAlloc_bv, size_partial]
    cases hal : md.alloc (UInt64.ofNat (cloObjOff nf.toNat + 8)) none with
    | fail e =>
      rw [hal] at hcall
      simp [runFrom, execOps, execOp, regs_set_apply, hcall, binopSem, Regs.int, LLVM.Int.add,
        LLVM.Int.mul, Interp.bind_ok, Id.run] at hrun
    | ub e =>
      rw [hal] at hcall
      simp [runFrom, execOps, execOp, regs_set_apply, hcall, binopSem, Regs.int, LLVM.Int.add,
        LLVM.Int.mul, Interp.bind_ok, Id.run] at hrun
    | ok y =>
      obtain ⟨m1, d⟩ := y
      rw [hal] at hcall
      simp only [hal, Interp.bind_ok]
      simp [runFrom, execOps, execOp, regs_set_apply, hcall, binopSem, Regs.int, LLVM.Int.add,
        LLVM.Int.mul, Interp.bind_ok, Id.run, hmod, hne, castSem, LLVM.Int.trunc, trunc_partial,
        gepSem_lit, toInt_partial, gepDyn_addr, ofInt_add_addr, len_partial] at hrun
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
      rw [hadr] at hrun
      rw [hcl] at hrun ⊢
      obtain ⟨m2, h1, hrun⟩ := Interp.bind_eq_ok hrun
      obtain ⟨m3, h2, hrun⟩ := Interp.bind_eq_ok hrun
      obtain ⟨m4, h3, hrun⟩ := Interp.bind_eq_ok hrun
      simp only [Interp.ok.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      rw [← hcl] at h1 h3 ⊢
      simp only [h1, h2, h3, Interp.bind_ok]
      rfl
  · simp only [hcase, ite_false] at hrun
    simp only [applyOneBodyP, cloArityOff, cloNumFixedOff, hl1, hl2, Interp.bind_ok, hcase,
      ite_false]
    cases f with
    | zero => simp [runFrom] at hrun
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
        Interp.bind_ok, Id.run, hsz, hal8] at hrun
    | ub e =>
      have hal8 := hal; rw [← h8] at hal8
      simp [runFrom, execOps, execOp, regs_set_apply, binopSem, Regs.int, LLVM.Int.mul,
        Interp.bind_ok, Id.run, hsz, hal8] at hrun
    | ok y =>
      obtain ⟨m1, arr⟩ := y
      have hal8 := hal; rw [← h8] at hal8
      simp only [hal, Interp.bind_ok]
      simp [runFrom, execOps, execOp, regs_set_apply, binopSem, Regs.int, LLVM.Int.mul,
        Interp.bind_ok, Id.run, hsz, hal8, gepSem_lit, len_full, toInt_full, gepDyn_addr,
        ofInt_add_addr] at hrun
      have hmod2 : nf.toNat * 8 % 18446744073709551616 = 8 * nf.toNat := by omega
      rw [hmod2] at hrun
      simp only [cloObjOff, cloFunOff, Nat.mul_zero, Nat.add_zero]
      by_cases h0 : 8 * nf.toNat = 0
      · simp only [h0, ite_true] at hrun
        rw [h0, memcpy_zero, Interp.bind_ok]
        simp [regs_set_apply, gepSem_lit, toInt_full, gepDyn_addr, ofInt_add_addr, h0,
          Interp.bind_ok] at hrun
        have hbm2 : ((nf.toNat : Int) * 8).bmod 18446744073709551616 = ((8 * nf.toNat : Nat) : Int) := by
          have h1 : ((nf.toNat : Int) * 8) % ((18446744073709551616 : Nat) : Int) =
              (nf.toNat : Int) * 8 := Int.emod_eq_of_lt (by omega) (by omega)
          rw [Int.bmod_def, h1, if_pos (by omega)]
          push_cast; omega
        have hadr2 : ({ address := UInt64.ofInt (arr.address.toNat : Int) +
            UInt64.ofInt (((nf.toNat : Int) * 8).bmod 18446744073709551616) } : Pointer) =
            ptrAt (arr.address.toNat + 8 * nf.toNat) := by
          rw [hbm2, ofInt_add_addr]
        rw [hadr2] at hrun
        obtain ⟨m3, hs, hrun⟩ := Interp.bind_eq_ok hrun
        obtain ⟨v, hlf, hrun⟩ := Interp.bind_eq_ok hrun
        rw [show ptrAt (arr.address.toNat + 0) = ptrAt (arr.address.toNat + 8 * nf.toNat) by rw [h0], hs, Interp.bind_ok, hlf, Interp.bind_ok]
        cases v with
        | addr p =>
          cases p with
          | val fp =>
            cases hg : m3.globalAt? fp with
            | none => simp [hg] at hrun
            | some sy =>
              simp only [hg] at hrun ⊢
              obtain ⟨⟨regs5, m5⟩, hcl, hrun⟩ := Interp.bind_eq_ok hrun
              obtain ⟨⟨m4, rs⟩, hcall, hcl⟩ := Interp.bind_eq_ok hcl
              rw [show (List.toArray [RuntimeValue.addr (LLVM.Ptr.val arr)]) =
                #[RuntimeValue.addr (LLVM.Ptr.val arr)] from rfl] at hcall
              rw [hcall, Interp.bind_ok]
              simp only at hcl ⊢
              split at hcl
              · rename_i rv' hrv
                simp only [Interp.ok.injEq, Prod.mk.injEq] at hcl
                obtain ⟨rfl, rfl⟩ := hcl
                simp [regs_set_apply] at hrun
                obtain ⟨rfl, rfl⟩ := hrun
                simp [hrv]
              · cases hcl
          | poison => simp at hrun
        | _ => simp at hrun
      · simp only [h0, ite_false] at hrun
        cases hm : m1.memcpy arr (ptrAt (c.address.toNat + 24)) (8 * nf.toNat) with
        | fail e => simp [hm] at hrun
        | ub e => simp [hm] at hrun
        | ok m2 =>
        simp only [Interp.bind_ok]
        simp [hm, regs_set_apply, gepSem_lit, toInt_full, gepDyn_addr, ofInt_add_addr, h0,
          Interp.bind_ok] at hrun
        have hbm2 : ((nf.toNat : Int) * 8).bmod 18446744073709551616 = ((8 * nf.toNat : Nat) : Int) := by
          have h1 : ((nf.toNat : Int) * 8) % ((18446744073709551616 : Nat) : Int) =
              (nf.toNat : Int) * 8 := Int.emod_eq_of_lt (by omega) (by omega)
          rw [Int.bmod_def, h1, if_pos (by omega)]
          push_cast; omega
        have hadr2 : ({ address := UInt64.ofInt (arr.address.toNat : Int) +
            UInt64.ofInt (((nf.toNat : Int) * 8).bmod 18446744073709551616) } : Pointer) =
            ptrAt (arr.address.toNat + 8 * nf.toNat) := by
          rw [hbm2, ofInt_add_addr]
        rw [hadr2] at hrun
        obtain ⟨m3, hs, hrun⟩ := Interp.bind_eq_ok hrun
        obtain ⟨v, hlf, hrun⟩ := Interp.bind_eq_ok hrun
        rw [show ptrAt (arr.address.toNat + 8 * nf.toNat) = ptrAt (arr.address.toNat + 8 * nf.toNat) from rfl, hs, Interp.bind_ok, hlf, Interp.bind_ok]
        cases v with
        | addr p =>
          cases p with
          | val fp =>
            cases hg : m3.globalAt? fp with
            | none => simp [hg] at hrun
            | some sy =>
              simp only [hg] at hrun ⊢
              obtain ⟨⟨regs5, m5⟩, hcl, hrun⟩ := Interp.bind_eq_ok hrun
              obtain ⟨⟨m4, rs⟩, hcall, hcl⟩ := Interp.bind_eq_ok hcl
              rw [show (List.toArray [RuntimeValue.addr (LLVM.Ptr.val arr)]) =
                #[RuntimeValue.addr (LLVM.Ptr.val arr)] from rfl] at hcall
              rw [hcall, Interp.bind_ok]
              simp only at hcl ⊢
              split at hcl
              · rename_i rv' hrv
                simp only [Interp.ok.injEq, Prod.mk.injEq] at hcl
                obtain ⟨rfl, rfl⟩ := hcl
                simp [regs_set_apply] at hrun
                obtain ⟨rfl, rfl⟩ := hrun
                simp [hrv]
              · cases hcl
          | poison => simp at hrun
        | _ => simp at hrun

end PureVeir.RtHandlers
