module

public import PureVeir.Proof.KnotRtN
public import PureVeir.Proof.ApplyNLit
import all Veir.Interpreter.Memory.Allocation
import all Veir.Data.LLVM.Int.Basic
import Std.Data.String.ToNat

/-!
# The emitted `pg_apply_n` and `pg_apply_w<j>` against their models

`applyNFn_runs_lit`: a run of the model `applyNFnM` with VeIR's oracle whose result is a pointer is
a run of the model of the emitted `applyNFnLit` with the masked oracle (symbolic execution of its
five blocks, as the whole-program `applyOneFn_runs_lit` for `pg_apply_1`). With the `Bool` shapes of the parsed
functions (`funcShapedA`), this gives the links `ApplyNLink`.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure

theorem sub16_toNat {ar nf : BitVec 16} (h : nf.toNat ≤ ar.toNat) :
    (BitVec.setWidth 64 ar - BitVec.setWidth 64 nf).toNat = ar.toNat - nf.toNat := by
  have := ar.isLt; have := nf.isLt
  rw [BitVec.toNat_sub]; simp only [BitVec.toNat_setWidth]; omega

theorem mul8_toNat {x : BitVec 64} (h : x.toNat < 2 ^ 61) : (x * 8#64).toNat = 8 * x.toNat := by
  rw [BitVec.toNat_mul]; simp; omega

theorem toInt_of_lt {x : BitVec 64} (h : x.toNat < 2 ^ 63) : x.toInt = (x.toNat : Int) := by
  rw [BitVec.toInt_eq_toNat_of_msb]
  rw [BitVec.msb_eq_decide]; simp; omega

theorem size_partialN (nf : BitVec 16) {nb : BitVec 64} (h : nb.toNat < 2 ^ 61) :
    UInt64.ofBitVec (BitVec.setWidth 64 nf * 8#64 + 24#64 + nb * 8#64) =
      UInt64.ofNat (cloObjOff nf.toNat + 8 * nb.toNat) := by
  apply UInt64.toNat_inj.mp
  have := nf.isLt
  rw [UInt64.toNat_ofBitVec, UInt64.toNat_ofNat']
  simp only [cloObjOff, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem trunc_partialN (nf : BitVec 16) (nb : BitVec 64) :
    BitVec.truncate 16 (BitVec.setWidth 64 nf + nb) = BitVec.ofNat 16 (nf.toNat + nb.toNat) := by
  apply BitVec.eq_of_toNat_eq
  have := nf.isLt
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem sub_rem {ar nf : BitVec 16} {nb : BitVec 64} (h : nf.toNat ≤ ar.toNat)
    (h2 : ar.toNat - nf.toNat ≤ nb.toNat) :
    nb - (BitVec.setWidth 64 ar - BitVec.setWidth 64 nf) =
      BitVec.ofNat 64 (nb.toNat - (ar.toNat - nf.toNat)) := by
  apply BitVec.eq_of_toNat_eq
  have := sub16_toNat (ar := ar) (nf := nf) h
  rw [BitVec.toNat_sub, this, BitVec.toNat_ofNat]
  have := nb.isLt
  omega

theorem addr_lin (x y : Nat) :
    (⟨UInt64.ofInt (x : Int) + UInt64.ofInt 8 * UInt64.ofInt (y : Int)⟩ : Pointer) = ptrAt (x + 8 * y) := by
  rw [← UInt64.ofInt_mul, ← UInt64.ofInt_add]
  rw [show ((x : Int) + 8 * (y : Int)) = ((x + 8 * y : Nat) : Int) by push_cast; rfl, uint64_ofInt_nat]
  rfl

theorem addr_zero (x : Nat) :
    (⟨UInt64.ofInt (x : Int) + UInt64.ofInt 0⟩ : Pointer) = ptrAt x := by
  rw [← UInt64.ofInt_add, Int.add_zero, uint64_ofInt_nat]; rfl

theorem ult_rem {ar nf : BitVec 16} {nb : BitVec 64} (h : nf.toNat ≤ ar.toNat) :
    BitVec.ofBool (nb.ult (BitVec.setWidth 64 ar - BitVec.setWidth 64 nf)) =
      if nb.toNat < ar.toNat - nf.toNat then 1#1 else 0#1 := by
  have := sub16_toNat (ar := ar) (nf := nf) h
  by_cases hc : nb.toNat < ar.toNat - nf.toNat
  · simp only [hc, ite_true]; simp [BitVec.ult, this, hc]
  · simp only [hc, ite_false]; simp [BitVec.ult, this, hc]

theorem eq_rem {ar nf : BitVec 16} {nb : BitVec 64} (h : nf.toNat ≤ ar.toNat) :
    BitVec.ofBool (nb == BitVec.setWidth 64 ar - BitVec.setWidth 64 nf) =
      if nb.toNat = ar.toNat - nf.toNat then 1#1 else 0#1 := by
  have := sub16_toNat (ar := ar) (nf := nf) h
  by_cases hc : nb.toNat = ar.toNat - nf.toNat
  · simp only [hc, ite_true]
    have : nb = BitVec.setWidth 64 ar - BitVec.setWidth 64 nf := BitVec.eq_of_toNat_eq (by omega)
    simp [this]
  · simp only [hc, ite_false]
    have : nb ≠ BitVec.setWidth 64 ar - BitVec.setWidth 64 nf := fun e => hc (by rw [e]; omega)
    rw [show (nb == BitVec.setWidth 64 ar - BitVec.setWidth 64 nf) = false from by simpa using this]
    rfl

set_option maxRecDepth 200000 in
theorem applyNFn_runs_lit {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {T : MTy → TypeAttr}
    {pa : LLVM.PointerType} (hT : (T .ptr).val = .llvmPointerType pa)
    (halloc : ∀ a m, interpretSym M (sym "pg_alloc") a m = pgAlloc a m)
    (c : Pointer) (nb : BitVec 64) (a : Pointer) (m : MemoryState) (r : MemoryState × Array RuntimeValue)
    (h : applyNFnM (interpretSym M) (T (.i 16)) (T .ptr)
      #[.addr (.val c), .int 64 (.val nb), .addr (.val a)] m = .ok r)
    (hconf : ∀ rv ∈ r.2.toList, rv.Conforms (T .ptr)) :
    runFuncCFG T (maskOracle M T tyPtrAll) 5 applyNFnLit
      #[.addr (.val c), .int 64 (.val nb), .addr (.val a)] m = .ok r := by
  simp only [applyNFnM] at h
  obtain ⟨⟨mb, rv⟩, hb, h⟩ := Interp.bind_eq_ok h
  simp only [Interp.pure_eq, Interp.ok.injEq] at h
  subst h
  generalize hmd : ({ m with depth := m.depth + 1 } : MemoryState) = md at hb
  simp only [applyNBody] at hb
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
  by_cases hg : ar.toNat ≤ nf.toNat ∨ 2 ^ 61 ≤ nb.toNat
  · rw [if_pos hg] at hb; cases hb
  rw [if_neg hg] at hb
  have har := ar.isLt
  have hnf := nf.isLt
  have hrem := sub16_toNat (ar := ar) (nf := nf) (by omega)
  simp only [runFuncCFG, applyNFnLit, bindArgs, Option.map]
  rw [hmd]
  simp only [cloArityOff, cloNumFixedOff] at hl1 hl2
  simp [runFrom, execOps, execOp, regs_set_apply, gepSem_lit, Interp.bind_ok, hl1, hl2, castSem,
    binopSem, Regs.int, LLVM.Int.zext, LLVM.Int.add, LLVM.Int.mul, LLVM.Int.sub, LLVM.Int.icmp,
    LLVM.IntPred.fromNat, blockOf, bindInto, Id.run, LLVM.IntPred.eval, ult_rem (nb := nb) (by omega : nf.toNat ≤ ar.toNat)]
  by_cases hcase : nb.toNat < ar.toNat - nf.toNat
  · -- partial
    rw [if_pos hcase] at hb
    obtain ⟨⟨m1, d⟩, ha, hb⟩ := Interp.bind_eq_ok hb
    obtain ⟨m2, hm, hb⟩ := Interp.bind_eq_ok hb
    obtain ⟨m3, hs3, hb⟩ := Interp.bind_eq_ok hb
    obtain ⟨m4, hm4, hb⟩ := Interp.bind_eq_ok hb
    simp only [Interp.pure_eq, Interp.ok.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    have hnb : nb.toNat < 2 ^ 61 := by omega
    have hpa := mask_alloc hT halloc (BitVec.setWidth 64 nf * 8#64 + 24#64 + nb * 8#64) md m1 d
      (by rw [size_partialN nf hnb]; exact ha)
    have hne' : ¬ (cloObjOff nf.toNat = 0) := by simp [cloObjOff]
    have h8 := mul8_toNat hnb
    have hnb64 : (nb * 8#64).toInt = ((8 * nb.toNat : Nat) : Int) := by
      rw [toInt_of_lt (by rw [h8]; omega), h8]
    simp only [cloNumFixedOff] at hs3
    unfold mcopy at hm4
    have hc' : nb.toNat + nf.toNat < ar.toNat := by omega
    simp only [hc', ite_true, hpa, Interp.bind_ok, regs_set_apply, String.reduceEq, ite_true, ite_false,
      ↓reduceIte, List.toList_toArray, Array.toList, execOps, execOp, Option.some.injEq,
      len_partial, hne', hm, castSem, LLVM.Int.trunc, Id.run, trunc_partialN, gepSem_lit, hs3,
      toInt_partial, gepDyn_addr, Bool.false_and, Bool.false_eq_true, ↓reduceDIte, Nat.reduceLT,
      true_and, and_true, and_self, dite_true, ofInt_add_addr, binopSem, Regs.int, LLVM.Int.add, h8]
    by_cases h0 : 8 * nb.toNat = 0
    · simp only [h0, ite_true] at hm4 ⊢
      cases hm4
      simp [regs_set_apply]
    · simp only [h0, ite_false] at hm4 ⊢
      simp [hm4, regs_set_apply]
  · rw [if_neg hcase] at hb
    have hc' : ¬ (nb.toNat + nf.toNat < ar.toNat) := by omega
    have hnf8 : (BitVec.setWidth 64 nf * 8#64).toNat = 8 * nf.toNat := len_full nf
    have hnfI : (BitVec.setWidth 64 nf * 8#64).toInt = ((8 * nf.toNat : Nat) : Int) := toInt_full nf
    have hfun : ∀ k, cloFunOff + k = 8 + k := fun _ => rfl
    simp only [hc', ite_false, eq_rem (nb := nb) (by omega : nf.toNat ≤ ar.toNat)]
    simp [runFrom, execOps, execOp, regs_set_apply, gepSem_lit, Interp.bind_ok, castSem,
      binopSem, Regs.int, LLVM.Int.mul, LLVM.Int.sub, LLVM.Int.icmp, LLVM.IntPred.fromNat, blockOf,
      bindInto, Id.run, LLVM.IntPred.eval]
    by_cases hover : ar.toNat - nf.toNat < nb.toNat
    · -- over-application
      rw [if_pos hover] at hb
      have hne : ¬ (nb.toNat = ar.toNat - nf.toNat) := by omega
      simp only [hne, ite_false]
      obtain ⟨⟨m1, rest⟩, ha1, hb⟩ := Interp.bind_eq_ok hb
      obtain ⟨m2, hmr, hb⟩ := Interp.bind_eq_ok hb
      simp only [Interp.pure_eq, Interp.bind_ok] at hb
      obtain ⟨⟨m3, arr⟩, ha2, hb⟩ := Interp.bind_eq_ok hb
      obtain ⟨m4, hm4, hb⟩ := Interp.bind_eq_ok hb
      obtain ⟨m5, hm5, hb⟩ := Interp.bind_eq_ok hb
      obtain ⟨vf, hlf, hb⟩ := Interp.bind_eq_ok hb
      split at hb
      rotate_left
      · cases hb
      rename_i fp
      split at hb
      rotate_left
      · cases hb
      rename_i sf hsf
      obtain ⟨⟨m6, rs⟩, hcall, hb⟩ := Interp.bind_eq_ok hb
      split at hb
      rotate_left
      · cases hb
      rename_i r6 hr6
      simp only at hb
      split at hb
      rotate_left
      · cases hb
      rename_i q
      obtain ⟨⟨m7, rs2⟩, hrec, hb⟩ := Interp.bind_eq_ok hb
      split at hb
      rotate_left
      · cases hb
      rename_i r7 hr7
      simp only [Interp.pure_eq, Interp.ok.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      have hrs : rs = #[.addr (.val q)] := by apply Array.ext'; simpa using hr6
      subst hrs
      have hrs2 : rs2 = #[r7] := by apply Array.ext'; simpa using hr7
      subst hrs2
      have hk : nb.toNat - (ar.toNat - nf.toNat) < 2 ^ 61 := by omega
      have hsub := sub_rem (nb := nb) (by omega : nf.toNat ≤ ar.toNat) (by omega)
      have hk8 := mul8_toNat (x := BitVec.ofNat 64 (nb.toNat - (ar.toNat - nf.toNat)))
        (by rw [BitVec.toNat_ofNat]; omega)
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hk8
      have hsz1 : UInt64.ofBitVec (BitVec.ofNat 64 (nb.toNat - (ar.toNat - nf.toNat)) * 8#64) =
          UInt64.ofNat (8 * (nb.toNat - (ar.toNat - nf.toNat))) := by
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_ofBitVec, hk8, UInt64.toNat_ofNat']; omega
      have hpa1 := mask_alloc hT halloc (BitVec.ofNat 64 (nb.toNat - (ar.toNat - nf.toNat)) * 8#64) md m1
        rest (by rw [hsz1]; exact ha1)
      have hr8 := mul8_toNat (x := BitVec.setWidth 64 ar - BitVec.setWidth 64 nf) (by rw [hrem]; omega)
      rw [hrem] at hr8
      have hr8I : (( BitVec.setWidth 64 ar - BitVec.setWidth 64 nf) * 8#64).toInt =
          ((8 * (ar.toNat - nf.toNat) : Nat) : Int) := by rw [toInt_of_lt (by rw [hr8]; omega), hr8]
      have hne1 : ¬ (8 * (nb.toNat - (ar.toNat - nf.toNat)) = 0) := by omega
      have hne2 : ¬ (8 * (ar.toNat - nf.toNat) = 0) := by omega
      unfold mcopy at hmr hm4 hm5
      simp only [hne1, ite_false] at hmr
      simp only [hne2, ite_false] at hm5
      have hal2 : m2.alloc (⟨BitVec.setWidth 64 ar * 8#64⟩ : UInt64) (some m2.depth) = .ok (m3, arr) := by
        rw [size_full]; exact ha2
      have hc6 : ∀ rv ∈ (#[.addr (.val q)] : Array RuntimeValue).toList, rv.Conforms (T .ptr) := by
        intro rv hrv; simp at hrv; subst hrv; exact conforms_addr ⟨pa, hT⟩ _
      have hmc6 := mask_ok hcall hc6
      have hmc7 := mask_ok hrec (fun rv hrv => hconf rv (by simpa using hrv))
      simp only [cloObjOff, cloFunOff, Nat.mul_zero, Nat.add_zero] at hm4 hlf
      simp only [hsub, hpa1, Interp.bind_ok, regs_set_apply, String.reduceEq, ite_true, ite_false,
        ↓reduceIte, execOps, execOp, Option.some.injEq, Id.run, gepSem_lit, hk8, hne1, hr8, hr8I,
        gepDyn_addr, ofInt_add_addr, hmr, hal2, hnf8, hnfI, hne2, hm5, hlf, hsf, hmc6, hmc7,
        binopSem, Regs.int, LLVM.Int.mul, LLVM.Int.sub, ↓reduceDIte, List.mapM_cons, List.mapM_nil, addr_lin,
        Option.bind_eq_bind, Option.bind_some, List.toArray, Nat.add_zero, List.toList_toArray]
      by_cases h0 : 8 * nf.toNat = 0
      · simp only [h0, ite_true] at hm4 ⊢
        cases hm4
        simp [regs_set_apply, String.reduceEq, ite_true, ite_false,
        ↓reduceIte, execOps, execOp, Option.some.injEq, Id.run, gepSem_lit, hk8, hne1, hr8, hr8I,
        gepDyn_addr, ofInt_add_addr, hmr, hal2, hnf8, hnfI, hne2, hm5, hlf, hsf, hmc6, hmc7,
        binopSem, Regs.int, LLVM.Int.mul, LLVM.Int.sub, ↓reduceDIte, List.mapM_cons, List.mapM_nil, addr_lin,
        Option.bind_eq_bind, Option.bind_some, List.toArray, Nat.add_zero, List.toList_toArray]
      · simp only [h0, ite_false] at hm4 ⊢
        simp [hm4, regs_set_apply, String.reduceEq, ite_true, ite_false,
        ↓reduceIte, execOps, execOp, Option.some.injEq, Id.run, gepSem_lit, hk8, hne1, hr8, hr8I,
        gepDyn_addr, ofInt_add_addr, hmr, hal2, hnf8, hnfI, hne2, hm5, hlf, hsf, hmc6, hmc7,
        binopSem, Regs.int, LLVM.Int.mul, LLVM.Int.sub, ↓reduceDIte, List.mapM_cons, List.mapM_nil, addr_lin,
        Option.bind_eq_bind, Option.bind_some, List.toArray, Nat.add_zero, List.toList_toArray]
    · -- exact application
      rw [if_neg hover] at hb
      have heq : nb.toNat = ar.toNat - nf.toNat := by omega
      simp only [heq, ite_true]
      simp only [Interp.pure_eq, Interp.bind_ok] at hb
      obtain ⟨⟨m3, arr⟩, ha2, hb⟩ := Interp.bind_eq_ok hb
      obtain ⟨m4, hm4, hb⟩ := Interp.bind_eq_ok hb
      obtain ⟨m5, hm5, hb⟩ := Interp.bind_eq_ok hb
      obtain ⟨vf, hlf, hb⟩ := Interp.bind_eq_ok hb
      split at hb
      rotate_left
      · cases hb
      rename_i fp
      split at hb
      rotate_left
      · cases hb
      rename_i sf hsf
      obtain ⟨⟨m6, rs⟩, hcall, hb⟩ := Interp.bind_eq_ok hb
      split at hb
      rotate_left
      · cases hb
      rename_i r6 hr6
      simp only [Interp.pure_eq, Interp.ok.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      have hrs : rs = #[r6] := by apply Array.ext'; simpa using hr6
      subst hrs
      have hmc6 := mask_ok hcall (fun rv hrv => hconf rv (by simpa using hrv))
      have hal : md.alloc ((⟨BitVec.setWidth 64 ar⟩ : UInt64) * OfNat.ofNat 8) (some md.depth) =
          .ok (m3, arr) := by rw [size_full']; exact ha2
      have hnb8 := mul8_toNat (x := nb) (by omega)
      rw [heq] at hnb8
      have hne2 : ¬ (8 * (ar.toNat - nf.toNat) = 0) := by omega
      unfold mcopy at hm4 hm5
      simp only [hne2, ite_false] at hm5
      simp only [cloObjOff, cloFunOff, Nat.mul_zero, Nat.add_zero] at hm4 hlf
      have hmodnf : nf.toNat * 8 % 18446744073709551616 = 8 * nf.toNat := by omega
      by_cases h0 : 8 * nf.toNat = 0
      · simp only [h0, ite_true] at hm4
        cases hm4
        rw [h0, Nat.add_zero] at hm5
        have h0' : nf.toNat * 8 % 18446744073709551616 = 0 := by omega
        simp [h0', hne2, addr_zero, hal, hm5, hlf, hsf, hmc6, hnb8, regs_set_apply, gepSem_lit, execOps, execOp,
          binopSem, Regs.int, LLVM.Int.mul, Id.run, addr_lin, gepDyn_addr, ofInt_add_addr, hnfI, hnf8,
          h0, List.mapM_cons, List.mapM_nil]
      · simp only [h0, ite_false] at hm4
        simp [hmodnf, h0, hne2, hal, hm4, hm5, hlf, hsf, hmc6, hnb8, regs_set_apply, gepSem_lit, execOps,
          execOp, binopSem, Regs.int, LLVM.Int.mul, Id.run, addr_lin, gepDyn_addr, ofInt_add_addr, hnfI,
          hnf8, List.mapM_cons, List.mapM_nil]

/-- **The link of the parsed `pg_apply_n`** from the `Bool` shapes of the parsed function against
    `applyNFnLit`, with `pg_alloc` the external of the module. -/
theorem applyNLink_worker {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {T : MTy → TypeAttr}
    {pa : LLVM.PointerType} (hT : (T .ptr).val = .llvmPointerType pa)
    {sg64 : IntegerType.Signedness} (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    (halloc : ∀ a m, interpretSym M (sym "pg_alloc") a m = pgAlloc a m)
    {L : List (String × ValuePtr)} {P : List (String × BlockPtr)}
    (hsh : funcShapedA M T tyPtrAll applyNFnLit L P = true) :
    ∀ args m r, applyNFnM (interpretSym M) (T (.i 16)) (T .ptr) args m = .ok r →
      (∀ rv ∈ r.2.toList, rv.Conforms (T .ptr)) → interpretSym M (sym "pg_apply_n") args m = .ok r := by
  intro args m r h hconf
  have hargs : ∃ (c : Pointer) (nb : BitVec 64) (a : Pointer),
      args = #[.addr (.val c), .int 64 (.val nb), .addr (.val a)] := by
    unfold applyNFnM at h
    split at h
    · rename_i c nb a hl
      exact ⟨c, nb, a, Array.ext' (by simpa using hl)⟩
    · cases h
  obtain ⟨c, nb, a, rfl⟩ := hargs
  have hrun := applyNFn_runs_lit hT halloc c nb a m r h hconf
  have hfit : ArgsFitM T applyNFnLit #[.addr (.val c), .int 64 (.val nb), .addr (.val a)] := by
    refine ⟨rfl, fun j h1 h2 => ?_⟩
    match j, h1 with
    | 0, _ => exact conforms_addr ⟨pa, hT⟩ _
    | 1, _ => exact conforms_intT hT64 _
    | 2, _ => exact conforms_addr ⟨pa, hT⟩ _
  have := funcLinkMask_of_shapedA hsh _ m 5 r hfit hrun
  simpa [applyNFnLit] using this

/-! ## The wrappers -/

theorem pfx_ne {p q : String} (h : p.toList.head? ≠ q.toList.head?) (hp : p ≠ "") (hq0 : q ≠ "")
    (s t : String) : p ++ s ≠ q ++ t := by
  intro e
  have := congrArg (fun x => x.toList.head?) e
  simp only [String.toList_append] at this
  obtain ⟨c, cs, hc⟩ : ∃ c cs, p.toList = c :: cs := by
    cases hl : p.toList with
    | nil => exact absurd (String.toList_eq_nil_iff.mp hl) hp
    | cons c cs => exact ⟨c, cs, rfl⟩
  rw [hc] at this h
  cases hq : q.toList with
  | nil => exact absurd (String.toList_eq_nil_iff.mp hq) hq0
  | cons d ds => simp [hq] at this h; exact h this

theorem a_ne_x (n m : Nat) : s!"a{n}" ≠ s!"x{m}" := pfx_ne (by decide) (by decide) (by decide) _ _
theorem a_ne_c (n m : Nat) : s!"a{n}" ≠ s!"c{m}" := pfx_ne (by decide) (by decide) (by decide) _ _
theorem a_ne_a {n m : Nat} (h : n ≠ m) : s!"a{n}" ≠ s!"a{m}" := by simpa [Nat.repr_inj] using h
theorem x_ne_x {n m : Nat} (h : n ≠ m) : s!"x{n}" ≠ s!"x{m}" := by simpa [Nat.repr_inj] using h
theorem c_ne_x (n m : Nat) : s!"c{n}" ≠ s!"x{m}" := pfx_ne (by decide) (by decide) (by decide) _ _
theorem c_ne_a (n m : Nat) : s!"c{n}" ≠ s!"a{m}" := pfx_ne (by decide) (by decide) (by decide) _ _
theorem v_ne_x (n m : Nat) : s!"v{n}" ≠ s!"x{m}" := pfx_ne (by decide) (by decide) (by decide) _ _
theorem v_ne_a (n m : Nat) : s!"v{n}" ≠ s!"a{m}" := pfx_ne (by decide) (by decide) (by decide) _ _
theorem v_ne_c (n m : Nat) : s!"v{n}" ≠ s!"c{m}" := pfx_ne (by decide) (by decide) (by decide) _ _

/-- The parameters `x0, …, x_{k-1}` bound to `vs`. -/
theorem bindArgs_xs : ∀ (vs : List RuntimeValue) (s : Nat),
    ∃ regs, bindArgs ((List.range' s vs.length).map fun i => (s!"x{i}", MTy.ptr)) vs = some regs ∧
      (∀ i (h : i < vs.length), regs s!"x{s + i}" = some vs[i]) ∧
      (∀ t, (∀ i : Nat, t ≠ s!"x{i}") → regs t = none)
  | [], s => ⟨fun _ => none, rfl, fun i h => absurd h (by simp), fun _ _ => rfl⟩
  | v :: vs, s => by
    obtain ⟨regs, hb, hget, hnone⟩ := bindArgs_xs vs (s + 1)
    refine ⟨regs.set s!"x{s}" v, ?_, fun i h => ?_, fun t ht => ?_⟩
    · simp only [List.length_cons, List.range'_succ, List.map_cons, bindArgs, hb, Option.map_some]
    · cases i with
      | zero => simp [Regs.set]
      | succ i =>
        rw [Regs.set_other _ _ (x_ne_x (by omega))]
        have := hget i (by simpa using h)
        rw [show s + 1 + i = s + (i + 1) by omega] at this
        simpa using this
    · rw [Regs.set_other _ _ (ht s)]; exact hnone t ht

/-- The stores of `pg_apply_w<j>` from index `s` on: the operations store the pointers `xs[s..]`
    at `arr + 8 i`, as `storeWords`, and set only the address registers `a{j+3+i}`. -/
theorem wrap_loop {T : MTy → TypeAttr} {call : CallOracle} (j : Nat) (arr : Pointer)
    (xs : List Pointer) : ∀ (n s : Nat) (regs : Regs) (m m' : MemoryState),
    s + n ≤ xs.length → arr.address.toNat + 8 * (s + n) < 2 ^ 64 →
    regs s!"a{j + 2}" = some (.addr (.val arr)) →
    (∀ i (h : i < xs.length), s ≤ i → regs s!"x{i + 1}" = some (.addr (.val xs[i]))) →
    storeWords m (arr.address.toNat + 8 * s) ((xs.drop s).take n) = .ok m' →
    ∃ regs', execOps T call ((List.range' s n).flatMap (wrapStoreOps j)) (regs, m) = .ok (regs', m') ∧
      ∀ t, (∀ i, t ≠ s!"a{j + 3 + i}") → regs' t = regs t
  | 0, s, regs, m, m', _, _, _, _, hs => by
    simp only [List.drop_eq_nil_of_le, List.take_zero, storeWords, Interp.pure_eq, Interp.ok.injEq] at hs
    subst hs
    exact ⟨regs, rfl, fun _ _ => rfl⟩
  | n + 1, s, regs, m, m', hl, hlt, ha, hx, hs => by
    have hsl : s < xs.length := by omega
    rw [List.drop_eq_getElem_cons hsl, List.take_succ_cons] at hs
    simp only [storeWords] at hs
    obtain ⟨m1, h1, hs⟩ := Interp.bind_eq_ok hs
    rw [show arr.address.toNat + 8 * s + 8 = arr.address.toNat + 8 * (s + 1) by omega] at hs
    let regs1 := regs.set s!"a{j + 3 + s}" (.addr (.val (ptrAt (arr.address.toNat + 8 * s))))
    have ha1 : regs1 s!"a{j + 2}" = some (.addr (.val arr)) := by
      simp only [regs1]; rw [Regs.set_other _ _ (a_ne_a (by omega))]; exact ha
    have hx1 : ∀ i (h : i < xs.length), s + 1 ≤ i → regs1 s!"x{i + 1}" = some (.addr (.val xs[i])) := by
      intro i h hi
      simp only [regs1]; rw [Regs.set_other _ _ (Ne.symm (a_ne_x _ _))]; exact hx i h (by omega)
    obtain ⟨regs', hrun, hkeep⟩ := wrap_loop j arr xs n (s + 1) regs1 m1 m' (by omega) (by omega)
      ha1 hx1 hs
    refine ⟨regs', ?_, fun t ht => ?_⟩
    · rw [List.range'_succ, List.flatMap_cons, execOps_append]
      have hstep : execOps T call (wrapStoreOps j s) (regs, m) = .ok (regs1, m1) := by
        have hg : gepSem (LLVM.Ptr.val arr) (8 * (s : Int)) =
            LLVM.Ptr.val (ptrAt (arr.address.toNat + 8 * s)) := by
          rw [show (8 * (s : Int)) = ((8 * s : Nat) : Int) by push_cast; rfl, gepSem_nat]
        simp only [wrapStoreOps, execOps, execOp, ha, Interp.bind_ok]
        rw [Regs.set_other _ _ (Ne.symm (a_ne_x _ _)), hx s hsl (Nat.le_refl _), Regs.set_same]
        simp only [hg, h1, Interp.bind_ok, Interp.pure_eq]
        rfl
      rw [hstep, Interp.bind_ok]
      exact hrun
    · rw [hkeep t ht]
      simp only [regs1]
      exact Regs.set_other _ _ (ht s)

theorem ptrsOf_some : ∀ {rs : List RuntimeValue} {xs : List Pointer}, ptrsOf rs = some xs →
    rs = xs.map fun p => RuntimeValue.addr (.val p)
  | [], xs, h => by simp [ptrsOf] at h; subst h; rfl
  | .addr (.val p) :: rs, xs, h => by
    simp only [ptrsOf, Option.map_eq_some_iff] at h
    obtain ⟨ys, hys, rfl⟩ := h
    simp [ptrsOf_some hys]
  | .addr .poison :: _, _, h => by simp [ptrsOf] at h
  | .int _ _ :: _, _, h => by simp [ptrsOf] at h

set_option maxRecDepth 200000 in
/-- A run of the model `applyWrapM j` with VeIR's oracle whose result is a pointer is a run of the
    model of the emitted `applyWrapLit j` with the masked oracle. -/
theorem applyWrap_runs_lit {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {T : MTy → TypeAttr}
    (j : Nat) (args : Array RuntimeValue) (m : MemoryState) (r : MemoryState × Array RuntimeValue)
    (h : applyWrapM (interpretSym M) j args m = .ok r)
    (hconf : ∀ rv ∈ r.2.toList, rv.Conforms (T .ptr)) :
    runFuncCFG T (maskOracle M T tyPtrAll) 1 (applyWrapLit j) args m = .ok r := by
  unfold applyWrapM at h
  split at h
  rotate_left
  · cases h
  rename_i c rest hargs
  split at h
  rotate_left
  · cases h
  rename_i xs hxs
  split at h
  rotate_left
  · cases h
  rename_i hcond
  obtain ⟨hlen, hsz⟩ := hcond
  obtain ⟨⟨m1, arr⟩, ha, h⟩ := Interp.bind_eq_ok h
  obtain ⟨m2, hs, h⟩ := Interp.bind_eq_ok h
  obtain ⟨⟨m3, rs⟩, hcall, h⟩ := Interp.bind_eq_ok h
  simp only at h
  split at h
  rotate_left
  · cases h
  rename_i r' hr'
  simp only [Interp.pure_eq, Interp.ok.injEq] at h
  subst h
  have hrs : rs = #[r'] := by apply Array.ext'; simpa using hr'
  subst hrs
  have hrest := ptrsOf_some hxs
  subst hrest
  -- the parameters
  obtain ⟨regs, hb, hget, -⟩ := bindArgs_xs (.addr (.val c) :: xs.map fun p => RuntimeValue.addr (.val p)) 0
  have hx0 : regs s!"x{0}" = some (.addr (.val c)) := by simpa using hget 0 (by simp)
  have hxi : ∀ i (h : i < xs.length), regs s!"x{i + 1}" = some (.addr (.val xs[i])) := by
    intro i h
    have := hget (i + 1) (by simp; omega)
    simpa [Nat.zero_add] using this
  have hblk : ((List.range (j + 1)).map fun i => (s!"x{i}", MTy.ptr)) =
      (List.range' 0 (List.length (RuntimeValue.addr (LLVM.Ptr.val c) ::
        List.map (fun p => RuntimeValue.addr (LLVM.Ptr.val p)) xs))).map fun i => (s!"x{i}", MTy.ptr) := by
    simp [List.range_eq_range', hlen]
  simp only [runFuncCFG, applyWrapLit, hargs, hblk, hb]
  -- the array
  have hn : (UInt64.ofNat (8 * j)).toNat = 8 * j := UInt64.toNat_ofNat_of_lt' hsz
  obtain ⟨hm1, hlt, -, -, -⟩ := alloc_ok ha
  rw [hn] at hlt
  have hsz' : (⟨BitVec.ofInt 64 (8 * (j : Int))⟩ : UInt64) = UInt64.ofNat (8 * j) := by
    rw [show (8 * (j : Int)) = ((8 * j : Nat) : Int) by push_cast; rfl, BitVec.ofInt_natCast]; rfl
  let regs2 := (regs.set s!"c{j + 1}" (.int 64 (.val (BitVec.ofInt 64 (8 * (j : Int)))))).set
    s!"a{j + 2}" (.addr (.val arr))
  have ha2 : regs2 s!"a{j + 2}" = some (.addr (.val arr)) := Regs.set_same _ _ _
  have hx2 : ∀ i (h : i < xs.length), 0 ≤ i → regs2 s!"x{i + 1}" = some (.addr (.val xs[i])) := by
    intro i h _
    simp only [regs2]
    rw [Regs.set_other _ _ (Ne.symm (a_ne_x _ _)), Regs.set_other _ _ (Ne.symm (c_ne_x _ _))]
    exact hxi i h
  have hs' : storeWords m1 (arr.address.toNat + 8 * 0) ((xs.drop 0).take j) = .ok m2 := by
    simpa [← hlen] using hs
  obtain ⟨regs3, hloop, hkeep⟩ := wrap_loop (T := T) (call := maskOracle M T tyPtrAll) j arr xs j 0
    regs2 m1 m2 (by omega) (by omega) ha2 hx2 hs'
  have hx03 : regs3 s!"x{0}" = some (.addr (.val c)) := by
    rw [hkeep _ (fun i => Ne.symm (a_ne_x _ _))]
    simp only [regs2]
    rw [Regs.set_other _ _ (Ne.symm (a_ne_x _ _)), Regs.set_other _ _ (Ne.symm (c_ne_x _ _))]
    exact hx0
  have ha3 : regs3 s!"a{j + 2}" = some (.addr (.val arr)) := by
    rw [hkeep _ (fun i => a_ne_a (by omega))]; exact ha2
  have hmc : maskOracle M T tyPtrAll (sym "pg_apply_n")
      #[.addr (.val c), .int 64 (.val (BitVec.ofInt 64 (j : Int))), .addr (.val arr)] m2 =
        .ok (m3, #[r']) := by
    rw [BitVec.ofInt_natCast]
    exact mask_ok hcall (fun rv hrv => hconf rv (by simpa using hrv))
  -- the three segments of the operations
  have hA : execOps T (maskOracle M T tyPtrAll)
      [MOp.const s!"c{j + 1}" (MTy.i 64) (8 * (j : Int)), MOp.alloca s!"a{j + 2}" s!"c{j + 1}"]
      (regs, { m with depth := m.depth + 1 }) = .ok (regs2, m1) := by
    simp only [execOps, execOp, Regs.set_same, Interp.bind_ok, hsz']
    rw [ha]
    rfl
  have hB : execOps T (maskOracle M T tyPtrAll) ((List.range j).flatMap (wrapStoreOps j)) (regs2, m1) =
      .ok (regs3, m2) := by
    rw [List.range_eq_range']; exact hloop
  let regs4 := regs3.set s!"c{2 * j + 3}" (.int 64 (.val (BitVec.ofInt 64 (j : Int))))
  have hC : execOps T (maskOracle M T tyPtrAll)
      [MOp.const s!"c{2 * j + 3}" (MTy.i 64) (j : Int),
       MOp.call s!"v{2 * j + 4}" MTy.ptr "pg_apply_n"
         [(s!"x{0}", MTy.ptr), (s!"c{2 * j + 3}", MTy.i 64), (s!"a{j + 2}", MTy.ptr)]] (regs3, m2) =
      .ok (regs4.set s!"v{2 * j + 4}" r', m3) := by
    have h1 : regs4 s!"x{0}" = some (.addr (.val c)) := by
      simp only [regs4]; rw [Regs.set_other _ _ (Ne.symm (c_ne_x _ 0))]; exact hx03
    have h2 : regs4 s!"c{2 * j + 3}" = some (.int 64 (.val (BitVec.ofInt 64 (j : Int)))) :=
      Regs.set_same _ _ _
    have h3 : regs4 s!"a{j + 2}" = some (.addr (.val arr)) := by
      simp only [regs4]; rw [Regs.set_other _ _ (a_ne_c _ _)]; exact ha3
    simp only [regs4] at h1 h2 h3
    simp only [execOps, execOp, Interp.bind_ok, List.mapM_cons, List.mapM_nil, h1, h2, h3,
      Option.pure_def, Option.bind_eq_bind, Option.bind_some]
    have hmc' : maskOracle M T tyPtrAll (sym "pg_apply_n")
        #[.addr (.val c), .int 64 (.val (BitVec.ofNat 64 j)), .addr (.val arr)] m2 = .ok (m3, #[r']) :=
      mask_ok hcall (fun rv hrv => hconf rv (by simpa using hrv))
    simp [hmc', regs4]
  have hsplit : wrapOps j = [MOp.const s!"c{j + 1}" (MTy.i 64) (8 * (j : Int)),
      MOp.alloca s!"a{j + 2}" s!"c{j + 1}"] ++ (List.range j).flatMap (wrapStoreOps j) ++
      [MOp.const s!"c{2 * j + 3}" (MTy.i 64) (j : Int),
       MOp.call s!"v{2 * j + 4}" MTy.ptr "pg_apply_n"
         [(s!"x{0}", MTy.ptr), (s!"c{2 * j + 3}", MTy.i 64), (s!"a{j + 2}", MTy.ptr)]] := rfl
  simp only [hsplit, runFrom, execOps_append, hA, Interp.bind_ok, hB, hC, Regs.set_same]
  rfl

/-- **The link of the parsed `pg_apply_w<j>`** from the `Bool` shapes of the parsed function against
    `applyWrapLit j`. -/
theorem applyNLink_wrap {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {T : MTy → TypeAttr}
    {pa : LLVM.PointerType} (hT : (T .ptr).val = .llvmPointerType pa) {j : Nat}
    {L : List (String × ValuePtr)} {P : List (String × BlockPtr)}
    (hsh : funcShapedA M T tyPtrAll (applyWrapLit j) L P = true) :
    ∀ args m r, applyWrapM (interpretSym M) j args m = .ok r →
      (∀ rv ∈ r.2.toList, rv.Conforms (T .ptr)) →
      interpretSym M (sym (applyWrapName j)) args m = .ok r := by
  intro args m r h hconf
  have hrun := applyWrap_runs_lit j args m r h hconf
  have hfit : ArgsFitM T (applyWrapLit j) args := by
    unfold applyWrapM at h
    split at h
    rotate_left
    · cases h
    rename_i c rest hargs
    split at h
    rotate_left
    · cases h
    rename_i xs hxs
    split at h
    rotate_left
    · cases h
    rename_i hcond
    have hrest := ptrsOf_some hxs
    subst hrest
    have hl : args.toList.length = j + 1 := by rw [hargs]; simp [hcond.1]
    refine ⟨by simpa [applyWrapLit] using hl, fun i h1 h2 => ?_⟩
    simp only [applyWrapLit, List.getElem_replicate]
    have : args[i] = args.toList[i]'(by simpa using h1) := by simp
    rw [this]
    simp only [hargs]
    cases i with
    | zero => exact conforms_addr ⟨pa, hT⟩ _
    | succ i => simp only [List.getElem_cons_succ, List.getElem_map]; exact conforms_addr ⟨pa, hT⟩ _
  exact funcLinkMask_of_shapedA hsh args m 1 r hfit hrun

/-- **`ApplyNLink` from the `Bool` shapes** of the parsed `pg_apply_n` and of the parsed wrappers. -/
theorem applyNLink_of_shapes {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {T : MTy → TypeAttr}
    {pa : LLVM.PointerType} (hT : (T .ptr).val = .llvmPointerType pa)
    {sg64 : IntegerType.Signedness} (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    (halloc : ∀ a m, interpretSym M (sym "pg_alloc") a m = pgAlloc a m)
    (hshN : funcShapedA M T tyPtrAll applyNFnLit (vmList M applyNFnLit) (ptrList M applyNFnLit) = true)
    {ws : List Nat}
    (hshW : ws.all (fun j => funcShapedA M T tyPtrAll (applyWrapLit j) (vmList M (applyWrapLit j))
        (ptrList M (applyWrapLit j))) = true) : ApplyNLink M T ws :=
  ⟨applyNLink_worker hT hT64 halloc hshN, fun j _ hj =>
    applyNLink_wrap hT (List.all_eq_true.mp hshW j hj)⟩

end PureVeir.Proof
