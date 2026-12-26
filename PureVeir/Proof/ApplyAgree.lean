module

public import PureVeir.Proof.MainB
import all Veir.Interpreter.Memory.Allocation
import all Veir.Data.LLVM.Int.Basic

/-!
# The emitted `pg_apply_1` against the run-time model model (`ApplyAgree`)

`applyFnLit` is the function that `applyFn` emits (checked by evaluation: `applyFn P = .ok
applyFnLit` for the closure programs of the instances, `PureVeirTest/ShapesPV5.lean`; the
generator's names, `"x" ++ toString n`, are not evaluated by the kernel). `applyOneFn_runs_lit`
runs the model of `applyFnLit` symbolically against the run-time model `applyOneFn` (both branches, and the
copy of length 0); `applyAgree_lit` is `ApplyAgree` for it, and `applyLinkC_lit` gives
`ApplyLinkC` from the `Bool` shapes of the parsed `pg_apply_1`.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure

/-- The emitted `pg_apply_1`. -/
def applyFnLit : MFunc :=
{ name := "pg_apply_1",
  params := [MTy.ptr, MTy.ptr],
  ret := MTy.ptr,
  blocks := [{ label := "entry",
               args := [("x0", MTy.ptr), ("x1", MTy.ptr)],
               ops := #[MOp.gep "a2" "x0" 16,
                        MOp.load "v3" (MTy.i 16) "a2",
                        MOp.gep "a4" "x0" 18,
                        MOp.load "v5" (MTy.i 16) "a4",
                        MOp.cast
                          "v6"
                          "zext"
                          (MTy.i 16)
                          (MTy.i 64)
                          "v3",
                        MOp.cast
                          "v7"
                          "zext"
                          (MTy.i 16)
                          (MTy.i 64)
                          "v5",
                        MOp.const "c8" (MTy.i 64) 1,
                        MOp.const "c9" (MTy.i 64) 8,
                        MOp.binop "v10" "add" (MTy.i 64) "v7" "c8",
                        MOp.icmp "v11" 6 (MTy.i 64) "v10" "v6",
                        MOp.binop "v12" "mul" (MTy.i 64) "v7" "c9"],
               term := MTerm.condBr "v11" "partial" [] "full" [] },
             { label := "partial",
               args := [],
               ops := #[MOp.const "c13" (MTy.i 64) 24,
                        MOp.binop "v14" "add" (MTy.i 64) "v12" "c13",
                        MOp.binop "v15" "add" (MTy.i 64) "v14" "c9",
                        MOp.call
                          "o16"
                          (MTy.ptr)
                          "pg_alloc"
                          [("v15", MTy.i 64)],
                        MOp.memcpy "o16" "x0" "v14",
                        MOp.cast
                          "v17"
                          "trunc"
                          (MTy.i 64)
                          (MTy.i 16)
                          "v10",
                        MOp.gep "a18" "o16" 18,
                        MOp.store "v17" (MTy.i 16) "a18",
                        MOp.gepDyn "a19" "o16" "v14",
                        MOp.store "x1" (MTy.ptr) "a19"],
               term := MTerm.ret ("o16", MTy.ptr) },
             { label := "full",
               args := [],
               ops := #[MOp.binop "v20" "mul" (MTy.i 64) "v6" "c9",
                        MOp.alloca "a21" "v20", MOp.gep "a22" "x0" 24,
                        MOp.memcpy "a21" "a22" "v12", MOp.gepDyn "a23" "a21" "v12",
                        MOp.store "x1" (MTy.ptr) "a23",
                        MOp.gep "a24" "x0" 8,
                        MOp.load "v25" (MTy.ptr) "a24",
                        MOp.callInd
                          "v26"
                          (MTy.ptr)
                          "v25"
                          [("a21", MTy.ptr)]],
               term := MTerm.ret ("v26", MTy.ptr) }] }

theorem uint64_ofInt_nat (n : Nat) : UInt64.ofInt (n : Int) = UInt64.ofNat n := by
  unfold UInt64.ofInt
  have h : ((n : Int) % (2 : Int) ^ 64) = ((n % 2 ^ 64 : Nat) : Int) := by
    rw [Int.natCast_emod]; norm_cast
  rw [h, Int.toNat_natCast, UInt64.ofNat_mod_size]

theorem gepSem_nat (p : Pointer) (k : Nat) :
    gepSem (.val p) (k : Int) = .val (ptrAt (p.address.toNat + k)) := by
  simp only [gepSem, ptrAt]
  rw [show ((p.address.toNat : Int) + (k : Int)) = ((p.address.toNat + k : Nat) : Int) by push_cast; rfl,
    uint64_ofInt_nat]

theorem gepSem_lit (p : Pointer) (k : Nat) :
    gepSem (.val p) (no_index (OfNat.ofNat k : Int)) = .val (ptrAt (p.address.toNat + k)) :=
  gepSem_nat p k

theorem ult_cond (nf ar : BitVec 16) :
    BitVec.ofBool ((BitVec.setWidth 64 nf + 1#64).ult (BitVec.setWidth 64 ar)) =
      if nf.toNat + 1 < ar.toNat then 1#1 else 0#1 := by
  have h1 : (BitVec.setWidth 64 nf + 1#64).toNat = nf.toNat + 1 := by
    have := nf.isLt; simp [BitVec.toNat_add, BitVec.toNat_setWidth]; omega
  have h2 : (BitVec.setWidth 64 ar).toNat = ar.toNat := by
    have := ar.isLt; simp [BitVec.toNat_setWidth]; omega
  by_cases h : nf.toNat + 1 < ar.toNat
  · simp only [h, ite_true]; simp [BitVec.ult, h1, h2, h]
  · simp only [h, ite_false]; simp [BitVec.ult, h1, h2, h]

theorem size_partial (nf : BitVec 16) :
    UInt64.ofBitVec (BitVec.setWidth 64 nf * 8#64 + 24#64 + 8#64) = UInt64.ofNat (cloObjOff nf.toNat + 8) := by
  apply UInt64.toNat_inj.mp
  have := nf.isLt
  rw [UInt64.toNat_ofBitVec, UInt64.toNat_ofNat']
  simp only [cloObjOff, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem len_partial (nf : BitVec 16) :
    (BitVec.setWidth 64 nf * 8#64 + 24#64).toNat = cloObjOff nf.toNat := by
  have := nf.isLt
  simp [cloObjOff, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_setWidth]
  omega

theorem toInt_partial (nf : BitVec 16) :
    (BitVec.setWidth 64 nf * 8#64 + 24#64).toInt = ((cloObjOff nf.toNat : Nat) : Int) := by
  have := nf.isLt
  rw [BitVec.toInt_eq_toNat_of_msb]
  · rw [len_partial]
  · rw [BitVec.msb_eq_decide]; simp [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_setWidth]; omega

theorem trunc_partial (nf : BitVec 16) :
    BitVec.truncate 16 (BitVec.setWidth 64 nf + 1#64) = BitVec.ofNat 16 (nf.toNat + 1) := by
  apply BitVec.eq_of_toNat_eq
  have := nf.isLt
  simp [BitVec.toNat_add, BitVec.toNat_setWidth]

theorem mask_alloc {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {T : MTy → TypeAttr}
    {pa : LLVM.PointerType} (hT : (T .ptr).val = .llvmPointerType pa)
    (halloc : ∀ a m, interpretSym M (sym "pg_alloc") a m = pgAlloc a m)
    (n : BitVec 64) (md m1 : MemoryState) (d : Pointer)
    (ha : md.alloc (UInt64.ofBitVec n) none = .ok (m1, d)) :
    maskOracle M T tyPtrAll (sym "pg_alloc") #[.int 64 (.val n)] md =
      .ok (m1, #[.addr (.val d)]) := by
  have hp : pgAlloc #[.int 64 (.val n)] md = .ok (m1, #[.addr (.val d)]) := by
    unfold pgAlloc
    show (do let (mem, p) ← md.alloc (UInt64.ofBitVec n) none; return (mem, #[RuntimeValue.addr (.val p)])) = _
    rw [ha]; rfl
  unfold maskOracle
  rw [halloc, hp]
  have hc : ∀ t, tyPtrAll (sym "pg_alloc") = some t → RsConform T t #[.addr (.val d)] := by
    intro t ht
    simp only [tyPtrAll, Option.some.injEq] at ht
    subst ht
    intro rv hrv
    simp at hrv; subst hrv; exact conforms_addr ⟨pa, hT⟩ _
  exact ite_cond_eq_true _ _ (eq_true hc)

theorem gepDyn_addr (p : Pointer) (k : Nat) :
    (⟨UInt64.ofInt ((p.address.toNat : Int) + (k : Int))⟩ : Pointer) = ptrAt (p.address.toNat + k) := by
  simp only [ptrAt]
  rw [show ((p.address.toNat : Int) + (k : Int)) = ((p.address.toNat + k : Nat) : Int) by push_cast; rfl,
    uint64_ofInt_nat]

theorem addr_partial (d : Pointer) (k : Nat) (hk : k < 2 ^ 16) :
    UInt64.ofInt ↑d.address.toNat + UInt64.ofInt (((k : Int) * 8 + 24).bmod 18446744073709551616) =
      (ptrAt (d.address.toNat + (24 + 8 * k))).address := by
  have hb : ((k : Int) * 8 + 24).bmod 18446744073709551616 = ((24 + 8 * k : Nat) : Int) := by
    rw [Int.bmod_eq_iff (by decide)]
    refine ⟨by omega, by omega, ?_⟩
    rw [show (((24 + 8 * k : Nat) : Int) - ((k : Int) * 8 + 24)) = 0 by omega]
    exact Int.dvd_zero _
  rw [hb, ← UInt64.ofInt_add, ← Int.natCast_add, uint64_ofInt_nat]
  rfl

theorem ofInt_add_addr (a k : Nat) :
    (⟨UInt64.ofInt (a : Int) + UInt64.ofInt (k : Int)⟩ : Pointer) = ptrAt (a + k) := by
  rw [← UInt64.ofInt_add, ← Int.natCast_add, uint64_ofInt_nat]; rfl

theorem size_full (ar : BitVec 16) :
    (⟨BitVec.setWidth 64 ar * 8#64⟩ : UInt64) = UInt64.ofNat (8 * ar.toNat) := by
  apply UInt64.toNat_inj.mp
  have := ar.isLt
  show (BitVec.setWidth 64 ar * 8#64).toNat = (UInt64.ofNat (8 * ar.toNat)).toNat
  rw [UInt64.toNat_ofNat']
  simp only [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem len_full (nf : BitVec 16) : (BitVec.setWidth 64 nf * 8#64).toNat = 8 * nf.toNat := by
  have := nf.isLt
  simp only [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem toInt_full (nf : BitVec 16) :
    (BitVec.setWidth 64 nf * 8#64).toInt = ((8 * nf.toNat : Nat) : Int) := by
  have := nf.isLt
  rw [BitVec.toInt_eq_toNat_of_msb]
  · rw [len_full]
  · rw [BitVec.msb_eq_decide]; simp only [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    simp only [decide_eq_false_iff_not]; omega

theorem mask_ok {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {T : MTy → TypeAttr}
    {s : ByteArray} {a : Array RuntimeValue} {m m' : MemoryState} {rs : Array RuntimeValue}
    (h : interpretSym M s a m = .ok (m', rs)) (hc : ∀ rv ∈ rs.toList, rv.Conforms (T .ptr)) :
    maskOracle M T tyPtrAll s a m = .ok (m', rs) := by
  unfold maskOracle
  rw [h]
  have hc' : ∀ t, tyPtrAll s = some t → RsConform T t rs := by
    intro t ht; simp only [tyPtrAll, Option.some.injEq] at ht; subst ht; exact hc
  exact ite_cond_eq_true _ _ (eq_true hc')

theorem memcpy_zero (m : MemoryState) (dst src : Pointer) : m.memcpy dst src 0 = .ok m := by
  rw [memcpy_eq m dst src 0 (by omega)]
  rfl

theorem size_full' (ar : BitVec 16) :
    ((⟨BitVec.setWidth 64 ar⟩ : UInt64) * OfNat.ofNat 8) = UInt64.ofNat (8 * ar.toNat) := by
  apply UInt64.toNat_inj.mp
  have := ar.isLt
  rw [UInt64.toNat_mul, UInt64.toNat_ofNat']
  show ((BitVec.setWidth 64 ar).toNat * 8) % 2 ^ 64 = (8 * ar.toNat) % 2 ^ 64
  simp only [BitVec.toNat_setWidth]
  omega

theorem regs_set_apply (r : Regs) (s t : String) (v : RuntimeValue) :
    (r.set s v) t = if t = s then some v else r t := rfl

set_option maxRecDepth 200000 in
/-- A run of the run-time model `applyOneFn` with a pointer result is a run of the model of `applyFnLit`
    (two blocks: the entry and one branch), with the oracle that masks non-pointer results. -/
theorem applyOneFn_runs_lit {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {T : MTy → TypeAttr}
    {pa : LLVM.PointerType} (hT : (T .ptr).val = .llvmPointerType pa)
    (halloc : ∀ a m, interpretSym M (sym "pg_alloc") a m = pgAlloc a m)
    (c x : Pointer) (m : MemoryState) (r : MemoryState × Array RuntimeValue)
    (h : applyOneFn (interpretSym M) (T (.i 16)) (T .ptr) #[.addr (.val c), .addr (.val x)] m = .ok r)
    (hconf : ∀ rv ∈ r.2.toList, rv.Conforms (T .ptr)) :
    runFuncCFG T (maskOracle M T tyPtrAll) 2 applyFnLit #[.addr (.val c), .addr (.val x)] m = .ok r := by
  simp only [applyOneFn] at h
  obtain ⟨⟨mb, rv⟩, hb, h⟩ := Interp.bind_eq_ok h
  simp only [Interp.pure_eq, Interp.ok.injEq] at h
  subst h
  generalize hmd : ({ m with depth := m.depth + 1 } : MemoryState) = md at hb
  simp only [applyOneBody] at hb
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
    have hpa := mask_alloc hT halloc (BitVec.setWidth 64 nf * 8#64 + 24#64 + 8#64) md m1 d
      (by rw [size_partial]; exact ha)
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

/-- **`ApplyAgree` for the emitted `pg_apply_1`.** -/
theorem applyAgree_lit {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {T : MTy → TypeAttr}
    {pa : LLVM.PointerType} (hT : (T .ptr).val = .llvmPointerType pa)
    (halloc : ∀ a m, interpretSym M (sym "pg_alloc") a m = pgAlloc a m) :
    ApplyAgree M T applyFnLit := by
  intro args m r h hconf
  have hargs : ∃ c x : Pointer, args = #[.addr (.val c), .addr (.val x)] := by
    unfold applyOneFn at h
    split at h
    · rename_i c x hl
      exact ⟨c, x, Array.ext' (by simpa using hl)⟩
    · cases h
  obtain ⟨c, x, rfl⟩ := hargs
  refine ⟨2, ⟨rfl, fun j h1 h2 => ?_⟩, applyOneFn_runs_lit hT halloc c x m r h hconf⟩
  match j, h1 with
  | 0, _ => exact conforms_addr ⟨pa, hT⟩ _
  | 1, _ => exact conforms_addr ⟨pa, hT⟩ _

/-- **`ApplyLinkC` from two checks**: the shapes of the parsed `pg_apply_1` against
    `applyFnLit` (a `Bool`), with `pg_alloc` the external of the module. -/
theorem applyLinkC_lit {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {T : MTy → TypeAttr}
    {pa : LLVM.PointerType} (hT : (T .ptr).val = .llvmPointerType pa)
    (halloc : ∀ a m, interpretSym M (sym "pg_alloc") a m = pgAlloc a m)
    {L : List (String × ValuePtr)} {P : List (String × BlockPtr)}
    (hsh : funcShapedA M T tyPtrAll applyFnLit L P = true) : ApplyLinkC M T :=
  applyLinkC_of_shapes rfl hsh (applyAgree_lit hT halloc)

open Lean Lean.Compiler.LCNF in
/-- **The main theorem with closures, every hypothesis on the program and on the parsed module a
    check**: `pure_veir_correct2B` with `ApplyLinkC` from `applyLinkC_lit`. -/
theorem pure_veir_correct2D {vctx : WfIRContext OpCode} {M : ModuleEnv vctx}
    {T : MTy → TypeAttr} {ds : List (Decl .impure)} {ns cs : List Name}
    {widths : List ((Name × Nat) × Nat)} {m₀ : MemoryState}
    (hfrag : InFragment (rtOf ds widths) (IProg.ofDecls ds) ds = true)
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
    (∀ k, OkOrFail (knotCall2C T (rtOf ds widths) (IProg.ofDecls ds) (fns2 (IProg.ofDecls ds) ds ns cs) k
        (sym (mangle (nameStr main))) #[] m₀)
      fun r => Extends m₀ r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv (rtOf ds widths) r.1 rt v rv) ∧
    (∀ k r, knotCall2C T (rtOf ds widths) (IProg.ofDecls ds) (fns2 (IProg.ofDecls ds) ds ns cs) k
        (sym (mangle (nameStr main))) #[] m₀ = .ok r →
      interpretSym M (sym (mangle (nameStr main))) #[] m₀ = .ok r ∧
      Extends m₀ r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv (rtOf ds widths) r.1 rt v rv) :=
  pure_veir_correct2B hfrag hnames hcs har hptr hint hsh
    (applyLinkC_lit hptr.choose_spec halloc hshA) halloc hheap hglob hsig h

end PureVeir.Proof
