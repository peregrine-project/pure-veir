module

public import PureVeir.Proof.RcFree.Obj
public import PureVeir.Proof.RcFree.DecLit
public import PureVeir.Proof.RcFree.DecLitA
import all Veir.Interpreter.Memory
import all Lean.Compiler.LCNF.Basic

/-!
# The `pg_dec` of a mode

`decM` is the emitted `pg_dec` of the mode: that of `compileProgRC` (`decFnLit`, for `NumM.old`), that of
`compileProgRCN` (`decFnNLit`) or that of programs with arrays (`decFnNALit`, for `NumM.arr`). `DecSteps` lists the
steps of a run that the proofs on the counted heap use; the functions differ in the names of some registers, the index
of the block `kl`, and in what they do with a number object or an array of count 1. `decM_steps`: the function of each
mode has these steps.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Free

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

/-- The `pg_dec` of the mode. -/
def decM [NumM] : MFunc := if NumM.arr then NA.decFnNALit else if NumM.old then decFnLit else decFnNLit

/-- In a mode without arrays it is one of the two others. -/
theorem decM_noArr [NumM] (h : NumM.arr = false) : decM = if NumM.old then decFnLit else decFnNLit := by
  unfold decM; rw [h]; rfl

/-- The new `pg_dec` of a mode without arrays. -/
theorem decM_new [NumM] [h : NoArr] (ho : NumM.old = false) : decM = decFnNLit := by
  rw [decM_noArr h.no, ho]; rfl

/-- The loop head of `pg_dec`. -/
abbrev dTop [NumM] : MBlock := decM.blocks[1]!

/-- The loop over the first fields of a freed constructor. -/
abbrev dCl [NumM] : MBlock := decM.blocks[9]!

/-- **The steps of the loop `al` over the slots** of an array, in a function with the blocks `bs`: the counter is in the
    register `rk`, the length in `rv`, the address of the slots in `ra`. There is no bound but that the slots lie below
    `2 ^ 64`. -/
structure AlSteps (T : MTy → TypeAttr) (call : CallOracle) (bs : List MBlock) (al : MBlock) (rk rv ra : String) :
    Prop where
  fail : ∀ (b : Nat), b ≠ 0 → ∀ (k L : Nat), k < L → b + 8 * L < 2 ^ 64 →
    ∀ (m : MemoryState) (f : Nat) (regs : Regs) {w : Nat}, PtrAt m (b + 8 * k) w →
    ∀ {op : Option OperationPtr},
    call (sym "pg_dec") #[.addr (.val ⟨UInt64.ofNat w⟩)] m = .fail op →
    regs rk = some (.int 64 (.val (BitVec.ofNat 64 k))) →
    regs rv = some (.int 64 (.val (BitVec.ofNat 64 L))) →
    regs ra = some (.addr (.val (ptrAt b))) →
    runFrom T call bs (f + 2) al.ops.toList al.term regs m = .fail op
  step : ∀ (b : Nat), b ≠ 0 → ∀ (k L : Nat), k < L → b + 8 * L < 2 ^ 64 →
    ∀ (m m' : MemoryState) (f : Nat) (regs : Regs) {w : Nat}, PtrAt m (b + 8 * k) w →
    ∀ {r : RuntimeValue},
    call (sym "pg_dec") #[.addr (.val ⟨UInt64.ofNat w⟩)] m = .ok (m', #[r]) →
    regs rk = some (.int 64 (.val (BitVec.ofNat 64 k))) →
    regs rv = some (.int 64 (.val (BitVec.ofNat 64 L))) →
    regs ra = some (.addr (.val (ptrAt b))) →
    ∃ regs', (∀ s ∈ [rv, ra, "o1", "x0"], regs' s = regs s) ∧
      regs' rk = some (.int 64 (.val (BitVec.ofNat 64 (k + 1)))) ∧
      runFrom T call bs (f + 2) al.ops.toList al.term regs m =
        runFrom T call bs f al.ops.toList al.term regs' m'
  exit : ∀ (L : Nat), L < 2 ^ 64 → ∀ (m : MemoryState) (f : Nat) (regs : Regs)
    {a : Pointer} {mf : MemoryState} {rf x0v : RuntimeValue},
    call (sym "pg_free") #[.addr (.val a)] m = .ok (mf, #[rf]) →
    regs rk = some (.int 64 (.val (BitVec.ofNat 64 L))) →
    regs rv = some (.int 64 (.val (BitVec.ofNat 64 L))) →
    regs "o1" = some (.addr (.val a)) → regs "x0" = some x0v →
    runFrom T call bs (f + 3) al.ops.toList al.term regs m = .ok (x0v, mf)

/-- The steps of `decM` on an array: from the loop head to the loop over the slots, and that loop. -/
def ArrSteps [NumM] (T : MTy → TypeAttr) (call : CallOracle) : Prop :=
  ∃ al rk rv ra, AlSteps T call decM.blocks al rk rv ra ∧
    ∀ (a : Nat), a + 24 < 2 ^ 64 → ∀ (m : MemoryState) (f : Nat) (regs : Regs),
      regs "o1" = some (.addr (.val ⟨UInt64.ofNat a⟩)) → a % 2 = 0 → a ≠ 0 → ScalarAt m a 4 1 →
      ScalarAt m (a + 7) 1 246 → ∀ {n : Nat}, WordAt m (a + 8) n →
      ∃ regs', regs' "x0" = regs "x0" ∧ regs' "o1" = regs "o1" ∧
        regs' rk = some (.int 64 (.val (BitVec.ofNat 64 0))) ∧
        regs' rv = some (.int 64 (.val (BitVec.ofNat 64 n))) ∧
        regs' ra = some (.addr (.val (ptrAt (a + 24)))) ∧
        runFrom T call decM.blocks (f + 8) dTop.ops.toList dTop.term regs m =
          runFrom T call decM.blocks f al.ops.toList al.term regs' m

/-- The steps of `decM`; `kl` is the loop over the arguments of a freed closure, with its counter in the
    register `rk`, its bound in `rv` and the address of the arguments in `ra`. -/
structure DecSteps [NumM] (T : MTy → TypeAttr) (call : CallOracle) (kl : MBlock) (rk rv ra : String) :
    Prop where
  entry : ∀ (f : Nat) (v : RuntimeValue) (m : MemoryState), runFuncCFG T call (f + 1) decM #[v] m =
      (runFrom T call decM.blocks f dTop.ops.toList dTop.term
        (Regs.set (Regs.set (fun _ => none) "x0" v) "o1" v) { m with depth := m.depth + 1 }) >>=
        fun p => .ok (p.2.popFrame m.depth, #[p.1])
  box : ∀ (a : Pointer) (m : MemoryState) (f : Nat) (regs : Regs),
    regs "o1" = some (.addr (.val a)) → a.address.toNat % 2 = 1 → ∀ {x0v : RuntimeValue},
    regs "x0" = some x0v →
    runFrom T call decM.blocks (f + 2) dTop.ops.toList dTop.term regs m = .ok (x0v, m)
  zero : ∀ (a : Pointer) (m : MemoryState) (f : Nat) (regs : Regs),
    regs "o1" = some (.addr (.val a)) → a.address.toNat % 2 = 0 → a.address.toNat ≠ 0 →
    ScalarAt m a.address.toNat 4 0 → ∀ {x0v : RuntimeValue}, regs "x0" = some x0v →
    runFrom T call decM.blocks (f + 3) dTop.ops.toList dTop.term regs m = .ok (x0v, m)
  decr : ∀ (a : Pointer) (m : MemoryState) (f : Nat) (regs : Regs),
    regs "o1" = some (.addr (.val a)) → a.address.toNat % 2 = 0 → a.address.toNat ≠ 0 →
    ∀ {k : Nat}, ScalarAt m a.address.toNat 4 (k + 2) → ∀ {x0v : RuntimeValue}, regs "x0" = some x0v →
    ∃ m', runFrom T call decM.blocks (f + 5) dTop.ops.toList dTop.term regs m = .ok (x0v, m') ∧
      ScalarAt m' a.address.toNat 4 (k + 1) ∧ SameOutside m m' a.address.toNat 4
  /-- A number object of count 1 goes to `pg_free_big`. -/
  big : NumM.old = false → ∀ (a : Nat), a + 8 < 2 ^ 64 → ∀ (m : MemoryState) (f : Nat) (regs : Regs),
    regs "o1" = some (.addr (.val ⟨UInt64.ofNat a⟩)) → ∀ {x0v : RuntimeValue}, regs "x0" = some x0v →
    a % 2 = 0 → a ≠ 0 → ScalarAt m a 4 1 → ScalarAt m (a + 7) 1 250 →
    ∀ {mf : MemoryState} {rf : RuntimeValue},
    call (sym "pg_free_big") #[.addr (.val ⟨UInt64.ofNat a⟩)] m = .ok (mf, #[rf]) →
    runFrom T call decM.blocks (f + 8) dTop.ops.toList dTop.term regs m = .ok (x0v, mf)
  /-- The same when `pg_free_big` fails. -/
  bigFail : NumM.old = false → ∀ (a : Nat), a + 8 < 2 ^ 64 → ∀ (m : MemoryState) (f : Nat) (regs : Regs),
    regs "o1" = some (.addr (.val ⟨UInt64.ofNat a⟩)) → ∀ {x0v : RuntimeValue}, regs "x0" = some x0v →
    a % 2 = 0 → a ≠ 0 → ScalarAt m a 4 1 → ScalarAt m (a + 7) 1 250 → ∀ {op : Option OperationPtr},
    call (sym "pg_free_big") #[.addr (.val ⟨UInt64.ofNat a⟩)] m = .fail op →
    runFrom T call decM.blocks (f + 8) dTop.ops.toList dTop.term regs m = .fail op
  free0 : ∀ (a : Pointer) (m : MemoryState) (f : Nat) (regs : Regs),
    regs "o1" = some (.addr (.val a)) → ∀ {x0v : RuntimeValue}, regs "x0" = some x0v →
    a.address.toNat % 2 = 0 → a.address.toNat ≠ 0 → ScalarAt m a.address.toNat 4 1 →
    ∀ {t : Nat}, ScalarAt m (a.address.toNat + 7) 1 t → t < 245 → ScalarAt m (a.address.toNat + 6) 1 0 →
    ∀ {mf : MemoryState} {rf : RuntimeValue}, call (sym "pg_free") #[.addr (.val a)] m = .ok (mf, #[rf]) →
    runFrom T call decM.blocks (f + 8) dTop.ops.toList dTop.term regs m = .ok (x0v, mf)
  toCl : ∀ (a : Nat), a + 16 < 2 ^ 64 → ∀ (m : MemoryState) (f : Nat) (regs : Regs),
    regs "o1" = some (.addr (.val ⟨UInt64.ofNat a⟩)) → a % 2 = 0 → a ≠ 0 → ScalarAt m a 4 1 →
    ∀ {t : Nat}, ScalarAt m (a + 7) 1 t → t < 245 → ∀ {n : Nat}, ScalarAt m (a + 6) 1 n → 1 ≤ n →
    ∃ regs', regs' "x0" = regs "x0" ∧ regs' "o1" = regs "o1" ∧
      regs' "k27" = some (.int 64 (.val (BitVec.ofNat 64 0))) ∧
      regs' "v24" = some (.int 64 (.val (BitVec.ofNat 64 (n - 1)))) ∧
      regs' "a25" = some (.addr (.val (ptrAt (a + 8)))) ∧
      runFrom T call decM.blocks (f + 6) dTop.ops.toList dTop.term regs m =
        runFrom T call decM.blocks f dCl.ops.toList dCl.term regs' m
  clFail : ∀ (a k L : Nat), a + 8 + 8 * (L + 1) < 2 ^ 64 → k < L → L < 256 →
    ∀ (m : MemoryState) (f : Nat) (regs : Regs) {w : Nat}, PtrAt m (a + 8 + 8 * k) w →
    ∀ {op : Option OperationPtr},
    call (sym "pg_dec") #[.addr (.val ⟨UInt64.ofNat w⟩)] m = .fail op →
    regs "k27" = some (.int 64 (.val (BitVec.ofNat 64 k))) →
    regs "v24" = some (.int 64 (.val (BitVec.ofNat 64 L))) →
    regs "a25" = some (.addr (.val (ptrAt (a + 8)))) →
    runFrom T call decM.blocks (f + 2) dCl.ops.toList dCl.term regs m = .fail op
  clStep : ∀ (a k L : Nat), a + 8 + 8 * (L + 1) < 2 ^ 64 → k < L → L < 256 →
    ∀ (m m' : MemoryState) (f : Nat) (regs : Regs) {w : Nat}, PtrAt m (a + 8 + 8 * k) w →
    ∀ {r : RuntimeValue},
    call (sym "pg_dec") #[.addr (.val ⟨UInt64.ofNat w⟩)] m = .ok (m', #[r]) →
    regs "k27" = some (.int 64 (.val (BitVec.ofNat 64 k))) →
    regs "v24" = some (.int 64 (.val (BitVec.ofNat 64 L))) →
    regs "a25" = some (.addr (.val (ptrAt (a + 8)))) →
    ∃ regs', (∀ s ∈ ["v24", "a25", "o1", "x0"], regs' s = regs s) ∧
      regs' "k27" = some (.int 64 (.val (BitVec.ofNat 64 (k + 1)))) ∧
      runFrom T call decM.blocks (f + 2) dCl.ops.toList dCl.term regs m =
        runFrom T call decM.blocks f dCl.ops.toList dCl.term regs' m'
  clExit : ∀ (a L : Nat), a + 8 + 8 * (L + 1) < 2 ^ 64 → L < 256 →
    ∀ (m : MemoryState) (f : Nat) (regs : Regs) {w : Nat}, PtrAt m (a + 8 + 8 * L) w →
    ∀ {mf : MemoryState} {rf : RuntimeValue},
    call (sym "pg_free") #[.addr (.val ⟨UInt64.ofNat a⟩)] m = .ok (mf, #[rf]) →
    regs "k27" = some (.int 64 (.val (BitVec.ofNat 64 L))) →
    regs "v24" = some (.int 64 (.val (BitVec.ofNat 64 L))) →
    regs "a25" = some (.addr (.val (ptrAt (a + 8)))) →
    regs "o1" = some (.addr (.val ⟨UInt64.ofNat a⟩)) →
    ∃ regs', regs' "x0" = regs "x0" ∧ regs' "o1" = some (.addr (.val ⟨UInt64.ofNat w⟩)) ∧
      runFrom T call decM.blocks (f + 2) dCl.ops.toList dCl.term regs m =
        runFrom T call decM.blocks f dTop.ops.toList dTop.term regs' mf
  toKl : ∀ (a : Nat), a + 24 < 2 ^ 64 → ∀ (m : MemoryState) (f : Nat) (regs : Regs),
    regs "o1" = some (.addr (.val ⟨UInt64.ofNat a⟩)) → a % 2 = 0 → a ≠ 0 → ScalarAt m a 4 1 →
    ScalarAt m (a + 7) 1 245 → ∀ {nf : Nat}, HalfAt m (a + 18) nf →
    ∃ regs', regs' "x0" = regs "x0" ∧ regs' "o1" = regs "o1" ∧
      regs' rk = some (.int 64 (.val (BitVec.ofNat 64 0))) ∧
      regs' rv = some (.int 64 (.val (BitVec.ofNat 64 nf))) ∧
      regs' ra = some (.addr (.val (ptrAt (a + 24)))) ∧
      runFrom T call decM.blocks (f + 6) dTop.ops.toList dTop.term regs m =
        runFrom T call decM.blocks f kl.ops.toList kl.term regs' m
  klFail : ∀ (b : Nat), b ≠ 0 → ∀ (k L : Nat), k < L → L < 65536 → b + 8 * L < 2 ^ 64 →
    ∀ (m : MemoryState) (f : Nat) (regs : Regs) {w : Nat}, PtrAt m (b + 8 * k) w →
    ∀ {op : Option OperationPtr},
    call (sym "pg_dec") #[.addr (.val ⟨UInt64.ofNat w⟩)] m = .fail op →
    regs rk = some (.int 64 (.val (BitVec.ofNat 64 k))) →
    regs rv = some (.int 64 (.val (BitVec.ofNat 64 L))) →
    regs ra = some (.addr (.val (ptrAt b))) →
    runFrom T call decM.blocks (f + 2) kl.ops.toList kl.term regs m = .fail op
  klStep : ∀ (b : Nat), b ≠ 0 → ∀ (k L : Nat), k < L → L < 65536 → b + 8 * L < 2 ^ 64 →
    ∀ (m m' : MemoryState) (f : Nat) (regs : Regs) {w : Nat}, PtrAt m (b + 8 * k) w →
    ∀ {r : RuntimeValue},
    call (sym "pg_dec") #[.addr (.val ⟨UInt64.ofNat w⟩)] m = .ok (m', #[r]) →
    regs rk = some (.int 64 (.val (BitVec.ofNat 64 k))) →
    regs rv = some (.int 64 (.val (BitVec.ofNat 64 L))) →
    regs ra = some (.addr (.val (ptrAt b))) →
    ∃ regs', (∀ s ∈ [rv, ra, "o1", "x0"], regs' s = regs s) ∧
      regs' rk = some (.int 64 (.val (BitVec.ofNat 64 (k + 1)))) ∧
      runFrom T call decM.blocks (f + 2) kl.ops.toList kl.term regs m =
        runFrom T call decM.blocks f kl.ops.toList kl.term regs' m'
  klExit : ∀ (L : Nat), L < 65536 → ∀ (m : MemoryState) (f : Nat) (regs : Regs)
    {a : Pointer} {mf : MemoryState} {rf x0v : RuntimeValue},
    call (sym "pg_free") #[.addr (.val a)] m = .ok (mf, #[rf]) →
    regs rk = some (.int 64 (.val (BitVec.ofNat 64 L))) →
    regs rv = some (.int 64 (.val (BitVec.ofNat 64 L))) →
    regs "o1" = some (.addr (.val a)) → regs "x0" = some x0v →
    runFrom T call decM.blocks (f + 3) kl.ops.toList kl.term regs m = .ok (x0v, mf)
  /-- An array of count 1. -/
  arr : NumM.arr = true → ArrSteps T call
  /-- A byte array of count 1 goes to `pg_free`. -/
  byt : NumM.arr = true → ∀ (a : Nat), a + 8 < 2 ^ 64 → ∀ (m : MemoryState) (f : Nat) (regs : Regs),
    regs "o1" = some (.addr (.val ⟨UInt64.ofNat a⟩)) → ∀ {x0v : RuntimeValue}, regs "x0" = some x0v →
    a % 2 = 0 → a ≠ 0 → ScalarAt m a 4 1 → ScalarAt m (a + 7) 1 248 →
    ∀ {mf : MemoryState} {rf : RuntimeValue},
    call (sym "pg_free") #[.addr (.val ⟨UInt64.ofNat a⟩)] m = .ok (mf, #[rf]) →
    runFrom T call decM.blocks (f + 10) dTop.ops.toList dTop.term regs m = .ok (x0v, mf)

/-- The `pg_dec` of a mode with arrays has the steps. -/
theorem decM_stepsA [NumM] (h : NumM.arr = true) {T : MTy → TypeAttr} {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (call : CallOracle) :
    DecSteps T call NA.bKl "k50" "v47" "a48" := by
  have hd : decM = NA.decFnNALit := by unfold decM; rw [if_pos h]
  have hP : ∀ {a : Nat}, a < 2 ^ 64 → (⟨UInt64.ofNat a⟩ : Pointer).address.toNat = a :=
    fun ha => UInt64.toNat_ofNat_of_lt ha
  constructor <;> (try unfold ArrSteps) <;> simp only [dTop, dCl, hd]
  · exact NA.dec_entry
  · exact fun a m f regs h1 h2 _ h3 => NA.decTop_box a m f regs h1 h2 h3
  · exact fun a m f regs h1 h2 h3 h4 _ h5 => NA.decTop_zero a m f regs h1 h2 h3 hT h4 h5
  · exact fun a m f regs h1 h2 h3 _ h4 _ h5 => NA.decTop_decr a m f regs h1 h2 h3 hT h4 h5
  · intro _ a h1 m f regs h2 _ h3 h4 h5 h6 h7 mf rf h8
    exact (NA.decTop_big_run ⟨UInt64.ofNat a⟩ m f regs h2 (by rwa [hP (by omega)]) (by rwa [hP (by omega)]) hT8 hT
      (by rwa [hP (by omega)]) (by rwa [hP (by omega)]) h3).1 mf rf h8
  · intro _ a h1 m f regs h2 _ h3 h4 h5 h6 h7 op h8
    exact (NA.decTop_big_run ⟨UInt64.ofNat a⟩ m f regs h2 (by rwa [hP (by omega)]) (by rwa [hP (by omega)]) hT8 hT
      (by rwa [hP (by omega)]) (by rwa [hP (by omega)]) h3).2 op h8
  · exact fun a m f regs h1 _ h2 h3 h4 h5 _ h6 h7 h8 _ _ h9 =>
      NA.decTop_free0 a m f regs h1 h3 h4 hT8 hT h5 h6 h7 h8 h2 h9
  · intro a h1 m f regs h2 h3 h4 h5 t h6 h7 n h8 h9
    have := NA.decTop_toCl (call := call) ⟨UInt64.ofNat a⟩ m f regs h2 (by rwa [hP (by omega)])
      (by rwa [hP (by omega)]) hT8 hT (by rwa [hP (by omega)]) (by rw [hP (by omega)]; exact h6) h7
      (by rw [hP (by omega)]; exact h8) h9
    rwa [hP (by omega)] at this
  · intro a k L h1 h2 h3 m f regs w h4 op h5 h6 h7 h8
    exact (NA.loop_run (H := NA.bCl) (B := NA.bClb) rfl rfl NA.bk_cl NA.bk_clb (by decide) (by decide) hTp (by omega) h2
      (by omega) h4 h6 h7 h8 f).1 op h5
  · intro a k L h1 h2 h3 m m' f regs w h4 r h5 h6 h7 h8
    obtain ⟨r', e1, e2, e3⟩ := (NA.loop_run (H := NA.bCl) (B := NA.bClb) rfl rfl NA.bk_cl NA.bk_clb (by decide)
      (by decide) hTp (by omega) h2 (by omega) h4 h6 h7 h8 f).2 m' r h5
    refine ⟨r', fun s hs => e1 s ?_, e2, e3⟩
    revert s; decide
  · intro a L h1 h2 m f regs w h3 mf rf h4 h5 h6 h7 h8
    exact NA.decCl_exit hTp (a + 8) L (by omega) h1 m f regs h3 h4 h5 h6 h7 h8
  · intro a h1 m f regs h2 h3 h4 h5 h6 nf h7
    have := NA.decTop_toKl (call := call) ⟨UInt64.ofNat a⟩ m f regs h2 (by rwa [hP (by omega)])
      (by rwa [hP (by omega)]) hT8 hT16 hT (by rwa [hP (by omega)]) (by rwa [hP (by omega)])
      (by rw [hP (by omega)]; exact h7)
    rwa [hP (by omega)] at this
  · intro b h0 k L h1 h2 h3 m f regs w h4 op h5 h6 h7 h8
    exact (NA.loop_run (H := NA.bKl) (B := NA.bKlb) rfl rfl NA.bk_kl NA.bk_klb (by decide) (by decide) hTp h0 h1
      h3 h4 h6 h7 h8 f).1 op h5
  · intro b h0 k L h1 h2 h3 m m' f regs w h4 r h5 h6 h7 h8
    obtain ⟨r', e1, e2, e3⟩ := (NA.loop_run (H := NA.bKl) (B := NA.bKlb) rfl rfl NA.bk_kl NA.bk_klb (by decide)
      (by decide) hTp h0 h1 h3 h4 h6 h7 h8 f).2 m' r h5
    refine ⟨r', fun s hs => e1 s ?_, e2, e3⟩
    revert s; decide
  · exact fun L h1 m f regs _ _ _ _ h2 h3 h4 h5 h6 => NA.decKl_exit L (by omega) m f regs h2 h3 h4 h5 h6
  · refine fun _ => ⟨NA.bAl, "k67", "v64", "a65", ⟨?_, ?_, ?_⟩, ?_⟩
    · intro b h0 k L h1 h3 m f regs w h4 op h5 h6 h7 h8
      exact (NA.loop_run (H := NA.bAl) (B := NA.bAlb) rfl rfl NA.bk_al NA.bk_alb (by decide) (by decide) hTp h0 h1
        h3 h4 h6 h7 h8 f).1 op h5
    · intro b h0 k L h1 h3 m m' f regs w h4 r h5 h6 h7 h8
      obtain ⟨r', e1, e2, e3⟩ := (NA.loop_run (H := NA.bAl) (B := NA.bAlb) rfl rfl NA.bk_al NA.bk_alb (by decide)
        (by decide) hTp h0 h1 h3 h4 h6 h7 h8 f).2 m' r h5
      refine ⟨r', fun s hs => e1 s ?_, e2, e3⟩
      revert s; decide
    · exact fun L h1 m f regs _ _ _ _ h2 h3 h4 h5 h6 => NA.decAl_exit L h1 m f regs h2 h3 h4 h5 h6
    · intro a h1 m f regs h2 h3 h4 h5 h6 n h7
      have := NA.decTop_toAl (call := call) ⟨UInt64.ofNat a⟩ m f regs h2 (by rwa [hP (by omega)])
        (by rwa [hP (by omega)]) hT8 hT hTp (by rwa [hP (by omega)]) (by rwa [hP (by omega)])
        (by rw [hP (by omega)]; exact h7)
      rwa [hP (by omega)] at this
  · intro _ a h1 m f regs h2 _ h3 h4 h5 h6 h7 mf rf h8
    exact NA.decTop_byt ⟨UInt64.ofNat a⟩ m f regs h2 (by rwa [hP (by omega)]) (by rwa [hP (by omega)]) hT8 hT
      (by rwa [hP (by omega)]) (by rwa [hP (by omega)]) h3 h8

/-- **The `pg_dec` of each mode has the steps.** -/
theorem decM_steps [NumM] {T : MTy → TypeAttr} {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (call : CallOracle) :
    ∃ kl rk rv ra, DecSteps T call kl rk rv ra := by
  cases har : NumM.arr with
  | true => exact ⟨_, _, _, _, decM_stepsA har hT8 hT hT16 hTp call⟩
  | false =>
  cases ho : NumM.old with
  | true =>
    have hd : decM = decFnLit := by simp [decM, har, ho]
    refine ⟨PureVeir.Proof.decKl, "k47", "v44", "a45", ?_⟩
    constructor <;> try simp only [dTop, dCl, hd]
    · exact PureVeir.Proof.decFnLit_entry
    · exact fun a m f regs h1 h2 _ h3 => PureVeir.Proof.decTop_box a m f regs h1 h2 h3
    · exact fun a m f regs h1 h2 h3 h4 _ h5 => PureVeir.Proof.decTop_zero hT a m f regs h1 h2 h3 h4 h5
    · exact fun a m f regs h1 h2 h3 _ h4 _ h5 => PureVeir.Proof.decTop_decr hT a m f regs h1 h2 h3 h4 h5
    · exact fun h => by rw [ho] at h; cases h
    · exact fun h => by rw [ho] at h; cases h
    · exact fun a m f regs h1 _ h2 h3 h4 h5 _ h6 h7 h8 _ _ h9 =>
        PureVeir.Proof.decTop_free0 hT8 hT a m f regs h1 h2 h3 h4 h5 h6 h7 h8 h9
    · exact fun a h1 m f regs h2 h3 h4 h5 _ h6 h7 _ h8 h9 =>
        PureVeir.Proof.decTop_toCl' hT8 hT a h1 m f regs h2 h3 h4 h5 h6 h7 h8 h9
    · exact fun a k L h1 h2 h3 m f regs _ h4 _ h5 h6 h7 h8 =>
        PureVeir.Proof.decCl_step_fail hTp a k L h1 h2 h3 m f regs h4 h5 h6 h7 h8
    · intro a k L h1 h2 h3 m m' f regs _ h4 _ h5 h6 h7 h8
      obtain ⟨r, e1, e2, e3⟩ := PureVeir.Proof.decCl_step' hTp a k L h1 h2 h3 m m' f regs h4 h5 h6 h7 h8
      refine ⟨r, fun s hs => ?_, e2, e3⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl <;> (apply e1 <;> decide)
    · exact fun a L h1 h2 m f regs _ h3 _ _ h4 h5 h6 h7 h8 =>
        PureVeir.Proof.decCl_exit' hTp a L h1 h2 m f regs h3 h4 h5 h6 h7 h8
    · exact fun a h1 m f regs h2 h3 h4 h5 h6 _ h7 =>
        PureVeir.Proof.decTop_toKl_le hT8 hT16 hT a h1 m f regs h2 h3 h4 h5 h6 h7
    · exact fun b h0 k L h1 h2 h3 m f regs _ h4 _ h5 h6 h7 h8 =>
        PureVeir.Proof.decKl_step_fail hTp b h0 k L h1 h2 h3 m f regs h4 h5 h6 h7 h8
    · intro b h0 k L h1 h2 h3 m m' f regs _ h4 _ h5 h6 h7 h8
      obtain ⟨r, e1, e2, e3⟩ := PureVeir.Proof.decKl_step_le hTp b h0 k L h1 h2 h3 m m' f regs h4 h5 h6 h7 h8
      refine ⟨r, fun s hs => ?_, e2, e3⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl <;> (apply e1 <;> decide)
    · exact fun L h1 m f regs _ _ _ _ h2 h3 h4 h5 h6 =>
        PureVeir.Proof.decKl_exit L h1 m f regs h2 h3 h4 h5 h6
    · exact fun h => by rw [har] at h; cases h
    · exact fun h => by rw [har] at h; cases h
  | false =>
    have hd : decM = decFnNLit := by simp [decM, har, ho]
    refine ⟨decKl, "k50", "v47", "a48", ?_⟩
    constructor <;> try simp only [dTop, dCl, hd]
    · exact decFnNLit_entry
    · exact fun a m f regs h1 h2 _ h3 => decTop_box a m f regs h1 h2 h3
    · exact fun a m f regs h1 h2 h3 h4 _ h5 => decTop_zero hT a m f regs h1 h2 h3 h4 h5
    · exact fun a m f regs h1 h2 h3 _ h4 _ h5 => decTop_decr hT a m f regs h1 h2 h3 h4 h5
    · exact fun _ a h1 m f regs h2 _ h3 h4 h5 h6 h7 _ _ h8 =>
        decTop_big hT8 hT a h1 m f regs h2 h3 h4 h5 h6 h7 h8
    · exact fun _ a h1 m f regs h2 _ h3 h4 h5 h6 h7 _ h8 =>
        decTop_big_fail hT8 hT a h1 m f regs h2 h3 h4 h5 h6 h7 h8
    · exact fun a m f regs h1 _ h2 h3 h4 h5 _ h6 h7 h8 _ _ h9 =>
        decTop_free0 hT8 hT a m f regs h1 h2 h3 h4 h5 h6 h7 h8 h9
    · exact fun a h1 m f regs h2 h3 h4 h5 _ h6 h7 _ h8 h9 =>
        decTop_toCl' hT8 hT a h1 m f regs h2 h3 h4 h5 h6 h7 h8 h9
    · exact fun a k L h1 h2 h3 m f regs _ h4 _ h5 h6 h7 h8 =>
        decCl_step_fail hTp a k L h1 h2 h3 m f regs h4 h5 h6 h7 h8
    · intro a k L h1 h2 h3 m m' f regs _ h4 _ h5 h6 h7 h8
      obtain ⟨r, e1, e2, e3⟩ := decCl_step' hTp a k L h1 h2 h3 m m' f regs h4 h5 h6 h7 h8
      refine ⟨r, fun s hs => ?_, e2, e3⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl <;> (apply e1 <;> decide)
    · exact fun a L h1 h2 m f regs _ h3 _ _ h4 h5 h6 h7 h8 =>
        decCl_exit' hTp a L h1 h2 m f regs h3 h4 h5 h6 h7 h8
    · exact fun a h1 m f regs h2 h3 h4 h5 h6 _ h7 =>
        decTop_toKl_le hT8 hT16 hT a h1 m f regs h2 h3 h4 h5 h6 h7
    · exact fun b h0 k L h1 h2 h3 m f regs _ h4 _ h5 h6 h7 h8 =>
        decKl_step_fail hTp b h0 k L h1 h2 h3 m f regs h4 h5 h6 h7 h8
    · intro b h0 k L h1 h2 h3 m m' f regs _ h4 _ h5 h6 h7 h8
      obtain ⟨r, e1, e2, e3⟩ := decKl_step_le hTp b h0 k L h1 h2 h3 m m' f regs h4 h5 h6 h7 h8
      refine ⟨r, fun s hs => ?_, e2, e3⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl <;> (apply e1 <;> decide)
    · exact fun L h1 m f regs _ _ _ _ h2 h3 h4 h5 h6 => decKl_exit L h1 m f regs h2 h3 h4 h5 h6
    · exact fun h => by rw [har] at h; cases h
    · exact fun h => by rw [har] at h; cases h

end PureVeir.Proof.RcMain.Free
