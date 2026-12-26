module

public import PureVeir.Proof.RCView
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory
import all Veir.Data.LLVM.Int.Basic
import all Lean.Compiler.LCNF.Basic

/-!
# The counted heap and the emitted `pg_dec`

The invariant of a heap with reference counts, at the level of the memory, and the
specification of the emitted `pg_dec` (`decFnLit`, VeIR's semantics) against it.

* A counted object is an entry `e : CEnt` (address `e.a`, object fields `e.ws`, index `e.i` of its
  heap object and its size `e.s`). `CObj m e n`: in `m` the heap object `e.i` is live with base
  `e.a` (the only live heap object of positive size there), its count word holds `n`, its tag is
  below 245 (a constructor), `m_other` is the number of object fields and the fields hold `e.ws`.
  `CClo m e n`: the same for a closure (tag `245`, the number of captured arguments `e.ws` in
  `m_num_fixed`, the captured arguments from `cloObjOff 0`); `CAny m e n` is `CObj m e n ∨ CClo m e n`.
* `CHeap U m G T`: `G` are the live counted objects of `m` (a sub-list of the universe `U` of
  counted objects, which are pairwise disjoint), `T` is the multiset of references held outside
  the heap (by variables, by callers, or pending in a running `pg_dec`), and the count of every
  object of `G` is the number of its references, `refs G T c = T.count c + Σ_{e ∈ G} e.ws.count c`.
  The objects of `G` are constructor objects or closures (`CAny`). Every reference is a box, an
  object of `G`, or a persistent object (count `0`, not counted, disjoint from the counted
  objects: `PersOut`).
* `decCall_spec`: `pg_dec` on a reference `a` of `T` returns `a`; afterwards `CHeap U m' G' T`
  with `G'` a sub-list of `G` (the objects whose count reached `0` were freed by `pg_free`), and
  `m'` differs from `m` only in the count words of `G` and the liveness of objects of `G`
  (`DFrame`). This is the statement "`dec` frees at zero": exactly the objects whose count drops to
  zero are freed, recursively over their fields (for a closure, over its captured arguments:
  the loop `kl` of `pg_dec`, `decKlLoop`), and the counting invariant is kept.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {T : MTy → TypeAttr} {call : CallOracle}

/-! ## Fuel -/

/-- A run of `runFrom` either runs out of fuel or gives the result of a run with more fuel. -/
theorem runFrom_fuel (T : MTy → TypeAttr) (call : CallOracle) (bs : List MBlock) :
    ∀ (fuel k : Nat) (ops : List MOp) (term : MTerm) (regs : Regs) (m : MemoryState),
      runFrom T call bs fuel ops term regs m = .fail none ∨
        runFrom T call bs fuel ops term regs m = runFrom T call bs (fuel + k) ops term regs m
  | 0, k, ops, term, regs, m => .inl (by simp [runFrom])
  | fuel + 1, k, ops, term, regs, m => by
    rw [show fuel + 1 + k = (fuel + k) + 1 by omega]
    simp only [runFrom]
    cases hex : execOps T call ops (regs, m) with
    | ok s =>
      obtain ⟨regs', m'⟩ := s
      simp only [Interp.bind_ok]
      have hj : ∀ (l : String) (args : List MArg),
          (match blockOf bs l, args.mapM (fun a => regs' a.1) with
            | some b, some vs =>
              match bindInto regs' b.args vs with
              | some regs'' => runFrom T call bs fuel b.ops.toList b.term regs'' m'
              | none => .fail none
            | _, _ => .fail none) = .fail none ∨
          (match blockOf bs l, args.mapM (fun a => regs' a.1) with
            | some b, some vs =>
              match bindInto regs' b.args vs with
              | some regs'' => runFrom T call bs fuel b.ops.toList b.term regs'' m'
              | none => .fail none
            | _, _ => .fail none) =
          (match blockOf bs l, args.mapM (fun a => regs' a.1) with
            | some b, some vs =>
              match bindInto regs' b.args vs with
              | some regs'' => runFrom T call bs (fuel + k) b.ops.toList b.term regs'' m'
              | none => .fail none
            | _, _ => .fail none) := by
        intro l args
        split
        · rename_i b vs _ _
          split
          · exact runFrom_fuel T call bs fuel k _ _ _ _
          · exact .inl rfl
        · exact .inl rfl
      cases term with
      | ret v => exact .inr rfl
      | br l args => exact hj l args
      | condBr c t ta e ea =>
        dsimp only
        split
        · rename_i b _
          split
          · exact hj t ta
          · exact hj e ea
        · exact .inr rfl
        · exact .inr rfl
      | switch v ty d cases =>
        cases ty with
        | i w =>
          dsimp only
          split
          · exact hj _ _
          · exact .inr rfl
          · exact .inr rfl
        | ptr => exact .inr rfl
      | unreachable => exact .inr rfl
    | fail op => exact .inr rfl
    | ub op => exact .inr rfl

/-- `OkOrFail` of a run at every fuel from `OkOrFail` at every fuel of at least `K`. -/
theorem okOrFail_runFrom {bs : List MBlock} {ops : List MOp} {term : MTerm} {regs : Regs}
    {m : MemoryState} {Q : RuntimeValue × MemoryState → Prop} (K : Nat)
    (h : ∀ f, OkOrFail (runFrom T call bs (f + K) ops term regs m) Q) (F : Nat) :
    OkOrFail (runFrom T call bs F ops term regs m) Q := by
  rcases runFrom_fuel T call bs F K ops term regs m with h1 | h1
  · rw [h1]; exact .inl ⟨none, rfl⟩
  · rw [h1]; exact h F

/-! ## Two further paths of `pg_dec` -/

set_option maxHeartbeats 4000000 in
/-- The decrement path of `pg_dec` from the loop head: on an object `a` with count `k + 2`, the
    count becomes `k + 1` and `x0` is returned; nothing else changes. -/
theorem decTop_decr {sg : IntegerType.Signedness} (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    (a : Pointer) (m : MemoryState) (f : Nat) (regs : Regs)
    (hr : regs "o1" = some (.addr (.val a))) (h : a.address.toNat % 2 = 0)
    (h0 : a.address.toNat ≠ 0) {k : Nat} (hs : ScalarAt m a.address.toNat 4 (k + 2))
    {x0v : RuntimeValue} (hx : regs "x0" = some x0v) :
    ∃ m', runFrom T call decFnLit.blocks (f + 5) decTop.ops.toList decTop.term regs m = .ok (x0v, m') ∧
      ScalarAt m' a.address.toNat 4 (k + 1) ∧ SameOutside m m' a.address.toNat 4 := by
  have hk : k + 2 < 2 ^ 32 := by have := hs.1; simpa using this
  obtain ⟨m', hst, hsc, hso⟩ := store_count (m := m) hs h0 (c := k + 1) (by omega)
  rw [ptrAt_toNat] at hst
  refine ⟨m', ?_, hsc, hso⟩
  have h' : a.address.toBitVec.toNat % 2 = 0 := by simpa using h
  have l32 := llvmLoad_i32_of_scalarAt hs h0 hT
  rw [ptrAt_toNat] at l32
  simp (maxSteps := 2000000) [decTop, decFnLit, runFrom, execOps, execOp, regs_set_apply, castSem,
    binopSem, Regs.int, LLVM.IntPred.fromNat, blockOf, bindInto, LLVM.Int.and, LLVM.Int.icmp,
    LLVM.IntPred.eval, lowbit_and, h, Id.run, l32, ofNat32_succ_ne_zero (k := k + 1) (by omega),
    ofNat32_succ_succ_ne_one hk, LLVM.Int.sub, ofNat32_sub_one, hst, hr, hx]

set_option maxHeartbeats 4000000 in
/-- An iteration of the loop `cl` whose call of `pg_dec` fails: the run fails. -/
theorem decCl_step_fail {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa)
    (a : Nat) (k L : Nat) (ha : a + 8 + 8 * (L + 1) < 2 ^ 64) (hkL : k < L) (hL : L < 256)
    (m : MemoryState) (f : Nat) (regs : Regs) {w : Nat} (hw : PtrAt m (a + 8 + 8 * k) w)
    {op : Option OperationPtr}
    (hcall : call (sym "pg_dec") #[.addr (.val ⟨UInt64.ofNat w⟩)] m = .fail op)
    (hk : regs "k27" = some (.int 64 (.val (BitVec.ofNat 64 k))))
    (hv24 : regs "v24" = some (.int 64 (.val (BitVec.ofNat 64 L))))
    (ha25 : regs "a25" = some (.addr (.val (ptrAt (a + 8))))) :
    runFrom T call decFnLit.blocks (f + 2) decCl.ops.toList decCl.term regs m = .fail op := by
  have hp8 : (ptrAt (a + 8)).address.toNat = a + 8 := ptrAt_address (by omega)
  have l8 := llvmLoad_ptr_of_wordAt hw (by omega) hTp
  have hg : ({ address := UInt64.ofInt ((ptrAt (a + 8)).address.toNat : Int) + UInt64.ofInt 8 *
      UInt64.ofInt (k : Int) } : Pointer) = ptrAt (a + 8 + 8 * k) := by
    rw [hp8, show (8:Int) = ((8:Nat):Int) from rfl, uint64_ofInt_nat, uint64_ofInt_nat, uint64_ofInt_nat]
    simp only [ptrAt]
    congr 1
    apply UInt64.toNat_inj.mp
    simp [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat] <;> omega
  simp (maxSteps := 2000000) [decCl, decFnLit, runFrom, execOps, execOp, regs_set_apply,
    binopSem, Regs.int, LLVM.IntPred.fromNat, blockOf, bindInto, LLVM.Int.icmp,
    LLVM.IntPred.eval, Id.run, hk, hv24, ha25, ofNat64_ult (by omega : k < 256) hL, hkL,
    LLVM.Int.mul, LLVM.Int.add, ofNat64_mul8 (by omega : k < 256), ofNat64_toInt (by omega : 8 * k < 2 ^ 63),
    hg, l8, hcall]

/-! ## The free path with the bound of the object's fields -/

set_option maxHeartbeats 4000000 in
/-- `decCl_step` with the bound of the object's fields. One iteration of the loop `cl`: `pg_dec` on field `k` through the oracle, then the loop on
    `k + 1`. -/
theorem decCl_step' {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa)
    (a : Nat) (k L : Nat) (ha : a + 8 + 8 * (L + 1) < 2 ^ 64) (hkL : k < L) (hL : L < 256)
    (m m' : MemoryState) (f : Nat) (regs : Regs) {w : Nat} (hw : PtrAt m (a + 8 + 8 * k) w)
    {r : RuntimeValue}
    (hcall : call (sym "pg_dec") #[.addr (.val ⟨UInt64.ofNat w⟩)] m = .ok (m', #[r]))
    (hk : regs "k27" = some (.int 64 (.val (BitVec.ofNat 64 k))))
    (hv24 : regs "v24" = some (.int 64 (.val (BitVec.ofNat 64 L))))
    (ha25 : regs "a25" = some (.addr (.val (ptrAt (a + 8))))) :
    ∃ regs', (∀ s, s ≠ "k27" → s ≠ "v28" → s ≠ "c29" → s ≠ "v30" → s ≠ "a31" → s ≠ "v32" →
        s ≠ "v33" → s ≠ "c34" → s ≠ "v35" → regs' s = regs s) ∧
      regs' "k27" = some (.int 64 (.val (BitVec.ofNat 64 (k + 1)))) ∧
      runFrom T call decFnLit.blocks (f + 2) decCl.ops.toList decCl.term regs m =
        runFrom T call decFnLit.blocks f decCl.ops.toList decCl.term regs' m' := by
  have hp8 : (ptrAt (a + 8)).address.toNat = a + 8 := ptrAt_address (by omega)
  have l8 := llvmLoad_ptr_of_wordAt hw (by omega) hTp
  have hg : ({ address := UInt64.ofInt ((ptrAt (a + 8)).address.toNat : Int) + UInt64.ofInt 8 *
      UInt64.ofInt (k : Int) } : Pointer) = ptrAt (a + 8 + 8 * k) := by
    rw [hp8, show (8:Int) = ((8:Nat):Int) from rfl, uint64_ofInt_nat, uint64_ofInt_nat, uint64_ofInt_nat]
    simp only [ptrAt]
    congr 1
    apply UInt64.toNat_inj.mp
    simp [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat] <;> omega
  refine ⟨?_, ?_, ?_, ?_⟩
  rotate_left 3
  · simp (maxSteps := 2000000) [decCl, decFnLit, runFrom, execOps, execOp, regs_set_apply,
      binopSem, Regs.int, LLVM.IntPred.fromNat, blockOf, bindInto, LLVM.Int.icmp,
      LLVM.IntPred.eval, Id.run, hk, hv24, ha25, ofNat64_ult (by omega : k < 256) hL, hkL,
      LLVM.Int.mul, LLVM.Int.add, ofNat64_mul8 (by omega : k < 256), ofNat64_toInt (by omega : 8 * k < 2 ^ 63),
      ofNat64_add1 (by omega : k < 256), hg, l8, hcall]
    rfl
  · intro s h1 h2 h3 h4 h5 h6 h7 h8 h9
    simp [regs_set_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9]
  · simp [regs_set_apply, ofNat64_add1 (by omega : k < 256)]

set_option maxHeartbeats 4000000 in
/-- `decCl_exit` with the bound of the object's fields. The exit of the loop `cl` (`k = L`): the last field `w` is read, `pg_free(a)`, then the loop
    head on `w`. -/
theorem decCl_exit' {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa)
    (a : Nat) (L : Nat) (ha : a + 8 + 8 * (L + 1) < 2 ^ 64) (hL : L < 256)
    (m : MemoryState) (f : Nat) (regs : Regs) {w : Nat} (hw : PtrAt m (a + 8 + 8 * L) w)
    {mf : MemoryState} {rf : RuntimeValue}
    (hfree : call (sym "pg_free") #[.addr (.val ⟨UInt64.ofNat a⟩)] m = .ok (mf, #[rf]))
    (hk : regs "k27" = some (.int 64 (.val (BitVec.ofNat 64 L))))
    (hv24 : regs "v24" = some (.int 64 (.val (BitVec.ofNat 64 L))))
    (ha25 : regs "a25" = some (.addr (.val (ptrAt (a + 8)))))
    (ho1 : regs "o1" = some (.addr (.val ⟨UInt64.ofNat a⟩))) :
    ∃ regs', regs' "x0" = regs "x0" ∧ regs' "o1" = some (.addr (.val ⟨UInt64.ofNat w⟩)) ∧
      runFrom T call decFnLit.blocks (f + 2) decCl.ops.toList decCl.term regs m =
        runFrom T call decFnLit.blocks f decTop.ops.toList decTop.term regs' mf := by
  have hp8 : (ptrAt (a + 8)).address.toNat = a + 8 := ptrAt_address (by omega)
  have l8 := llvmLoad_ptr_of_wordAt hw (by omega) hTp
  have hg : ({ address := UInt64.ofInt ((ptrAt (a + 8)).address.toNat : Int) + UInt64.ofInt 8 *
      UInt64.ofInt (L : Int) } : Pointer) = ptrAt (a + 8 + 8 * L) := by
    rw [hp8, show (8:Int) = ((8:Nat):Int) from rfl, uint64_ofInt_nat, uint64_ofInt_nat, uint64_ofInt_nat]
    simp only [ptrAt]
    congr 1
    apply UInt64.toNat_inj.mp
    simp [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat] <;> omega
  refine ⟨?_, ?_, ?_, ?_⟩
  rotate_left 3
  · simp (maxSteps := 2000000) [decCl, decTop, decFnLit, runFrom, execOps, execOp, regs_set_apply,
      binopSem, Regs.int, LLVM.IntPred.fromNat, blockOf, bindInto, LLVM.Int.icmp,
      LLVM.IntPred.eval, Id.run, hk, hv24, ha25, ho1, ofNat64_ult hL hL,
      LLVM.Int.mul, ofNat64_mul8 hL, ofNat64_toInt (by omega : 8 * L < 2 ^ 63), hg, l8, hfree]
    rfl
  · simp [regs_set_apply]
  · simp [regs_set_apply]

set_option maxHeartbeats 4000000 in
/-- `decTop_toCl` with a bound on the first field. From the loop head on a unique constructor object `a` (count 1, tag below 245, `n ≥ 1` object
    fields) to the loop `cl` at `k = 0`. -/
theorem decTop_toCl' {sg8 sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
    (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    (a : Nat) (ha : a + 16 < 2 ^ 64) (m : MemoryState) (f : Nat) (regs : Regs)
    (hr : regs "o1" = some (.addr (.val ⟨UInt64.ofNat a⟩)))
    (h : a % 2 = 0) (h0 : a ≠ 0) (hs : ScalarAt m a 4 1)
    {t : Nat} (ht : ScalarAt m (a + 7) 1 t) (htl : t < 245)
    {n : Nat} (hn : ScalarAt m (a + 6) 1 n) (hn1 : 1 ≤ n) :
    ∃ regs', regs' "x0" = regs "x0" ∧ regs' "o1" = regs "o1" ∧
      regs' "k27" = some (.int 64 (.val (BitVec.ofNat 64 0))) ∧
      regs' "v24" = some (.int 64 (.val (BitVec.ofNat 64 (n - 1)))) ∧
      regs' "a25" = some (.addr (.val (ptrAt (a + 8)))) ∧
      runFrom T call decFnLit.blocks (f + 6) decTop.ops.toList decTop.term regs m =
        runFrom T call decFnLit.blocks f decCl.ops.toList decCl.term regs' m := by
  have hP : (⟨UInt64.ofNat a⟩ : Pointer).address.toNat = a :=
    UInt64.toNat_ofNat_of_lt (show a < 2 ^ 64 by omega)
  have h' : (UInt64.ofNat a).toBitVec.toNat % 2 = 0 := by
    have : (UInt64.ofNat a).toBitVec.toNat = a := by simpa using hP
    rw [this]; exact h
  have hn256 : n < 256 := by have := hn.1; simpa using this
  have l32 := llvmLoad_i32_of_scalarAt hs h0 hT
  rw [← hP, ptrAt_toNat] at l32
  have l7 := llvmLoad_i8_of_scalarAt ht (by omega) hT8
  have l6 := llvmLoad_i8_of_scalarAt hn (by omega) hT8
  have hn0 : (BitVec.ofNat 64 n == 0#64) = false := by
    rw [beq_eq_false_iff_ne]; intro he
    have := congrArg BitVec.toNat he; simp at this; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  rotate_left 6
  · simp (maxSteps := 2000000) [decTop, decCl, decFnLit, runFrom, execOps, execOp, regs_set_apply,
      castSem, binopSem, Regs.int, LLVM.IntPred.fromNat, blockOf, bindInto, LLVM.Int.and,
      LLVM.Int.icmp, LLVM.IntPred.eval, lowbit_and, h', Id.run, l32, gepSem_lit, l7, l6,
      LLVM.Int.zext, tag_ult htl, hr, hP, ofNat8_zext hn256, hn0, LLVM.Int.sub, ofNat64_sub1 hn1 hn256, h]
    rfl
  all_goals simp [regs_set_apply]


/-! ## Counted objects and the counted heap -/

/-- The `k` bytes from `b` hold `v` (little-endian, without poison), whichever object holds them. -/
def BytesVal (m : MemoryState) (b k v : Nat) : Prop :=
  v < 2 ^ (8 * k) ∧ ∀ j (h : j < (leBytes k v).length),
    m.byte (UInt64.ofNat (b + j)) = ⟨(leBytes k v)[j], 0⟩

/-- The object `i` of `m` is a live heap object with base `a` and size `s`. -/
def ObjAt (m : MemoryState) (i a s : Nat) : Prop :=
  ∃ o, m.objects[i]? = some o ∧ o.live = true ∧ o.frame = none ∧ o.base.toNat = a ∧ o.size = s ∧
    a + s < 2 ^ 64

/-- The object `i` is the only live heap object of positive size with base `a`. -/
def ObjUniq (m : MemoryState) (i a : Nat) : Prop :=
  ∀ (j : Nat) (o : MemoryObject), m.objects[j]? = some o → o.base.toNat = a → o.frame = none →
    o.live = true → 0 < o.size → j = i

theorem ObjAt.scalarAt {m : MemoryState} {i a s b k v : Nat} (ho : ObjAt m i a s) (h1 : a ≤ b)
    (h2 : b + k ≤ a + s) (hb : BytesVal m b k v) : ScalarAt m b k v := by
  obtain ⟨o, hoi, hl, hf, hb', hs, hlt⟩ := ho
  exact ⟨hb.1, ⟨o, Array.mem_of_getElem? hoi, hl, hf, by omega, by simp; omega, by omega⟩, hb.2⟩

theorem BytesVal.of_scalarAt {m : MemoryState} {b k v : Nat} (h : ScalarAt m b k v) :
    BytesVal m b k v := ⟨h.1, h.2.2⟩

/-- A counted object: address `a`, object fields `ws`, index `i` and size `s` of its heap object. -/
structure CEnt where
  a : Nat
  ws : List Nat
  i : Nat
  s : Nat
  deriving DecidableEq

/-- The facts of the counted constructor object `e` with count `n` in `m`. -/
structure CObj (m : MemoryState) (e : CEnt) (n : Nat) : Prop where
  even : e.a % 2 = 0
  ne0 : e.a ≠ 0
  lt : e.a + 8 + 8 * e.ws.length < 2 ^ 64
  len : e.ws.length < 256
  size : 8 + 8 * e.ws.length ≤ e.s
  obj : ObjAt m e.i e.a e.s
  uniq : ObjUniq m e.i e.a
  count : BytesVal m e.a 4 n
  tag : ∃ t, t < 245 ∧ BytesVal m (e.a + 7) 1 t
  other : BytesVal m (e.a + 6) 1 e.ws.length
  fields : ∀ k (h : k < e.ws.length), BytesVal m (e.a + 8 + 8 * k) 8 e.ws[k]
  /-- No other object of the memory (live or freed) of positive size overlaps the object: the
      allocator places every object past all objects (`MemoryState.nextBase`). -/
  excl : ∀ (j : Nat) (o : MemoryObject), m.objects[j]? = some o → j ≠ e.i → 0 < o.size →
    o.base.toNat + o.size ≤ e.a ∨ e.a + e.s ≤ o.base.toNat

/-- The facts of the counted closure object `e` with count `n` in `m` (captured arguments `e.ws`). -/
structure CClo (m : MemoryState) (e : CEnt) (n : Nat) : Prop where
  even : e.a % 2 = 0
  ne0 : e.a ≠ 0
  lt : e.a + 24 + 8 * e.ws.length < 2 ^ 64
  len : e.ws.length < 65536
  size : 24 + 8 * e.ws.length ≤ e.s
  obj : ObjAt m e.i e.a e.s
  uniq : ObjUniq m e.i e.a
  count : BytesVal m e.a 4 n
  tag : BytesVal m (e.a + 7) 1 245
  nfix : BytesVal m (e.a + cloNumFixedOff) 2 e.ws.length
  fields : ∀ k (h : k < e.ws.length), BytesVal m (e.a + cloObjOff k) 8 e.ws[k]
  excl : ∀ (j : Nat) (o : MemoryObject), m.objects[j]? = some o → j ≠ e.i → 0 < o.size →
    o.base.toNat + o.size ≤ e.a ∨ e.a + e.s ≤ o.base.toNat


/-- A counted object of either kind: a constructor object (`CObj`) or a closure (`CClo`). -/
def CAny (m : MemoryState) (e : CEnt) (n : Nat) : Prop := CObj m e n ∨ CClo m e n

theorem CAny.even {m : MemoryState} {e : CEnt} {n : Nat} (h : CAny m e n) : e.a % 2 = 0 := by
  rcases h with c | c <;> exact c.even

theorem CAny.ne0 {m : MemoryState} {e : CEnt} {n : Nat} (h : CAny m e n) : e.a ≠ 0 := by
  rcases h with c | c <;> exact c.ne0

theorem CAny.obj {m : MemoryState} {e : CEnt} {n : Nat} (h : CAny m e n) : ObjAt m e.i e.a e.s := by
  rcases h with c | c <;> exact c.obj

theorem CAny.uniq {m : MemoryState} {e : CEnt} {n : Nat} (h : CAny m e n) : ObjUniq m e.i e.a := by
  rcases h with c | c <;> exact c.uniq

theorem CAny.count {m : MemoryState} {e : CEnt} {n : Nat} (h : CAny m e n) : BytesVal m e.a 4 n := by
  rcases h with c | c <;> exact c.count

/-- A counted object of either kind has at least the eight bytes of its header. -/
theorem CAny.size {m : MemoryState} {e : CEnt} {n : Nat} (h : CAny m e n) : 8 ≤ e.s := by
  rcases h with c | c
  · have := c.size; omega
  · have := c.size; omega

theorem CAny.lt {m : MemoryState} {e : CEnt} {n : Nat} (h : CAny m e n) : e.a + e.s < 2 ^ 64 := by
  obtain ⟨o, -, -, -, hb, hs, hlt⟩ := h.obj
  omega

theorem CAny.excl {m : MemoryState} {e : CEnt} {n : Nat} (h : CAny m e n) :
    ∀ (j : Nat) (o : MemoryObject), m.objects[j]? = some o → j ≠ e.i → 0 < o.size →
      o.base.toNat + o.size ≤ e.a ∨ e.a + e.s ≤ o.base.toNat := by
  rcases h with c | c <;> exact c.excl

/-- A persistent object at `p` (count `0`) outside the counted objects `U`. -/
def PersOut (U : List CEnt) (m : MemoryState) (p : Nat) : Prop :=
  p % 2 = 0 ∧ p ≠ 0 ∧ BytesVal m p 4 0 ∧ ∃ j b s, ObjAt m j b s ∧ b ≤ p ∧ p + 4 ≤ b + s ∧
    ∀ e ∈ U, j ≠ e.i ∧ (p + 4 ≤ e.a ∨ e.a + e.s ≤ p)

/-- The number of references to `c`: those held outside the heap (`T`) and the object fields of
    the live counted objects `G`. -/
def refs (G : List CEnt) (T : List Nat) (c : Nat) : Nat :=
  T.count c + (G.map fun e => e.ws.count c).sum

/-- A valid reference: a box, a live counted object, or a persistent object. -/
def URef (U G : List CEnt) (m : MemoryState) (p : Nat) : Prop :=
  p % 2 = 1 ∨ p ∈ G.map CEnt.a ∨ PersOut U m p

/-- The universe of counted objects: distinct addresses, disjoint heap objects. -/
structure UDisj (U : List CEnt) : Prop where
  nodup : (U.map CEnt.a).Nodup
  size : ∀ e ∈ U, 8 ≤ e.s
  disj : ∀ e ∈ U, ∀ e' ∈ U, e.a ≠ e'.a → e.i ≠ e'.i ∧ (e.a + e.s ≤ e'.a ∨ e'.a + e'.s ≤ e.a)

/-- **The counted heap**: the live counted objects `G` of `m` (in the universe `U`; constructor
    objects or closures) and the references `T` held outside the heap; the count of each object
    of `G` is its number of references, and every reference is valid. -/
structure CHeap (U : List CEnt) (m : MemoryState) (G : List CEnt) (T : List Nat) : Prop where
  udisj : UDisj U
  sub : ∀ e ∈ G, e ∈ U
  nodup : (G.map CEnt.a).Nodup
  obj : ∀ e ∈ G, CAny m e (refs G T e.a)
  valid : ∀ p ∈ T ++ G.flatMap CEnt.ws, URef U G m p
  /-- Every counted object, live or freed, is the object `e.i` of the memory with its base and
      size (a new allocation is disjoint from all of them). -/
  uobj : ∀ e ∈ U, ∃ o : MemoryObject, m.objects[e.i]? = some o ∧ o.base.toNat = e.a ∧ o.size = e.s

/-- `m'` differs from `m` only in the count words of the objects `G` and in liveness (objects are
    only killed; those of `G` and those with a frame). -/
structure DFrame (G : List CEnt) (m m' : MemoryState) : Prop where
  size : m'.objects.size = m.objects.size
  objs : ∀ (j : Nat) (o : MemoryObject), m.objects[j]? = some o → o.frame = none → (∀ e ∈ G, j ≠ e.i) → m'.objects[j]? = some o
  kill : ∀ (j : Nat) (o : MemoryObject), m.objects[j]? = some o → ∃ o' : MemoryObject, m'.objects[j]? = some o' ∧ o'.base = o.base ∧
    o'.size = o.size ∧ o'.frame = o.frame ∧ (o'.live = true → o.live = true)
  bytes : ∀ b, b < 2 ^ 64 → (∀ e ∈ G, b < e.a ∨ e.a + 4 ≤ b) →
    m'.byte (UInt64.ofNat b) = m.byte (UInt64.ofNat b)
  globals : m'.globals = m.globals

theorem DFrame.refl (G : List CEnt) (m : MemoryState) : DFrame G m m :=
  ⟨rfl, fun _ _ h _ _ => h, fun _ o h => ⟨o, h, rfl, rfl, rfl, id⟩, fun _ _ _ => rfl, rfl⟩

theorem DFrame.trans {G₁ G₂ : List CEnt} {m m₁ m₂ : MemoryState} (h₁ : DFrame G₁ m m₁)
    (h₂ : DFrame G₂ m₁ m₂) (hs : ∀ e ∈ G₂, e ∈ G₁) : DFrame G₁ m m₂ := by
  refine ⟨h₂.size.trans h₁.size, fun j o hj hf hG => ?_, fun j o hj => ?_, fun b hb hG => ?_,
    h₂.globals.trans h₁.globals⟩
  · exact h₂.objs j o (h₁.objs j o hj hf hG) hf fun e he => hG e (hs e he)
  · obtain ⟨o₁, h1, b1, s1, f1, l1⟩ := h₁.kill j o hj
    obtain ⟨o₂, h2, b2, s2, f2, l2⟩ := h₂.kill j o₁ h1
    exact ⟨o₂, h2, b2.trans b1, s2.trans s1, f2.trans f1, fun h => l1 (l2 h)⟩
  · rw [h₂.bytes b hb (fun e he => hG e (hs e he)), h₁.bytes b hb hG]

theorem DFrame.mono {G G' : List CEnt} {m m' : MemoryState} (h : DFrame G m m')
    (hs : ∀ e ∈ G, e ∈ G') : DFrame G' m m' :=
  (DFrame.refl G' m).trans h hs

/-- The frame of a change of depth. -/
theorem DFrame.depth (G : List CEnt) (m : MemoryState) (d : Nat) :
    DFrame G m ({ m with depth := d } : MemoryState) :=
  ⟨rfl, fun _ _ h _ _ => h, fun _ o h => ⟨o, h, rfl, rfl, rfl, id⟩, fun _ _ _ => rfl, rfl⟩

/-- `popFrame` kills only objects with a frame. -/
theorem DFrame.popFrame (G : List CEnt) (m : MemoryState) (d : Nat) : DFrame G m (m.popFrame d) := by
  refine ⟨by simp [MemoryState.popFrame], fun j o hj hf _ => ?_, fun j o hj => ?_, fun _ _ _ => rfl,
    rfl⟩
  · exact MemoryState.popFrame_getElem?_of_ne hj (by simp [hf])
  · have hlt : j < m.objects.size := (Array.getElem?_eq_some_iff.mp hj).1
    have hoj : m.objects[j] = o := (Array.getElem?_eq_some_iff.mp hj).2
    refine ⟨if o.frame = some (d + 1) then { o with live := false } else o, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [MemoryState.popFrame, Array.getElem?_map, hj, Option.map_some]
    all_goals by_cases h : o.frame = some (d + 1) <;> simp [h]

theorem DFrame.byteVal {G : List CEnt} {m m' : MemoryState} (h : DFrame G m m') {b k v : Nat}
    (hb : BytesVal m b k v) (hlt : b + k ≤ 2 ^ 64) (hG : ∀ e ∈ G, b + k ≤ e.a ∨ e.a + 4 ≤ b) :
    BytesVal m' b k v := by
  refine ⟨hb.1, fun j hj => ?_⟩
  simp only [leBytes_length] at hj
  rw [h.bytes (b + j) (by omega) (fun e he => by have := hG e he; omega)]
  exact hb.2 j (by simpa using hj)

theorem DFrame.objAt {G : List CEnt} {m m' : MemoryState} (h : DFrame G m m') {i a s : Nat}
    (ho : ObjAt m i a s) (hG : ∀ e ∈ G, i ≠ e.i) : ObjAt m' i a s := by
  obtain ⟨o, hoi, hl, hf, hb, hs, hlt⟩ := ho
  exact ⟨o, h.objs i o hoi hf hG, hl, hf, hb, hs, hlt⟩

theorem DFrame.objUniq {G : List CEnt} {m m' : MemoryState} (h : DFrame G m m') {i a : Nat}
    (hu : ObjUniq m i a) : ObjUniq m' i a := by
  intro j o' hj hb hf hl hs
  have hlt : j < m.objects.size := by
    rw [← h.size]; exact (Array.getElem?_eq_some_iff.mp hj).1
  obtain ⟨o'', h1, b1, s1, f1, l1⟩ := h.kill j m.objects[j] (Array.getElem?_eq_getElem hlt)
  rw [hj] at h1; cases h1
  exact hu j m.objects[j] (Array.getElem?_eq_getElem hlt) (by rw [← b1]; exact hb)
    (by rw [← f1]; exact hf) (l1 hl) (by rw [← s1]; exact hs)

/-- Every object of `m'` is an object of `m` with the same base and size. -/
theorem DFrame.back {G : List CEnt} {m m' : MemoryState} (h : DFrame G m m') {j : Nat}
    {o' : MemoryObject} (hj : m'.objects[j]? = some o') :
    ∃ o : MemoryObject, m.objects[j]? = some o ∧ o.base = o'.base ∧ o.size = o'.size := by
  have hlt : j < m.objects.size := by rw [← h.size]; exact (Array.getElem?_eq_some_iff.mp hj).1
  obtain ⟨o'', h1, b1, s1, -, -⟩ := h.kill j m.objects[j] (Array.getElem?_eq_getElem hlt)
  rw [hj] at h1; cases h1
  exact ⟨m.objects[j], Array.getElem?_eq_getElem hlt, b1.symm, s1.symm⟩

theorem DFrame.excl {G : List CEnt} {m m' : MemoryState} (h : DFrame G m m') {i a s : Nat}
    (hx : ∀ (j : Nat) (o : MemoryObject), m.objects[j]? = some o → j ≠ i → 0 < o.size →
      o.base.toNat + o.size ≤ a ∨ a + s ≤ o.base.toNat) :
    ∀ (j : Nat) (o : MemoryObject), m'.objects[j]? = some o → j ≠ i → 0 < o.size →
      o.base.toNat + o.size ≤ a ∨ a + s ≤ o.base.toNat := by
  intro j o' hj hji hs
  obtain ⟨o, ho, hb, hs'⟩ := h.back hj
  rw [← hb, ← hs']
  exact hx j o ho hji (by rw [hs']; exact hs)

/-- The facts of a counted object outside the changes of a frame. -/
theorem DFrame.cObj {G : List CEnt} {m m' : MemoryState} (h : DFrame G m m') {e : CEnt} {n : Nat}
    (hc : CObj m e n) (hG : ∀ e' ∈ G, e.i ≠ e'.i ∧ (e.a + e.s ≤ e'.a ∨ e'.a + e'.s ≤ e.a))
    (hG8 : ∀ e' ∈ G, 4 ≤ e'.s) : CObj m' e n := by
  have hs := hc.size
  have hlt := hc.lt
  have hlen := hc.len
  have hd : ∀ b k, e.a ≤ b → b + k ≤ e.a + e.s → ∀ e' ∈ G, b + k ≤ e'.a ∨ e'.a + 4 ≤ b := by
    intro b k h1 h2 e' he'
    have := (hG e' he').2; have := hG8 e' he'; omega
  have hes : e.a + e.s < 2 ^ 64 := by obtain ⟨o, -, -, -, -, -, h⟩ := hc.obj; exact h
  obtain ⟨t, ht, htv⟩ := hc.tag
  refine ⟨hc.even, hc.ne0, hc.lt, hc.len, hc.size, h.objAt hc.obj fun e' he' => (hG e' he').1,
    h.objUniq hc.uniq, h.byteVal hc.count (by omega) (hd _ _ (by omega) (by omega)),
    ⟨t, ht, h.byteVal htv (by omega) (hd _ _ (by omega) (by omega))⟩,
    h.byteVal hc.other (by omega) (hd _ _ (by omega) (by omega)), fun k hk => ?_, h.excl hc.excl⟩
  exact h.byteVal (hc.fields k hk) (by omega) (hd _ _ (by omega) (by omega))

/-- The facts of a counted closure outside the changes of a frame. -/
theorem DFrame.cClo {G : List CEnt} {m m' : MemoryState} (h : DFrame G m m') {e : CEnt} {n : Nat}
    (hc : CClo m e n) (hG : ∀ e' ∈ G, e.i ≠ e'.i ∧ (e.a + e.s ≤ e'.a ∨ e'.a + e'.s ≤ e.a))
    (hG8 : ∀ e' ∈ G, 4 ≤ e'.s) : CClo m' e n := by
  have hs := hc.size
  have hlt := hc.lt
  have hlen := hc.len
  have hd : ∀ b k, e.a ≤ b → b + k ≤ e.a + e.s → ∀ e' ∈ G, b + k ≤ e'.a ∨ e'.a + 4 ≤ b := by
    intro b k h1 h2 e' he'
    have := (hG e' he').2; have := hG8 e' he'; omega
  have hes : e.a + e.s < 2 ^ 64 := by obtain ⟨o, -, -, -, -, -, h⟩ := hc.obj; exact h
  refine ⟨hc.even, hc.ne0, hc.lt, hc.len, hc.size, h.objAt hc.obj fun e' he' => (hG e' he').1,
    h.objUniq hc.uniq, h.byteVal hc.count (by omega) (hd _ _ (by omega) (by omega)),
    h.byteVal hc.tag (by omega) (hd _ _ (by omega) (by omega)),
    h.byteVal hc.nfix (by unfold cloNumFixedOff; omega)
      (hd _ _ (by unfold cloNumFixedOff; omega) (by unfold cloNumFixedOff; omega)),
    fun k hk => ?_, h.excl hc.excl⟩
  exact h.byteVal (hc.fields k hk) (by unfold cloObjOff; omega)
    (hd _ _ (by unfold cloObjOff; omega) (by unfold cloObjOff; omega))

/-- The facts of a counted object of either kind outside the changes of a frame. -/
theorem DFrame.cAny {G : List CEnt} {m m' : MemoryState} (h : DFrame G m m') {e : CEnt} {n : Nat}
    (hc : CAny m e n) (hG : ∀ e' ∈ G, e.i ≠ e'.i ∧ (e.a + e.s ≤ e'.a ∨ e'.a + e'.s ≤ e.a))
    (hG8 : ∀ e' ∈ G, 4 ≤ e'.s) : CAny m' e n := by
  rcases hc with c | c
  · exact Or.inl (h.cObj c hG hG8)
  · exact Or.inr (h.cClo c hG hG8)

theorem DFrame.persOut {U G : List CEnt} {m m' : MemoryState} (h : DFrame G m m')
    (hGU : ∀ e ∈ G, e ∈ U) (hU : ∀ e ∈ U, 8 ≤ e.s) {p : Nat} (hp : PersOut U m p) :
    PersOut U m' p := by
  obtain ⟨h2, h0, hb, j, b, s, ho, h1, h3, hU'⟩ := hp
  have hlt : b + s < 2 ^ 64 := by obtain ⟨o, -, -, -, -, -, h⟩ := ho; exact h
  refine ⟨h2, h0, h.byteVal hb (by omega) fun e he => ?_, j, b, s,
    h.objAt ho fun e he => (hU' e (hGU e he)).1, h1, h3, hU'⟩
  · have := (hU' e (hGU e he)).2; have := hU e (hGU e he); omega

/-! ## The counted heap under changes -/

theorem UDisj.eq_of_a {U : List CEnt} (h : UDisj U) {e e' : CEnt} (he : e ∈ U) (he' : e' ∈ U)
    (ha : e.a = e'.a) : e = e' := by
  have hn := h.nodup
  clear h
  induction U with
  | nil => cases he
  | cons x U ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    simp only [List.mem_cons] at he he'
    rcases he with h1 | h1 <;> rcases he' with h2 | h2
    · rw [h1, h2]
    · exfalso; apply hn.1; rw [← h1, ha]; exact List.mem_map.mpr ⟨_, h2, rfl⟩
    · exfalso; apply hn.1; rw [← h2, ← ha]; exact List.mem_map.mpr ⟨_, h1, rfl⟩
    · exact ih h1 h2 hn.2

theorem nat_le_sum_of_mem {l : List Nat} {x : Nat} (h : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => cases h
  | cons y l ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h; omega

/-- **The counted heap across a frame** that touches only counted objects other than those of
    `G` (e.g. freeing them) or nothing (a change of depth, `popFrame`). -/
theorem CHeap.frame {U G F : List CEnt} {m m' : MemoryState} {T : List Nat} (h : CHeap U m G T)
    (hf : DFrame F m m') (hFU : ∀ f ∈ F, f ∈ U) (hFG : ∀ e ∈ G, ∀ f ∈ F, e.a ≠ f.a) :
    CHeap U m' G T := by
  refine ⟨h.udisj, h.sub, h.nodup, fun e he => ?_, fun p hp => ?_, fun e he => ?_⟩
  rotate_left 2
  · obtain ⟨o, ho, hb, hs⟩ := h.uobj e he
    obtain ⟨o', ho', hb', hs', -, -⟩ := hf.kill e.i o ho
    exact ⟨o', ho', by rw [hb']; exact hb, by rw [hs']; exact hs⟩
  · exact hf.cAny (h.obj e he) (fun f hfF => h.udisj.disj e (h.sub e he) f (hFU f hfF) (hFG e he f hfF))
      fun f hfF => by have := h.udisj.size f (hFU f hfF); omega
  · rcases h.valid p hp with h1 | h1 | h1
    · exact .inl h1
    · exact .inr (.inl h1)
    · exact .inr (.inr (hf.persOut hFU h.udisj.size h1))

theorem refs_cons_ne {G : List CEnt} {T : List Nat} {a c : Nat} (h : c ≠ a) :
    refs G (a :: T) c = refs G T c := by
  simp [refs, Ne.symm h]

theorem refs_cons_self (G : List CEnt) (T : List Nat) (a : Nat) :
    refs G (a :: T) a = refs G T a + 1 := by
  simp [refs]; omega

/-- Detaching `g` from the heap: its fields become references held outside. -/
theorem refs_detach (s t : List CEnt) (g : CEnt) (T : List Nat) (c : Nat) :
    refs (s ++ t) (g.ws ++ T) c = refs (s ++ g :: t) T c := by
  simp [refs, List.count_append, List.map_append, List.sum_append]; omega

/-- A counted object whose count word alone changed. -/
theorem CObj.setCount {m m' : MemoryState} {e : CEnt} {n n' : Nat} (hc : CObj m e n)
    (hs : SameOutside m m' e.a 4) (hn : BytesVal m' e.a 4 n') : CObj m' e n' := by
  have hlt := hc.lt
  have hlen := hc.len
  have hsz := hc.size
  have hb : ∀ b k v, e.a + 4 ≤ b → b + k ≤ 2 ^ 64 → BytesVal m b k v → BytesVal m' b k v := by
    intro b k v h1 h2 hv
    refine ⟨hv.1, fun j hj => ?_⟩
    simp only [leBytes_length] at hj
    rw [hs.bytes (b + j) (by omega) (by omega)]
    exact hv.2 j (by simpa using hj)
  obtain ⟨t, ht, htv⟩ := hc.tag
  obtain ⟨o, hoi, hl, hf, hob, hos, holt⟩ := hc.obj
  refine ⟨hc.even, hc.ne0, hc.lt, hc.len, hc.size, ⟨o, by rw [hs.objects]; exact hoi, hl, hf, hob, hos, holt⟩,
    fun j o' hj => hc.uniq j o' (by rw [← hs.objects]; exact hj), hn,
    ⟨t, ht, hb _ _ _ (by omega) (by omega) htv⟩, hb _ _ _ (by omega) (by omega) hc.other,
    fun k hk => hb _ _ _ (by omega) (by omega) (hc.fields k hk),
    fun j o' hj => hc.excl j o' (by rw [← hs.objects]; exact hj)⟩

/-- A counted closure whose count word alone changed. -/
theorem CClo.setCount {m m' : MemoryState} {e : CEnt} {n n' : Nat} (hc : CClo m e n)
    (hs : SameOutside m m' e.a 4) (hn : BytesVal m' e.a 4 n') : CClo m' e n' := by
  have hlt := hc.lt
  have hlen := hc.len
  have hsz := hc.size
  have hb : ∀ b k v, e.a + 4 ≤ b → b + k ≤ 2 ^ 64 → BytesVal m b k v → BytesVal m' b k v := by
    intro b k v h1 h2 hv
    refine ⟨hv.1, fun j hj => ?_⟩
    simp only [leBytes_length] at hj
    rw [hs.bytes (b + j) (by omega) (by omega)]
    exact hv.2 j (by simpa using hj)
  obtain ⟨o, hoi, hl, hf, hob, hos, holt⟩ := hc.obj
  refine ⟨hc.even, hc.ne0, hc.lt, hc.len, hc.size, ⟨o, by rw [hs.objects]; exact hoi, hl, hf, hob, hos, holt⟩,
    fun j o' hj => hc.uniq j o' (by rw [← hs.objects]; exact hj), hn,
    hb _ _ _ (by omega) (by omega) hc.tag,
    hb _ _ _ (by unfold cloNumFixedOff; omega) (by unfold cloNumFixedOff; omega) hc.nfix,
    fun k hk => hb _ _ _ (by unfold cloObjOff; omega) (by unfold cloObjOff; omega) (hc.fields k hk),
    fun j o' hj => hc.excl j o' (by rw [← hs.objects]; exact hj)⟩

/-- A counted object of either kind whose count word alone changed. -/
theorem CAny.setCount {m m' : MemoryState} {e : CEnt} {n n' : Nat} (hc : CAny m e n)
    (hs : SameOutside m m' e.a 4) (hn : BytesVal m' e.a 4 n') : CAny m' e n' := by
  rcases hc with c | c
  · exact Or.inl (c.setCount hs hn)
  · exact Or.inr (c.setCount hs hn)

/-- The frame of a store into the count word of `g`. -/
theorem DFrame.ofSameOutside {m m' : MemoryState} {g : CEnt} (hs : SameOutside m m' g.a 4) :
    DFrame [g] m m' := by
  refine ⟨by rw [hs.objects], fun j o hj _ _ => by rw [hs.objects]; exact hj,
    fun j o hj => ⟨o, by rw [hs.objects]; exact hj, rfl, rfl, rfl, id⟩, fun b hb hg => ?_, hs.globals⟩
  have := hg g (List.mem_singleton_self _)
  exact hs.bytes b hb (by omega)

/-- **The decrement**: the head reference `a` of an object `g` of `G` with count `k + 2` is
    released by a store of `k + 1` into its count word. -/
theorem CHeap.decr {U G : List CEnt} {m m' : MemoryState} {T : List Nat} {g : CEnt}
    (h : CHeap U m G (g.a :: T)) (hg : g ∈ G) (hs : SameOutside m m' g.a 4) {k : Nat}
    (hk : refs G (g.a :: T) g.a = k + 2) (hn : BytesVal m' g.a 4 (k + 1)) : CHeap U m' G T := by
  have hf := DFrame.ofSameOutside hs
  refine ⟨h.udisj, h.sub, h.nodup, fun e he => ?_, fun p hp => ?_,
    fun e he => by rw [hs.objects]; exact h.uobj e he⟩
  · by_cases hea : e.a = g.a
    · have heg : e = g := h.udisj.eq_of_a (h.sub e he) (h.sub g hg) hea
      subst heg
      rw [refs_cons_self] at hk
      exact (h.obj e he).setCount hs (by rw [show refs G T e.a = k + 1 by omega]; exact hn)
    · rw [← refs_cons_ne (a := g.a) hea]
      exact hf.cAny (h.obj e he) (fun f hfF => by
          rw [List.mem_singleton.mp hfF]
          exact h.udisj.disj e (h.sub e he) g (h.sub g hg) hea)
        fun f hfF => by rw [List.mem_singleton.mp hfF]; have := h.udisj.size g (h.sub g hg); omega
  · have hp' : p ∈ (g.a :: T) ++ G.flatMap CEnt.ws := by
      rcases List.mem_append.mp hp with hp | hp
      · exact List.mem_append_left _ (List.mem_cons_of_mem _ hp)
      · exact List.mem_append_right _ hp
    rcases h.valid p hp' with h1 | h1 | h1
    · exact .inl h1
    · exact .inr (.inl h1)
    · exact .inr (.inr (hf.persOut (fun f hfF => by rw [List.mem_singleton.mp hfF]; exact h.sub g hg)
        h.udisj.size h1))

/-- **Detaching an object of count 1**: when the head reference `a = g.a` is the only reference to
    `g`, `g` leaves the heap and its fields become references held outside. -/
theorem CHeap.detach {U s t : List CEnt} {m : MemoryState} {T : List Nat} {g : CEnt}
    (h : CHeap U m (s ++ g :: t) (g.a :: T)) (h1 : refs (s ++ g :: t) (g.a :: T) g.a = 1) :
    CHeap U m (s ++ t) (g.ws ++ T) ∧ T.count g.a = 0 ∧ (∀ e ∈ s ++ g :: t, g.a ∉ e.ws) ∧
      ∀ e ∈ s ++ t, e.a ≠ g.a := by
  have hcnt : T.count g.a = 0 ∧ ∀ e ∈ s ++ g :: t, g.a ∉ e.ws := by
    simp only [refs, List.count_cons, beq_self_eq_true, ite_true] at h1
    have hsum : ((s ++ g :: t).map fun e => e.ws.count g.a).sum = 0 := by omega
    refine ⟨by omega, fun e he ha => ?_⟩
    have hle : e.ws.count g.a ≤ ((s ++ g :: t).map fun e => e.ws.count g.a).sum :=
      nat_le_sum_of_mem (List.mem_map.mpr ⟨e, he, rfl⟩)
    have := List.count_pos_iff.mpr ha
    omega
  obtain ⟨hT0, hws⟩ := hcnt
  have hsub : (s ++ t).Sublist (s ++ g :: t) := List.Sublist.append_left (List.sublist_cons_self g t) s
  have hmem : ∀ e ∈ s ++ t, e ∈ s ++ g :: t := fun e he => hsub.subset he
  have hne : ∀ e ∈ s ++ t, e.a ≠ g.a := by
    intro e he hea
    have hn := h.nodup
    rw [List.map_append, List.map_cons, List.nodup_append] at hn
    obtain ⟨-, hn2, hn3⟩ := hn
    rw [List.nodup_cons] at hn2
    rcases List.mem_append.mp he with he | he
    · exact hn3 e.a (List.mem_map.mpr ⟨e, he, rfl⟩) g.a (List.mem_cons_self) hea
    · exact hn2.1 (hea ▸ List.mem_map.mpr ⟨e, he, rfl⟩)
  refine ⟨⟨h.udisj, fun e he => h.sub e (hmem e he), (h.nodup).sublist (hsub.map _),
    fun e he => ?_, fun p hp => ?_, h.uobj⟩, hT0, hws, hne⟩
  · rw [refs_detach, ← refs_cons_ne (a := g.a) (hne e he)]
    exact h.obj e (hmem e he)
  · have hp' : p ∈ (g.a :: T) ++ (s ++ g :: t).flatMap CEnt.ws ∧ p ≠ g.a := by
      simp only [List.mem_append, List.mem_flatMap] at hp
      rcases hp with (hp | hp) | ⟨e, he, hp⟩
      · exact ⟨List.mem_append_right _ (List.mem_flatMap.mpr ⟨g, by simp, hp⟩),
          fun he => hws g (by simp) (he ▸ hp)⟩
      · exact ⟨List.mem_append_left _ (List.mem_cons_of_mem _ hp),
          fun he => by rw [he] at hp; exact absurd (List.count_pos_iff.mpr hp) (by omega)⟩
      · exact ⟨List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, hmem e (List.mem_append.mpr he), hp⟩),
          fun he' => hws e (hmem e (List.mem_append.mpr he)) (he' ▸ hp)⟩
    rcases h.valid p hp'.1 with h1 | h1 | h1
    · exact .inl h1
    · refine .inr (.inl ?_)
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp h1
      rcases List.mem_append.mp he with he | he
      · exact List.mem_map.mpr ⟨e, List.mem_append_left _ he, rfl⟩
      · rcases List.mem_cons.mp he with rfl | he
        · exact absurd rfl hp'.2
        · exact List.mem_map.mpr ⟨e, List.mem_append_right _ he, rfl⟩
    · exact .inr (.inr h1)

/-- Dropping a reference to a box or to a persistent object (not an object of `G`). -/
theorem CHeap.drop {U G : List CEnt} {m : MemoryState} {T : List Nat} {a : Nat}
    (h : CHeap U m G (a :: T)) (ha : a ∉ G.map CEnt.a) : CHeap U m G T := by
  refine ⟨h.udisj, h.sub, h.nodup, fun e he => ?_, fun p hp => h.valid p ?_, h.uobj⟩
  · rw [← refs_cons_ne (a := a) (fun he' => ha (he' ▸ List.mem_map.mpr ⟨e, he, rfl⟩))]
    exact h.obj e he
  · rcases List.mem_append.mp hp with hp | hp
    · exact List.mem_append_left _ (List.mem_cons_of_mem _ hp)
    · exact List.mem_append_right _ hp

theorem CHeap.not_mem_of_odd {U G : List CEnt} {m : MemoryState} {T : List Nat} {a : Nat}
    (h : CHeap U m G T) (ha : a % 2 = 1) : a ∉ G.map CEnt.a := by
  intro hm
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
  have := (h.obj e he).even; omega

theorem CHeap.not_mem_of_pers {U G : List CEnt} {m : MemoryState} {T : List Nat} {a : Nat}
    (h : CHeap U m G T) (ha : PersOut U m a) : a ∉ G.map CEnt.a := by
  intro hm
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
  obtain ⟨-, -, -, j, b, s, -, -, -, hU⟩ := ha
  have h1 := (hU e (h.sub e he)).2
  have h2 := h.udisj.size e (h.sub e he)
  omega

/-- The interpreter's `pg_free` at a counted object kills its heap object. -/
theorem pgFree_at {m : MemoryState} {i a s : Nat} (ho : ObjAt m i a s) (hs : 0 < s)
    (hu : ObjUniq m i a) :
    pgFreeModel #[.addr (.val ⟨UInt64.ofNat a⟩)] m =
      .ok ({ m with objects := m.objects.modify i fun o => { o with live := false } },
        #[.addr (.val ⟨UInt64.ofNat a⟩)]) := by
  obtain ⟨o, hoi, hl, hf, hb, hsz, hlt⟩ := ho
  have hilt : i < m.objects.size := (Array.getElem?_eq_some_iff.mp hoi).1
  have hoi' : m.objects[i] = o := (Array.getElem?_eq_some_iff.mp hoi).2
  have hP : (UInt64.ofNat a).toNat = a := UInt64.toNat_ofNat_of_lt (show a < 2 ^ 64 by omega)
  have hbase : o.base = UInt64.ofNat a := by
    apply UInt64.toNat_inj.mp; rw [hb, hP]
  have hfind : m.objects.findIdx? (fun o => o.base == (⟨UInt64.ofNat a⟩ : Pointer).address &&
      o.frame.isNone && o.live && decide (0 < o.size)) = some i := by
    rw [Array.findIdx?_eq_some_iff_getElem]
    refine ⟨hilt, ?_, fun j hj => ?_⟩
    · rw [hoi']; simp [hbase, hf, hl, hsz, hs]
    · intro hp
      have hjlt : j < m.objects.size := by omega
      simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none, decide_eq_true_eq] at hp
      have := hu j m.objects[j] (Array.getElem?_eq_getElem hjlt)
        (by rw [hp.1.1.1, hP]) hp.1.1.2 hp.1.2 hp.2
      omega
  simp only [pgFreeModel]
  rw [hfind]

/-- The frame of killing the heap object of `g`. -/
theorem DFrame.kill_at {m : MemoryState} (g : CEnt) :
    DFrame [g] m ({ m with objects := m.objects.modify g.i fun o => { o with live := false } }) := by
  refine ⟨by simp, fun j o hj _ hG => ?_, fun j o hj => ?_, fun _ _ _ => rfl, rfl⟩
  · have hji : g.i ≠ j := fun he => hG g (List.mem_singleton_self _) he.symm
    simp only [Array.getElem?_modify, hji, ite_false]; exact hj
  · simp only [Array.getElem?_modify, hj]
    by_cases hji : g.i = j
    · refine ⟨{ o with live := false }, by simp [hji], rfl, rfl, rfl, by simp⟩
    · exact ⟨o, by simp [hji], rfl, rfl, rfl, id⟩

/-- The entry of `pg_dec`: one frame deeper, the loop head on the argument. -/
theorem decFnLit_entry (f : Nat) (v : RuntimeValue) (m : MemoryState) :
    runFuncCFG T call (f + 1) decFnLit #[v] m =
      (runFrom T call decFnLit.blocks f decTop.ops.toList decTop.term
        (Regs.set (Regs.set (fun _ => none) "x0" v) "o1" v) { m with depth := m.depth + 1 }) >>=
        fun p => .ok (p.2.popFrame m.depth, #[p.1]) := by
  simp [runFuncCFG, decFnLit, runFrom, bindArgs, blockOf, bindInto, execOps, decTop, Regs.set]

/-- **The premises of the closure path of `pg_dec` from a counted closure**: on the memory, the
    count word, the tag `245`, the number of captured arguments and the captured arguments, as
    `decTop_clo` reads them. -/
theorem CClo.decFacts {m : MemoryState} {e : CEnt} {n : Nat} (hc : CClo m e n) :
    ScalarAt m e.a 4 n ∧ ScalarAt m (e.a + 7) 1 245 ∧ HalfAt m (e.a + 18) e.ws.length ∧
      ∀ k (h : k < e.ws.length), PtrAt m (e.a + 24 + 8 * k) e.ws[k] := by
  have hsz := hc.size
  have hlen := hc.len
  refine ⟨hc.obj.scalarAt (by omega) (by omega) hc.count, hc.obj.scalarAt (by omega) (by omega) hc.tag,
    hc.obj.scalarAt (b := e.a + 18) (by omega) (by omega) hc.nfix, fun k hk => ?_⟩
  have hf := hc.fields k hk
  unfold cloObjOff at hf
  rw [show e.a + (24 + 8 * k) = e.a + 24 + 8 * k by omega] at hf
  exact hc.obj.scalarAt (b := e.a + 24 + 8 * k) (by omega) (by omega) hf

/-- One byte holds one value. -/
theorem BytesVal.byte_unique {m : MemoryState} {b v v' : Nat} (h : BytesVal m b 1 v)
    (h' : BytesVal m b 1 v') : v = v' := by
  have e1 := h.2 0 (by simp)
  have e2 := h'.2 0 (by simp)
  rw [e1] at e2
  simp only [leBytes_getElem, Nat.mul_zero, Nat.pow_zero, Nat.div_one, MemoryByte.mk.injEq,
    and_true] at e2
  have hv := h.1
  have hv' := h'.1
  have := congrArg UInt8.toNat e2
  simp at this hv hv'
  omega

/-- **No counted object is both a constructor and a closure**: the tag byte of a constructor is
    below `245`, that of a closure is `245`. -/
theorem CObj.not_cClo {m : MemoryState} {e : CEnt} {n n' : Nat} (hc : CObj m e n)
    (hk : CClo m e n') : False := by
  obtain ⟨t, ht, htv⟩ := hc.tag
  have := htv.byte_unique hk.tag
  omega

/-- **A counted object with a constructor's tag is a constructor object**: a counted closure
    has the tag byte `245`. -/
theorem CAny.cObj_of_tag {m : MemoryState} {e : CEnt} {n t : Nat} (hc : CAny m e n)
    (ht : BytesVal m (e.a + 7) 1 t) (h245 : t ≠ 245) : CObj m e n := by
  rcases hc with c | c
  · exact c
  · exact absurd (ht.byte_unique c.tag) h245

/-! ## The specification of `pg_dec` -/

/-- After `pg_dec` released one reference: the counted heap with a sub-list `G'` of `G` (the objects
    whose count reached zero are gone), the memory changed only in count words and liveness of
    objects of `G`. -/
def DecPost (U G : List CEnt) (Tk : List Nat) (m m' : MemoryState) : Prop :=
  ∃ G', G'.Sublist G ∧ CHeap U m' G' Tk ∧ DFrame G m m'

/-- The loop head of `pg_dec` on a reference `a`, for heaps of at most `n` live counted objects. -/
def DecLoopP (T : MTy → TypeAttr) (call : CallOracle) (U : List CEnt) (n : Nat) : Prop :=
  ∀ (G : List CEnt) (Tk : List Nat) (m : MemoryState) (a : Nat) (regs : Regs) (F : Nat)
    (x0v : RuntimeValue), G.length ≤ n → CHeap U m G (a :: Tk) → a < 2 ^ 64 →
    regs "o1" = some (.addr (.val ⟨UInt64.ofNat a⟩)) → regs "x0" = some x0v →
    OkOrFail (runFrom T call decFnLit.blocks F decTop.ops.toList decTop.term regs m)
      (fun r => r.1 = x0v ∧ DecPost U G Tk m r.2)

/-- A call of `pg_dec` on a reference `a`, for heaps of at most `n` live counted objects. -/
def DecCallQ (call : CallOracle) (U : List CEnt) (n : Nat) : Prop :=
  ∀ (G : List CEnt) (Tk : List Nat) (m : MemoryState) (a : Nat), G.length ≤ n →
    CHeap U m G (a :: Tk) → a < 2 ^ 64 →
    OkOrFail (call (sym "pg_dec") #[.addr (.val ⟨UInt64.ofNat a⟩)] m)
      (fun r => r.2 = #[.addr (.val ⟨UInt64.ofNat a⟩)] ∧ DecPost U G Tk m r.1)

theorem decCallQ_of_loopP {U : List CEnt} {n : Nat} (fi : Nat)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    (hP : DecLoopP T call U n) : DecCallQ call U n := by
  intro G Tk m a hn h ha
  rw [hdec, show fi + 6 = (fi + 5) + 1 from rfl, decFnLit_entry]
  have h' : CHeap U ({ m with depth := m.depth + 1 } : MemoryState) G (a :: Tk) :=
    h.frame (DFrame.depth [] m _) (by simp) (by simp)
  refine OkOrFail.bind (hP G Tk _ a _ (fi + 5) (.addr (.val ⟨UInt64.ofNat a⟩)) hn h' ha
    (by simp [Regs.set]) (by simp [Regs.set])) ?_
  rintro ⟨rv, m'⟩ ⟨hrv, G', hsub, hch, hfr⟩
  simp only at hrv
  subst hrv
  refine OkOrFail.ok ⟨rfl, G', hsub, hch.frame (DFrame.popFrame [] m' _) (by simp) (by simp), ?_⟩
  exact ((DFrame.depth G m (m.depth + 1)).trans hfr (fun e he => he)).trans
    (DFrame.popFrame [] m' _) (by simp)

set_option maxHeartbeats 1000000 in
/-- The loop `cl` of the free path of `g` (count 1, `L + 1` object fields): `pg_dec` through the
    oracle on the fields `k … L − 1`, then `pg_free(g)` and the loop head on the last field. -/
theorem decClLoop {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m) {U : List CEnt} {n : Nat}
    (ih : ∀ n' < n, DecLoopP T call U n') (g : CEnt) (hgU : g ∈ U) (L : Nat)
    (hlen : g.ws.length = L + 1) (Tk : List Nat) (x0v : RuntimeValue) :
    ∀ (j k : Nat) (regs : Regs) (Gk : List CEnt) (Mk : MemoryState) (f : Nat), k + j = L →
      Gk.length < n → (∀ e ∈ Gk, e.a ≠ g.a) → CHeap U Mk Gk (g.ws.drop k ++ Tk) → CObj Mk g 1 →
      regs "k27" = some (.int 64 (.val (BitVec.ofNat 64 k))) →
      regs "v24" = some (.int 64 (.val (BitVec.ofNat 64 L))) →
      regs "a25" = some (.addr (.val (ptrAt (g.a + 8)))) →
      regs "o1" = some (.addr (.val ⟨UInt64.ofNat g.a⟩)) → regs "x0" = some x0v →
      OkOrFail (runFrom T call decFnLit.blocks (f + 2 * j + 2) decCl.ops.toList decCl.term regs Mk)
        (fun r => r.1 = x0v ∧ ∃ G', G'.Sublist Gk ∧ CHeap U r.2 G' Tk ∧ DFrame (g :: Gk) Mk r.2)
  | 0, k, regs, Gk, Mk, f, hkj, hn, hne, h, hg, hk, hv24, ha25, ho1, hx => by
    obtain rfl : k = L := by omega
    have hgs := hg.size
    have hglt := hg.lt
    have hL : k < 256 := by have := hg.len; omega
    have hkl : k < g.ws.length := by omega
    have hw := hg.obj.scalarAt (b := g.a + 8 + 8 * k) (k := 8) (by omega) (by omega) (hg.fields k hkl)
    have hfr : call (sym "pg_free") #[.addr (.val ⟨UInt64.ofNat g.a⟩)] Mk =
        .ok ({ Mk with objects := Mk.objects.modify g.i fun o => { o with live := false } },
          #[.addr (.val ⟨UInt64.ofNat g.a⟩)]) := by
      rw [hfree]; exact pgFree_at hg.obj (by omega) hg.uniq
    obtain ⟨regs', hx', ho', hrun⟩ := decCl_exit' (call := call) hTp g.a k (by omega) hL Mk f regs hw
      hfr hk hv24 ha25 ho1
    rw [Nat.mul_zero, Nat.add_zero, hrun]
    have hdrop : g.ws.drop k = [g.ws[k]] := by
      rw [List.drop_eq_getElem_cons hkl, List.drop_eq_nil_of_le (by omega)]
    rw [hdrop] at h
    have h' := h.frame (DFrame.kill_at g) (by simpa using hgU) (by simpa using hne)
    have hwlt : g.ws[k] < 2 ^ 64 := by have := (hg.fields k hkl).1; simpa using this
    refine (ih Gk.length hn Gk Tk _ g.ws[k] regs' f x0v (Nat.le_refl _) h' hwlt ho'
      (by rw [hx', hx])).mono ?_
    rintro r ⟨hr1, G', hsub, hch, hfr'⟩
    exact ⟨hr1, G', hsub, hch, ((DFrame.kill_at g).mono (by simp)).trans hfr'
      (fun e he => List.mem_cons_of_mem _ he)⟩
  | j + 1, k, regs, Gk, Mk, f, hkj, hn, hne, h, hg, hk, hv24, ha25, ho1, hx => by
    have hgs := hg.size
    have hglt := hg.lt
    have hkL : k < L := by omega
    have hL : L < 256 := by have := hg.len; omega
    have hkl : k < g.ws.length := by omega
    have hw := hg.obj.scalarAt (b := g.a + 8 + 8 * k) (k := 8) (by omega) (by omega) (hg.fields k hkl)
    have hwlt : g.ws[k] < 2 ^ 64 := by have := (hg.fields k hkl).1; simpa using this
    have hdrop : g.ws.drop k ++ Tk = g.ws[k] :: (g.ws.drop (k + 1) ++ Tk) := by
      rw [List.drop_eq_getElem_cons hkl]; rfl
    rw [hdrop] at h
    have hq := decCallQ_of_loopP fi hdec (ih Gk.length hn) Gk _ Mk g.ws[k] (Nat.le_refl _) h hwlt
    rw [show f + 2 * (j + 1) + 2 = (f + 2 * j + 2) + 2 by omega]
    rcases hq with ⟨op, hop⟩ | ⟨⟨m', rs⟩, hok, hrs, G', hsub, hch, hfr⟩
    · rw [decCl_step_fail hTp g.a k L (by omega) hkL hL Mk _ regs hw hop hk hv24 ha25]
      exact .inl ⟨op, rfl⟩
    · simp only at hrs
      subst hrs
      obtain ⟨regs₁, hsame, hk₁, hstep⟩ := decCl_step' (call := call) hTp g.a k L (by omega) hkL hL
        Mk m' (f + 2 * j + 2) regs hw hok hk hv24 ha25
      rw [hstep]
      have hg' : CObj m' g 1 := hfr.cObj hg
        (fun e he => h.udisj.disj g hgU e (h.sub e he) (fun hh => hne e he hh.symm))
        (fun e he => by have := h.udisj.size e (h.sub e he); omega)
      refine (decClLoop hTp fi hdec hfree ih g hgU L hlen Tk x0v j (k + 1) regs₁ G' m' f (by omega)
        (Nat.lt_of_le_of_lt hsub.length_le hn) (fun e he => hne e (hsub.subset he)) hch hg' hk₁
        (by rw [hsame] <;> simp [hv24]) (by rw [hsame] <;> simp [ha25])
        (by rw [hsame] <;> simp [ho1]) (by rw [hsame] <;> simp [hx])).mono ?_
      rintro r ⟨hr1, G'', hsub', hch', hfr'⟩
      refine ⟨hr1, G'', hsub'.trans hsub, hch', (hfr.mono fun e he => List.mem_cons_of_mem _ he).trans
        hfr' fun e he => ?_⟩
      rcases List.mem_cons.mp he with rfl | he
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hsub.subset he)

/-! ## The free path of a counted closure under the counted heap -/

set_option maxHeartbeats 4000000 in
/-- One iteration of the closure loop `kl` of `pg_dec` whose call on the argument fails. -/
theorem decKl_step_fail {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa)
    (b : Nat) (hb0 : b ≠ 0) (k L : Nat) (hkL : k < L) (hL : L < 65536) (hb : b + 8 * L < 2 ^ 64)
    (m : MemoryState) (f : Nat) (regs : Regs) {w : Nat} (hw : PtrAt m (b + 8 * k) w)
    {op : Option OperationPtr}
    (hcall : call (sym "pg_dec") #[.addr (.val ⟨UInt64.ofNat w⟩)] m = .fail op)
    (hk : regs "k47" = some (.int 64 (.val (BitVec.ofNat 64 k))))
    (hv44 : regs "v44" = some (.int 64 (.val (BitVec.ofNat 64 L))))
    (ha45 : regs "a45" = some (.addr (.val (ptrAt b)))) :
    runFrom T call decFnLit.blocks (f + 2) decKl.ops.toList decKl.term regs m = .fail op := by
  have l8 := llvmLoad_ptr_of_wordAt hw (by omega) hTp
  simp (maxSteps := 2000000) [decKl, decFnLit, runFrom, execOps, execOp, regs_set_apply,
    binopSem, Regs.int, LLVM.IntPred.fromNat, blockOf, bindInto, LLVM.Int.icmp,
    LLVM.IntPred.eval, Id.run, hk, hv44, ha45, ofNat64_ult' (by omega : k < 65536) hL, hkL,
    LLVM.Int.mul, LLVM.Int.add, ofNat64_mul8' (by omega : k < 65536),
    ofNat64_toInt (by omega : 8 * k < 2 ^ 63), ofNat64_add1' (by omega : k < 65536),
    gepDyn_lit b k (by omega), l8, hcall]

set_option maxHeartbeats 4000000 in
/-- One iteration of the closure loop `kl` of `pg_dec` (`decKl_step` with the bound of the
    closure's captured arguments in place of `65536`). -/
theorem decKl_step_le {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa)
    (b : Nat) (hb0 : b ≠ 0) (k L : Nat) (hkL : k < L) (hL : L < 65536) (hb : b + 8 * L < 2 ^ 64)
    (m m' : MemoryState) (f : Nat) (regs : Regs) {w : Nat} (hw : PtrAt m (b + 8 * k) w)
    {r : RuntimeValue}
    (hcall : call (sym "pg_dec") #[.addr (.val ⟨UInt64.ofNat w⟩)] m = .ok (m', #[r]))
    (hk : regs "k47" = some (.int 64 (.val (BitVec.ofNat 64 k))))
    (hv44 : regs "v44" = some (.int 64 (.val (BitVec.ofNat 64 L))))
    (ha45 : regs "a45" = some (.addr (.val (ptrAt b)))) :
    ∃ regs', (∀ s, s ≠ "k47" → s ≠ "v48" → s ≠ "c49" → s ≠ "v50" → s ≠ "a51" → s ≠ "v52" →
        s ≠ "v53" → s ≠ "c54" → s ≠ "v55" → regs' s = regs s) ∧
      regs' "k47" = some (.int 64 (.val (BitVec.ofNat 64 (k + 1)))) ∧
      runFrom T call decFnLit.blocks (f + 2) decKl.ops.toList decKl.term regs m =
        runFrom T call decFnLit.blocks f decKl.ops.toList decKl.term regs' m' := by
  have l8 := llvmLoad_ptr_of_wordAt hw (by omega) hTp
  refine ⟨?_, ?_, ?_, ?_⟩
  rotate_left 3
  · simp (maxSteps := 2000000) [decKl, decFnLit, runFrom, execOps, execOp, regs_set_apply,
      binopSem, Regs.int, LLVM.IntPred.fromNat, blockOf, bindInto, LLVM.Int.icmp,
      LLVM.IntPred.eval, Id.run, hk, hv44, ha45, ofNat64_ult' (by omega : k < 65536) hL, hkL,
      LLVM.Int.mul, LLVM.Int.add, ofNat64_mul8' (by omega : k < 65536),
      ofNat64_toInt (by omega : 8 * k < 2 ^ 63), ofNat64_add1' (by omega : k < 65536),
      gepDyn_lit b k (by omega), l8, hcall]
    rfl
  · intro s h1 h2 h3 h4 h5 h6 h7 h8 h9
    simp [regs_set_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9]
  · simp [regs_set_apply, ofNat64_add1' (by omega : k < 65536)]

set_option maxHeartbeats 1000000 in
/-- **The closure loop of the free path under the counted heap** (the closure analogue of
    `decClLoop`): for a counted closure `g` with count `1`, detached from the counted heap (its
    captured arguments `k …` held as references), `pg_dec` through the oracle on the arguments
    `k … L − 1`, then `pg_free(g)`, then return; the counted heap of the remaining objects holds
    after it, the memory changed only in count words and liveness of `g` and `Gk`. -/
theorem decKlLoop {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m) {U : List CEnt} {n : Nat}
    (ih : ∀ n' < n, DecLoopP T call U n') (g : CEnt) (hgU : g ∈ U) (Tk : List Nat)
    (x0v : RuntimeValue) :
    ∀ (j k : Nat) (regs : Regs) (Gk : List CEnt) (Mk : MemoryState) (f : Nat), k + j = g.ws.length →
      Gk.length < n → (∀ e ∈ Gk, e.a ≠ g.a) → CHeap U Mk Gk (g.ws.drop k ++ Tk) → CClo Mk g 1 →
      regs "k47" = some (.int 64 (.val (BitVec.ofNat 64 k))) →
      regs "v44" = some (.int 64 (.val (BitVec.ofNat 64 g.ws.length))) →
      regs "a45" = some (.addr (.val (ptrAt (g.a + 24)))) →
      regs "o1" = some (.addr (.val ⟨UInt64.ofNat g.a⟩)) → regs "x0" = some x0v →
      OkOrFail (runFrom T call decFnLit.blocks (f + 2 * j + 3) decKl.ops.toList decKl.term regs Mk)
        (fun r => r.1 = x0v ∧ ∃ G', G'.Sublist Gk ∧ CHeap U r.2 G' Tk ∧ DFrame (g :: Gk) Mk r.2)
  | 0, k, regs, Gk, Mk, f, hkj, hn, hne, h, hg, hk, hv44, ha45, ho1, hx => by
    obtain rfl : k = g.ws.length := by omega
    have hgs := hg.size
    have hfr : call (sym "pg_free") #[.addr (.val ⟨UInt64.ofNat g.a⟩)] Mk =
        .ok ({ Mk with objects := Mk.objects.modify g.i fun o => { o with live := false } },
          #[.addr (.val ⟨UInt64.ofNat g.a⟩)]) := by
      rw [hfree]; exact pgFree_at hg.obj (by omega) hg.uniq
    rw [Nat.mul_zero, Nat.add_zero, decKl_exit (call := call) g.ws.length hg.len Mk f regs hfr hk hv44
      ho1 hx]
    rw [List.drop_eq_nil_of_le (Nat.le_refl _), List.nil_append] at h
    have h' := h.frame (DFrame.kill_at g) (by simpa using hgU) (by simpa using hne)
    exact OkOrFail.ok ⟨rfl, Gk, List.Sublist.refl _, h', (DFrame.kill_at g).mono (by simp)⟩
  | j + 1, k, regs, Gk, Mk, f, hkj, hn, hne, h, hg, hk, hv44, ha45, ho1, hx => by
    have hgs := hg.size
    have hglt := hg.lt
    have hkL : k < g.ws.length := by omega
    have hL := hg.len
    obtain ⟨-, -, -, hws⟩ := hg.decFacts
    have hw := hws k hkL
    have hwlt : g.ws[k] < 2 ^ 64 := by have := (hg.fields k hkL).1; simpa using this
    have hdrop : g.ws.drop k ++ Tk = g.ws[k] :: (g.ws.drop (k + 1) ++ Tk) := by
      rw [List.drop_eq_getElem_cons hkL]; rfl
    rw [hdrop] at h
    have hq := decCallQ_of_loopP fi hdec (ih Gk.length hn) Gk _ Mk g.ws[k] (Nat.le_refl _) h hwlt
    rw [show f + 2 * (j + 1) + 3 = (f + 2 * j + 3) + 2 by omega]
    rcases hq with ⟨op, hop⟩ | ⟨⟨m', rs⟩, hok, hrs, G', hsub, hch, hfr⟩
    · rw [decKl_step_fail hTp (g.a + 24) (by omega) k g.ws.length hkL hL (by omega) Mk _ regs hw hop hk
        hv44 ha45]
      exact .inl ⟨op, rfl⟩
    · simp only at hrs
      subst hrs
      obtain ⟨regs₁, hsame, hk₁, hstep⟩ := decKl_step_le (call := call) hTp (g.a + 24) (by omega) k
        g.ws.length hkL hL (by omega) Mk m' (f + 2 * j + 3) regs hw hok hk hv44 ha45
      rw [hstep]
      have hg' : CClo m' g 1 := hfr.cClo hg
        (fun e he => h.udisj.disj g hgU e (h.sub e he) (fun hh => hne e he hh.symm))
        (fun e he => by have := h.udisj.size e (h.sub e he); omega)
      refine (decKlLoop hTp fi hdec hfree ih g hgU Tk x0v j (k + 1) regs₁ G' m' f (by omega)
        (Nat.lt_of_le_of_lt hsub.length_le hn) (fun e he => hne e (hsub.subset he)) hch hg' hk₁
        (by rw [hsame] <;> simp [hv44]) (by rw [hsame] <;> simp [ha45])
        (by rw [hsame] <;> simp [ho1]) (by rw [hsame] <;> simp [hx])).mono ?_
      rintro r ⟨hr1, G'', hsub', hch', hfr'⟩
      refine ⟨hr1, G'', hsub'.trans hsub, hch', (hfr.mono fun e he => List.mem_cons_of_mem _ he).trans
        hfr' fun e he => ?_⟩
      rcases List.mem_cons.mp he with rfl | he
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hsub.subset he)

set_option maxHeartbeats 4000000 in
/-- From the loop head on a unique closure `a` (count 1, tag 245, `nf` captured arguments) to the
    loop `kl` at `k = 0` (`decTop_toKl` with the room of the header only). -/
theorem decTop_toKl_le {sg8 sg16 sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
    (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    (a : Nat) (ha : a + 24 < 2 ^ 64) (m : MemoryState) (f : Nat) (regs : Regs)
    (hr : regs "o1" = some (.addr (.val ⟨UInt64.ofNat a⟩)))
    (h : a % 2 = 0) (h0 : a ≠ 0) (hs : ScalarAt m a 4 1)
    (ht : ScalarAt m (a + 7) 1 245) {nf : Nat} (hn : HalfAt m (a + 18) nf) :
    ∃ regs', regs' "x0" = regs "x0" ∧ regs' "o1" = regs "o1" ∧
      regs' "k47" = some (.int 64 (.val (BitVec.ofNat 64 0))) ∧
      regs' "v44" = some (.int 64 (.val (BitVec.ofNat 64 nf))) ∧
      regs' "a45" = some (.addr (.val (ptrAt (a + 24)))) ∧
      runFrom T call decFnLit.blocks (f + 6) decTop.ops.toList decTop.term regs m =
        runFrom T call decFnLit.blocks f decKl.ops.toList decKl.term regs' m := by
  have hP : (⟨UInt64.ofNat a⟩ : Pointer).address.toNat = a :=
    UInt64.toNat_ofNat_of_lt (show a < 2 ^ 64 by omega)
  have h' : (UInt64.ofNat a).toBitVec.toNat % 2 = 0 := by
    have : (UInt64.ofNat a).toBitVec.toNat = a := by simpa using hP
    rw [this]; exact h
  have hnf : nf < 65536 := by have := hn.1; simpa using this
  have l32 := llvmLoad_i32_of_scalarAt hs h0 hT
  rw [← hP, ptrAt_toNat] at l32
  have l7 := llvmLoad_i8_of_scalarAt ht (by omega) hT8
  have l18 := llvmLoad_i16_of_halfAt hn (by omega) hT16
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  rotate_left 6
  · simp (maxSteps := 2000000) [decTop, decKl, decFnLit, runFrom, execOps, execOp, regs_set_apply,
      castSem, binopSem, Regs.int, LLVM.IntPred.fromNat, blockOf, bindInto, LLVM.Int.and,
      LLVM.Int.icmp, LLVM.IntPred.eval, lowbit_and, h', Id.run, l32, gepSem_lit, l7, l18,
      LLVM.Int.zext, tag_ge (t := 245) (Nat.le_refl 245) (by decide), tag_eq_iff (t := 245) (by decide), hr, hP, h,
      ofNat16_zext hnf]
    rfl
  all_goals simp [regs_set_apply]

set_option maxHeartbeats 1000000 in
/-- One step of the induction: the loop head of `pg_dec`, for heaps of at most `n` objects, from
    the statement for fewer objects (the calls on the fields and the loop on the last field; for a
    closure, the calls on its captured arguments). -/
theorem decLoopP_step {sg8 sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
    (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) {sg16 : IntegerType.Signedness}
    (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩) {pa : LLVM.PointerType}
    (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m) {U : List CEnt} (n : Nat)
    (ih : ∀ n' < n, DecLoopP T call U n') : DecLoopP T call U n := by
  intro G Tk m a regs F x0v hn h ha hr hx
  have hP : (⟨UInt64.ofNat a⟩ : Pointer).address.toNat = a :=
    UInt64.toNat_ofNat_of_lt (show a < 2 ^ 64 from ha)
  rcases h.valid a (List.mem_append_left _ List.mem_cons_self) with hodd | hmem | hpers
  · -- a box
    refine okOrFail_runFrom 2 (fun f => ?_) F
    rw [decTop_box ⟨UInt64.ofNat a⟩ m f regs hr (by rw [hP]; exact hodd) hx]
    exact OkOrFail.ok ⟨rfl, G, List.Sublist.refl G, h.drop (h.not_mem_of_odd hodd), DFrame.refl G m⟩
  · -- a counted object `g` of `G`
    obtain ⟨g, hg, hga⟩ := List.mem_map.mp hmem
    subst hga
    have hc := h.obj g hg
    have hgs := hc.size
    have hgo := hc.obj
    have hN := refs_cons_self G Tk g.a
    by_cases h1 : refs G (g.a :: Tk) g.a = 1
    · -- count 1: the free path
      obtain ⟨s, u, rfl⟩ := List.append_of_mem hg
      obtain ⟨hch, hT0, hws, hne⟩ := h.detach h1
      have hfr : call (sym "pg_free") #[.addr (.val ⟨UInt64.ofNat g.a⟩)] m =
          .ok ({ m with objects := m.objects.modify g.i fun o => { o with live := false } },
            #[.addr (.val ⟨UInt64.ofNat g.a⟩)]) := by
        rw [hfree]; exact pgFree_at hgo (by omega) hc.uniq
      have hsub : (s ++ u).Sublist (s ++ g :: u) :=
        List.Sublist.append_left (List.sublist_cons_self g u) s
      have hgU : g ∈ U := h.sub g hg
      rcases hc with hc | hc
      · -- a constructor object
        have hgs := hc.size
        have hglt := hc.lt
        obtain ⟨t, htl, htv⟩ := hc.tag
        have hc1 : CObj m g 1 := h1 ▸ hc
        have hcnt : ScalarAt m g.a 4 1 := hgo.scalarAt (by omega) (by omega) hc1.count
        have htag : ScalarAt m (g.a + 7) 1 t := hgo.scalarAt (by omega) (by omega) htv
        have hoth : ScalarAt m (g.a + 6) 1 g.ws.length := hgo.scalarAt (by omega) (by omega) hc.other
        by_cases hl0 : g.ws.length = 0
        · -- no object field: `pg_free`, return
          refine okOrFail_runFrom 8 (fun f => ?_) F
          rw [decTop_free0 hT8 hT ⟨UInt64.ofNat g.a⟩ m f regs hr hx (by rw [hP]; exact hc.even)
            (by rw [hP]; exact hc.ne0) (by rw [hP]; exact hcnt) (by rw [hP]; exact htag) htl
            (by rw [hP, ← hl0]; exact hoth) hfr]
          rw [List.eq_nil_of_length_eq_zero hl0, List.nil_append] at hch
          refine OkOrFail.ok ⟨rfl, s ++ u, hsub, hch.frame (DFrame.kill_at g) (by simpa using hgU)
            (by simpa using hne), (DFrame.kill_at g).mono (by simpa using hg)⟩
        · -- `L + 1` object fields
          obtain ⟨L, hL⟩ : ∃ L, g.ws.length = L + 1 := ⟨g.ws.length - 1, by omega⟩
          refine okOrFail_runFrom (2 * L + 8) (fun f => ?_) F
          rw [show f + (2 * L + 8) = (f + 2 * L + 2) + 6 by omega]
          obtain ⟨regs₁, hx₁, ho₁, hk₁, hv₁, ha₁, hpre⟩ := decTop_toCl' (call := call) hT8 hT g.a
            (by omega) m (f + 2 * L + 2) regs hr hc.even hc.ne0 hcnt htag htl hoth (by omega)
          rw [hpre]
          have hlen : (s ++ g :: u).length = (s ++ u).length + 1 := by simp; omega
          refine (decClLoop hTp fi hdec hfree ih g hgU L hL Tk x0v L 0 regs₁ (s ++ u) m f (by omega)
            (by omega) hne (by simpa using hch) hc1 hk₁ (by rw [hv₁, hL]; rfl) ha₁ (by rw [ho₁]; exact hr)
            (by rw [hx₁]; exact hx)).mono ?_
          rintro r ⟨hr1, G', hsub', hch', hfr'⟩
          refine ⟨hr1, G', hsub'.trans hsub, hch', hfr'.mono fun e he => ?_⟩
          rcases List.mem_cons.mp he with rfl | he
          · exact hg
          · exact hsub.subset he
      · -- a closure: the loop over its captured arguments, then `pg_free`
        have hc1 : CClo m g 1 := h1 ▸ hc
        obtain ⟨hcnt, htag, hnf, -⟩ := hc1.decFacts
        refine okOrFail_runFrom (2 * g.ws.length + 9) (fun f => ?_) F
        rw [show f + (2 * g.ws.length + 9) = (f + 2 * g.ws.length + 3) + 6 by omega]
        obtain ⟨regs₁, hx₁, ho₁, hk₁, hv₁, ha₁, hpre⟩ := decTop_toKl_le (call := call) hT8 hT16 hT g.a
          (by have := hc.lt; omega) m (f + 2 * g.ws.length + 3) regs hr hc.even hc.ne0 hcnt htag hnf
        rw [hpre]
        have hlen : (s ++ g :: u).length = (s ++ u).length + 1 := by simp; omega
        refine (decKlLoop hTp fi hdec hfree ih g hgU Tk x0v g.ws.length 0 regs₁ (s ++ u) m f
          (by omega) (by omega) hne (by simpa using hch) hc1 hk₁ hv₁ ha₁ (by rw [ho₁]; exact hr)
          (by rw [hx₁]; exact hx)).mono ?_
        rintro r ⟨hr1, G', hsub', hch', hfr'⟩
        refine ⟨hr1, G', hsub'.trans hsub, hch', hfr'.mono fun e he => ?_⟩
        rcases List.mem_cons.mp he with rfl | he
        · exact hg
        · exact hsub.subset he
    · -- count `k + 2`: the decrement
      obtain ⟨k, hk⟩ : ∃ k, refs G (g.a :: Tk) g.a = k + 2 := ⟨refs G (g.a :: Tk) g.a - 2, by omega⟩
      have hcnt : ScalarAt m g.a 4 (k + 2) := hgo.scalarAt (by omega) (by omega) (hk ▸ hc.count)
      refine okOrFail_runFrom 5 (fun f => ?_) F
      obtain ⟨m', hrun, hsc, hso⟩ := decTop_decr (call := call) hT ⟨UInt64.ofNat g.a⟩ m f regs hr
        (by rw [hP]; exact hc.even) (by rw [hP]; exact hc.ne0) (by rw [hP]; exact hcnt) hx
      rw [hP] at hsc hso
      rw [hrun]
      exact OkOrFail.ok ⟨rfl, G, List.Sublist.refl G, h.decr hg hso hk (BytesVal.of_scalarAt hsc),
        (DFrame.ofSameOutside hso).mono (by simpa using hg)⟩
  · -- a persistent object
    have hpers' := hpers
    obtain ⟨h2, h0, hb, j, b, s, ho, h1, h3, -⟩ := hpers
    have hs0 : ScalarAt m a 4 0 := ho.scalarAt h1 h3 hb
    refine okOrFail_runFrom 3 (fun f => ?_) F
    rw [decTop_zero hT ⟨UInt64.ofNat a⟩ m f regs hr (by rw [hP]; exact h2) (by rw [hP]; exact h0)
      (by rw [hP]; exact hs0) hx]
    exact OkOrFail.ok ⟨rfl, G, List.Sublist.refl G, h.drop (h.not_mem_of_pers hpers'), DFrame.refl G m⟩

/-- The loop head of `pg_dec` for every heap, by strong induction on the number of objects. -/
theorem decLoopP_all {sg8 sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
    (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) {sg16 : IntegerType.Signedness}
    (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩) {pa : LLVM.PointerType}
    (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m) (U : List CEnt) (n : Nat) :
    DecLoopP T call U n :=
  Nat.strongRecOn n fun n ih => decLoopP_step hT8 hT hT16 hTp fi hdec hfree n ih

/-- **`pg_dec` releases one reference and frees at zero** (VeIR's semantics of the emitted
    `pg_dec`, with the oracle running it at `pg_dec` and the interpreter's `pg_free`). On a counted
    heap `CHeap U m G (a :: Tk)` whose references outside the heap are `a` and `Tk`, the call
    `pg_dec(a)` returns `a`; afterwards the heap is `CHeap U m' G' Tk` for a sub-list `G'` of `G`:
    the count of every remaining object is again its number of references, the objects whose count
    reached zero were freed (recursively over their fields; a list or a unary number by the loop,
    without stack), and the memory changed only in the count words and the liveness of objects of
    `G` (`DFrame G m m'`). -/
theorem decCall_spec {sg8 sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
    (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) {sg16 : IntegerType.Signedness}
    (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩) {pa : LLVM.PointerType}
    (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    {U G : List CEnt} {Tk : List Nat} {m : MemoryState} {a : Nat}
    (h : CHeap U m G (a :: Tk)) (ha : a < 2 ^ 64) :
    OkOrFail (call (sym "pg_dec") #[.addr (.val ⟨UInt64.ofNat a⟩)] m)
      (fun r => r.2 = #[.addr (.val ⟨UInt64.ofNat a⟩)] ∧
        ∃ G', G'.Sublist G ∧ CHeap U r.1 G' Tk ∧ DFrame G m r.1) :=
  decCallQ_of_loopP fi hdec (decLoopP_all hT8 hT hT16 hTp fi hdec hfree U G.length) G Tk m a
    (Nat.le_refl _) h ha

end PureVeir.Proof
