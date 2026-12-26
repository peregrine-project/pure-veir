module

public import PureVeir.Proof.ReuseInv.Emit
public import PureVeir.Proof.ApplyNAgree
public meta import PureVeir.Compiler.RCReuse
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory
import all Veir.Data.LLVM.Int.Basic
import Std.Data.String.ToNat

/-!
# The emitted reuse of every constructor shape

`reuseLit t n` is the function that `reuseFn P t n false` emits for the constructor tag `t` with
`n` object fields (checked by evaluation below for `t < 4`, `n ≤ 8`): on an even address (the
token of a reset) it stores the header `RC.initWord t n (8 + 8 n)` and the `n` fields
(`reuseLit_inplace`); on the token keeps the counting invariant with the object rewritten in
place (`reuseLit_cheap`). `resetMLit n` is the function that `resetMFn P n (2 ^ n - 1)` emits
(every field projected); on an object of count `1` it stores `m_other := 0` and returns the
object (`resetMLit_unique`), and keeps the counting invariant with the object detached and its
memory the token (`resetMLit_cheap`).
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure

variable {T : MTy → TypeAttr} {call : CallOracle}

/-! ## The literal of the emitted reuse -/

/-- The `k`-th field store of `_rcb_reuse.t.n` on the object `o`: `a{j+k} = o + 8 + 8 k`;
    `store x{k+1}`. -/
def reuseStoreOps (o : String) (j k : Nat) : List MOp :=
  [MOp.gep s!"a{j + k}" o ((8 + 8 * k : Nat) : Int), MOp.store s!"x{k + 1}" MTy.ptr s!"a{j + k}"]

/-- The header store and the field stores of `_rcb_reuse.t.n` on the object `o`. -/
def reuseFill (o : String) (c j n : Nat) (hw : Int) : List MOp :=
  MOp.const s!"c{c}" (MTy.i 64) hw :: MOp.store s!"c{c}" (MTy.i 64) o ::
    (List.range' 0 n).flatMap (reuseStoreOps o j)

/-- The header word of `_rcb_reuse.t.n`. -/
def reuseHW (t n : Nat) : Int := (RC.initWord t n (ctorBytes n 0 0) : Nat)

/-- The emitted `_rcb_reuse.t.n(x0 = w, x1, …, xn)`. -/
def reuseLit (t n : Nat) : MFunc :=
  { name := mangle (nameStr (RCB.reuseName t n)), params := List.replicate (n + 1) MTy.ptr,
    ret := MTy.ptr,
    blocks := [
      { label := "entry", args := (List.range' 0 (n + 1)).map fun k => (s!"x{k}", MTy.ptr),
        ops := #[MOp.cast s!"v{n + 1}" "ptrtoint" MTy.ptr (MTy.i 64) s!"x{0}",
                 MOp.const s!"c{n + 2}" (MTy.i 64) 1,
                 MOp.binop s!"v{n + 3}" "and" (MTy.i 64) s!"v{n + 1}" s!"c{n + 2}",
                 MOp.icmp s!"v{n + 4}" 0 (MTy.i 64) s!"v{n + 3}" s!"c{n + 2}"],
        term := MTerm.condBr s!"v{n + 4}" "fresh" [] "inplace" [] },
      { label := "inplace", args := [], ops := (reuseFill s!"x{0}" (n + 5) (n + 6) n (reuseHW t n)).toArray,
        term := MTerm.ret (s!"x{0}", MTy.ptr) },
      { label := "fresh", args := [],
        ops := (MOp.const s!"c{2 * n + 6}" (MTy.i 64) (ctorBytes n 0 0 : Nat) ::
                MOp.call s!"o{2 * n + 7}" MTy.ptr "pg_alloc" [(s!"c{2 * n + 6}", MTy.i 64)] ::
                reuseFill s!"o{2 * n + 7}" (2 * n + 8) (2 * n + 9) n (reuseHW t n)).toArray,
        term := MTerm.ret (s!"o{2 * n + 7}", MTy.ptr) }] }

-- The emitter's output is the literal, for the tags `t < 4` and the field counts `n ≤ 8`.
#guard (List.range 4).all fun t => (List.range 9).all fun n =>
  match reuseFn { decl? := fun _ => none, prim? := fun _ => none } t n false with
  | .ok f => f == reuseLit t n | .error _ => false

/-! ## The field stores -/

theorem gep_field (p k : Nat) (h : p + 8 + 8 * k < 2 ^ 64) :
    gepSem (.val ⟨UInt64.ofNat p⟩) ((8 + 8 * k : Nat) : Int) = .val (ptrAt (p + 8 + 8 * k)) := by
  have hP : ({ address := UInt64.ofNat p } : Pointer).address.toNat = p :=
    UInt64.toNat_ofNat_of_lt (show p < 2 ^ 64 by omega)
  rw [gepSem_nat, hP, Nat.add_assoc]

/-- **The field stores of the emitted reuse** from index `s` on are `storeWords` of the fields
    `ys[s..s+n]` at `p + 8 + 8 s`; they set only the address registers `a{j+i}`. -/
theorem reuse_loop (o : String) (j p : Nat) (ys : List Pointer) :
    ∀ (n s : Nat) (regs : Regs), s + n ≤ ys.length → p + 8 + 8 * (s + n) < 2 ^ 64 →
    regs o = some (.addr (.val ⟨UInt64.ofNat p⟩)) → (∀ i, o ≠ s!"a{j + i}") →
    (∀ i (h : i < ys.length), s ≤ i → regs s!"x{i + 1}" = some (.addr (.val ys[i]))) →
    ∃ regs', (∀ t, (∀ i, t ≠ s!"a{j + i}") → regs' t = regs t) ∧ ∀ m,
      execOps T call ((List.range' s n).flatMap (reuseStoreOps o j)) (regs, m) =
        (storeWords m (p + 8 + 8 * s) ((ys.drop s).take n)).map fun m' => (regs', m')
  | 0, s, regs, _, _, _, _, _ => ⟨regs, fun _ _ => rfl, fun m => by
      simp [storeWords, execOps_nil]⟩
  | n + 1, s, regs, hl, hlt, ho, hoa, hx => by
    have hsl : s < ys.length := by omega
    let regs1 := regs.set s!"a{j + s}" (.addr (.val (ptrAt (p + 8 + 8 * s))))
    have ho1 : regs1 o = some (.addr (.val ⟨UInt64.ofNat p⟩)) := by
      simp only [regs1]; rw [Regs.set_other _ _ (hoa s)]; exact ho
    have hx1 : ∀ i (h : i < ys.length), s + 1 ≤ i → regs1 s!"x{i + 1}" = some (.addr (.val ys[i])) := by
      intro i h hi
      simp only [regs1]; rw [Regs.set_other _ _ (Ne.symm (a_ne_x _ _))]; exact hx i h (by omega)
    obtain ⟨regs', hkeep, hrun⟩ := reuse_loop o j p ys n (s + 1) regs1 (by omega) (by omega) ho1 hoa hx1
    refine ⟨regs', fun t ht => ?_, fun m => ?_⟩
    · rw [hkeep t ht]; simp only [regs1]; rw [Regs.set_other _ _ (ht s)]
    · rw [List.range'_succ, List.flatMap_cons, execOps_append, List.drop_eq_getElem_cons hsl,
        List.take_succ_cons]
      simp only [storeWords]
      have hg := gep_field p s (by omega)
      simp only [reuseStoreOps, execOps_cons, execOp, ho, hg, Interp.bind_ok]
      rw [Regs.set_other _ _ (Ne.symm (a_ne_x _ _)), hx s hsl (Nat.le_refl _), Regs.set_same]
      cases h1 : m.llvmStore (ptrAt (p + 8 + 8 * s)) (.addr (.val ys[s])) with
      | ok m1 =>
        simp only [h1, Interp.bind_ok, Interp.pure_eq, execOps_nil]
        rw [show p + 8 + 8 * s + 8 = p + 8 + 8 * (s + 1) by omega]
        exact hrun m1
      | ub o => simp [h1]
      | fail o => simp [h1]

theorem v_ne_v {n m : Nat} (h : n ≠ m) : s!"v{n}" ≠ s!"v{m}" := by simpa [Nat.repr_inj] using h
theorem c_ne_v' (n m : Nat) : s!"c{n}" ≠ s!"v{m}" := Ne.symm (v_ne_c _ _)
theorem c_ne_c {n m : Nat} (h : n ≠ m) : s!"c{n}" ≠ s!"c{m}" := by simpa [Nat.repr_inj] using h

/-- The entry block of the emitted reuse on an even address: the test of the low bit is false. -/
theorem reuse_entry (n : Nat) (regs : Regs) {a : Nat} (heven : a % 2 = 0) (ha : a < 2 ^ 64)
    (hx0 : regs s!"x{0}" = some (.addr (.val ⟨UInt64.ofNat a⟩))) (m : MemoryState) :
    ∃ regsE, execOps T call [MOp.cast s!"v{n + 1}" "ptrtoint" MTy.ptr (MTy.i 64) s!"x{0}",
                 MOp.const s!"c{n + 2}" (MTy.i 64) 1,
                 MOp.binop s!"v{n + 3}" "and" (MTy.i 64) s!"v{n + 1}" s!"c{n + 2}",
                 MOp.icmp s!"v{n + 4}" 0 (MTy.i 64) s!"v{n + 3}" s!"c{n + 2}"] (regs, m) =
        .ok (regsE, m) ∧ regsE s!"v{n + 4}" = some (.int 1 (.val 0#1)) ∧
      ∀ s, (∀ i : Nat, s ≠ s!"v{i}") → (∀ i : Nat, s ≠ s!"c{i}") → regsE s = regs s := by
  have hP : (⟨UInt64.ofNat a⟩ : Pointer).address.toNat = a :=
    UInt64.toNat_ofNat_of_lt (show a < 2 ^ 64 by omega)
  have h' : (⟨UInt64.ofNat a⟩ : Pointer).address.toBitVec.toNat % 2 = 0 := by
    have : (⟨UInt64.ofNat a⟩ : Pointer).address.toBitVec.toNat = a := by simpa using hP
    rw [this]; exact heven
  have e1 : s!"c{n + 2}" ≠ s!"v{n + 1}" := c_ne_v' _ _
  have e2 : s!"v{n + 1}" ≠ s!"c{n + 2}" := v_ne_c _ _
  have e4 : s!"c{n + 2}" ≠ s!"v{n + 3}" := c_ne_v' _ _
  have e5 : s!"v{n + 1}" ≠ s!"x{0}" := v_ne_x _ _
  simp only [execOps_cons, execOp, castSem, hx0, Interp.bind_ok, Regs.int,
    Regs.set_same, Regs.set_other _ _ e2, Regs.set_other _ _ e4, binopSem, dite_true, LLVM.Ptr.toInt_val]
  have hv : ((LLVM.Int.val (UInt64.ofNat a).toBitVec).and (LLVM.Int.val (BitVec.ofInt 64 1))).icmp
      (LLVM.Int.val (BitVec.ofInt 64 1)) LLVM.IntPred.eq = LLVM.Int.val 0#1 := by
    have h2 := lowbit_and0 _ h'
    simp only [BitVec.ofInt_ofNat] at h2 ⊢
    simp only [LLVM.Int.and, LLVM.Int.icmp, LLVM.IntPred.eval, Id.run, h2]
    rfl
  refine ⟨_, rfl, by rw [Regs.set_same, hv], fun s hv hc => ?_⟩
  rw [Regs.set_other _ _ (hv _), Regs.set_other _ _ (hv _), Regs.set_other _ _ (hc _),
    Regs.set_other _ _ (hv _)]

/-- The entry block of the emitted reuse on an odd address (a box): the test of the low bit is
    true. -/
theorem reuse_entry_odd (n : Nat) (regs : Regs) {a : Nat} (hodd : a % 2 = 1) (ha : a < 2 ^ 64)
    (hx0 : regs s!"x{0}" = some (.addr (.val ⟨UInt64.ofNat a⟩))) (m : MemoryState) :
    ∃ regsE, execOps T call [MOp.cast s!"v{n + 1}" "ptrtoint" MTy.ptr (MTy.i 64) s!"x{0}",
                 MOp.const s!"c{n + 2}" (MTy.i 64) 1,
                 MOp.binop s!"v{n + 3}" "and" (MTy.i 64) s!"v{n + 1}" s!"c{n + 2}",
                 MOp.icmp s!"v{n + 4}" 0 (MTy.i 64) s!"v{n + 3}" s!"c{n + 2}"] (regs, m) =
        .ok (regsE, m) ∧ regsE s!"v{n + 4}" = some (.int 1 (.val 1#1)) ∧
      ∀ s, (∀ i : Nat, s ≠ s!"v{i}") → (∀ i : Nat, s ≠ s!"c{i}") → regsE s = regs s := by
  have hP : (⟨UInt64.ofNat a⟩ : Pointer).address.toNat = a :=
    UInt64.toNat_ofNat_of_lt (show a < 2 ^ 64 by omega)
  have h' : (⟨UInt64.ofNat a⟩ : Pointer).address.toBitVec.toNat % 2 = 1 := by
    have : (⟨UInt64.ofNat a⟩ : Pointer).address.toBitVec.toNat = a := by simpa using hP
    rw [this]; exact hodd
  have e1 : s!"c{n + 2}" ≠ s!"v{n + 1}" := c_ne_v' _ _
  have e2 : s!"v{n + 1}" ≠ s!"c{n + 2}" := v_ne_c _ _
  have e4 : s!"c{n + 2}" ≠ s!"v{n + 3}" := c_ne_v' _ _
  have e5 : s!"v{n + 1}" ≠ s!"x{0}" := v_ne_x _ _
  simp only [execOps_cons, execOp, castSem, hx0, Interp.bind_ok, Regs.int,
    Regs.set_same, Regs.set_other _ _ e2, Regs.set_other _ _ e4, binopSem, dite_true, LLVM.Ptr.toInt_val]
  have hv : ((LLVM.Int.val (UInt64.ofNat a).toBitVec).and (LLVM.Int.val (BitVec.ofInt 64 1))).icmp
      (LLVM.Int.val (BitVec.ofInt 64 1)) LLVM.IntPred.eq = LLVM.Int.val 1#1 := by
    have h2 : ((UInt64.ofNat a).toBitVec &&& 1#64 == 1#64) = true := by
      rw [lowbit_and]; simpa using h'
    simp only [BitVec.ofInt_ofNat] at h2 ⊢
    simp only [LLVM.Int.and, LLVM.Int.icmp, LLVM.IntPred.eval, Id.run, h2]
    rfl
  refine ⟨_, rfl, by rw [Regs.set_same, hv], fun s hv hc => ?_⟩
  rw [Regs.set_other _ _ (hv _), Regs.set_other _ _ (hv _), Regs.set_other _ _ (hc _),
    Regs.set_other _ _ (hv _)]

/-- **The emitted reuse on a token** (an even address), for every tag and number of fields: the
    header store, then the stores of the fields. -/
theorem reuseLit_inplace (t n : Nat) {a : Nat} (ys : List Pointer) (hn : ys.length = n)
    (ha : a + 8 + 8 * n < 2 ^ 64) (heven : a % 2 = 0) (m : MemoryState) (f : Nat) :
    runFuncCFG T call (f + 2) (reuseLit t n)
        ((RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩) :: ys.map fun q => .addr (.val q)).toArray) m =
      ((({ m with depth := m.depth + 1 } : MemoryState).llvmStore (ptrAt a)
          (.int 64 (.val (BitVec.ofNat 64 (RC.initWord t n (ctorBytes n 0 0))))) >>= fun m₁ =>
        storeWords m₁ (a + 8) ys).map fun m' =>
        (m'.popFrame m.depth, #[.addr (.val ⟨UInt64.ofNat a⟩)])) := by
  have hP : (⟨UInt64.ofNat a⟩ : Pointer).address.toNat = a :=
    UInt64.toNat_ofNat_of_lt (show a < 2 ^ 64 by omega)
  have h' : (⟨UInt64.ofNat a⟩ : Pointer).address.toBitVec.toNat % 2 = 0 := by
    have : (⟨UInt64.ofNat a⟩ : Pointer).address.toBitVec.toNat = a := by simpa using hP
    rw [this]; exact heven
  let vs : List RuntimeValue := RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩) :: ys.map fun q => .addr (.val q)
  have hlen : vs.length = n + 1 := by simp [vs, hn]
  obtain ⟨regs, hb, hget, -⟩ := bindArgs_xs vs 0
  rw [hlen] at hb
  have hx0 : regs s!"x{0}" = some (.addr (.val ⟨UInt64.ofNat a⟩)) := by
    have := hget 0 (by omega); simpa [vs] using this
  have hxs : ∀ i (h : i < ys.length), regs s!"x{i + 1}" = some (.addr (.val ys[i])) := by
    intro i h
    have := hget (i + 1) (by omega)
    simp only [Nat.zero_add] at this
    rw [this]; simp [vs]
  simp only [runFuncCFG, reuseLit]
  rw [hb]
  obtain ⟨regsE, hE, hv4, hkeepE⟩ := reuse_entry (T := T) (call := call) n regs heven (by omega) hx0
    { m with depth := m.depth + 1 }
  have h01 : ((0#1 : BitVec 1) = 1) = False := by decide
  simp only [runFrom, hE, Interp.bind_ok, hv4, h01, ite_false, blockOf, List.find?, String.reduceBEq,
    List.mapM_nil, bindInto, reuseFill, execOps_cons, execOp, Option.pure_def]
  have hxE : regsE s!"x{0}" = some (.addr (.val ⟨UInt64.ofNat a⟩)) := by
    rw [hkeepE _ (fun i => Ne.symm (v_ne_x _ _)) (fun i => Ne.symm (c_ne_x _ _))]; exact hx0
  let regs1 := regsE.set s!"c{n + 5}" (.int 64 (.val (BitVec.ofNat 64 (RC.initWord t n (ctorBytes n 0 0)))))
  have hx1 : regs1 s!"x{0}" = some (.addr (.val ⟨UInt64.ofNat a⟩)) := by
    simp only [regs1]; rw [Regs.set_other _ _ (Ne.symm (c_ne_x _ _))]; exact hxE
  have hW : BitVec.ofInt 64 (reuseHW t n) = BitVec.ofNat 64 (RC.initWord t n (ctorBytes n 0 0)) :=
    BitVec.ofInt_natCast _ _
  have hxs1 : ∀ i (h : i < ys.length), 0 ≤ i → regs1 s!"x{i + 1}" = some (.addr (.val ys[i])) := by
    intro i h _
    simp only [regs1]; rw [Regs.set_other _ _ (Ne.symm (c_ne_x _ _))]
    rw [hkeepE _ (fun i => Ne.symm (v_ne_x _ _)) (fun i => Ne.symm (c_ne_x _ _))]; exact hxs i h
  obtain ⟨regs', hkeep, hrun⟩ := reuse_loop (T := T) (call := call) s!"x{0}" (n + 6) a ys n 0 regs1
    (by omega) (by omega) hx1 (fun i => Ne.symm (a_ne_x _ _)) hxs1
  have hx' : regs' s!"x{0}" = some (.addr (.val ⟨UInt64.ofNat a⟩)) := by
    rw [hkeep _ (fun i => Ne.symm (a_ne_x _ _))]; exact hx1
  have hys : (ys.drop 0).take n = ys := by rw [List.drop_zero, ← hn, List.take_length]
  have hpa : ptrAt a = ⟨UInt64.ofNat a⟩ := rfl
  rw [Regs.set_same, Regs.set_other _ _ (Ne.symm (c_ne_x _ _)), hxE]
  simp only [hW, ← hpa]
  cases h1 : ({ m with depth := m.depth + 1 } : MemoryState).llvmStore (ptrAt a)
      (.int 64 (.val (BitVec.ofNat 64 (RC.initWord t n (ctorBytes n 0 0))))) with
  | ok m₁ =>
    have := hrun m₁
    rw [hys, Nat.mul_zero, Nat.add_zero] at this
    simp only [Interp.bind_ok, Interp.pure_eq]
    rw [this]
    cases h2 : storeWords m₁ (a + 8) ys with
    | ok m' => simp only [Interp.map_ok, Interp.bind_ok, hx', hpa]
    | ub o => simp only [Interp.map_ub, Interp.bind_ub]
    | fail o => simp only [Interp.map_fail, Interp.bind_fail]
  | ub o => simp only [Interp.map_ub, Interp.bind_ub]
  | fail o => simp only [Interp.map_fail, Interp.bind_fail]

theorem o_ne_x (n m : Nat) : s!"o{n}" ≠ s!"x{m}" := pfx_ne (by decide) (by decide) (by decide) _ _
theorem o_ne_a (n m : Nat) : s!"o{n}" ≠ s!"a{m}" := pfx_ne (by decide) (by decide) (by decide) _ _
theorem c_ne_o (n m : Nat) : s!"c{n}" ≠ s!"o{m}" := pfx_ne (by decide) (by decide) (by decide) _ _

/-- **The emitted reuse on a box** (an odd address), for every tag and number of fields: the
    allocation `pg_alloc(8 + 8 n)` (VeIR's allocator, the owned-only model), the header store and the stores
    of the fields into the new object. -/
theorem reuseLit_freshRun (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m) (t n : Nat)
    {w : Nat} (ys : List Pointer) (hn : ys.length = n) (hn256 : n < 256) (hodd : w % 2 = 1)
    (hw : w < 2 ^ 64) (m : MemoryState) (f : Nat) :
    runFuncCFG T call (f + 2) (reuseLit t n)
        ((RuntimeValue.addr (.val ⟨UInt64.ofNat w⟩) :: ys.map fun q => .addr (.val q)).toArray) m =
      (do
        let (m₁, P) ← ({ m with depth := m.depth + 1 } : MemoryState).alloc
          (UInt64.ofNat (ctorBytes n 0 0)) none
        let m₂ ← m₁.llvmStore (ptrAt P.address.toNat)
          (.int 64 (.val (BitVec.ofNat 64 (RC.initWord t n (ctorBytes n 0 0)))))
        let m₃ ← storeWords m₂ (P.address.toNat + 8) ys
        return (m₃.popFrame m.depth, #[RuntimeValue.addr (.val P)])) := by
  let vs : List RuntimeValue := RuntimeValue.addr (.val ⟨UInt64.ofNat w⟩) :: ys.map fun q => .addr (.val q)
  have hlen : vs.length = n + 1 := by simp [vs, hn]
  obtain ⟨regs, hb, hget, -⟩ := bindArgs_xs vs 0
  rw [hlen] at hb
  have hx0 : regs s!"x{0}" = some (.addr (.val ⟨UInt64.ofNat w⟩)) := by
    have := hget 0 (by omega); simpa [vs] using this
  have hxs : ∀ i (h : i < ys.length), regs s!"x{i + 1}" = some (.addr (.val ys[i])) := by
    intro i h
    have := hget (i + 1) (by omega)
    simp only [Nat.zero_add] at this
    rw [this]; simp [vs]
  simp only [runFuncCFG, reuseLit]
  rw [hb]
  obtain ⟨regsE, hE, hv4, hkeepE⟩ := reuse_entry_odd (T := T) (call := call) n regs hodd hw hx0
    { m with depth := m.depth + 1 }
  have h11 : ((1#1 : BitVec 1) = 1) = True := by decide
  simp only [runFrom, hE, Interp.bind_ok, hv4, h11, ite_true, blockOf, List.find?, String.reduceBEq,
    List.mapM_nil, bindInto, reuseFill, execOps_cons, execOp, Option.pure_def, Regs.set_same,
    List.mapM_cons, Option.bind_eq_bind, Option.bind_some, hcall]
  have hB : BitVec.ofInt 64 ((ctorBytes n 0 0 : Nat) : Int) = BitVec.ofNat 64 (ctorBytes n 0 0) :=
    BitVec.ofInt_natCast _ _
  simp only [hB, pgAlloc]
  have hU : ({ toBitVec := BitVec.ofNat 64 (ctorBytes n 0 0) } : UInt64) = UInt64.ofNat (ctorBytes n 0 0) :=
    rfl
  have hW : BitVec.ofInt 64 (reuseHW t n) = BitVec.ofNat 64 (RC.initWord t n (ctorBytes n 0 0)) :=
    BitVec.ofInt_natCast _ _
  rw [hU]
  cases ha : ({ m with depth := m.depth + 1 } : MemoryState).alloc (UInt64.ofNat (ctorBytes n 0 0)) none with
  | ok r =>
    obtain ⟨m₁, P⟩ := r
    have hPP : (⟨UInt64.ofNat P.address.toNat⟩ : Pointer) = P := by
      cases P; simp
    let regs2 := (regsE.set s!"c{2 * n + 6}" (.int 64 (.val (BitVec.ofNat 64 (ctorBytes n 0 0))))).set
      s!"o{2 * n + 7}" (.addr (.val P))
    let regs3 := regs2.set s!"c{2 * n + 8}" (.int 64 (.val (BitVec.ofNat 64 (RC.initWord t n (ctorBytes n 0 0)))))
    have ho3 : regs3 s!"o{2 * n + 7}" = some (.addr (.val ⟨UInt64.ofNat P.address.toNat⟩)) := by
      simp only [regs3, regs2]; rw [Regs.set_other _ _ (Ne.symm (c_ne_o _ _)), Regs.set_same, hPP]
    have hxs3 : ∀ i (h : i < ys.length), 0 ≤ i → regs3 s!"x{i + 1}" = some (.addr (.val ys[i])) := by
      intro i h _
      simp only [regs3, regs2]
      rw [Regs.set_other _ _ (Ne.symm (c_ne_x _ _)), Regs.set_other _ _ (Ne.symm (o_ne_x _ _)),
        Regs.set_other _ _ (Ne.symm (c_ne_x _ _)),
        hkeepE _ (fun i => Ne.symm (v_ne_x _ _)) (fun i => Ne.symm (c_ne_x _ _))]
      exact hxs i h
    have hPlt := (alloc_ok ha).2.1
    have hbn : (UInt64.ofNat (ctorBytes n 0 0)).toNat = ctorBytes n 0 0 :=
      UInt64.toNat_ofNat_of_lt' (by simp only [ctorBytes]; have : UInt64.size = 2 ^ 64 := rfl; omega)
    rw [hbn] at hPlt
    have hcb : ctorBytes n 0 0 = 8 + 8 * n := by simp [ctorBytes]
    obtain ⟨regs', hkeep, hrun⟩ := reuse_loop (T := T) (call := call) s!"o{2 * n + 7}" (2 * n + 9)
      P.address.toNat ys n 0 regs3 (by omega) (by omega) ho3 (fun i => o_ne_a _ _) hxs3
    have ho' : regs' s!"o{2 * n + 7}" = some (.addr (.val P)) := by
      rw [hkeep _ (fun i => o_ne_a _ _), ho3, hPP]
    have hys : (ys.drop 0).take n = ys := by rw [List.drop_zero, ← hn, List.take_length]
    simp only [Interp.bind_ok, Interp.pure_eq, execOps_cons, execOp,
      Regs.set_same, hW]
    rw [Regs.set_other _ _ (Ne.symm (c_ne_o _ _)), Regs.set_same]
    have hpP : ptrAt P.address.toNat = P := hPP
    rw [hpP]
    cases h1 : m₁.llvmStore P
        (.int 64 (.val (BitVec.ofNat 64 (RC.initWord t n (ctorBytes n 0 0))))) with
    | ok m₂ =>
      have := hrun m₂
      rw [hys, Nat.mul_zero, Nat.add_zero] at this
      simp only [h1, Interp.bind_ok]
      rw [this]
      cases h2 : storeWords m₂ (P.address.toNat + 8) ys with
      | ok m₃ => simp only [Interp.map_ok, Interp.bind_ok, ho']
      | ub o => simp only [Interp.map_ub, Interp.bind_ub]
      | fail o => simp only [Interp.map_fail, Interp.bind_fail]
    | ub o => simp only [h1, Interp.bind_ub]
    | fail o => simp only [h1, Interp.bind_fail]
  | ub o => simp only [Interp.bind_ub]
  | fail o => simp only [Interp.bind_fail]

/-- The stores of the emitted reuse of `n` fields are those of `reuse_inplace`. -/
theorem reuseStores_gen {m m₁ m' : MemoryState} {g : CEnt} {t : Nat} (ys : List Pointer)
    (ht : t < 245) (hn : ys.length < 256) (ha : g.a + 8 + 8 * ys.length < 2 ^ 64)
    (h1 : m.llvmStore (ptrAt g.a)
      (.int 64 (.val (BitVec.ofNat 64 (RC.initWord t ys.length (ctorBytes ys.length 0 0))))) = .ok m₁)
    (h2 : storeWords m₁ (g.a + 8) ys = .ok m') :
    ReuseStores m m' g (ys.map (·.address.toNat)) := by
  obtain ⟨hcnt, hoth, htag, hout, ho1, hg1, -⟩ :=
    initStore_bytes (by omega) hn (by omega) h1
  obtain ⟨ho2, hg2, hout2, hfld⟩ := storeWords_spec ys h2 (by omega)
  have hsame2 : SameOutside m₁ m' (g.a + 8) (8 * ys.length) :=
    ⟨ho2, hg2, fun b hb hd => hout2 b hb (by omega)⟩
  have hsame : SameOutside m m' g.a (8 + 8 * (ys.map (·.address.toNat)).length) := by
    refine ⟨ho2.trans ho1, hg2.trans hg1, fun b hb hd => ?_⟩
    simp only [List.length_map] at hd
    rw [hout2 b hb (by omega), hout b hb (by omega)]
  refine ⟨hsame, hcnt.of_sameOutside hsame2 (by omega) (by omega), ⟨t, ht,
    htag.of_sameOutside hsame2 (by omega) (by omega)⟩, by
      simpa using hoth.of_sameOutside hsame2 (by omega) (by omega), fun k hk => ?_⟩
  simp only [List.length_map] at hk
  refine ⟨by simpa using ys[k].address.toNat_lt, fun j hj => ?_⟩
  simp only [leBytes_length] at hj
  have := hfld k hk j hj
  simp only [List.getElem_map]
  rw [this, leBytes_getElem]

/-- **The emitted reuse in place keeps the counting invariant**, for every tag `t < 245` and number
    of fields: on the token `g` of a reset with as many fields, the run writes the object
    `{g with ws := ys}` with count `1`, which joins the heap with the reference of the result; the
    references of the fields move into it. -/
theorem reuseLit_cheap {U G : List CEnt} {m : MemoryState} {Tk : List Nat} {g : CEnt} {t : Nat}
    {ys : List Pointer} (ht : t < 245)
    (h : CHeap U m G (ys.map (·.address.toNat) ++ Tk)) (hgU : g ∈ U) (htok : Token m g)
    (hgG : ∀ e ∈ G, e.a ≠ g.a) (hT0 : Tk.count g.a = 0) (hws : ∀ e ∈ G, g.a ∉ e.ws)
    (hys : g.a ∉ ys.map (·.address.toNat)) (hlen : g.ws.length = ys.length) (f : Nat) :
    OkOrFail (runFuncCFG T call (f + 2) (reuseLit t ys.length)
        ((RuntimeValue.addr (.val ⟨UInt64.ofNat g.a⟩) :: ys.map fun q => .addr (.val q)).toArray) m)
      fun r => r.2 = #[.addr (.val ⟨UInt64.ofNat g.a⟩)] ∧ ∃ m₃, r.1 = m₃.popFrame m.depth ∧
        CHeap (reuseU U g (ys.map (·.address.toNat))) m₃
          ({ g with ws := ys.map (·.address.toNat) } :: G) (g.a :: Tk) := by
  have hlt := htok.lt
  have hsz := htok.size
  have hl256 := htok.len
  rw [hlen] at hlt hsz hl256
  rw [reuseLit_inplace t ys.length ys rfl hlt htok.even m f]
  have hd : CHeap U ({ m with depth := m.depth + 1 } : MemoryState) G
      (ys.map (·.address.toNat) ++ Tk) := h.frame (DFrame.depth [] m _) (by simp) (by simp)
  have htok' : Token ({ m with depth := m.depth + 1 } : MemoryState) g :=
    ⟨htok.even, htok.ne0, htok.lt, htok.len, htok.size, htok.obj, htok.uniq, htok.count, htok.excl⟩
  obtain ⟨o, hoi, hl, -, hob, hos, holt⟩ := htok.obj
  have hlive : ∀ b k, g.a ≤ b → b + k ≤ g.a + 8 + 8 * ys.length →
      LiveHolds ({ m with depth := m.depth + 1 } : MemoryState) b k :=
    fun b k h1 h2 => ⟨o, Array.mem_of_getElem? hoi, hl, by omega, by omega, by omega⟩
  cases h1 : ({ m with depth := m.depth + 1 } : MemoryState).llvmStore (ptrAt g.a)
      (.int 64 (.val (BitVec.ofNat 64 (RC.initWord t ys.length (ctorBytes ys.length 0 0))))) with
  | ok m₁ =>
    simp only [Interp.bind_ok]
    obtain ⟨ho1, -, -, -⟩ := MemoryState.llvmStore_objects h1
    cases h2 : storeWords m₁ (g.a + 8) ys with
    | ok m₃ =>
      have hst := reuseStores_gen ys ht hl256 hlt h1 h2
      exact .inr ⟨_, rfl, rfl, m₃, rfl, reuse_inplace hd hgU htok' hgG hT0 hws hys
        (by simp [hlen]) hst⟩
    | ub o' =>
      exfalso
      have hlv : LiveHolds m₁ (g.a + 8) (8 * ys.length) := by
        obtain ⟨o', ho', hl', hb1, hb2, hb3⟩ := hlive (g.a + 8) (8 * ys.length) (by omega) (by omega)
        exact ⟨o', by rw [ho1]; exact ho', hl', hb1, hb2, hb3⟩
      obtain ⟨m₃, hm₃⟩ := storeWords_ok ys m₁ (g.a + 8) hlv (by omega)
      rw [hm₃] at h2; cases h2
    | fail o' => exact .inl ⟨o', rfl⟩
  | ub o' =>
    exfalso
    obtain ⟨m₁, hm₁⟩ := llvmStore_int_ok (w := 64) (.inr (.inr (.inr rfl)))
      (hlive g.a 8 (Nat.le_refl _) (by omega)) htok.ne0
      (BitVec.ofNat 64 (RC.initWord t ys.length (ctorBytes ys.length 0 0)))
    rw [hm₁] at h1; cases h1
  | fail o' => exact .inl ⟨o', rfl⟩

/-! ## The fresh path of the emitted reuse -/

/-- **The new object of the fresh path**: after the allocation, the store of the counted header
    word and the stores of the fields, the object is new (past every object of `m`) and a counted
    object with count `1` whose fields are the addresses `ys`. -/
theorem freshInit_facts {m m₁ m₂ m₃ : MemoryState} {t : Nat} {ys : List Pointer} {P : Pointer}
    (ha : m.alloc (UInt64.ofNat (ctorBytes ys.length 0 0)) none = .ok (m₁, P))
    (ht : t < 245) (hn : ys.length < 256)
    (h1 : m₁.llvmStore (ptrAt P.address.toNat)
      (.int 64 (.val (BitVec.ofNat 64 (RC.initWord t ys.length (ctorBytes ys.length 0 0))))) = .ok m₂)
    (h2 : storeWords m₂ (P.address.toNat + 8) ys = .ok m₃) :
    NewObj m m₃ ⟨P.address.toNat, ys.map (·.address.toNat), m.objects.size, ctorBytes ys.length 0 0⟩ ∧
      CObj m₃ ⟨P.address.toNat, ys.map (·.address.toNat), m.objects.size, ctorBytes ys.length 0 0⟩ 1 := by
  have hcb : ctorBytes ys.length 0 0 = 8 + 8 * ys.length := by simp [ctorBytes]
  have hbn : (UInt64.ofNat (ctorBytes ys.length 0 0)).toNat = ctorBytes ys.length 0 0 :=
    UInt64.toNat_ofNat_of_lt' (by rw [hcb]; have : UInt64.size = 2 ^ 64 := rfl; omega)
  obtain ⟨hm1, hlt, hpast, h16, h64k⟩ := alloc_ok ha
  rw [hbn] at hlt hm1
  obtain ⟨hc4, hc6, hc7, hout1, ho1, hg1, -⟩ := initStore_bytes (a := P.address.toNat)
    (by omega : t < 256) hn (by omega) h1
  obtain ⟨ho2, hg2, hout2, hfld⟩ := storeWords_spec ys h2 (by omega)
  have hsame2 : SameOutside m₂ m₃ (P.address.toNat + 8) (8 * ys.length) :=
    ⟨ho2, hg2, fun b hb hd => hout2 b hb (by omega)⟩
  have hobj : m₃.objects = m.objects.push
      { base := P.address, size := ctorBytes ys.length 0 0, frame := none } := by
    rw [ho2, ho1, hm1]
  have hlenm : (ys.map (·.address.toNat)).length = ys.length := List.length_map _
  refine ⟨⟨⟨{ base := P.address, size := ctorBytes ys.length 0 0, frame := none }, hobj, rfl, rfl,
    rfl, rfl⟩, rfl, hpast, fun b hb hlt' => ?_, by rw [hg2, hg1, hm1]⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hc4.of_sameOutside hsame2 (by dsimp only; omega) (by dsimp only; omega),
    ⟨t, ht, hc7.of_sameOutside hsame2 (by dsimp only; omega) (by dsimp only; omega)⟩, ?_, ?_, ?_⟩⟩
  · have hlt'' : b < P.address.toNat := hlt'
    rw [hout2 b hb (.inl (by omega)), hout1 b hb (.inl hlt''), hm1]; rfl
  · show P.address.toNat % 2 = 0; omega
  · show P.address.toNat ≠ 0; omega
  · show P.address.toNat + 8 + 8 * (ys.map (·.address.toNat)).length < 2 ^ 64
    rw [hlenm]; omega
  · show (ys.map (·.address.toNat)).length < 256
    rw [hlenm]; exact hn
  · show 8 + 8 * (ys.map (·.address.toNat)).length ≤ ctorBytes ys.length 0 0
    rw [hlenm]; omega
  · refine ⟨{ base := P.address, size := ctorBytes ys.length 0 0, frame := none }, ?_, rfl, rfl, rfl,
      rfl, by show P.address.toNat + ctorBytes ys.length 0 0 < 2 ^ 64; omega⟩
    show m₃.objects[m.objects.size]? = _
    rw [hobj]; simp
  · intro j o hj hb' hf hl hs'
    show j = m.objects.size
    rw [hobj, Array.getElem?_push] at hj
    split at hj
    · assumption
    · have := hpast o (Array.mem_of_getElem? hj)
      have hb'' : o.base.toNat = P.address.toNat := hb'
      omega
  · show BytesVal m₃ (P.address.toNat + 6) 1 (ys.map (·.address.toNat)).length
    rw [hlenm]; exact hc6.of_sameOutside hsame2 (by omega) (by omega)
  · intro k hk
    simp only [List.getElem_map, List.length_map] at hk ⊢
    refine ⟨by simpa using ys[k].address.toNat_lt, fun j hj => ?_⟩
    simp only [leBytes_length] at hj
    rw [hfld k hk j hj, leBytes_getElem]
  · intro j o hj hji _
    show o.base.toNat + o.size ≤ P.address.toNat ∨ _
    rw [hobj, Array.getElem?_push] at hj
    split at hj
    · exact absurd (by assumption) hji
    · exact .inl (by have := hpast o (Array.mem_of_getElem? hj); omega)

/-- **The emitted reuse on a box keeps the counting invariant**, for every tag `t < 245` and number
    of fields: the new object `e` with fields `ys` and count `1` joins the counted heap and the
    universe; the references of the fields move into it, the result holds its reference. -/
theorem reuseLit_fresh_cheap (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m) (t : Nat)
    {w : Nat} {ys : List Pointer} (ht : t < 245) (hn : ys.length < 256) (hodd : w % 2 = 1)
    (hw : w < 2 ^ 64) {U G : List CEnt} {m : MemoryState} {Tk : List Nat}
    (h : CHeap U m G (ys.map (·.address.toNat) ++ Tk))
    (hcl : CClosed G (ys.map (·.address.toNat) ++ Tk)) (f : Nat) :
    OkOrFail (runFuncCFG T call (f + 2) (reuseLit t ys.length)
        ((RuntimeValue.addr (.val ⟨UInt64.ofNat w⟩) :: ys.map fun q => .addr (.val q)).toArray) m)
      fun r => ∃ (m₁ : MemoryState) (e : CEnt), r.1 = m₁.popFrame m.depth ∧
        r.2 = #[.addr (.val ⟨UInt64.ofNat e.a⟩)] ∧
        e.ws = ys.map (·.address.toNat) ∧ CHeap (e :: U) m₁ (e :: G) (e.a :: Tk) ∧
        CClosed (e :: G) (e.a :: Tk) ∧
        total (e :: G) (e.a :: Tk) = total G (ys.map (·.address.toNat) ++ Tk) + 1 := by
  rw [reuseLit_freshRun hcall t ys.length ys rfl hn hodd hw m f]
  have hd : CHeap U ({ m with depth := m.depth + 1 } : MemoryState) G
      (ys.map (·.address.toNat) ++ Tk) := h.frame (DFrame.depth [] m _) (by simp) (by simp)
  have hcb : ctorBytes ys.length 0 0 = 8 + 8 * ys.length := by simp [ctorBytes]
  cases ha : ({ m with depth := m.depth + 1 } : MemoryState).alloc
      (UInt64.ofNat (ctorBytes ys.length 0 0)) none with
  | ok r =>
    obtain ⟨m₁, P⟩ := r
    have hPP : (⟨UInt64.ofNat P.address.toNat⟩ : Pointer) = P := by cases P; simp
    obtain ⟨hm1, hPlt, -, h16, h64k⟩ := alloc_ok ha
    have hbn : (UInt64.ofNat (ctorBytes ys.length 0 0)).toNat = ctorBytes ys.length 0 0 :=
      UInt64.toNat_ofNat_of_lt' (by rw [hcb]; have : UInt64.size = 2 ^ 64 := rfl; omega)
    rw [hbn] at hPlt hm1
    have hlive1 : ∀ b k, P.address.toNat ≤ b → b + k ≤ P.address.toNat + ctorBytes ys.length 0 0 →
        LiveHolds m₁ b k := fun b k hb1 hb2 => by
      rw [hm1]
      exact ⟨_, Array.mem_push_self, rfl, hb1, hb2, hPlt⟩
    simp only [Interp.bind_ok]
    cases h1 : m₁.llvmStore (ptrAt P.address.toNat)
        (.int 64 (.val (BitVec.ofNat 64 (RC.initWord t ys.length (ctorBytes ys.length 0 0))))) with
    | ok m₂ =>
      simp only [Interp.bind_ok]
      obtain ⟨ho1, -, -, -⟩ := MemoryState.llvmStore_objects h1
      cases h2 : storeWords m₂ (P.address.toNat + 8) ys with
      | ok m₃ =>
        obtain ⟨hN, hc⟩ := freshInit_facts ha ht hn h1 h2
        obtain ⟨hch, hcl', htot⟩ := CHeap.alloc hd hcl hN rfl hc
        exact .inr ⟨_, rfl, m₃, _, rfl, by simp only [hPP], rfl, hch, hcl', htot⟩
      | ub o =>
        exfalso
        have hlv : LiveHolds m₂ (P.address.toNat + 8) (8 * ys.length) := by
          obtain ⟨o', ho', hl', hb1, hb2, hb3⟩ := hlive1 (P.address.toNat + 8) (8 * ys.length)
            (by omega) (by omega)
          exact ⟨o', by rw [ho1]; exact ho', hl', hb1, hb2, hb3⟩
        obtain ⟨m₃, hm₃⟩ := storeWords_ok ys m₂ (P.address.toNat + 8) hlv (by omega)
        rw [hm₃] at h2; cases h2
      | fail o => exact .inl ⟨o, rfl⟩
    | ub o =>
      exfalso
      obtain ⟨m₂, hm₂⟩ := llvmStore_int_ok (w := 64) (.inr (.inr (.inr rfl)))
        (hlive1 P.address.toNat 8 (Nat.le_refl _) (by omega)) (by omega)
        (BitVec.ofNat 64 (RC.initWord t ys.length (ctorBytes ys.length 0 0)))
      rw [hm₂] at h1; cases h1
    | fail o => exact .inl ⟨o, rfl⟩
  | ub o =>
    exfalso
    unfold MemoryState.alloc at ha
    dsimp only at ha
    split at ha <;> cases ha
  | fail o => exact .inl ⟨o, rfl⟩

/-! ## The literal of the emitted masked reset with every field projected -/

/-- The increment of the `k`-th field in the shared path of `_rcb_resetm.n.M`. -/
def resetIncOps (k : Nat) : List MOp :=
  [MOp.gep s!"a{6 + 3 * k}" "x0" ((8 + 8 * k : Nat) : Int),
   MOp.load s!"v{7 + 3 * k}" MTy.ptr s!"a{6 + 3 * k}",
   MOp.call s!"v{8 + 3 * k}" MTy.ptr "pg_inc" [(s!"v{7 + 3 * k}", MTy.ptr)]]

/-- The emitted `_rcb_resetm.n.(2^n-1)(x0)`: the masked reset of a constructor with `n` object
    fields, all of them projected. -/
def resetMLit (n : Nat) : MFunc :=
  { name := mangle (nameStr (RCB.resetMName n (2 ^ n - 1))), params := [MTy.ptr], ret := MTy.ptr,
    blocks := [
      { label := "entry", args := [("x0", MTy.ptr)],
        ops := #[MOp.load "v1" (MTy.i 32) "x0", MOp.const "c2" (MTy.i 32) 1,
                 MOp.icmp "v3" 0 (MTy.i 32) "v1" "c2"],
        term := MTerm.condBr "v3" "uniq" [] "shared" [] },
      { label := "uniq", args := [],
        ops := #[MOp.const "c4" (MTy.i 8) 0, MOp.gep "a5" "x0" 6, MOp.store "c4" (MTy.i 8) "a5"],
        term := MTerm.ret ("x0", MTy.ptr) },
      { label := "shared", args := [],
        ops := ((List.range' 0 n).flatMap resetIncOps ++
          [MOp.call s!"v{6 + 3 * n}" MTy.ptr "pg_dec" [("x0", MTy.ptr)],
           MOp.const s!"c{7 + 3 * n}" (MTy.i 64) 1,
           MOp.cast s!"v{8 + 3 * n}" "inttoptr" (MTy.i 64) MTy.ptr s!"c{7 + 3 * n}"]).toArray,
        term := MTerm.ret (s!"v{8 + 3 * n}", MTy.ptr) }] }

-- The emitter's output is the literal, for the field counts `n ≤ 8`.
#guard (List.range 9).all fun n =>
  match resetMFn { decl? := fun _ => none, prim? := fun _ => none } n (2 ^ n - 1) with
  | .ok f => f == resetMLit n | .error _ => false

/-- **The emitted masked reset on an object of count `1`**, every field projected, for every number
    of fields: the store of `m_other := 0`, and the object returned. -/
theorem resetMLit_unique {sg : IntegerType.Signedness} (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    (n : Nat) {a : Nat} (ha : a + 6 < 2 ^ 64) (h0 : a ≠ 0) (m : MemoryState) (f : Nat)
    (hs : ScalarAt m a 4 1) :
    runFuncCFG T call (f + 2) (resetMLit n) #[.addr (.val ⟨UInt64.ofNat a⟩)] m =
      ((({ m with depth := m.depth + 1 } : MemoryState).llvmStore (ptrAt (a + 6))
          (.int 8 (.val 0#8))).map fun m' =>
        (m'.popFrame m.depth, #[.addr (.val ⟨UInt64.ofNat a⟩)])) := by
  have hP : (⟨UInt64.ofNat a⟩ : Pointer).address.toNat = a :=
    UInt64.toNat_ofNat_of_lt (show a < 2 ^ 64 by omega)
  have hL := load_depth_i32' hT (a := ⟨UInt64.ofNat a⟩) (m := m) (w := 1)
    (by rw [hP]; exact h0) (by rw [hP]; exact hs)
  have hg := ptr_add6 ha
  cases hst : ({ m with depth := m.depth + 1 } : MemoryState).llvmStore (ptrAt (a + 6))
      (.int 8 (.val 0#8)) with
  | ok m' =>
    simp [runFuncCFG, resetMLit, runFrom, execOps, execOp, regs_set_apply, Regs.int,
      LLVM.IntPred.fromNat, blockOf, bindInto, bindArgs, LLVM.Int.icmp, LLVM.IntPred.eval, Id.run, hL,
      hg, hst, Interp.map]
  | ub o =>
    simp [runFuncCFG, resetMLit, runFrom, execOps, execOp, regs_set_apply, Regs.int,
      LLVM.IntPred.fromNat, blockOf, bindInto, bindArgs, LLVM.Int.icmp, LLVM.IntPred.eval, Id.run, hL,
      hg, hst, Interp.map]
  | fail o =>
    simp [runFuncCFG, resetMLit, runFrom, execOps, execOp, regs_set_apply, Regs.int,
      LLVM.IntPred.fromNat, blockOf, bindInto, bindArgs, LLVM.Int.icmp, LLVM.IntPred.eval, Id.run, hL,
      hg, hst, Interp.map]

/-- **The emitted masked reset keeps the counting invariant** on a unique object, every field
    projected, for every number of fields: the object leaves the heap, its fields are held outside,
    its memory is the token. -/
theorem resetMLit_cheap {sg : IntegerType.Signedness} (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    (n : Nat) {U s t : List CEnt} {m : MemoryState} {Tk : List Nat} {g : CEnt}
    (h : CHeap U m (s ++ g :: t) (g.a :: Tk)) (h1 : refs (s ++ g :: t) (g.a :: Tk) g.a = 1)
    {tg : Nat} (htg : BytesVal m (g.a + 7) 1 tg) (h245 : tg ≠ 245)
    (f : Nat) :
    OkOrFail (runFuncCFG T call (f + 2) (resetMLit n) #[.addr (.val ⟨UInt64.ofNat g.a⟩)] m)
      fun r => r.2 = #[.addr (.val ⟨UInt64.ofNat g.a⟩)] ∧ ∃ m₁, r.1 = m₁.popFrame m.depth ∧
        CHeap U m₁ (s ++ t) (g.ws ++ Tk) ∧ Token m₁ g := by
  have hgG : g ∈ s ++ g :: t := by simp
  have hc : CObj m g 1 := ((h1 ▸ h.obj g hgG : CAny m g 1)).cObj_of_tag htg h245
  have hlt := hc.lt
  have hsz := hc.size
  have hs1 : ScalarAt m g.a 4 1 := hc.obj.scalarAt (Nat.le_refl _) (by omega) hc.count
  rw [resetMLit_unique hT n (by omega) hc.ne0 m f hs1]
  have hd : CHeap U ({ m with depth := m.depth + 1 } : MemoryState) (s ++ g :: t) (g.a :: Tk) :=
    h.frame (DFrame.depth [] m _) (by simp) (by simp)
  cases hst : ({ m with depth := m.depth + 1 } : MemoryState).llvmStore (ptrAt (g.a + 6))
      (.int 8 (.val 0#8)) with
  | ok m₁ =>
    have hso := sameOutside_llvmStore hst (by omega) (by omega)
    obtain ⟨hc', htok, -⟩ := reset_unique hd h1 htg h245 hso
    exact .inr ⟨_, rfl, rfl, m₁, rfl, hc', htok⟩
  | ub o =>
    exfalso
    obtain ⟨o', hoi, hl, -, hob, hos, holt⟩ := hc.obj
    obtain ⟨m', hm'⟩ := llvmStore_int_ok (m := ({ m with depth := m.depth + 1 } : MemoryState))
      (a := g.a + 6) (w := 8) (.inl rfl)
      ⟨o', Array.mem_of_getElem? hoi, hl, by omega, by omega, by omega⟩ (by omega) 0#8
    rw [hm'] at hst; cases hst
  | fail o => exact .inl ⟨o, rfl⟩

/-! ## The shared path of the emitted masked reset -/

theorem x0_eq : ("x0" : String) = "x" ++ "0" := by decide
theorem v_ne_x0 (n : Nat) : s!"v{n}" ≠ "x0" := by
  rw [x0_eq]; exact pfx_ne (by decide) (by decide) (by decide) _ _
theorem a_ne_x0 (n : Nat) : s!"a{n}" ≠ "x0" := by
  rw [x0_eq]; exact pfx_ne (by decide) (by decide) (by decide) _ _
theorem c_ne_x0 (n : Nat) : s!"c{n}" ≠ "x0" := by
  rw [x0_eq]; exact pfx_ne (by decide) (by decide) (by decide) _ _

theorem CClosed.cons_field {G : List CEnt} {L : List Nat} {g : CEnt} {p : Nat} (hcl : CClosed G L)
    (hg : g ∈ G) (hp : p ∈ g.ws) : CClosed G (p :: L) := by
  intro q hq
  rcases List.mem_append.mp hq with hq | hq
  · rcases List.mem_cons.mp hq with rfl | hq
    · exact hcl q (List.mem_append_right _ (List.mem_flatMap.mpr ⟨g, hg, hp⟩))
    · exact hcl q (List.mem_append_left _ hq)
  · exact hcl q (List.mem_append_right _ hq)

theorem total_cons (G : List CEnt) (L : List Nat) (p : Nat) : total G (p :: L) = total G L + 1 := by
  simp only [total, List.length_cons]; omega

/-- **The increments of the shared path** from field `s` on: each field `g.ws[k]` is loaded and
    `pg_inc` adds a reference to it; the references held outside grow by the fields. -/
theorem reset_inc_loop {sg : IntegerType.Signedness} (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hinc : ∀ args m, call (sym "pg_inc") args m = runFuncCFG T call (fi + 4) incFnLit args m)
    {U G : List CEnt} {g : CEnt} (hg : g ∈ G) (Tk : List Nat) {tg : Nat} (h245 : tg ≠ 245) :
    ∀ (n s : Nat) (regs : Regs) (m : MemoryState), s + n ≤ g.ws.length →
      regs "x0" = some (.addr (.val ⟨UInt64.ofNat g.a⟩)) →
      CHeap U m G ((g.ws.take s).reverse ++ Tk) → BytesVal m (g.a + 7) 1 tg →
      CClosed G ((g.ws.take s).reverse ++ Tk) →
      total G ((g.ws.take s).reverse ++ Tk) + n < 2 ^ 32 →
      OkOrFail (execOps T call ((List.range' s n).flatMap resetIncOps) (regs, m)) fun r =>
        r.1 "x0" = regs "x0" ∧ CHeap U r.2 G ((g.ws.take (s + n)).reverse ++ Tk) ∧
          CClosed G ((g.ws.take (s + n)).reverse ++ Tk) ∧
          total G ((g.ws.take (s + n)).reverse ++ Tk) < 2 ^ 32
  | 0, s, regs, m, _, _, h, _, hcl, hb => by
    simp only [List.range'_zero, List.flatMap_nil, execOps_nil, Nat.add_zero]
    exact .ok ⟨rfl, h, hcl, by omega⟩
  | n + 1, s, regs, m, hl, hx, h, htg, hcl, hb => by
    have hsl : s < g.ws.length := by omega
    have hc := (h.obj g hg).cObj_of_tag htg h245
    have hlt := hc.lt
    have hsz := hc.size
    have hk : g.a + 8 + 8 * s + 8 ≤ g.a + g.s := by omega
    have hw : WordAt m (g.a + 8 + 8 * s) g.ws[s] :=
      hc.obj.scalarAt (by omega) hk (hc.fields s hsl)
    have hwl : g.ws[s] < 2 ^ 64 := hw.1
    have hL := llvmLoad_ptr_of_wordAt hw (by omega) hTp
    have hg' := gep_field g.a s (by omega)
    have hp : g.ws[s] ∈ (g.ws.take s).reverse ++ Tk ++ G.flatMap CEnt.ws :=
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨g, hg, List.getElem_mem hsl⟩)
    obtain ⟨m', hcall, hch', hfr⟩ := incCall_spec hT fi hinc h hcl (.inr hp) (by omega) hwl
    rw [hinc] at hcall
    have htake : (g.ws.take (s + 1)).reverse ++ Tk = g.ws[s] :: ((g.ws.take s).reverse ++ Tk) := by
      rw [List.take_succ_eq_append_getElem hsl, List.reverse_append]; rfl
    let regs1 := ((regs.set s!"a{6 + 3 * s}" (.addr (.val (ptrAt (g.a + 8 + 8 * s))))).set
      s!"v{7 + 3 * s}" (.addr (.val ⟨UInt64.ofNat g.ws[s]⟩))).set s!"v{8 + 3 * s}"
        (.addr (.val ⟨UInt64.ofNat g.ws[s]⟩))
    have hx1 : regs1 "x0" = regs "x0" := by
      simp only [regs1]
      rw [Regs.set_other _ _ (Ne.symm (v_ne_x0 _)), Regs.set_other _ _ (Ne.symm (v_ne_x0 _)),
        Regs.set_other _ _ (Ne.symm (a_ne_x0 _))]
    have hstep : execOps T call (resetIncOps s) (regs, m) = .ok (regs1, m') := by
      have e1 : s!"v{7 + 3 * s}" ≠ s!"a{6 + 3 * s}" := v_ne_a _ _
      simp only [resetIncOps, execOps_cons, execOp, hx, hg', Interp.bind_ok,
        Regs.set_same, List.mapM_cons, List.mapM_nil, Option.pure_def,
        hL, Interp.pure_eq]
      rw [← hinc] at hcall
      simp only [
        Option.bind_eq_bind, Option.bind_some]
      rw [hcall]
      rfl
    rw [List.range'_succ, List.flatMap_cons, execOps_append, hstep, Interp.bind_ok]
    have hx1' : regs1 "x0" = some (.addr (.val ⟨UInt64.ofNat g.a⟩)) := hx1.trans hx
    rw [← htake] at hch'
    have hcl' : CClosed G ((g.ws.take (s + 1)).reverse ++ Tk) := by
      rw [htake]; exact hcl.cons_field hg (List.getElem_mem hsl)
    have hb' : total G ((g.ws.take (s + 1)).reverse ++ Tk) + n < 2 ^ 32 := by
      rw [htake, total_cons]; omega
    refine (reset_inc_loop hT hTp fi hinc hg Tk h245 n (s + 1) regs1 m' (by omega) hx1'
      hch' (h.tag_frame hg hfr htg) hcl' hb').mono ?_
    rintro r ⟨h1, h2, h3, h4⟩
    rw [show s + 1 + n = s + (n + 1) by omega] at h2 h3 h4
    exact ⟨h1.trans hx1, h2, h3, h4⟩

/-- The end of the shared path: `pg_dec` of the object, then the box `0`. -/
theorem reset_tail {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) {sg16 : IntegerType.Signedness}
    (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩) {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fd : Nat)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fd + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    (n : Nat) {U G : List CEnt} {L : List Nat} {a : Nat} {regs : Regs} {m : MemoryState}
    (hx : regs "x0" = some (.addr (.val ⟨UInt64.ofNat a⟩))) (h : CHeap U m G (a :: L))
    (ha : a < 2 ^ 64) :
    OkOrFail (execOps T call
        [MOp.call s!"v{6 + 3 * n}" MTy.ptr "pg_dec" [("x0", MTy.ptr)],
         MOp.const s!"c{7 + 3 * n}" (MTy.i 64) 1,
         MOp.cast s!"v{8 + 3 * n}" "inttoptr" (MTy.i 64) MTy.ptr s!"c{7 + 3 * n}"] (regs, m))
      fun r => r.1 s!"v{8 + 3 * n}" = some (.addr (.val (ptrAt 1))) ∧
        ∃ G', G'.Sublist G ∧ CHeap U r.2 G' L := by
  have hd := decCall_spec hT8 hT hT16 hTp fd hdec hfree h ha
  have hpf : ∀ mm : MemoryState, mm.ptrFromInt (.val (BitVec.ofInt 64 1)) = .val (ptrAt 1) :=
    fun mm => by simpa using ptrFromInt_ofInt mm (a := 1) (by decide)
  simp only [execOps_cons, execOp, hx, List.mapM_cons, List.mapM_nil, Option.pure_def,
    Option.bind_eq_bind, Option.bind_some]
  have e1 : s!"v{8 + 3 * n}" ≠ s!"v{6 + 3 * n}" := v_ne_v (by omega)
  refine OkOrFail.bind (OkOrFail.bind hd (R := fun s : Regs × MemoryState =>
      s.1 = regs.set s!"v{6 + 3 * n}" (.addr (.val ⟨UInt64.ofNat a⟩)) ∧
        ∃ G', G'.Sublist G ∧ CHeap U s.2 G' L) fun r hr => ?_) fun st hst => ?_
  · obtain ⟨hr2, G', hsub, hch, -⟩ := hr
    rw [hr2]
    exact OkOrFail.ok ⟨rfl, G', hsub, hch⟩
  · obtain ⟨hreg, G', hsub, hch⟩ := hst
    obtain ⟨regs2, m2⟩ := st
    simp only at hreg hch
    subst hreg
    simp only [execOps_cons, execOps_nil, execOp, Regs.set_same, castSem, dite_true, hpf,
      Interp.bind_ok]
    exact OkOrFail.ok ⟨Regs.set_same _ _ _, G', hsub, hch⟩

/-- **The emitted masked reset on a shared object**, every field projected, for every number of
    fields: the fields gain a reference each, the object loses one (`pg_dec`, which may free
    objects), and the result is the box `0`. -/
theorem resetMLit_shared {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) {sg16 : IntegerType.Signedness}
    (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩) {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi fd : Nat)
    (hinc : ∀ args m, call (sym "pg_inc") args m = runFuncCFG T call (fi + 4) incFnLit args m)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fd + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    (n : Nat) {U G : List CEnt} {m : MemoryState} {Tk : List Nat} {g : CEnt}
    (h : CHeap U m G (g.a :: Tk)) (hg : g ∈ G) (hcl : CClosed G (g.a :: Tk))
    {tg : Nat} (htg : BytesVal m (g.a + 7) 1 tg) (h245 : tg ≠ 245)
    (hb : total G (g.a :: Tk) + n < 2 ^ 32) (hn : g.ws.length = n)
    (h2 : refs G (g.a :: Tk) g.a ≠ 1) (f : Nat) :
    OkOrFail (runFuncCFG T call (f + 2) (resetMLit n) #[.addr (.val ⟨UInt64.ofNat g.a⟩)] m)
      fun r => r.2 = #[.addr (.val (ptrAt 1))] ∧ ∃ m₁ G', r.1 = m₁.popFrame m.depth ∧
        G'.Sublist G ∧ CHeap U m₁ G' (g.ws ++ Tk) := by
  have hc := (h.obj g hg).cObj_of_tag htg h245
  have hlt := hc.lt
  have hsz := hc.size
  have hs1 : ScalarAt m g.a 4 (refs G (g.a :: Tk) g.a) :=
    hc.obj.scalarAt (Nat.le_refl _) (by omega) hc.count
  have hP : (⟨UInt64.ofNat g.a⟩ : Pointer).address.toNat = g.a :=
    UInt64.toNat_ofNat_of_lt (show g.a < 2 ^ 64 by omega)
  have hL := load_depth_i32' hT (a := ⟨UInt64.ofNat g.a⟩) (m := m)
    (by rw [hP]; exact hc.ne0) (by rw [hP]; exact hs1)
  have hr32 : refs G (g.a :: Tk) g.a < 2 ^ 32 := hs1.1
  have hd : CHeap U ({ m with depth := m.depth + 1 } : MemoryState) G (g.a :: Tk) :=
    h.frame (DFrame.depth [] m _) (by simp) (by simp)
  simp only [runFuncCFG, resetMLit, bindArgs, Option.map, runFrom,
    execOps_cons, execOp, Regs.set_same, hL, Interp.bind_ok, Interp.pure_eq]
  have hicmp : (LLVM.Int.val (BitVec.ofNat 32 (refs G (g.a :: Tk) g.a))).icmp
      (LLVM.Int.val (BitVec.ofInt 32 1)) LLVM.IntPred.eq = LLVM.Int.val 0#1 := by
    have hne : BitVec.ofNat 32 (refs G (g.a :: Tk) g.a) ≠ BitVec.ofInt 32 1 := by
      intro he
      have := congrArg BitVec.toNat he
      simp only [BitVec.toNat_ofNat, BitVec.ofInt_ofNat] at this
      rw [Nat.mod_eq_of_lt hr32] at this
      exact h2 (by simpa using this)
    have hbf : (BitVec.ofNat 32 (refs G (g.a :: Tk) g.a) == BitVec.ofInt 32 1) = false := by
      simpa using hne
    simp only [LLVM.Int.icmp, LLVM.IntPred.eval, Id.run, hbf]
    rfl
  have h01 : ((0#1 : BitVec 1) = 1) = False := by decide
  simp only [Regs.int, regs_set_apply, String.reduceEq, ↓reduceIte, ↓reduceDIte, LLVM.IntPred.fromNat,
    hicmp, h01, blockOf, List.find?, String.reduceBEq, List.mapM_nil, Option.pure_def, bindInto,
    Interp.bind_ok, execOps_nil]
  rw [execOps_append]
  have h0 : CHeap U ({ m with depth := m.depth + 1 } : MemoryState) G
      ((g.ws.take 0).reverse ++ (g.a :: Tk)) := by simpa using hd
  have hcl0 : CClosed G ((g.ws.take 0).reverse ++ (g.a :: Tk)) := by simpa using hcl
  have hb0 : total G ((g.ws.take 0).reverse ++ (g.a :: Tk)) + n < 2 ^ 32 := by simpa using hb
  let regsS : Regs := (((Regs.set (fun _ => none) "x0" (.addr (.val ⟨UInt64.ofNat g.a⟩))).set "v1"
    (.int 32 (.val (BitVec.ofNat 32 (refs G (g.a :: Tk) g.a))))).set "c2"
      (.int 32 (.val (BitVec.ofInt 32 1)))).set "v3" (.int 1 (.val 0#1))
  have hxS : regsS "x0" = some (.addr (.val ⟨UInt64.ofNat g.a⟩)) := by simp [regsS, regs_set_apply]
  have hloop := reset_inc_loop (call := call) hT hTp fi hinc hg (g.a :: Tk) h245 n 0 regsS
    ({ m with depth := m.depth + 1 } : MemoryState) (by omega) hxS h0 htg hcl0 hb0
  have hwn : g.ws.take (0 + n) = g.ws := by rw [Nat.zero_add, ← hn, List.take_length]
  refine OkOrFail.bind (Q := fun p : RuntimeValue × MemoryState => p.1 = .addr (.val (ptrAt 1)) ∧
      ∃ G', G'.Sublist G ∧ CHeap U p.2 G' (g.ws ++ Tk)) ?_ ?_
  · refine OkOrFail.bind (Q := fun st : Regs × MemoryState =>
        st.1 s!"v{8 + 3 * n}" = some (.addr (.val (ptrAt 1))) ∧
          ∃ G', G'.Sublist G ∧ CHeap U st.2 G' (g.ws ++ Tk)) ?_ ?_
    · refine OkOrFail.bind hloop ?_
      rintro ⟨regs', m'⟩ ⟨hx', hch', -, -⟩
      simp only at hx' hch'
      rw [hwn] at hch'
      have hch'' : CHeap U m' G (g.a :: (g.ws.reverse ++ Tk)) := hch'.perm List.perm_middle
      refine (reset_tail hT8 hT hT16 hTp fd hdec hfree n (hx'.trans hxS) hch''
        (by omega)).mono ?_
      rintro ⟨regs2, m2⟩ ⟨hv, G', hsub, hch2⟩
      exact ⟨hv, G', hsub, hch2.perm ((List.reverse_perm _).append_right _)⟩
    · rintro ⟨regs2, m2⟩ ⟨hv, G', hsub, hch2⟩
      simp only at hv hch2 ⊢
      rw [hv]
      exact OkOrFail.ok ⟨rfl, G', hsub, hch2⟩
  · rintro ⟨rv, m2⟩ ⟨hv, G', hsub, hch2⟩
    simp only at hv hch2
    subst hv
    exact OkOrFail.ok ⟨rfl, m2, G', rfl, hsub, hch2⟩

/-! ## The emitted masked reset for every mask -/

/-- The field operations of a path of `_rcb_resetm.n.M`: for each `k` of `ks` with
    `M.testBit k = b`, `a{c} = x0 + 8 + 8 k; v{c+1} = load a{c}; v{c+2} = f(v{c+1})`. -/
def rmOps (f : String) (b : Bool) (M : Nat) : List Nat → Nat → List MOp
  | [], _ => []
  | k :: ks, c =>
    if M.testBit k = b then
      [MOp.gep s!"a{c}" "x0" ((8 + 8 * k : Nat) : Int), MOp.load s!"v{c + 1}" MTy.ptr s!"a{c}",
       MOp.call s!"v{c + 2}" MTy.ptr f [(s!"v{c + 1}", MTy.ptr)]] ++ rmOps f b M ks (c + 3)
    else rmOps f b M ks c

/-- The name counter after `rmOps`. -/
def rmNext (b : Bool) (M : Nat) : List Nat → Nat → Nat
  | [], c => c
  | k :: ks, c => if M.testBit k = b then rmNext b M ks (c + 3) else rmNext b M ks c

/-- The emitted `_rcb_resetm.n.M` (named `name`) for every mask `M`: the unique path decrements the
    fields outside `M`, the shared path increments those in `M`. -/
def resetMLitG (name : String) (n M : Nat) : MFunc :=
  let cu := rmNext false M (List.range n) 4
  let cs := rmNext true M (List.range n) (cu + 2)
  { name, params := [MTy.ptr], ret := MTy.ptr,
    blocks := [
      { label := "entry", args := [("x0", MTy.ptr)],
        ops := #[MOp.load "v1" (MTy.i 32) "x0", MOp.const "c2" (MTy.i 32) 1,
                 MOp.icmp "v3" 0 (MTy.i 32) "v1" "c2"],
        term := MTerm.condBr "v3" "uniq" [] "shared" [] },
      { label := "uniq", args := [],
        ops := (rmOps "pg_dec" false M (List.range n) 4 ++
          [MOp.const s!"c{cu}" (MTy.i 8) 0, MOp.gep s!"a{cu + 1}" "x0" 6,
           MOp.store s!"c{cu}" (MTy.i 8) s!"a{cu + 1}"]).toArray,
        term := MTerm.ret ("x0", MTy.ptr) },
      { label := "shared", args := [],
        ops := (rmOps "pg_inc" true M (List.range n) (cu + 2) ++
          [MOp.call s!"v{cs}" MTy.ptr "pg_dec" [("x0", MTy.ptr)],
           MOp.const s!"c{cs + 1}" (MTy.i 64) 1,
           MOp.cast s!"v{cs + 2}" "inttoptr" (MTy.i 64) MTy.ptr s!"c{cs + 1}"]).toArray,
        term := MTerm.ret (s!"v{cs + 2}", MTy.ptr) }] }

-- The emitter's output is the literal: the masked reset for `n ≤ 5` and every mask `M < 2 ^ n`, and
-- 6c8e09c's unmasked reset `resetFn` (the mask `0`) for `n ≤ 8`.
#guard (List.range 6).all fun n => (List.range (2 ^ n)).all fun M =>
  match resetMFn { decl? := fun _ => none, prim? := fun _ => none } n M with
  | .ok f => f == resetMLitG (mangle (nameStr (RCB.resetMName n M))) n M | .error _ => false
#guard (List.range 9).all fun n =>
  match resetFn { decl? := fun _ => none, prim? := fun _ => none } n with
  | .ok f => f == resetMLitG (mangle (nameStr (RCB.resetName n))) n 0 | .error _ => false

/-! ## The token across the decrements of the unique path -/

/-- The fields of `g` in memory. -/
def FieldsAt (m : MemoryState) (g : CEnt) : Prop :=
  ∀ k (h : k < g.ws.length), BytesVal m (g.a + 8 + 8 * k) 8 g.ws[k]

theorem BytesVal.dframe {G : List CEnt} {m m' : MemoryState} {b k v : Nat} (hv : BytesVal m b k v)
    (hf : DFrame G m m') (hk : b + k ≤ 2 ^ 64) (hb : ∀ e ∈ G, b + k ≤ e.a ∨ e.a + 4 ≤ b) :
    BytesVal m' b k v := by
  refine ⟨hv.1, fun j hj => ?_⟩
  simp only [leBytes_length] at hj
  rw [hf.bytes (b + j) (by omega) (fun e he => by rcases hb e he with h | h <;> omega)]
  exact hv.2 j (by simpa using hj)

/-- The disjointness of the token `g` from the objects `G` of the heap. -/
def TokDisj (G : List CEnt) (g : CEnt) : Prop :=
  ∀ e ∈ G, e.i ≠ g.i ∧ (e.a + e.s ≤ g.a ∨ g.a + g.s ≤ e.a) ∧ 8 ≤ e.s

theorem TokDisj.sublist {G G' : List CEnt} {g : CEnt} (h : TokDisj G g) (hs : G'.Sublist G) :
    TokDisj G' g := fun e he => h e (hs.subset he)

theorem tokDisj_of_cheap {U G : List CEnt} {m : MemoryState} {T : List Nat} {g : CEnt}
    (h : CHeap U m G T) (hgU : g ∈ U) (hne : ∀ e ∈ G, e.a ≠ g.a) : TokDisj G g := fun e he =>
  have hd := h.udisj.disj e (h.sub e he) g hgU (hne e he)
  ⟨hd.1, hd.2, h.udisj.size e (h.sub e he)⟩

theorem Token.dframe {G : List CEnt} {m m' : MemoryState} {g : CEnt} (ht : Token m g)
    (hf : DFrame G m m') (hd : TokDisj G g) : Token m' g := by
  have hlt := ht.lt
  have hsz := ht.size
  obtain ⟨o, hoi, hl, hf0, hob, hos, holt⟩ := ht.obj
  have hgi : ∀ e ∈ G, g.i ≠ e.i := fun e he => Ne.symm (hd e he).1
  have hback : ∀ (j : Nat) (o' : MemoryObject), m'.objects[j]? = some o' → ∃ o₀ : MemoryObject,
      m.objects[j]? = some o₀ ∧ o₀.base = o'.base ∧ o₀.size = o'.size ∧ o₀.frame = o'.frame ∧
        (o'.live = true → o₀.live = true) := by
    intro j o' hj
    have hjl : j < m.objects.size := by
      rw [← hf.size]; exact (Array.getElem?_eq_some_iff.mp hj).1
    obtain ⟨o₀, ho₀⟩ : ∃ o₀, m.objects[j]? = some o₀ := ⟨_, Array.getElem?_eq_getElem hjl⟩
    obtain ⟨o'', ho'', hb, hs, hfr, hlv⟩ := hf.kill j o₀ ho₀
    rw [hj] at ho''; cases ho''
    exact ⟨o₀, ho₀, hb.symm, hs.symm, hfr.symm, hlv⟩
  refine ⟨ht.even, ht.ne0, ht.lt, ht.len, ht.size,
    ⟨o, hf.objs g.i o hoi hf0 hgi, hl, hf0, hob, hos, holt⟩, fun j o' hj hb hfr hlv hsz' => ?_,
    ht.count.dframe hf (by omega) (fun e he => by have := (hd e he).2.1; have := (hd e he).2.2; omega),
    fun j o' hj hji hsz' => ?_⟩
  · obtain ⟨o₀, ho₀, hb₀, hs₀, hf₀, hl₀⟩ := hback j o' hj
    exact ht.uniq j o₀ ho₀ (by rw [hb₀]; exact hb) (by rw [hf₀]; exact hfr) (hl₀ hlv) (by omega)
  · obtain ⟨o₀, ho₀, hb₀, hs₀, -, -⟩ := hback j o' hj
    have := ht.excl j o₀ ho₀ hji (by omega)
    rw [hb₀, hs₀] at this
    exact this

theorem FieldsAt.dframe {G : List CEnt} {m m' : MemoryState} {g : CEnt} (hfa : FieldsAt m g)
    (ht : Token m g) (hf : DFrame G m m') (hd : TokDisj G g) : FieldsAt m' g := by
  have hlt := ht.lt
  have hsz := ht.size
  intro k hk
  exact (hfa k hk).dframe hf (by omega) (fun e he => by
    have := (hd e he).2.1; have := (hd e he).2.2; omega)

/-- The fields `g.ws[k]`, `k ∈ ks`, with `M.testBit k = b`. -/
def selK (g : CEnt) (M : Nat) (b : Bool) (ks : List Nat) : List Nat :=
  ks.filterMap fun k => if M.testBit k = b then g.ws[k]? else none

theorem selK_perm (g : CEnt) (M : Nat) : ∀ ks : List Nat,
    (selK g M false ks ++ selK g M true ks).Perm (ks.filterMap fun k => g.ws[k]?)
  | [] => by simp [selK]
  | k :: ks => by
    have ih := selK_perm g M ks
    simp only [selK] at ih ⊢
    cases hb : M.testBit k <;> cases hw : g.ws[k]? <;>
      simp only [List.filterMap_cons, hb, hw, ite_true, ite_false, Bool.false_eq_true,
        List.cons_append, reduceCtorEq] <;>
      first
        | exact ih
        | exact ih.cons _
        | exact (List.perm_middle.trans (ih.cons _))

theorem range_filterMap_getElem? {α : Type} : ∀ ws : List α,
    ((List.range ws.length).filterMap fun k => ws[k]?) = ws
  | [] => rfl
  | x :: ws => by
    rw [List.length_cons, List.range_succ_eq_map, List.filterMap_cons, List.filterMap_map]
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Function.comp_def]
    rw [range_filterMap_getElem? ws]

theorem ws_perm_selK (g : CEnt) (M : Nat) :
    g.ws.Perm (selK g M false (List.range g.ws.length) ++ selK g M true (List.range g.ws.length)) := by
  have := selK_perm g M (List.range g.ws.length)
  rw [range_filterMap_getElem?] at this
  exact this.symm

/-- **The decrements of the unique path**: each field `g.ws[k]` outside the mask is loaded from the
    token and `pg_dec` consumes its reference (the owned-only `decCall_spec`, which may free objects); the
    token and its fields are kept. -/
theorem reset_dec_loop {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) {sg16 : IntegerType.Signedness}
    (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩) {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fd : Nat)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fd + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    {U : List CEnt} {g : CEnt} (hgU : g ∈ U) (M : Nat) :
    ∀ (ks : List Nat) (c : Nat) (regs : Regs) (m : MemoryState) (G : List CEnt) (L : List Nat),
      (∀ k ∈ ks, k < g.ws.length) → regs "x0" = some (.addr (.val ⟨UInt64.ofNat g.a⟩)) →
      Token m g → FieldsAt m g → (∀ e ∈ G, e.a ≠ g.a) → CHeap U m G (selK g M false ks ++ L) →
      OkOrFail (execOps T call (rmOps "pg_dec" false M ks c) (regs, m)) fun r =>
        r.1 "x0" = regs "x0" ∧ Token r.2 g ∧ FieldsAt r.2 g ∧
          ∃ G', G'.Sublist G ∧ CHeap U r.2 G' L
  | [], c, regs, m, G, L, _, _, ht, hfa, _, h => by
    simp only [rmOps, execOps_nil]
    exact .ok ⟨rfl, ht, hfa, G, List.Sublist.refl _, by simpa [selK] using h⟩
  | k :: ks, c, regs, m, G, L, hks, hx, ht, hfa, hne, h => by
    have hk := hks k (by simp)
    have hks' : ∀ k ∈ ks, k < g.ws.length := fun k' hk' => hks k' (by simp [hk'])
    by_cases hb : M.testBit k = false
    · have hsel : selK g M false (k :: ks) = g.ws[k] :: selK g M false ks := by
        simp [selK, hb, List.getElem?_eq_getElem hk]
      rw [hsel] at h
      simp only [rmOps, hb, ite_true]
      rw [execOps_append]
      have hlt := ht.lt
      have hsz := ht.size
      have hw : WordAt m (g.a + 8 + 8 * k) g.ws[k] := ht.obj.scalarAt (by omega) (by omega) (hfa k hk)
      have hwl : g.ws[k] < 2 ^ 64 := hw.1
      have hL := llvmLoad_ptr_of_wordAt hw (by omega) hTp
      have hg' := gep_field g.a k (by omega)
      have hD := decCall_spec hT8 hT hT16 hTp fd hdec hfree h hwl
      refine OkOrFail.bind (Q := fun r : Regs × MemoryState => r.1 "x0" = regs "x0" ∧
          ∃ G'', G''.Sublist G ∧ CHeap U r.2 G'' (selK g M false ks ++ L) ∧ DFrame G m r.2) ?_ ?_
      · simp only [execOps_cons, execOp, hx, hg', Interp.bind_ok, Regs.set_same, hL,
          Interp.pure_eq, List.mapM_cons, List.mapM_nil, Option.pure_def, Option.bind_eq_bind,
          Option.bind_some]
        have hnil : ∀ x : Interp (Regs × MemoryState), (x >>= execOps T call []) = x := fun x => by
          cases x <;> rfl
        rw [hnil]
        refine OkOrFail.bind hD fun r hr => ?_
        obtain ⟨hr2, G'', hsub, hch, hfr⟩ := hr
        rw [hr2]
        simp only
        refine OkOrFail.ok ⟨?_, G'', hsub, hch, hfr⟩
        dsimp only
        rw [Regs.set_other _ _ (Ne.symm (v_ne_x0 _)), Regs.set_other _ _ (Ne.symm (v_ne_x0 _)),
          Regs.set_other _ _ (Ne.symm (a_ne_x0 _)), hx]
      · rintro ⟨regs', m'⟩ ⟨hx', G'', hsub, hch, hfr⟩
        simp only at hx' hch hfr
        have hd := tokDisj_of_cheap h hgU hne
        have ht' := ht.dframe hfr hd
        have hfa' := hfa.dframe ht hfr hd
        refine (reset_dec_loop hT8 hT hT16 hTp fd hdec hfree hgU M ks (c + 3) regs' m' G'' L hks'
          (hx'.trans hx) ht' hfa' (fun e he => hne e (hsub.subset he)) hch).mono ?_
        rintro r ⟨h1, h2, h3, G3, hs3, hc3⟩
        exact ⟨h1.trans hx', h2, h3, G3, hs3.trans hsub, hc3⟩
    · have hsel : selK g M false (k :: ks) = selK g M false ks := by simp [selK, hb]
      rw [hsel] at h
      simp only [rmOps, hb]
      exact reset_dec_loop hT8 hT hT16 hTp fd hdec hfree hgU M ks c regs m G L hks' hx ht hfa hne h

/-- The end of the shared path with the name counter `cs`. -/
theorem reset_tailC {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) {sg16 : IntegerType.Signedness}
    (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩) {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fd : Nat)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fd + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    (cs : Nat) {U G : List CEnt} {L : List Nat} {a : Nat} {regs : Regs} {m : MemoryState}
    (hx : regs "x0" = some (.addr (.val ⟨UInt64.ofNat a⟩))) (h : CHeap U m G (a :: L))
    (ha : a < 2 ^ 64) :
    OkOrFail (execOps T call
        [MOp.call s!"v{cs}" MTy.ptr "pg_dec" [("x0", MTy.ptr)],
         MOp.const s!"c{cs + 1}" (MTy.i 64) 1,
         MOp.cast s!"v{cs + 2}" "inttoptr" (MTy.i 64) MTy.ptr s!"c{cs + 1}"] (regs, m))
      fun r => r.1 s!"v{cs + 2}" = some (.addr (.val (ptrAt 1))) ∧
        ∃ G', G'.Sublist G ∧ CHeap U r.2 G' L := by
  have hd := decCall_spec hT8 hT hT16 hTp fd hdec hfree h ha
  have hpf : ∀ mm : MemoryState, mm.ptrFromInt (.val (BitVec.ofInt 64 1)) = .val (ptrAt 1) :=
    fun mm => by simpa using ptrFromInt_ofInt mm (a := 1) (by decide)
  simp only [execOps_cons, execOp, hx, List.mapM_cons, List.mapM_nil, Option.pure_def,
    Option.bind_eq_bind, Option.bind_some]
  have e1 : s!"v{cs + 2}" ≠ s!"v{cs}" := v_ne_v (by omega)
  refine OkOrFail.bind (OkOrFail.bind hd (R := fun s : Regs × MemoryState =>
      s.1 = regs.set s!"v{cs}" (.addr (.val ⟨UInt64.ofNat a⟩)) ∧
        ∃ G', G'.Sublist G ∧ CHeap U s.2 G' L) fun r hr => ?_) fun st hst => ?_
  · obtain ⟨hr2, G', hsub, hch, -⟩ := hr
    rw [hr2]
    exact OkOrFail.ok ⟨rfl, G', hsub, hch⟩
  · obtain ⟨hreg, G', hsub, hch⟩ := hst
    obtain ⟨regs2, m2⟩ := st
    simp only at hreg hch
    subst hreg
    simp only [execOps_cons, execOps_nil, execOp, Regs.set_same, castSem, dite_true, hpf,
      Interp.bind_ok]
    exact OkOrFail.ok ⟨Regs.set_same _ _ _, G', hsub, hch⟩

/-- **The increments of the shared path for every mask**: each field `g.ws[k]`, `k ∈ ks`, in the mask
    is loaded and `pg_inc` adds a reference to it. -/
theorem reset_incM_loop {sg : IntegerType.Signedness} (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hinc : ∀ args m, call (sym "pg_inc") args m = runFuncCFG T call (fi + 4) incFnLit args m)
    {U G : List CEnt} {g : CEnt} (hg : g ∈ G) (M : Nat) {tg : Nat} (h245 : tg ≠ 245) :
    ∀ (ks : List Nat) (c : Nat) (regs : Regs) (m : MemoryState) (L : List Nat),
      (∀ k ∈ ks, k < g.ws.length) → regs "x0" = some (.addr (.val ⟨UInt64.ofNat g.a⟩)) →
      CHeap U m G L → BytesVal m (g.a + 7) 1 tg → CClosed G L → total G L + ks.length < 2 ^ 32 →
      OkOrFail (execOps T call (rmOps "pg_inc" true M ks c) (regs, m)) fun r =>
        r.1 "x0" = regs "x0" ∧ CHeap U r.2 G ((selK g M true ks).reverse ++ L) ∧
          CClosed G ((selK g M true ks).reverse ++ L) ∧
          total G ((selK g M true ks).reverse ++ L) < 2 ^ 32
  | [], c, regs, m, L, _, _, h, _, hcl, hb => by
    simp only [rmOps, execOps_nil, selK, List.filterMap_nil, List.reverse_nil, List.nil_append]
    exact .ok ⟨rfl, h, hcl, by simp at hb; omega⟩
  | k :: ks, c, regs, m, L, hks, hx, h, htg, hcl, hb => by
    have hk := hks k (by simp)
    have hks' : ∀ k ∈ ks, k < g.ws.length := fun k' hk' => hks k' (by simp [hk'])
    by_cases hbit : M.testBit k = true
    · have hsel : selK g M true (k :: ks) = g.ws[k] :: selK g M true ks := by
        simp [selK, hbit, List.getElem?_eq_getElem hk]
      rw [hsel]
      simp only [rmOps, hbit, ite_true]
      rw [execOps_append]
      have hc := (h.obj g hg).cObj_of_tag htg h245
      have hlt := hc.lt
      have hsz := hc.size
      have hw : WordAt m (g.a + 8 + 8 * k) g.ws[k] :=
        hc.obj.scalarAt (by omega) (by omega) (hc.fields k hk)
      have hwl : g.ws[k] < 2 ^ 64 := hw.1
      have hL := llvmLoad_ptr_of_wordAt hw (by omega) hTp
      have hg' := gep_field g.a k (by omega)
      have hp : g.ws[k] ∈ L ++ G.flatMap CEnt.ws :=
        List.mem_append_right _ (List.mem_flatMap.mpr ⟨g, hg, List.getElem_mem hk⟩)
      obtain ⟨m', hcall, hch', hfr⟩ := incCall_spec hT fi hinc h hcl (.inr hp)
        (by simp at hb; omega) hwl
      let regs1 := ((regs.set s!"a{c}" (.addr (.val (ptrAt (g.a + 8 + 8 * k))))).set
        s!"v{c + 1}" (.addr (.val ⟨UInt64.ofNat g.ws[k]⟩))).set s!"v{c + 2}"
          (.addr (.val ⟨UInt64.ofNat g.ws[k]⟩))
      have hx1 : regs1 "x0" = regs "x0" := by
        simp only [regs1]
        rw [Regs.set_other _ _ (Ne.symm (v_ne_x0 _)), Regs.set_other _ _ (Ne.symm (v_ne_x0 _)),
          Regs.set_other _ _ (Ne.symm (a_ne_x0 _))]
      have hstep : execOps T call [MOp.gep s!"a{c}" "x0" ((8 + 8 * k : Nat) : Int),
          MOp.load s!"v{c + 1}" MTy.ptr s!"a{c}",
          MOp.call s!"v{c + 2}" MTy.ptr "pg_inc" [(s!"v{c + 1}", MTy.ptr)]] (regs, m) =
            .ok (regs1, m') := by
        simp only [execOps_cons, execOp, hx, hg', Interp.bind_ok, Regs.set_same, hL,
          Interp.pure_eq, List.mapM_cons, List.mapM_nil, Option.pure_def, Option.bind_eq_bind,
          Option.bind_some]
        rw [hcall]
        rfl
      rw [hstep, Interp.bind_ok]
      have hcl' : CClosed G (g.ws[k] :: L) := hcl.cons_field hg (List.getElem_mem hk)
      have hb' : total G (g.ws[k] :: L) + ks.length < 2 ^ 32 := by
        rw [total_cons]; simp at hb; omega
      refine (reset_incM_loop hT hTp fi hinc hg M h245 ks (c + 3) regs1 m' (g.ws[k] :: L) hks'
        (hx1.trans hx) hch' (h.tag_frame hg hfr htg) hcl' hb').mono ?_
      rintro r ⟨h1, h2, h3, h4⟩
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
      exact ⟨h1.trans hx1, h2, h3, h4⟩
    · have hsel : selK g M true (k :: ks) = selK g M true ks := by simp [selK, hbit]
      rw [hsel]
      simp only [rmOps, hbit]
      exact reset_incM_loop hT hTp fi hinc hg M h245 ks c regs m L hks' hx h htg hcl
        (by simp at hb; omega)

theorem Token.of_sameOutside {m m' : MemoryState} {g : CEnt} (ht : Token m g)
    (hs : SameOutside m m' (g.a + 6) 1) : Token m' g := by
  have hlt := ht.lt
  obtain ⟨o, hoi, hl, hf, hob, hos, holt⟩ := ht.obj
  exact ⟨ht.even, ht.ne0, ht.lt, ht.len, ht.size,
    ⟨o, by rw [hs.objects]; exact hoi, hl, hf, hob, hos, holt⟩,
    fun j o' hj => ht.uniq j o' (by rw [← hs.objects]; exact hj),
    ht.count.of_sameOutside hs (by omega) (by omega),
    fun j o' hj => ht.excl j o' (by rw [← hs.objects]; exact hj)⟩

/-- **The emitted masked reset on a unique object, for every mask** (and so 6c8e09c's unmasked
    reset, the mask `0`): the fields outside the mask are decremented, `m_other := 0`, and the object
    is the token; the fields in the mask are held outside (by their projections). -/
theorem resetMLitG_unique {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) {sg16 : IntegerType.Signedness}
    (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩) {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fd : Nat)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fd + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    (name : String) (n M : Nat) {U s t : List CEnt} {m : MemoryState} {Tk : List Nat} {g : CEnt}
    (h : CHeap U m (s ++ g :: t) (g.a :: Tk)) (h1 : refs (s ++ g :: t) (g.a :: Tk) g.a = 1)
    {tg : Nat} (htg : BytesVal m (g.a + 7) 1 tg) (h245 : tg ≠ 245)
    (hn : g.ws.length = n) (f : Nat) :
    OkOrFail (runFuncCFG T call (f + 2) (resetMLitG name n M) #[.addr (.val ⟨UInt64.ofNat g.a⟩)] m)
      fun r => r.2 = #[.addr (.val ⟨UInt64.ofNat g.a⟩)] ∧ ∃ m₁ G', r.1 = m₁.popFrame m.depth ∧
        G'.Sublist (s ++ t) ∧ CHeap U m₁ G' (selK g M true (List.range n) ++ Tk) ∧ Token m₁ g := by
  have hgG : g ∈ s ++ g :: t := by simp
  have hgU : g ∈ U := h.sub g hgG
  have hc : CObj m g 1 := ((h1 ▸ h.obj g hgG : CAny m g 1)).cObj_of_tag htg h245
  have hlt := hc.lt
  have hsz := hc.size
  have hs1 : ScalarAt m g.a 4 1 := hc.obj.scalarAt (Nat.le_refl _) (by omega) hc.count
  have hP : (⟨UInt64.ofNat g.a⟩ : Pointer).address.toNat = g.a :=
    UInt64.toNat_ofNat_of_lt (show g.a < 2 ^ 64 by omega)
  have hL := load_depth_i32' hT (a := ⟨UInt64.ofNat g.a⟩) (m := m) (w := 1)
    (by rw [hP]; exact hc.ne0) (by rw [hP]; exact hs1)
  obtain ⟨hd0, htok0, -, -, -, hne⟩ := reset_unique h h1 htg h245 (m' := m) ⟨rfl, rfl, fun _ _ _ => rfl⟩
  let md : MemoryState := { m with depth := m.depth + 1 }
  have hd : CHeap U md (s ++ t)
      (selK g M false (List.range n) ++ (selK g M true (List.range n) ++ Tk)) := by
    have := hd0.frame (DFrame.depth [] m (m.depth + 1)) (by simp) (by simp)
    refine this.perm ?_
    rw [← List.append_assoc, ← hn]
    exact (ws_perm_selK g M).append_right _
  have htok : Token md g :=
    ⟨htok0.even, htok0.ne0, htok0.lt, htok0.len, htok0.size, htok0.obj, htok0.uniq, htok0.count,
      htok0.excl⟩
  have hfa : FieldsAt md g := fun k hk => hc.fields k hk
  have hicmp : (LLVM.Int.val (BitVec.ofNat 32 1)).icmp (LLVM.Int.val (BitVec.ofInt 32 1))
      LLVM.IntPred.eq = LLVM.Int.val 1#1 := by decide
  have h11 : ((1#1 : BitVec 1) = 1) = True := by decide
  simp only [runFuncCFG, resetMLitG, bindArgs, Option.map, runFrom,
    execOps_cons, execOp, Regs.set_same, hL, Interp.bind_ok, Interp.pure_eq]
  simp only [Regs.int, regs_set_apply, String.reduceEq, ↓reduceIte, ↓reduceDIte, LLVM.IntPred.fromNat,
    hicmp, h11, blockOf, List.find?, String.reduceBEq, List.mapM_nil, Option.pure_def, bindInto,
    Interp.bind_ok, execOps_nil]
  rw [execOps_append]
  let regsS : Regs := (((Regs.set (fun _ => none) "x0" (.addr (.val ⟨UInt64.ofNat g.a⟩))).set "v1"
    (.int 32 (.val 1#32))).set "c2" (.int 32 (.val (BitVec.ofInt 32 1)))).set "v3" (.int 1 (.val 1#1))
  have hxS : regsS "x0" = some (.addr (.val ⟨UInt64.ofNat g.a⟩)) := by simp [regsS, regs_set_apply]
  have hloop := reset_dec_loop (call := call) hT8 hT hT16 hTp fd hdec hfree hgU M (List.range n) 4 regsS md
    (s ++ t) (selK g M true (List.range n) ++ Tk) (fun k hk => by simp at hk; omega) hxS htok hfa hne hd
  refine OkOrFail.bind (Q := fun p : RuntimeValue × MemoryState =>
      p.1 = .addr (.val ⟨UInt64.ofNat g.a⟩) ∧ ∃ G', G'.Sublist (s ++ t) ∧
        CHeap U p.2 G' (selK g M true (List.range n) ++ Tk) ∧ Token p.2 g) ?_ ?_
  · refine OkOrFail.bind (Q := fun st : Regs × MemoryState =>
        st.1 "x0" = some (.addr (.val ⟨UInt64.ofNat g.a⟩)) ∧ ∃ G', G'.Sublist (s ++ t) ∧
          CHeap U st.2 G' (selK g M true (List.range n) ++ Tk) ∧ Token st.2 g) ?_ ?_
    · refine OkOrFail.bind hloop ?_
      rintro ⟨regs', m'⟩ ⟨hx', ht', -, G', hsub, hch⟩
      simp only at hx' ht' hch
      rw [hxS] at hx'
      have hg6 := ptr_add6 (a := g.a) (by omega)
      have hz : BitVec.ofInt 8 0 = 0#8 := by decide
      have e1 : s!"c{rmNext false M (List.range n) 4}" ≠ s!"a{rmNext false M (List.range n) 4 + 1}" :=
        c_ne_a _ _
      simp only [execOps_cons, execOp, Regs.set_same, Regs.set_other _ _ e1,
        Regs.set_other _ _ (Ne.symm (c_ne_x0 _)), hx', hg6, hz, Interp.bind_ok]
      have hlt' := ht'.lt
      cases hst : m'.llvmStore (ptrAt (g.a + 6)) (.int 8 (.val 0#8)) with
      | ok m₁ =>
        have hso := sameOutside_llvmStore hst (by omega) (by omega)
        simp only [Interp.bind_ok, Interp.pure_eq]
        refine OkOrFail.ok ⟨?_, G', hsub,
          hch.frameIn hgU (fun e he => hne e (hsub.subset he)) hso (by omega) (by omega),
          ht'.of_sameOutside hso⟩
        dsimp only
        rw [Regs.set_other _ _ (Ne.symm (a_ne_x0 _)), Regs.set_other _ _ (Ne.symm (c_ne_x0 _)), hx']
      | ub o =>
        exfalso
        obtain ⟨o', hoi, hl, -, hob, hos, holt⟩ := ht'.obj
        have hsz' := ht'.size
        obtain ⟨m'', hm''⟩ := llvmStore_int_ok (m := m') (a := g.a + 6) (w := 8) (.inl rfl)
          ⟨o', Array.mem_of_getElem? hoi, hl, by omega, by omega, by omega⟩ (by omega) 0#8
        rw [hm''] at hst; cases hst
      | fail o => exact .inl ⟨o, rfl⟩
    · rintro ⟨regs2, m2⟩ ⟨hv, G', hsub, hch, ht⟩
      simp only at hv hch ht ⊢
      rw [hv]
      exact OkOrFail.ok ⟨rfl, G', hsub, hch, ht⟩
  · rintro ⟨rv, m2⟩ ⟨hv, G', hsub, hch, ht⟩
    simp only at hv hch ht
    subst hv
    exact OkOrFail.ok ⟨rfl, m2, G', rfl, hsub, hch, ht⟩


/-- **The emitted masked reset on a shared object, for every mask**: the fields in the mask gain a
    reference each (held by their projections), the object loses one (`pg_dec`, which may free
    objects), and the result is the box `0`. -/
theorem resetMLitG_shared {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) {sg16 : IntegerType.Signedness}
    (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩) {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi fd : Nat)
    (hinc : ∀ args m, call (sym "pg_inc") args m = runFuncCFG T call (fi + 4) incFnLit args m)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fd + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    (name : String) (n M : Nat) {U G : List CEnt} {m : MemoryState} {Tk : List Nat} {g : CEnt}
    (h : CHeap U m G (g.a :: Tk)) (hg : g ∈ G) (hcl : CClosed G (g.a :: Tk))
    {tg : Nat} (htg : BytesVal m (g.a + 7) 1 tg) (h245 : tg ≠ 245)
    (hb : total G (g.a :: Tk) + n < 2 ^ 32) (hn : g.ws.length = n)
    (h2 : refs G (g.a :: Tk) g.a ≠ 1) (f : Nat) :
    OkOrFail (runFuncCFG T call (f + 2) (resetMLitG name n M) #[.addr (.val ⟨UInt64.ofNat g.a⟩)] m)
      fun r => r.2 = #[.addr (.val (ptrAt 1))] ∧ ∃ m₁ G', r.1 = m₁.popFrame m.depth ∧
        G'.Sublist G ∧ CHeap U m₁ G' (selK g M true (List.range n) ++ Tk) := by
  have hc := (h.obj g hg).cObj_of_tag htg h245
  have hlt := hc.lt
  have hsz := hc.size
  have hs1 : ScalarAt m g.a 4 (refs G (g.a :: Tk) g.a) :=
    hc.obj.scalarAt (Nat.le_refl _) (by omega) hc.count
  have hP : (⟨UInt64.ofNat g.a⟩ : Pointer).address.toNat = g.a :=
    UInt64.toNat_ofNat_of_lt (show g.a < 2 ^ 64 by omega)
  have hL := load_depth_i32' hT (a := ⟨UInt64.ofNat g.a⟩) (m := m)
    (by rw [hP]; exact hc.ne0) (by rw [hP]; exact hs1)
  have hr32 : refs G (g.a :: Tk) g.a < 2 ^ 32 := hs1.1
  have hd : CHeap U ({ m with depth := m.depth + 1 } : MemoryState) G (g.a :: Tk) :=
    h.frame (DFrame.depth [] m _) (by simp) (by simp)
  simp only [runFuncCFG, resetMLitG, bindArgs, Option.map, runFrom,
    execOps_cons, execOp, Regs.set_same, hL, Interp.bind_ok, Interp.pure_eq]
  have hicmp : (LLVM.Int.val (BitVec.ofNat 32 (refs G (g.a :: Tk) g.a))).icmp
      (LLVM.Int.val (BitVec.ofInt 32 1)) LLVM.IntPred.eq = LLVM.Int.val 0#1 := by
    have hne : BitVec.ofNat 32 (refs G (g.a :: Tk) g.a) ≠ BitVec.ofInt 32 1 := by
      intro he
      have := congrArg BitVec.toNat he
      simp only [BitVec.toNat_ofNat, BitVec.ofInt_ofNat] at this
      rw [Nat.mod_eq_of_lt hr32] at this
      exact h2 (by simpa using this)
    have hbf : (BitVec.ofNat 32 (refs G (g.a :: Tk) g.a) == BitVec.ofInt 32 1) = false := by
      simpa using hne
    simp only [LLVM.Int.icmp, LLVM.IntPred.eval, Id.run, hbf]
    rfl
  have h01 : ((0#1 : BitVec 1) = 1) = False := by decide
  simp only [Regs.int, regs_set_apply, String.reduceEq, ↓reduceIte, ↓reduceDIte, LLVM.IntPred.fromNat,
    hicmp, h01, blockOf, List.find?, String.reduceBEq, List.mapM_nil, Option.pure_def, bindInto,
    Interp.bind_ok, execOps_nil]
  rw [execOps_append]
  let regsS : Regs := (((Regs.set (fun _ => none) "x0" (.addr (.val ⟨UInt64.ofNat g.a⟩))).set "v1"
    (.int 32 (.val (BitVec.ofNat 32 (refs G (g.a :: Tk) g.a))))).set "c2"
      (.int 32 (.val (BitVec.ofInt 32 1)))).set "v3" (.int 1 (.val 0#1))
  have hxS : regsS "x0" = some (.addr (.val ⟨UInt64.ofNat g.a⟩)) := by simp [regsS, regs_set_apply]
  have hloop := reset_incM_loop (call := call) hT hTp fi hinc hg M h245 (List.range n)
    (rmNext false M (List.range n) 4 + 2) regsS ({ m with depth := m.depth + 1 } : MemoryState)
    (g.a :: Tk) (fun k hk => by simp at hk; omega) hxS hd htg hcl (by simpa using hb)
  refine OkOrFail.bind (Q := fun p : RuntimeValue × MemoryState => p.1 = .addr (.val (ptrAt 1)) ∧
      ∃ G', G'.Sublist G ∧ CHeap U p.2 G' (selK g M true (List.range n) ++ Tk)) ?_ ?_
  · refine OkOrFail.bind (Q := fun st : Regs × MemoryState =>
        st.1 s!"v{rmNext true M (List.range n) (rmNext false M (List.range n) 4 + 2) + 2}" =
          some (.addr (.val (ptrAt 1))) ∧
          ∃ G', G'.Sublist G ∧ CHeap U st.2 G' (selK g M true (List.range n) ++ Tk)) ?_ ?_
    · refine OkOrFail.bind hloop ?_
      rintro ⟨regs', m'⟩ ⟨hx', hch', -, -⟩
      simp only at hx' hch'
      have hch'' : CHeap U m' G (g.a :: ((selK g M true (List.range n)).reverse ++ Tk)) :=
        hch'.perm List.perm_middle
      refine (reset_tailC hT8 hT hT16 hTp fd hdec hfree _ (hx'.trans hxS) hch''
        (by omega)).mono ?_
      rintro ⟨regs2, m2⟩ ⟨hv, G', hsub, hch2⟩
      exact ⟨hv, G', hsub, hch2.perm ((List.reverse_perm _).append_right _)⟩
    · rintro ⟨regs2, m2⟩ ⟨hv, G', hsub, hch2⟩
      simp only at hv hch2 ⊢
      rw [hv]
      exact OkOrFail.ok ⟨rfl, G', hsub, hch2⟩
  · rintro ⟨rv, m2⟩ ⟨hv, G', hsub, hch2⟩
    simp only at hv hch2
    subst hv
    exact OkOrFail.ok ⟨rfl, m2, G', rfl, hsub, hch2⟩

end PureVeir.Proof
