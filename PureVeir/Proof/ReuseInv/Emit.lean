module

public import PureVeir.Proof.ReuseInv.Reset
public import PureVeir.Proof.InlineDec.Basic
public import PureVeir.Compiler.RCReuse
public meta import PureVeir.Compiler.RCReuse
public import PureVeir.Proof.ScalarStore
public import PureVeir.Proof.ApplyAgree
public import PureVeir.Proof.RCCtorRule
public import PureVeir.Proof.InlineDec.DecLit
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory
import all Veir.Data.LLVM.Int.Basic

/-!
# The emitted masked reset on a unique object

`resetM23Lit` is the function that `resetMFn P 2 3` emits (the masked reset of a constructor with
two object fields, both projected; checked by evaluation below): on an object whose count word is
`1` it stores `m_other := 0` and returns the object (`resetM23_unique`), which is the store of
`reset_unique`; so the emitted reset keeps the counting invariant with the object detached and
its memory the token (`resetM23_cheap`).
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure

variable {T : MTy → TypeAttr} {call : CallOracle}

/-- The emitted `_rcb_resetm.2.3`. -/
def resetM23Lit : MFunc :=
  { name := "_rcb_resetm.2.3", params := [MTy.ptr], ret := MTy.ptr,
    blocks := [
      { label := "entry", args := [("x0", MTy.ptr)],
        ops := #[MOp.load "v1" (MTy.i 32) "x0", MOp.const "c2" (MTy.i 32) 1,
                 MOp.icmp "v3" 0 (MTy.i 32) "v1" "c2"],
        term := MTerm.condBr "v3" "uniq" [] "shared" [] },
      { label := "uniq", args := [],
        ops := #[MOp.const "c4" (MTy.i 8) 0, MOp.gep "a5" "x0" 6, MOp.store "c4" (MTy.i 8) "a5"],
        term := MTerm.ret ("x0", MTy.ptr) },
      { label := "shared", args := [],
        ops := #[MOp.gep "a6" "x0" 8, MOp.load "v7" MTy.ptr "a6",
                 MOp.call "v8" MTy.ptr "pg_inc" [("v7", MTy.ptr)], MOp.gep "a9" "x0" 16,
                 MOp.load "v10" MTy.ptr "a9", MOp.call "v11" MTy.ptr "pg_inc" [("v10", MTy.ptr)],
                 MOp.call "v12" MTy.ptr "pg_dec" [("x0", MTy.ptr)],
                 MOp.const "c13" (MTy.i 64) 1, MOp.cast "v14" "inttoptr" (MTy.i 64) MTy.ptr "c13"],
        term := MTerm.ret ("v14", MTy.ptr) }] }

-- The emitter's output is the literal (for a program without declarations; `resetMFn` reads the
-- program only for the context of its code generator).
#guard (match resetMFn { decl? := fun _ => none, prim? := fun _ => none } 2 3 with
  | .ok f => f == resetM23Lit | .error _ => false)

theorem ptr_add6 {a : Nat} (ha : a + 6 < 2 ^ 64) :
    gepSem (.val ⟨UInt64.ofNat a⟩) 6 = .val (ptrAt (a + 6)) := by
  have hP : ({ address := UInt64.ofNat a } : Pointer).address.toNat = a :=
    UInt64.toNat_ofNat_of_lt (show a < 2 ^ 64 by omega)
  rw [gepSem_lit, hP]

/-- **The emitted masked reset on an object of count `1`**: the store of `m_other := 0`, and the
    object returned. -/
theorem resetM23_unique {sg : IntegerType.Signedness} (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {a : Nat} (ha : a + 6 < 2 ^ 64) (h0 : a ≠ 0) (m : MemoryState) (f : Nat)
    (hs : ScalarAt m a 4 1) :
    runFuncCFG T call (f + 2) resetM23Lit #[.addr (.val ⟨UInt64.ofNat a⟩)] m =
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
    simp [runFuncCFG, resetM23Lit, runFrom, execOps, execOp, regs_set_apply, Regs.int,
      LLVM.IntPred.fromNat, blockOf, bindInto, bindArgs, LLVM.Int.icmp, LLVM.IntPred.eval, Id.run, hL,
      hg, hst, Interp.map]
  | ub o =>
    simp [runFuncCFG, resetM23Lit, runFrom, execOps, execOp, regs_set_apply, Regs.int,
      LLVM.IntPred.fromNat, blockOf, bindInto, bindArgs, LLVM.Int.icmp, LLVM.IntPred.eval, Id.run, hL,
      hg, hst, Interp.map]
  | fail o =>
    simp [runFuncCFG, resetM23Lit, runFrom, execOps, execOp, regs_set_apply, Regs.int,
      LLVM.IntPred.fromNat, blockOf, bindInto, bindArgs, LLVM.Int.icmp, LLVM.IntPred.eval, Id.run, hL,
      hg, hst, Interp.map]

/-- **The emitted masked reset keeps the counting invariant** on a unique object with two fields:
    the object leaves the heap, its fields are held outside, its memory is the token. -/
theorem resetM23_cheap {sg : IntegerType.Signedness} (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {U s t : List CEnt} {m : MemoryState} {Tk : List Nat} {g : CEnt}
    (h : CHeap U m (s ++ g :: t) (g.a :: Tk)) (h1 : refs (s ++ g :: t) (g.a :: Tk) g.a = 1)
    {tg : Nat} (htg : BytesVal m (g.a + 7) 1 tg) (h245 : tg ≠ 245) (f : Nat) :
    OkOrFail (runFuncCFG T call (f + 2) resetM23Lit #[.addr (.val ⟨UInt64.ofNat g.a⟩)] m)
      fun r => r.2 = #[.addr (.val ⟨UInt64.ofNat g.a⟩)] ∧ ∃ m₁, r.1 = m₁.popFrame m.depth ∧
        CHeap U m₁ (s ++ t) (g.ws ++ Tk) ∧ Token m₁ g := by
  have hgG : g ∈ s ++ g :: t := by simp
  have hc : CObj m g 1 := ((h1 ▸ h.obj g hgG : CAny m g 1)).cObj_of_tag htg h245
  have hlt := hc.lt
  have hsz := hc.size
  have hs1 : ScalarAt m g.a 4 1 := hc.obj.scalarAt (Nat.le_refl _) (by omega) hc.count
  rw [resetM23_unique hT (by omega) hc.ne0 m f hs1]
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

/-! ## The emitted reuse in place -/

/-- The emitted `_rcb_reuse.1.2` (constructor tag `1`, two object fields: `List.cons`). -/
def reuse12Lit : MFunc :=
  { name := "_rcb_reuse.1.2", params := [MTy.ptr, MTy.ptr, MTy.ptr], ret := MTy.ptr,
    blocks := [
      { label := "entry", args := [("x0", MTy.ptr), ("x1", MTy.ptr), ("x2", MTy.ptr)],
        ops := #[MOp.cast "v3" "ptrtoint" MTy.ptr (MTy.i 64) "x0", MOp.const "c4" (MTy.i 64) 1,
                 MOp.binop "v5" "and" (MTy.i 64) "v3" "c4", MOp.icmp "v6" 0 (MTy.i 64) "v5" "c4"],
        term := MTerm.condBr "v6" "fresh" [] "inplace" [] },
      { label := "inplace", args := [],
        ops := #[MOp.const "c7" (MTy.i 64) 72620647070564353, MOp.store "c7" (MTy.i 64) "x0",
                 MOp.gep "a8" "x0" 8, MOp.store "x1" MTy.ptr "a8", MOp.gep "a9" "x0" 16,
                 MOp.store "x2" MTy.ptr "a9"],
        term := MTerm.ret ("x0", MTy.ptr) },
      { label := "fresh", args := [],
        ops := #[MOp.const "c10" (MTy.i 64) 24, MOp.call "o11" MTy.ptr "pg_alloc" [("c10", MTy.i 64)],
                 MOp.const "c12" (MTy.i 64) 72620647070564353, MOp.store "c12" (MTy.i 64) "o11",
                 MOp.gep "a13" "o11" 8, MOp.store "x1" MTy.ptr "a13", MOp.gep "a14" "o11" 16,
                 MOp.store "x2" MTy.ptr "a14"],
        term := MTerm.ret ("o11", MTy.ptr) }] }

#guard (match reuseFn { decl? := fun _ => none, prim? := fun _ => none } 1 2 false with
  | .ok f => f == reuse12Lit | .error _ => false)

theorem header12 : (72620647070564353 : Int) = (RC.initWord 1 2 24 : Nat) := by decide

theorem ptr_addk {a k : Nat} (ha : a + k < 2 ^ 64) :
    gepSem (.val ⟨UInt64.ofNat a⟩) (k : Int) = .val (ptrAt (a + k)) := by
  have hP : ({ address := UInt64.ofNat a } : Pointer).address.toNat = a :=
    UInt64.toNat_ofNat_of_lt (show a < 2 ^ 64 by omega)
  rw [gepSem_nat, hP]

/-- **The emitted reuse on a token** (an even address): the header store, then the two fields. -/
theorem reuse12_inplace {a : Nat} (ha : a + 24 < 2 ^ 64) (heven : a % 2 = 0) (q1 q2 : Pointer)
    (m : MemoryState) (f : Nat) :
    runFuncCFG T call (f + 2) reuse12Lit
        #[.addr (.val ⟨UInt64.ofNat a⟩), .addr (.val q1), .addr (.val q2)] m =
      ((({ m with depth := m.depth + 1 } : MemoryState).llvmStore (ptrAt a)
          (.int 64 (.val (BitVec.ofNat 64 (RC.initWord 1 2 24)))) >>= fun m₁ =>
        storeWords m₁ (a + 8) [q1, q2]).map fun m' =>
        (m'.popFrame m.depth, #[.addr (.val ⟨UInt64.ofNat a⟩)])) := by
  have hP : (⟨UInt64.ofNat a⟩ : Pointer).address.toNat = a :=
    UInt64.toNat_ofNat_of_lt (show a < 2 ^ 64 by omega)
  have h' : (⟨UInt64.ofNat a⟩ : Pointer).address.toBitVec.toNat % 2 = 0 := by
    have : (⟨UInt64.ofNat a⟩ : Pointer).address.toBitVec.toNat = a := by simpa using hP
    rw [this]; exact heven
  have hg8 := ptr_addk (a := a) (k := 8) (by omega)
  have hg16 := ptr_addk (a := a) (k := 16) (by omega)
  have h816 : a + 8 + 8 = a + 16 := by omega
  have hW : BitVec.ofNat 64 (RC.initWord 1 2 24) = 72620647070564353#64 := by decide
  have hpa : ptrAt a = ⟨UInt64.ofNat a⟩ := rfl
  rw [hW]
  cases h1 : ({ m with depth := m.depth + 1 } : MemoryState).llvmStore (ptrAt a)
      (.int 64 (.val 72620647070564353#64)) with
  | ok m₁ =>
    rw [hpa] at h1
    cases h2 : m₁.llvmStore (ptrAt (a + 8)) (.addr (.val q1)) with
    | ok m₂ =>
      cases h3 : m₂.llvmStore (ptrAt (a + 16)) (.addr (.val q2)) with
      | ok m₃ =>
        simp [runFuncCFG, reuse12Lit, runFrom, execOps, execOp, regs_set_apply, castSem, binopSem,
          Regs.int, LLVM.IntPred.fromNat, blockOf, bindInto, bindArgs, LLVM.Int.and, LLVM.Int.icmp,
          LLVM.IntPred.eval, lowbit_and0 _ h', Id.run, gepSem_lit, hP, h1, h2, h3, storeWords, h816,
          Interp.map]
      | _ => simp [runFuncCFG, reuse12Lit, runFrom, execOps, execOp, regs_set_apply, castSem, binopSem,
          Regs.int, LLVM.IntPred.fromNat, blockOf, bindInto, bindArgs, LLVM.Int.and, LLVM.Int.icmp,
          LLVM.IntPred.eval, lowbit_and0 _ h', Id.run, gepSem_lit, hP, h1, h2, h3, storeWords, h816,
          Interp.map]
    | _ => simp [runFuncCFG, reuse12Lit, runFrom, execOps, execOp, regs_set_apply, castSem, binopSem,
          Regs.int, LLVM.IntPred.fromNat, blockOf, bindInto, bindArgs, LLVM.Int.and, LLVM.Int.icmp,
          LLVM.IntPred.eval, lowbit_and0 _ h', Id.run, gepSem_lit, hP, h1, h2, storeWords, h816,
          Interp.map]
  | _ =>
    rw [hpa] at h1
    simp [runFuncCFG, reuse12Lit, runFrom, execOps, execOp, regs_set_apply, castSem, binopSem,
          Regs.int, LLVM.IntPred.fromNat, blockOf, bindInto, bindArgs, LLVM.Int.and, LLVM.Int.icmp,
          LLVM.IntPred.eval, lowbit_and0 _ h', Id.run, h1, Interp.map]

/-- The stores of the emitted reuse are those of `reuse_inplace`. -/
theorem reuseStores_of {m m₁ m' : MemoryState} {g : CEnt} {q1 q2 : Pointer}
    (ha : g.a + 24 < 2 ^ 64)
    (h1 : m.llvmStore (ptrAt g.a) (.int 64 (.val (BitVec.ofNat 64 (RC.initWord 1 2 24)))) = .ok m₁)
    (h2 : storeWords m₁ (g.a + 8) [q1, q2] = .ok m') :
    ReuseStores m m' g [q1.address.toNat, q2.address.toNat] := by
  obtain ⟨hcnt, hoth, htag, hout, ho1, hg1, -⟩ := initStore_bytes (by decide) (by decide) (by omega) h1
  obtain ⟨ho2, hg2, hout2, hfld⟩ := storeWords_spec [q1, q2] h2 (by simp; omega)
  have hsame2 : SameOutside m₁ m' (g.a + 8) 16 := ⟨ho2, hg2, fun b hb hd => hout2 b hb (by simpa using hd)⟩
  have hsame : SameOutside m m' g.a (8 + 8 * 2) := by
    refine ⟨ho2.trans ho1, hg2.trans hg1, fun b hb hd => ?_⟩
    rw [hout2 b hb (by simp; omega), hout b hb (by omega)]
  have hq : ∀ q : Pointer, q.address.toNat < 2 ^ 64 := fun q => q.address.toNat_lt
  refine ⟨hsame, hcnt.of_sameOutside hsame2 (by omega) (by omega), ⟨1, by decide,
    htag.of_sameOutside hsame2 (by omega) (by omega)⟩, by
      simpa using hoth.of_sameOutside hsame2 (by omega) (by omega), fun k hk => ?_⟩
  simp only [List.length_cons, List.length_nil] at hk
  refine ⟨by have := hq ([q1, q2][k]'(by simp; omega)); rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> simpa using hq _, fun j hj => ?_⟩
  simp only [leBytes_length] at hj
  have := hfld k (by simp; omega) j hj
  rw [show g.a + 8 + 8 * k + j = g.a + 8 + 8 * k + j from rfl] at this
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · simp only [List.getElem_cons_zero] at this ⊢
    rw [this, leBytes_getElem]
  · simp only [List.getElem_cons_succ, List.getElem_cons_zero] at this ⊢
    rw [this, leBytes_getElem]

/-- **The emitted reuse in place keeps the counting invariant**: on the token `g` of a reset with
    two fields, the run writes the object `{g with ws := [q1, q2]}` with count `1`, which joins the
    heap with the reference of the result; the references of the fields move into it. -/
theorem reuse12_cheap {U G : List CEnt} {m : MemoryState} {Tk : List Nat} {g : CEnt}
    {q1 q2 : Pointer}
    (h : CHeap U m G (q1.address.toNat :: q2.address.toNat :: Tk)) (hgU : g ∈ U) (htok : Token m g)
    (hgG : ∀ e ∈ G, e.a ≠ g.a) (hT0 : Tk.count g.a = 0) (hws : ∀ e ∈ G, g.a ∉ e.ws)
    (hys : g.a ∉ [q1.address.toNat, q2.address.toNat]) (hlen : g.ws.length = 2) (f : Nat) :
    OkOrFail (runFuncCFG T call (f + 2) reuse12Lit
        #[.addr (.val ⟨UInt64.ofNat g.a⟩), .addr (.val q1), .addr (.val q2)] m)
      fun r => r.2 = #[.addr (.val ⟨UInt64.ofNat g.a⟩)] ∧ ∃ m₃, r.1 = m₃.popFrame m.depth ∧
        CHeap (reuseU U g [q1.address.toNat, q2.address.toNat]) m₃
          ({ g with ws := [q1.address.toNat, q2.address.toNat] } :: G) (g.a :: Tk) := by
  have hlt := htok.lt
  have hsz := htok.size
  rw [hlen] at hlt hsz
  rw [reuse12_inplace (by omega) htok.even q1 q2 m f]
  have hd : CHeap U ({ m with depth := m.depth + 1 } : MemoryState) G
      ([q1.address.toNat, q2.address.toNat] ++ Tk) := h.frame (DFrame.depth [] m _) (by simp) (by simp)
  have htok' : Token ({ m with depth := m.depth + 1 } : MemoryState) g :=
    ⟨htok.even, htok.ne0, htok.lt, htok.len, htok.size, htok.obj, htok.uniq, htok.count, htok.excl⟩
  obtain ⟨o, hoi, hl, -, hob, hos, holt⟩ := htok.obj
  have hlive : ∀ b k, g.a ≤ b → b + k ≤ g.a + 24 →
      LiveHolds ({ m with depth := m.depth + 1 } : MemoryState) b k :=
    fun b k h1 h2 => ⟨o, Array.mem_of_getElem? hoi, hl, by omega, by omega, by omega⟩
  cases h1 : ({ m with depth := m.depth + 1 } : MemoryState).llvmStore (ptrAt g.a)
      (.int 64 (.val (BitVec.ofNat 64 (RC.initWord 1 2 24)))) with
  | ok m₁ =>
    simp only [Interp.bind_ok]
    obtain ⟨ho1, -, -, -⟩ := MemoryState.llvmStore_objects h1
    cases h2 : storeWords m₁ (g.a + 8) [q1, q2] with
    | ok m₃ =>
      have hst := reuseStores_of (by omega) h1 h2
      exact .inr ⟨_, rfl, rfl, m₃, rfl, reuse_inplace hd hgU htok' hgG hT0 hws hys (by simp [hlen]) hst⟩
    | ub o =>
      exfalso
      have hlv : ∀ b k, g.a ≤ b → b + k ≤ g.a + 24 → LiveHolds m₁ b k := fun b k h1 h2 => by
        obtain ⟨o', ho', hl', hb1, hb2, hb3⟩ := hlive b k h1 h2
        exact ⟨o', by rw [ho1]; exact ho', hl', hb1, hb2, hb3⟩
      obtain ⟨m₂, hm₂⟩ := llvmStore_ptr_ok (hlv (g.a + 8) 8 (by omega) (by omega)) (by omega) q1
      have hlv2 : LiveHolds m₂ (g.a + 16) 8 := by
        obtain ⟨o', ho', hl', hb1, hb2, hb3⟩ := hlv (g.a + 16) 8 (by omega) (by omega)
        obtain ⟨ho2, -, -, -⟩ := MemoryState.llvmStore_objects hm₂
        exact ⟨o', by rw [ho2]; exact ho', hl', hb1, hb2, hb3⟩
      obtain ⟨m₃', hm₃⟩ := llvmStore_ptr_ok hlv2 (by omega) q2
      simp [storeWords, hm₂, show g.a + 8 + 8 = g.a + 16 by omega, hm₃] at h2
    | fail o => exact .inl ⟨o, rfl⟩
  | ub o =>
    exfalso
    obtain ⟨m₁, hm₁⟩ := llvmStore_int_ok (w := 64) (.inr (.inr (.inr rfl)))
      (hlive g.a 8 (Nat.le_refl _) (by omega)) htok.ne0 (BitVec.ofNat 64 (RC.initWord 1 2 24))
    rw [hm₁] at h1; cases h1
  | fail o => exact .inl ⟨o, rfl⟩

end PureVeir.Proof
