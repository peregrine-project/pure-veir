module

public import PureVeir.Proof.RCLink
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory
import all Veir.Data.LLVM.Int.Basic
import all Lean.Compiler.LCNF.Basic

/-!
# The relation with counted headers and freeing

With reference counting the header of an object is `headerWordRC tag other size rc`: the first
four bytes hold the count `m_rc`, the next two the byte size `m_cs_sz` (`rcHeaders`); the
persistent route's relation `RObj` reads headers with these six bytes zero (`HeaderAt`). The
relation of a memory `m` with counted objects at the addresses `C` is the persistent relation on
a *view* `m₀` of `m`: a memory with the same objects and globals and the same bytes outside the
six RC bytes of the headers at `C` (`CountView C m₀ m`):

  `RObjC R C m v a := ∃ m₀, CountView C m₀ m ∧ HeapInv m₀ ∧ RObj R m₀ v a`.

The counts themselves are a separate statement on `m` (`ScalarAt m c 4 (Φ c)`).

* `RObjC.frame`: a change of `m` inside the count word of an object of `C` (`SameOutside m m' c 4`)
  preserves `RObjC` of every value: counting changes no value.
* `incFnLit_RObjC`, `decFnLit_RObjC`: the emitted `pg_inc` and `pg_dec` (VeIR semantics, the
  literals of `RCLink`) on a counted object of `C` with count `k + 1` (resp. `k + 2`) change its
  count to `k + 2` (resp. `k + 1`) and preserve `RObjC` of every value. This is the `inc`/`dec`
  step of the ownership simulation for counts of at least 1 (resp. 2); count 1 is the free path.
* The free path of `pg_dec` (count 1), against VeIR's semantics with the oracle's `pg_free`:
  `decFnLit_free0` (a constructor without object fields: `pg_free`, then return; from the loop
  head `decTop_free0`), `decTop_one`
  (a constructor with one object field, e.g. a unary number cell: from the loop head on `a`,
  `pg_free(a)`, then the loop head on the field), `decTop_box`, `decTop_zero` (the loop exits).
  `decTop_ctor`: a constructor with any number `L + 1 < 256` of object fields: from the loop head,
  `pg_dec` through the oracle on the fields `0 … L − 1` (`decCl_step`, `decCl_loop`,
  `decCl_exit`), `pg_free(a)`, then the loop head on the last field. `decTop_clo`: a closure
  (tag 245) with `nf` captured arguments: `pg_dec` through the oracle on each (`decKl_step`,
  `decKl_loop`, `decKl_exit`), `pg_free(a)`, return. `decTop_other`: tags above 245 (the runtime's
  objects): nothing freed, return.
* Allocation and initialisation on the view: `CountView.alloc` (an allocation in the memory is
  the same allocation in the view), `CountView.store_int`, `CountView.store_ptr` (the same store in
  both keeps the view), `CountView.header`: the counted header `headerWordRC tag other size rc` in
  the memory and the persistent header `headerWord tag other` in the view keep the view with the
  new object counted. So the persistent route's allocation and initialisation of an object, run on
  the view, establish `RObjC` for the counted memory (the allocation rule's frame).
* Freed objects: `CountViewD C D m₀ m` relaxes the view by the liveness of the objects with
  indices in `D` (freed in `m`, live in the view), `RObjF` is the relation on such a view.
  `RObjF.free`: `pg_free` (`pgFreeModel`) preserves `RObjF` of every value — freeing changes no
  value of the view; what freeing may break is a *read*: `CountViewD.heapHolds`, a byte range the
  view holds is held by the memory when it lies in no freed object; `pgFree_frame`: the
  interpreter's `pg_free` kills one object, changes no byte and keeps every range held outside it;
  `CountViewD.scalarAt`, `CountViewD.ptrAt`: a read of the view is a read of the memory when it
  avoids the RC bytes and the memory holds it (the two obligations of a read). The ownership invariant that
  remains to be stated is that the objects reachable from the environment are not freed
  (count ≥ 1). `RObjF.frame`, `RObjF.callRet`: as for `RObjC`.
* The ownership invariant `OwnInv C D P Φ m` (a view with freed objects on which a monotone
  persistent-route property `P` holds, for example the variable state, and the counts `Φ` of the
  objects of `C`): `incFnLit_own`, `decFnLit_own` (one call, count `Φ a ± 1`), and
  `Triple.incLoopOwn`: the `N` calls that the emitter generates for `inc x N` add `N` to the count
  of `x`'s object and keep the invariant — the emitted code of `inc` under the ownership relation;
  `Triple.decLoopOwn` the same for a non-freeing `dec`. `sim_inc_own`, `sim_dec_own`: the `inc` and
  (non-freeing) `dec` rules of the ownership simulation for code, `CTriple` of
  `genCode env (.inc x N …)` from that of the continuation under `OPre` (names of the
  environment old, `OwnInv` with the variable state on the view, the addresses `A` of the
  variables) with the updated count map; `sim_ret_own` the `return` rule (`OPost`).
* `sim_oproj_own`, `sim_cases_own`: the projection and `cases` (constructor discriminant) rules,
  the read obligations (field word or tag byte avoids the RC bytes; the memory holds it, i.e. the
  object is not freed) as hypotheses.
* `sim_seq_own`: **the ownership simulation for the fragment `RCSeq`** (chains of `inc`,
  non-freeing `dec`, projections and `cases` on constructors, ending in `return`), by induction
  from the rules; the post-condition carries the λpure evaluation of the code.
  `rcSeq_inc_dec_ret`: the fragment is inhabited.
* `decTop_chain`: on a unique unary chain (`UChain`: cells of count 1 with one field, ending in a
  box), `pg_dec` calls `pg_free` on exactly the cells, in order, and returns, for a model `F` of
  `pg_free` that changes nothing outside the freed cell (`FreeFrame`). This is the release of a
  unary number (`Nat.succ` cells) with no stack growth.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

/-- `m₀` is `m` up to the six RC bytes (count and size) of the headers at the addresses `C`. -/
structure CountView (C : List Nat) (m₀ m : MemoryState) : Prop where
  objects : m₀.objects = m.objects
  globals : m₀.globals = m.globals
  bytes : ∀ b, b < 2 ^ 64 → (∀ c ∈ C, b < c ∨ c + 6 ≤ b) →
    m₀.byte (UInt64.ofNat b) = m.byte (UInt64.ofNat b)

/-- The relation with counted headers at `C`: the persistent relation on a view. -/
def RObjC (R : RtCtx) (C : List Nat) (m : MemoryState) (v : IVal) (a : Nat) : Prop :=
  ∃ m₀, CountView C m₀ m ∧ HeapInv m₀ ∧ RObj R m₀ v a

/-- Every memory is a view of itself: the persistent relation is the case `C = []`. -/
theorem CountView.refl (C : List Nat) (m : MemoryState) : CountView C m m :=
  ⟨rfl, rfl, fun _ _ _ => rfl⟩

theorem RObjC.of_RObj {R : RtCtx} {C : List Nat} {m : MemoryState} {v : IVal} {a : Nat}
    (hinv : HeapInv m) (h : RObj R m v a) : RObjC R C m v a :=
  ⟨m, CountView.refl C m, hinv, h⟩

theorem HeapHolds.sameObjects {m m' : MemoryState} (h : m'.objects = m.objects) {a n : Nat}
    (hh : HeapHolds m a n) : HeapHolds m' a n := by
  unfold HeapHolds; rw [h]; exact hh

/-- A change inside the count word of an object of `C` is invisible to the view. -/
theorem CountView.sameOutside {C : List Nat} {m₀ m m' : MemoryState} (hv : CountView C m₀ m)
    {c : Nat} (hc : c ∈ C) (hs : SameOutside m m' c 4) : CountView C m₀ m' := by
  refine ⟨hv.objects.trans hs.objects.symm, hv.globals.trans hs.globals.symm, fun b hb hC => ?_⟩
  rw [hv.bytes b hb hC, hs.bytes b hb (by have := hC c hc; omega)]

/-- **Counting changes no value**: `RObjC` is preserved by a change inside a count word. -/
theorem RObjC.frame {R : RtCtx} {C : List Nat} {m m' : MemoryState} {c : Nat} (hc : c ∈ C)
    (hs : SameOutside m m' c 4) {v : IVal} {a : Nat} (h : RObjC R C m v a) : RObjC R C m' v a := by
  obtain ⟨m₀, hv, hinv, hr⟩ := h
  exact ⟨m₀, hv.sameOutside hc hs, hinv, hr⟩

/-- The call depth is invisible to the view. -/
theorem CountView.depth {C : List Nat} {m₀ m : MemoryState} (hv : CountView C m₀ m) (d : Nat) :
    CountView C m₀ ({ m with depth := d } : MemoryState) :=
  ⟨hv.objects, hv.globals, fun b hb hC => hv.bytes b hb hC⟩

/-- The return of a call: the view returns too. -/
theorem CountView.popFrame {C : List Nat} {m₀ m : MemoryState} (hv : CountView C m₀ m) (d : Nat) :
    CountView C (m₀.popFrame d) (m.popFrame d) := by
  refine ⟨?_, hv.globals, fun b hb hC => hv.bytes b hb hC⟩
  simp only [MemoryState.popFrame, hv.objects]

/-- `RObjC` across a call that changes the memory `{m with depth := m.depth + 1}` to `m'` inside
    one count word and returns (`popFrame`). -/
theorem RObjC.call {R : RtCtx} {C : List Nat} {m m' : MemoryState} {c : Nat} (hc : c ∈ C)
    (hs : SameOutside ({ m with depth := m.depth + 1 } : MemoryState) m' c 4) {v : IVal} {a : Nat}
    (h : RObjC R C m v a) : RObjC R C (m'.popFrame m.depth) v a := by
  obtain ⟨m₀, hv, hinv, hr⟩ := h
  exact ⟨m₀.popFrame m.depth, ((hv.depth _).sameOutside hc hs).popFrame _,
    heapInv_popFrame hinv _, RObj_mono_ext (extends_popFrame _ _) v a hr⟩

variable {T : MTy → TypeAttr} {call : CallOracle}

/-- **`inc` under the counted relation**: `pg_inc` on an object of `C` with count `k + 1` sets
    the count to `k + 2` and preserves `RObjC` of every value. -/
theorem incFnLit_RObjC {sg : IntegerType.Signedness} (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {R : RtCtx} {C : List Nat} (a : Pointer) (hc : a.address.toNat ∈ C) (m : MemoryState) (f : Nat)
    (h : a.address.toNat % 2 = 0) (h0 : a.address.toNat ≠ 0) {k : Nat}
    (hs : ScalarAt m a.address.toNat 4 (k + 1)) (hk : k + 2 < 2 ^ 32) :
    ∃ m'', runFuncCFG T call (f + 4) incFnLit #[.addr (.val a)] m = .ok (m'', #[.addr (.val a)]) ∧
      ScalarAt m'' a.address.toNat 4 (k + 2) ∧
      ∀ v b, RObjC R C m v b → RObjC R C m'' v b := by
  obtain ⟨m', hrun, hsc, hso⟩ := incFnLit_count (call := call) hT a m f h h0 hs hk
  exact ⟨m'.popFrame m.depth, hrun, hsc.mono (extends_popFrame _ _),
    fun v b hr => hr.call hc hso⟩

/-- **`dec` under the counted relation** (no free): `pg_dec` on an object of `C` with count
    `k + 2` sets the count to `k + 1` and preserves `RObjC` of every value. -/
theorem decFnLit_RObjC {sg : IntegerType.Signedness} (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {R : RtCtx} {C : List Nat} (a : Pointer) (hc : a.address.toNat ∈ C) (m : MemoryState) (f : Nat)
    (h : a.address.toNat % 2 = 0) (h0 : a.address.toNat ≠ 0) {k : Nat}
    (hs : ScalarAt m a.address.toNat 4 (k + 2)) :
    ∃ m'', runFuncCFG T call (f + 6) decFnLit #[.addr (.val a)] m = .ok (m'', #[.addr (.val a)]) ∧
      ScalarAt m'' a.address.toNat 4 (k + 1) ∧
      ∀ v b, RObjC R C m v b → RObjC R C m'' v b := by
  obtain ⟨m', hrun, hsc, hso⟩ := decFnLit_count (call := call) hT a m f h h0 hs
  exact ⟨m'.popFrame m.depth, hrun, hsc.mono (extends_popFrame _ _),
    fun v b hr => hr.call hc hso⟩

/-! ## Freed objects -/

/-- The object `o` of the view, killed when its index is in `D` (freed by `pg_free`). -/
def killIf (D : List Nat) (i : Nat) (o : MemoryObject) : MemoryObject :=
  if i ∈ D then { o with live := false } else o

/-- `m₀` is `m` up to the six RC bytes of the headers at `C` and up to the liveness of the objects
    whose indices are in `D` (freed in `m`, live in the view). -/
structure CountViewD (C D : List Nat) (m₀ m : MemoryState) : Prop where
  size : m.objects.size = m₀.objects.size
  objects : ∀ i (h : i < m₀.objects.size), m.objects[i]? = some (killIf D i m₀.objects[i])
  globals : m₀.globals = m.globals
  bytes : ∀ b, b < 2 ^ 64 → (∀ c ∈ C, b < c ∨ c + 6 ≤ b) →
    m₀.byte (UInt64.ofNat b) = m.byte (UInt64.ofNat b)

/-- The relation with counted headers at `C` and freed objects: the persistent relation on a view
    in which no object is freed. -/
def RObjF (R : RtCtx) (C : List Nat) (m : MemoryState) (v : IVal) (a : Nat) : Prop :=
  ∃ m₀ D, CountViewD C D m₀ m ∧ HeapInv m₀ ∧ RObj R m₀ v a

theorem CountView.toD {C : List Nat} {m₀ m : MemoryState} (hv : CountView C m₀ m) :
    CountViewD C [] m₀ m := by
  refine ⟨by rw [hv.objects], fun i h => ?_, hv.globals, hv.bytes⟩
  simp [killIf, ← hv.objects, h]

theorem RObjC.toF {R : RtCtx} {C : List Nat} {m : MemoryState} {v : IVal} {a : Nat}
    (h : RObjC R C m v a) : RObjF R C m v a := by
  obtain ⟨m₀, hv, hinv, hr⟩ := h
  exact ⟨m₀, [], hv.toD, hinv, hr⟩

/-- **Freeing changes no value**: `pg_free` (`pgFreeModel`) kills one object of `m`; the view keeps
    it, with its index added to `D`. -/
theorem CountViewD.free {C D : List Nat} {m₀ m m' : MemoryState} (hv : CountViewD C D m₀ m)
    {p : Pointer} {rs : Array RuntimeValue} (hf : pgFreeModel #[.addr (.val p)] m = .ok (m', rs)) :
    ∃ i, CountViewD C (i :: D) m₀ m' := by
  simp only [pgFreeModel, List.toList_toArray] at hf
  split at hf
  · rename_i i hi
    simp only [Interp.ok.injEq, Prod.mk.injEq] at hf
    obtain ⟨rfl, -⟩ := hf
    refine ⟨i, ⟨by simp [hv.size], fun j hj => ?_, hv.globals, hv.bytes⟩⟩
    have hj' : j < m.objects.size := by rw [hv.size]; exact hj
    have hoj := hv.objects j hj
    simp only [Array.getElem?_modify]
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, hoj]
      simp [killIf]
      split <;> exact ⟨rfl, rfl, rfl⟩
    · rw [if_neg hij, hoj]
      simp [killIf, Ne.symm hij]
  · cases hf

/-- **The interpreter's `pg_free`** (`pgFreeModel`) kills one heap object `o` whose base is the
    argument, changes no byte, and keeps every byte range held outside `o`. -/
theorem pgFree_frame {m m' : MemoryState} {p : Pointer} {rs : Array RuntimeValue}
    (hf : pgFreeModel #[.addr (.val p)] m = .ok (m', rs)) :
    ∃ (i : Nat) (o : MemoryObject), m.objects[i]? = some o ∧ o.base = p.address ∧ m'.bytes = m.bytes ∧
      m'.globals = m.globals ∧
      ∀ b n, 0 < n → HeapHolds m b n → (b + n ≤ o.base.toNat ∨ o.base.toNat + o.size ≤ b) →
        HeapHolds m' b n := by
  simp only [pgFreeModel, List.toList_toArray] at hf
  split at hf
  · rename_i i hi
    simp only [Interp.ok.injEq, Prod.mk.injEq] at hf
    obtain ⟨rfl, -⟩ := hf
    obtain ⟨hlt, hpi, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
    refine ⟨i, m.objects[i], Array.getElem?_eq_getElem hlt, ?_, rfl, rfl, fun b n hn hh hd => ?_⟩
    · simp only [Bool.and_eq_true, beq_iff_eq] at hpi; exact hpi.1.1.1
    obtain ⟨o', ho', hl, hfr, h1, h2, h3⟩ := hh
    obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem ho'
    have hji : j ≠ i := by
      rintro rfl; omega
    refine ⟨m.objects[j], ?_, hl, hfr, h1, h2, h3⟩
    apply Array.mem_of_getElem? (i := j)
    simp only [Array.getElem?_modify, if_neg (Ne.symm hji)]
    exact Array.getElem?_eq_getElem hj
  · cases hf
/-- **Reads of the view are reads of the memory**: `k` bytes at `b` that the view holds with value
    `v` hold `v` in the memory when they avoid the RC bytes of `C` and the memory holds them (the
    object is not freed). These are the two obligations of a read under the ownership relation. -/
theorem CountViewD.scalarAt {C D : List Nat} {m₀ m : MemoryState} (hv : CountViewD C D m₀ m)
    {b k v : Nat} (hs : ScalarAt m₀ b k v) (hC : ∀ c ∈ C, b + k ≤ c ∨ c + 6 ≤ b)
    (hh : HeapHolds m b k) : ScalarAt m b k v := by
  refine ⟨hs.1, ?_, fun i hi => ?_⟩
  · simpa using hh
  · have hlt := hs.2.1.lt
    simp only [leBytes_length] at hi hlt
    rw [← hv.bytes (b + i) (by omega) (fun c hc => by have := hC c hc; omega)]
    exact hs.2.2 i (by simpa using hi)

theorem CountViewD.ptrAt {C D : List Nat} {m₀ m : MemoryState} (hv : CountViewD C D m₀ m)
    {b q : Nat} (hs : PtrAt m₀ b q) (hC : ∀ c ∈ C, b + 8 ≤ c ∨ c + 6 ≤ b)
    (hh : HeapHolds m b 8) : PtrAt m b q :=
  hv.scalarAt hs hC hh
theorem RObjF.free {R : RtCtx} {C : List Nat} {m m' : MemoryState} {p : Pointer}
    {rs : Array RuntimeValue} (hf : pgFreeModel #[.addr (.val p)] m = .ok (m', rs)) {v : IVal}
    {a : Nat} (h : RObjF R C m v a) : RObjF R C m' v a := by
  obtain ⟨m₀, D, hv, hinv, hr⟩ := h
  obtain ⟨i, hv'⟩ := hv.free hf
  exact ⟨m₀, i :: D, hv', hinv, hr⟩

theorem CountViewD.sameOutside {C D : List Nat} {m₀ m m' : MemoryState} (hv : CountViewD C D m₀ m)
    {c : Nat} (hc : c ∈ C) (hs : SameOutside m m' c 4) : CountViewD C D m₀ m' := by
  refine ⟨by rw [hs.objects, hv.size], fun i h => by rw [hs.objects]; exact hv.objects i h,
    hv.globals.trans hs.globals.symm, fun b hb hC => ?_⟩
  rw [hv.bytes b hb hC, hs.bytes b hb (by have := hC c hc; omega)]

theorem RObjF.frame {R : RtCtx} {C : List Nat} {m m' : MemoryState} {c : Nat} (hc : c ∈ C)
    (hs : SameOutside m m' c 4) {v : IVal} {a : Nat} (h : RObjF R C m v a) : RObjF R C m' v a := by
  obtain ⟨m₀, D, hv, hinv, hr⟩ := h
  exact ⟨m₀, D, hv.sameOutside hc hs, hinv, hr⟩

theorem CountViewD.depth {C D : List Nat} {m₀ m : MemoryState} (hv : CountViewD C D m₀ m) (d : Nat) :
    CountViewD C D m₀ ({ m with depth := d } : MemoryState) :=
  ⟨hv.size, hv.objects, hv.globals, hv.bytes⟩

theorem CountViewD.popFrame {C D : List Nat} {m₀ m : MemoryState} (hv : CountViewD C D m₀ m)
    (d : Nat) : CountViewD C D (m₀.popFrame d) (m.popFrame d) := by
  refine ⟨by simp [MemoryState.popFrame, hv.size], fun i h => ?_, hv.globals, hv.bytes⟩
  simp only [MemoryState.popFrame, Array.size_map] at h ⊢
  rw [Array.getElem?_map, hv.objects i h, Array.getElem_map]
  simp only [Option.map_some, Option.some.injEq, killIf]
  by_cases hD : i ∈ D <;> by_cases hfr : m₀.objects[i].frame = some (d + 1) <;> simp [hD, hfr]

/-- `RObjF` across a call that changes one count word and returns. -/
theorem RObjF.callRet {R : RtCtx} {C : List Nat} {m m' : MemoryState} {c : Nat} (hc : c ∈ C)
    (hs : SameOutside ({ m with depth := m.depth + 1 } : MemoryState) m' c 4) {v : IVal} {a : Nat}
    (h : RObjF R C m v a) : RObjF R C (m'.popFrame m.depth) v a := by
  obtain ⟨m₀, D, hv, hinv, hr⟩ := h
  exact ⟨m₀.popFrame m.depth, D, ((hv.depth _).sameOutside hc hs).popFrame _,
    heapInv_popFrame hinv _, RObj_mono_ext (extends_popFrame _ _) v a hr⟩

/-- Reads of the view are reads of the memory away from the freed objects: a byte range held by
    the view whose objects are not freed is held by the memory. -/
theorem CountViewD.heapHolds {C D : List Nat} {m₀ m : MemoryState} (hv : CountViewD C D m₀ m)
    {b n : Nat} (hh : HeapHolds m₀ b n)
    (hD : ∀ i (h : i < m₀.objects.size), i ∈ D → m₀.objects[i].base.toNat ≤ b →
      b + n ≤ m₀.objects[i].base.toNat + m₀.objects[i].size → False) :
    HeapHolds m b n := by
  obtain ⟨o, ho, hl, hf, h1, h2, h3⟩ := hh
  obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem ho
  have hoi := hv.objects i hi
  have hnD : i ∉ D := fun hm => hD i hi hm h1 h2
  rw [killIf, if_neg hnD] at hoi
  exact ⟨m₀.objects[i], Array.mem_of_getElem? hoi, hl, hf, h1, h2, h3⟩

/-! ## Allocation and stores on the view -/

/-- A store done on the memory and on its view, writing the same bytes, keeps the view. -/
theorem CountView.store {C : List Nat} {m₀ m m₀' m' : MemoryState} (hv : CountView C m₀ m)
    {a : Nat} {v : RuntimeValue} (ha : a < 2 ^ 64) (hn : a + storeBytes v ≤ 2 ^ 64)
    (hs : m.llvmStore (ptrAt a) v = .ok m') (hs₀ : m₀.llvmStore (ptrAt a) v = .ok m₀')
    (hin : ∀ i, i < storeBytes v → m₀'.byte (UInt64.ofNat (a + i)) = m'.byte (UInt64.ofNat (a + i))) :
    CountView C m₀' m' := by
  obtain ⟨ho, hg, -, -⟩ := MemoryState.llvmStore_objects hs
  obtain ⟨ho₀, hg₀, -, -⟩ := MemoryState.llvmStore_objects hs₀
  have hpa : (ptrAt a).address.toNat = a := ptrAt_address ha
  refine ⟨by rw [ho, ho₀, hv.objects], by rw [hg, hg₀, hv.globals], fun b hb hC => ?_⟩
  by_cases hr : a ≤ b ∧ b < a + storeBytes v
  · have := hin (b - a) (by omega)
    rwa [show a + (b - a) = b by omega] at this
  · have hd : b < (ptrAt a).address.toNat ∨ (ptrAt a).address.toNat + storeBytes v ≤ b := by
      rw [hpa]; omega
    rw [llvmStore_byte_other hs₀ hb (by rw [hpa]; exact hn) hd,
      llvmStore_byte_other hs hb (by rw [hpa]; exact hn) hd, hv.bytes b hb hC]

/-- The same integer store on the memory and on its view keeps the view. -/
theorem CountView.store_int {C : List Nat} {m₀ m m₀' m' : MemoryState} (hv : CountView C m₀ m)
    {a w : Nat} (hw : w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64) {x : BitVec w} (ha : a + w / 8 ≤ 2 ^ 64)
    (ha' : a < 2 ^ 64)
    (hs : m.llvmStore (ptrAt a) (.int w (.val x)) = .ok m')
    (hs₀ : m₀.llvmStore (ptrAt a) (.int w (.val x)) = .ok m₀') : CountView C m₀' m' := by
  have hsb : storeBytes (.int w (.val x)) = w / 8 := by simp only [storeBytes]; omega
  refine hv.store ha' (by rw [hsb]; exact ha) hs hs₀ fun i hi => ?_
  rw [hsb] at hi
  have e := ptrAt_add (j := i) ha'
  rw [← e, llvmStore_int_bytes hw hs₀ hi, llvmStore_int_bytes hw hs hi]

/-- The same pointer store on the memory and on its view keeps the view. -/
theorem CountView.store_ptr {C : List Nat} {m₀ m m₀' m' : MemoryState} (hv : CountView C m₀ m)
    {a : Nat} {q : Pointer} (ha : a + 8 ≤ 2 ^ 64) (ha' : a < 2 ^ 64)
    (hs : m.llvmStore (ptrAt a) (.addr (.val q)) = .ok m')
    (hs₀ : m₀.llvmStore (ptrAt a) (.addr (.val q)) = .ok m₀') : CountView C m₀' m' := by
  refine hv.store ha' (by simp only [storeBytes]; exact ha) hs hs₀ fun i hi => ?_
  simp only [storeBytes] at hi
  have e := ptrAt_add (j := i) ha'
  rw [← e, llvmStore_ptr_bytes hs₀ hi, llvmStore_ptr_bytes hs hi]

/-- An allocation in the memory is the same allocation in its view. -/
theorem CountView.alloc {C : List Nat} {m₀ m m' : MemoryState} (hv : CountView C m₀ m)
    (hl : m₀.heapLimit = m.heapLimit) {sz : UInt64} {fr : Option Nat} {p : Pointer}
    (h : m.alloc sz fr = .ok (m', p)) :
    m₀.alloc sz fr = .ok ({ m₀ with objects := m'.objects }, p) ∧
      CountView C ({ m₀ with objects := m'.objects } : MemoryState) m' := by
  have hnb : m₀.nextBase = m.nextBase := by simp only [MemoryState.nextBase, hv.objects]
  unfold MemoryState.alloc at h ⊢
  simp only [hnb, hl] at h ⊢
  by_cases hc : m.nextBase + sz.toNat + 1 > 2 ^ 64 ∨ m.nextBase + sz.toNat + 1 > m.heapLimit
  · rw [if_pos hc] at h; cases h
  · rw [if_neg hc] at h ⊢
    simp only [Interp.pure_eq, Interp.ok.injEq, Prod.mk.injEq] at h ⊢
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨⟨by simp [hv.objects], rfl⟩, rfl, hv.globals, fun b hb hC => hv.bytes b hb hC⟩

theorem headerWordRC_div {t o s rc j : Nat} (hs : s < 2 ^ 16) (hrc : rc < 2 ^ 32) (hj : 6 ≤ j)
    (hj8 : j < 8) : headerWordRC t o s rc / 2 ^ (8 * j) = headerWord t o / 2 ^ (8 * j) := by
  unfold headerWordRC headerWord
  rw [if_pos hs]
  rcases (by omega : j = 6 ∨ j = 7) with rfl | rfl <;> simp only [Nat.reduceMul, Nat.reducePow] at * <;> omega

theorem headerWordRC_byte_hi {t o s rc j : Nat} (hs : s < 2 ^ 16) (hrc : rc < 2 ^ 32) (hj : 6 ≤ j)
    (hj8 : j < 8) :
    UInt8.ofNat (headerWordRC t o s rc / 2 ^ (8 * j)) = UInt8.ofNat (headerWord t o / 2 ^ (8 * j)) := by
  rw [headerWordRC_div hs hrc hj hj8]

/-- **A counted header in the memory, the persistent header in the view.** The store of the
    header word `headerWordRC tag other size rc` (the emitter's `rcHeaders`) at `c` in the memory
    and of `headerWord tag other` (the persistent route's header) at `c` in the view keep the view,
    with `c` counted. So the persistent route's allocation of an object, run on the view, gives
    the counted relation `RObjC` with `c :: C`. -/
theorem CountView.header {C : List Nat} {m₀ m m₀' m' : MemoryState} (hv : CountView C m₀ m)
    {c t o s rc : Nat} (hc : c + 8 ≤ 2 ^ 64) (hs : s < 2 ^ 16) (hrc : rc < 2 ^ 32)
    (hW : headerWordRC t o s rc < 2 ^ 64) (hW₀ : headerWord t o < 2 ^ 64)
    (hst : m.llvmStore (ptrAt c) (.int 64 (.val (BitVec.ofNat 64 (headerWordRC t o s rc)))) = .ok m')
    (hst₀ : m₀.llvmStore (ptrAt c) (.int 64 (.val (BitVec.ofNat 64 (headerWord t o)))) = .ok m₀') :
    CountView (c :: C) m₀' m' := by
  obtain ⟨ho, hg, -, -⟩ := MemoryState.llvmStore_objects hst
  obtain ⟨ho₀, hg₀, -, -⟩ := MemoryState.llvmStore_objects hst₀
  have hc' : c < 2 ^ 64 := by omega
  have hpa : (ptrAt c).address.toNat = c := ptrAt_address hc'
  refine ⟨by rw [ho, ho₀, hv.objects], by rw [hg, hg₀, hv.globals], fun b hb hC => ?_⟩
  have hcC := hC c (by simp)
  by_cases hr : c ≤ b ∧ b < c + 8
  · have h1 := llvmStore_int_bytes' (j := b - c) (by omega) hW hc' hst (by omega)
    have h2 := llvmStore_int_bytes' (j := b - c) (by omega) hW₀ hc' hst₀ (by omega)
    rw [show c + (b - c) = b by omega] at h1 h2
    rw [h1, h2, headerWordRC_byte_hi hs hrc (by omega) (by omega)]
  · have hd : b < (ptrAt c).address.toNat ∨ (ptrAt c).address.toNat + storeBytes
        (.int 64 (.val (BitVec.ofNat 64 0))) ≤ b := by
      rw [hpa]; simp only [storeBytes]; omega
    rw [llvmStore_byte_other hst₀ hb (by rw [hpa]; simp only [storeBytes]; omega) (by
        rw [hpa]; simp only [storeBytes] at hd ⊢; omega),
      llvmStore_byte_other hst hb (by rw [hpa]; simp only [storeBytes]; omega) (by
        rw [hpa]; simp only [storeBytes] at hd ⊢; omega),
      hv.bytes b hb (fun c' h => hC c' (by simp [h]))]

/-! ## The free path of `pg_dec` -/

theorem load_depth_i8 {sg : IntegerType.Signedness} (hT : (T (.i 8)).val = .integerType ⟨8, sg⟩)
    {m : MemoryState} {a w : Nat} (h0 : a ≠ 0) (hs : ScalarAt m a 1 w) :
    ({ m with depth := m.depth + 1 } : MemoryState).llvmLoad (ptrAt a) (T (.i 8)) =
      .ok (.int 8 (.val (BitVec.ofNat 8 w))) :=
  llvmLoad_i8_of_scalarAt (m := { m with depth := m.depth + 1 }) hs h0 hT

theorem tag_ult {t : Nat} (h : t < 245) : (BitVec.setWidth 64 (BitVec.ofNat 8 t)).ult 245#64 = true := by
  have h8 : t < 256 := by omega
  simp only [BitVec.ult, BitVec.toNat_setWidth, BitVec.toNat_ofNat, decide_eq_true_eq]
  rw [Nat.mod_eq_of_lt h8, Nat.mod_eq_of_lt (by omega)]
  simpa using h

set_option maxHeartbeats 4000000 in
theorem decFnLit_free0 {sg8 sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
    (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    (a : Pointer) (m : MemoryState) (f : Nat) (h : a.address.toNat % 2 = 0)
    (h0 : a.address.toNat ≠ 0) (hs : ScalarAt m a.address.toNat 4 1)
    {t : Nat} (ht : ScalarAt m (a.address.toNat + 7) 1 t) (htl : t < 245)
    (hn : ScalarAt m (a.address.toNat + 6) 1 0)
    {mf : MemoryState} {rf : RuntimeValue}
    (hfree : call (sym "pg_free") #[.addr (.val a)] ({ m with depth := m.depth + 1 } : MemoryState) =
      .ok (mf, #[rf])) :
    runFuncCFG T call (f + 8) decFnLit #[.addr (.val a)] m = .ok (mf.popFrame m.depth, #[.addr (.val a)]) := by
  have h' : a.address.toBitVec.toNat % 2 = 0 := by simpa using h
  have hlt := hs.2.1.lt
  simp (maxSteps := 2000000) [runFuncCFG, decFnLit, runFrom, execOps, execOp, regs_set_apply, castSem, binopSem, Regs.int,
    LLVM.IntPred.fromNat, blockOf, bindInto, bindArgs, LLVM.Int.and, LLVM.Int.icmp, LLVM.IntPred.eval,
    lowbit_and, h', h, Id.run, load_depth_i32' hT h0 hs, gepSem_lit,
    load_depth_i8 hT8 (by omega) ht, load_depth_i8 hT8 (by omega) hn, LLVM.Int.zext, hfree, tag_ult htl]

theorem gep8_addr (a : Pointer) :
    ({ address := UInt64.ofInt (a.address.toNat : Int) + UInt64.ofInt 8 + UInt64.ofInt 0 } : Pointer) =
      ptrAt (a.address.toNat + 8) := by
  simp only [ptrAt]
  congr 1
  rw [show (8:Int) = ((8:Nat):Int) from rfl, show (0:Int) = ((0:Nat):Int) from rfl, uint64_ofInt_nat,
    uint64_ofInt_nat, uint64_ofInt_nat]
  apply UInt64.toNat_inj.mp
  simp [UInt64.toNat_add, UInt64.toNat_ofNat]

/-- The `top` block of `pg_dec` (the loop head: `o1` is the object being decremented). -/
abbrev decTop : MBlock := decFnLit.blocks[1]!

set_option maxHeartbeats 4000000 in
/-- **The free path of `pg_dec` for a one-field constructor** (a unary number cell, `Nat.succ`):
    from the loop head on a unique object `a` (count 1, tag below 245, one object field holding
    `w`), `pg_dec` calls `pg_free(a)` and continues at the loop head on `w`. -/
theorem decTop_one {sg8 sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
    (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) {pa : LLVM.PointerType}
    (hTp : (T .ptr).val = .llvmPointerType pa)
    (a : Pointer) (m : MemoryState) (f : Nat) (regs : Regs)
    (hr : regs "o1" = some (.addr (.val a)))
    (h : a.address.toNat % 2 = 0) (h0 : a.address.toNat ≠ 0) (hs : ScalarAt m a.address.toNat 4 1)
    {t : Nat} (ht : ScalarAt m (a.address.toNat + 7) 1 t) (htl : t < 245)
    (hn : ScalarAt m (a.address.toNat + 6) 1 1) {w : Nat}
    (hw : PtrAt m (a.address.toNat + 8) w)
    {mf : MemoryState} {rf : RuntimeValue}
    (hfree : call (sym "pg_free") #[.addr (.val a)] m = .ok (mf, #[rf])) :
    ∃ regs', regs' "x0" = regs "x0" ∧ regs' "o1" = some (.addr (.val ⟨UInt64.ofNat w⟩)) ∧
      runFrom T call decFnLit.blocks (f + 8) decTop.ops.toList decTop.term regs m =
        runFrom T call decFnLit.blocks f decTop.ops.toList decTop.term regs' mf := by
  have h' : a.address.toBitVec.toNat % 2 = 0 := by simpa using h
  have hlt := hw.2.1.lt
  have l32 := llvmLoad_i32_of_scalarAt hs h0 hT
  rw [ptrAt_toNat] at l32
  have l7 := llvmLoad_i8_of_scalarAt ht (by omega) hT8
  have l6 := llvmLoad_i8_of_scalarAt hn (by omega) hT8
  have l8 := llvmLoad_ptr_of_wordAt hw (by omega) hTp
  have hp8 : (ptrAt (a.address.toNat + 8)).address.toNat = a.address.toNat + 8 := ptrAt_address (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  rotate_left 3
  · simp (maxSteps := 2000000) [decTop, decFnLit, runFrom, execOps, execOp, regs_set_apply, castSem,
      binopSem, Regs.int, LLVM.IntPred.fromNat, blockOf, bindInto, LLVM.Int.and, LLVM.Int.icmp,
      LLVM.IntPred.eval, lowbit_and, h', h, Id.run, l32, gepSem_lit, l7, l6, LLVM.Int.zext, hfree,
      tag_ult htl, hr, hp8, l8, LLVM.Int.sub, LLVM.Int.mul, LLVM.Int.add, gep8_addr a]
    rfl
  · simp [regs_set_apply]
  · simp [regs_set_apply]

set_option maxHeartbeats 4000000 in
/-- The free path of `pg_dec` from the loop head for a constructor without object fields: on a
    unique object `a` (count 1, tag below 245, no object field), `pg_free(a)`, then return `x0`. -/
theorem decTop_free0 {sg8 sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
    (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    (a : Pointer) (m : MemoryState) (f : Nat) (regs : Regs)
    (hr : regs "o1" = some (.addr (.val a))) {x0v : RuntimeValue} (hx : regs "x0" = some x0v)
    (h : a.address.toNat % 2 = 0) (h0 : a.address.toNat ≠ 0) (hs : ScalarAt m a.address.toNat 4 1)
    {t : Nat} (ht : ScalarAt m (a.address.toNat + 7) 1 t) (htl : t < 245)
    (hn : ScalarAt m (a.address.toNat + 6) 1 0)
    {mf : MemoryState} {rf : RuntimeValue}
    (hfree : call (sym "pg_free") #[.addr (.val a)] m = .ok (mf, #[rf])) :
    runFrom T call decFnLit.blocks (f + 8) decTop.ops.toList decTop.term regs m = .ok (x0v, mf) := by
  have h' : a.address.toBitVec.toNat % 2 = 0 := by simpa using h
  have hlt := ht.2.1.lt
  have l32 := llvmLoad_i32_of_scalarAt hs h0 hT
  rw [ptrAt_toNat] at l32
  have l7 := llvmLoad_i8_of_scalarAt ht (by omega) hT8
  have l6 := llvmLoad_i8_of_scalarAt hn (by omega) hT8
  simp (maxSteps := 2000000) [decTop, decFnLit, runFrom, execOps, execOp, regs_set_apply, castSem,
      binopSem, Regs.int, LLVM.IntPred.fromNat, blockOf, bindInto, LLVM.Int.and, LLVM.Int.icmp,
      LLVM.IntPred.eval, lowbit_and, h', h, Id.run, l32, gepSem_lit, l7, l6, LLVM.Int.zext, hfree,
      tag_ult htl, hr, hx]

/-- The exit of the loop of `pg_dec`: on a box, `pg_dec` returns its argument `x0`. -/
theorem decTop_box (a : Pointer) (m : MemoryState) (f : Nat) (regs : Regs)
    (hr : regs "o1" = some (.addr (.val a))) (h : a.address.toNat % 2 = 1) {x0v : RuntimeValue}
    (hx : regs "x0" = some x0v) :
    runFrom T call decFnLit.blocks (f + 2) decTop.ops.toList decTop.term regs m = .ok (x0v, m) := by
  have h' : a.address.toBitVec.toNat % 2 = 1 := by simpa using h
  simp [decTop, decFnLit, runFrom, execOps, execOp, regs_set_apply, castSem,
      binopSem, Regs.int, LLVM.IntPred.fromNat, blockOf, bindInto, LLVM.Int.and, LLVM.Int.icmp,
      LLVM.IntPred.eval, lowbit_and, h', h, Id.run, hr, hx]

/-- The exit of the loop of `pg_dec`: on a persistent object (count 0), `pg_dec` returns `x0`. -/
theorem decTop_zero {sg : IntegerType.Signedness} (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    (a : Pointer) (m : MemoryState) (f : Nat) (regs : Regs)
    (hr : regs "o1" = some (.addr (.val a))) (h : a.address.toNat % 2 = 0) (h0 : a.address.toNat ≠ 0)
    (hs : ScalarAt m a.address.toNat 4 0) {x0v : RuntimeValue} (hx : regs "x0" = some x0v) :
    runFrom T call decFnLit.blocks (f + 3) decTop.ops.toList decTop.term regs m = .ok (x0v, m) := by
  have h' : a.address.toBitVec.toNat % 2 = 0 := by simpa using h
  have l32 := llvmLoad_i32_of_scalarAt hs h0 hT
  rw [ptrAt_toNat] at l32
  simp [decTop, decFnLit, runFrom, execOps, execOp, regs_set_apply, castSem,
      binopSem, Regs.int, LLVM.IntPred.fromNat, blockOf, bindInto, LLVM.Int.and, LLVM.Int.icmp,
      LLVM.IntPred.eval, lowbit_and, h', h, Id.run, hr, hx, l32]
/-! ## Constructors with several fields -/

/-- The loop block `cl` of `pg_dec` (over the first object fields of a freed constructor). -/
abbrev decCl : MBlock := decFnLit.blocks[9]!

theorem ofNat64_mul8 {k : Nat} (hk : k < 256) :
    BitVec.ofNat 64 k * 8#64 = BitVec.ofNat 64 (8 * k) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul] <;> omega

theorem ofNat64_toInt {k : Nat} (hk : k < 2 ^ 63) : (BitVec.ofNat 64 k).toInt = (k : Int) := by
  rw [toInt_of_lt (by simp; omega)]; simp; omega

theorem ofNat64_add1 {k : Nat} (hk : k < 256) :
    BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add] <;> omega

theorem ofNat64_ult {k L : Nat} (hk : k < 256) (hL : L < 256) :
    (BitVec.ofNat 64 k).ult (BitVec.ofNat 64 L) = decide (k < L) := by
  simp [BitVec.ult]; omega

set_option maxHeartbeats 4000000 in
/-- One iteration of the loop `cl`: `pg_dec` on field `k` through the oracle, then the loop on
    `k + 1`. -/
theorem decCl_step {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa)
    (a : Nat) (ha : a + 8 + 8 * 256 < 2 ^ 64) (k L : Nat) (hkL : k < L) (hL : L < 256)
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
/-- The exit of the loop `cl` (`k = L`): the last field `w` is read, `pg_free(a)`, then the loop
    head on `w`. -/
theorem decCl_exit {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa)
    (a : Nat) (ha : a + 8 + 8 * 256 < 2 ^ 64) (L : Nat) (hL : L < 256)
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

/-- The loop `cl` from `k` to `L`: `pg_dec` on the fields `k … L − 1` through the oracle (the
    memories `M k … M L`), the last field `w L` read in `M L`, `pg_free(a)`, then the loop head on
    `w L`. -/
theorem decCl_loop {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa)
    (a : Nat) (ha : a + 8 + 8 * 256 < 2 ^ 64) (L : Nat) (hL : L < 256)
    (M : Nat → MemoryState) (w : Nat → Nat) (r : Nat → RuntimeValue)
    (hw : ∀ k, k ≤ L → PtrAt (M k) (a + 8 + 8 * k) (w k))
    (hcall : ∀ k, k < L →
      call (sym "pg_dec") #[.addr (.val ⟨UInt64.ofNat (w k)⟩)] (M k) = .ok (M (k + 1), #[r k]))
    {mf : MemoryState} {rf : RuntimeValue}
    (hfree : call (sym "pg_free") #[.addr (.val ⟨UInt64.ofNat a⟩)] (M L) = .ok (mf, #[rf])) (f : Nat) :
    ∀ j k (regs : Regs), k + j = L →
      regs "k27" = some (.int 64 (.val (BitVec.ofNat 64 k))) →
      regs "v24" = some (.int 64 (.val (BitVec.ofNat 64 L))) →
      regs "a25" = some (.addr (.val (ptrAt (a + 8)))) →
      regs "o1" = some (.addr (.val ⟨UInt64.ofNat a⟩)) →
      ∃ regs', regs' "x0" = regs "x0" ∧ regs' "o1" = some (.addr (.val ⟨UInt64.ofNat (w L)⟩)) ∧
        runFrom T call decFnLit.blocks (f + 2 * j + 2) decCl.ops.toList decCl.term regs (M k) =
          runFrom T call decFnLit.blocks f decTop.ops.toList decTop.term regs' mf
  | 0, k, regs, hkj, hk, hv24, ha25, ho1 => by
    obtain rfl : k = L := by omega
    simpa using decCl_exit (call := call) hTp a ha k hL (M k) f regs (hw k (Nat.le_refl _)) hfree hk hv24 ha25 ho1
  | j + 1, k, regs, hkj, hk, hv24, ha25, ho1 => by
    obtain ⟨regs₁, hsame, hk₁, hstep⟩ := decCl_step (call := call) hTp a ha k L (by omega) hL (M k)
      (M (k + 1)) (f + 2 * j + 2) regs (hw k (by omega)) (hcall k (by omega)) hk hv24 ha25
    obtain ⟨regs', hx', ho', hrest⟩ := decCl_loop hTp a ha L hL M w r hw hcall hfree f j (k + 1) regs₁
      (by omega) hk₁ (by rw [hsame] <;> simp [hv24]) (by rw [hsame] <;> simp [ha25])
      (by rw [hsame] <;> simp [ho1])
    refine ⟨regs', by rw [hx', hsame] <;> simp, ho', ?_⟩
    rw [show f + 2 * (j + 1) + 2 = f + 2 * j + 2 + 2 by omega, hstep, hrest]

theorem ofNat64_sub1 {n : Nat} (hn : 1 ≤ n) (hn' : n < 256) :
    BitVec.ofNat 64 n - 1#64 = BitVec.ofNat 64 (n - 1) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub] <;> omega

theorem ofNat8_zext {n : Nat} (hn : n < 256) : BitVec.setWidth 64 (BitVec.ofNat 8 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq; simp; omega

set_option maxHeartbeats 4000000 in
/-- From the loop head on a unique constructor object `a` (count 1, tag below 245, `n ≥ 1` object
    fields) to the loop `cl` at `k = 0`. -/
theorem decTop_toCl {sg8 sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
    (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    (a : Nat) (ha : a + 8 + 8 * 256 < 2 ^ 64) (m : MemoryState) (f : Nat) (regs : Regs)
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

/-- **The free path of `pg_dec` for a constructor with `L + 1` object fields** (`L + 1 < 256`):
    from the loop head on a unique object `a` (count 1, tag below 245), `pg_dec` is called
    through the oracle on the fields `0 … L − 1` (the memories `M 0 … M L`), the last field
    `w L` is read, `pg_free(a)` is called, and the loop continues on `w L` (a tail call, no
    stack frame). -/
theorem decTop_ctor {sg8 sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
    (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) {pa : LLVM.PointerType}
    (hTp : (T .ptr).val = .llvmPointerType pa)
    (a : Nat) (ha : a + 8 + 8 * 256 < 2 ^ 64) (L : Nat) (hL : L + 1 < 256)
    (M : Nat → MemoryState) (w : Nat → Nat) (r : Nat → RuntimeValue)
    (hw : ∀ k, k ≤ L → PtrAt (M k) (a + 8 + 8 * k) (w k))
    (hcall : ∀ k, k < L →
      call (sym "pg_dec") #[.addr (.val ⟨UInt64.ofNat (w k)⟩)] (M k) = .ok (M (k + 1), #[r k]))
    {mf : MemoryState} {rf : RuntimeValue}
    (hfree : call (sym "pg_free") #[.addr (.val ⟨UInt64.ofNat a⟩)] (M L) = .ok (mf, #[rf]))
    (f : Nat) (regs : Regs) (hr : regs "o1" = some (.addr (.val ⟨UInt64.ofNat a⟩)))
    (h : a % 2 = 0) (h0 : a ≠ 0) (hs : ScalarAt (M 0) a 4 1)
    {t : Nat} (ht : ScalarAt (M 0) (a + 7) 1 t) (htl : t < 245)
    (hn : ScalarAt (M 0) (a + 6) 1 (L + 1)) :
    ∃ regs', regs' "x0" = regs "x0" ∧ regs' "o1" = some (.addr (.val ⟨UInt64.ofNat (w L)⟩)) ∧
      runFrom T call decFnLit.blocks (f + 2 * L + 2 + 6) decTop.ops.toList decTop.term regs (M 0) =
        runFrom T call decFnLit.blocks f decTop.ops.toList decTop.term regs' mf := by
  obtain ⟨regs₁, hx₁, ho₁, hk₁, hv₁, ha₁, hpre⟩ := decTop_toCl (call := call) hT8 hT a ha (M 0)
    (f + 2 * L + 2) regs hr h h0 hs ht htl hn (by omega)
  obtain ⟨regs', hx', ho', hloop⟩ := decCl_loop (call := call) hTp a ha L (by omega) M w r hw hcall
    hfree f L 0 regs₁ (by omega) hk₁ (by simpa using hv₁) ha₁ (by rw [ho₁]; exact hr)
  exact ⟨regs', hx'.trans hx₁, ho', by rw [hpre, hloop]⟩

/-! ## Closures and other tags -/

/-- The loop block `kl` of `pg_dec` (over the captured arguments of a freed closure). -/
abbrev decKl : MBlock := decFnLit.blocks[14]!

theorem ofNat64_mul8' {k : Nat} (hk : k < 65536) :
    BitVec.ofNat 64 k * 8#64 = BitVec.ofNat 64 (8 * k) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul] <;> omega

theorem ofNat64_add1' {k : Nat} (hk : k < 65536) :
    BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add] <;> omega

theorem ofNat64_ult' {k L : Nat} (hk : k < 65536) (hL : L < 65536) :
    (BitVec.ofNat 64 k).ult (BitVec.ofNat 64 L) = decide (k < L) := by
  simp [BitVec.ult]; omega

theorem gepDyn_lit (b k : Nat) (hb : b + 8 * k < 2 ^ 64) :
    ({ address := UInt64.ofInt ((ptrAt b).address.toNat : Int) + UInt64.ofInt 8 *
      UInt64.ofInt (k : Int) } : Pointer) = ptrAt (b + 8 * k) := by
  have hp : (ptrAt b).address.toNat = b := ptrAt_address (by omega)
  rw [hp, show (8:Int) = ((8:Nat):Int) from rfl, uint64_ofInt_nat, uint64_ofInt_nat, uint64_ofInt_nat]
  simp only [ptrAt]
  congr 1
  apply UInt64.toNat_inj.mp
  simp [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat] <;> omega

set_option maxHeartbeats 4000000 in
theorem decKl_step {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa)
    (b : Nat) (hb : b + 8 * 65536 < 2 ^ 64) (hb0 : b ≠ 0) (k L : Nat) (hkL : k < L) (hL : L < 65536)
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

set_option maxHeartbeats 4000000 in
theorem decKl_exit (L : Nat) (hL : L < 65536) (m : MemoryState) (f : Nat) (regs : Regs)
    {a : Pointer} {mf : MemoryState} {rf : RuntimeValue} {x0v : RuntimeValue}
    (hfree : call (sym "pg_free") #[.addr (.val a)] m = .ok (mf, #[rf]))
    (hk : regs "k47" = some (.int 64 (.val (BitVec.ofNat 64 L))))
    (hv44 : regs "v44" = some (.int 64 (.val (BitVec.ofNat 64 L))))
    (ho1 : regs "o1" = some (.addr (.val a))) (hx : regs "x0" = some x0v) :
    runFrom T call decFnLit.blocks (f + 3) decKl.ops.toList decKl.term regs m = .ok (x0v, mf) := by
  simp (maxSteps := 2000000) [decKl, decFnLit, runFrom, execOps, execOp, regs_set_apply,
      binopSem, Regs.int, LLVM.IntPred.fromNat, blockOf, bindInto, LLVM.Int.icmp,
      LLVM.IntPred.eval, Id.run, hk, hv44, ofNat64_ult' hL hL, ho1, hfree, hx]

theorem decKl_loop {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa)
    (b : Nat) (hb : b + 8 * 65536 < 2 ^ 64) (hb0 : b ≠ 0) (L : Nat) (hL : L < 65536)
    (M : Nat → MemoryState) (w : Nat → Nat) (r : Nat → RuntimeValue)
    (hw : ∀ k, k < L → PtrAt (M k) (b + 8 * k) (w k))
    (hcall : ∀ k, k < L →
      call (sym "pg_dec") #[.addr (.val ⟨UInt64.ofNat (w k)⟩)] (M k) = .ok (M (k + 1), #[r k]))
    {a : Pointer} {mf : MemoryState} {rf : RuntimeValue} {x0v : RuntimeValue}
    (hfree : call (sym "pg_free") #[.addr (.val a)] (M L) = .ok (mf, #[rf])) (f : Nat) :
    ∀ j k (regs : Regs), k + j = L →
      regs "k47" = some (.int 64 (.val (BitVec.ofNat 64 k))) →
      regs "v44" = some (.int 64 (.val (BitVec.ofNat 64 L))) →
      regs "a45" = some (.addr (.val (ptrAt b))) →
      regs "o1" = some (.addr (.val a)) → regs "x0" = some x0v →
      runFrom T call decFnLit.blocks (f + 2 * j + 3) decKl.ops.toList decKl.term regs (M k) =
        .ok (x0v, mf)
  | 0, k, regs, hkj, hk, hv44, ha45, ho1, hx => by
    obtain rfl : k = L := by omega
    simpa using decKl_exit (call := call) k hL (M k) f regs hfree hk hv44 ho1 hx
  | j + 1, k, regs, hkj, hk, hv44, ha45, ho1, hx => by
    obtain ⟨regs₁, hsame, hk₁, hstep⟩ := decKl_step (call := call) hTp b hb hb0 k L (by omega) hL (M k)
      (M (k + 1)) (f + 2 * j + 3) regs (hw k (by omega)) (hcall k (by omega)) hk hv44 ha45
    rw [show f + 2 * (j + 1) + 3 = f + 2 * j + 3 + 2 by omega, hstep]
    exact decKl_loop hTp b hb hb0 L hL M w r hw hcall hfree f j (k + 1) regs₁ (by omega) hk₁
      (by rw [hsame] <;> simp [hv44]) (by rw [hsame] <;> simp [ha45])
      (by rw [hsame] <;> simp [ho1]) (by rw [hsame] <;> simp [hx])

theorem tag_ge {t : Nat} (h : 245 ≤ t) (h8 : t < 256) :
    (BitVec.setWidth 64 (BitVec.ofNat 8 t)).ult 245#64 = false := by
  simp only [BitVec.ult, BitVec.toNat_setWidth, BitVec.toNat_ofNat, decide_eq_false_iff_not]
  rw [Nat.mod_eq_of_lt h8, Nat.mod_eq_of_lt (by omega)]
  simp; omega

theorem tag_eq_iff {t : Nat} (h8 : t < 256) :
    (BitVec.setWidth 64 (BitVec.ofNat 8 t) == 245#64) = decide (t = 245) := by
  by_cases ht : t = 245
  · subst ht; decide
  · simp only [ht, decide_false, beq_eq_false_iff_ne]
    intro he; apply ht
    have := congrArg BitVec.toNat he
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
    rw [Nat.mod_eq_of_lt h8, Nat.mod_eq_of_lt (by omega)] at this
    simpa using this

theorem ofNat16_zext {n : Nat} (hn : n < 65536) : BitVec.setWidth 64 (BitVec.ofNat 16 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq; simp; omega

set_option maxHeartbeats 4000000 in
/-- From the loop head on a unique closure `a` (count 1, tag 245, `nf` captured arguments) to the
    loop `kl` at `k = 0`. -/
theorem decTop_toKl {sg8 sg16 sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
    (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    (a : Nat) (ha : a + 24 + 8 * 65536 < 2 ^ 64) (m : MemoryState) (f : Nat) (regs : Regs)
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

set_option maxHeartbeats 4000000 in
/-- `pg_dec` at count 1 on an object with a tag above 245 (the runtime's own objects, for example
    big numbers, tag 250): nothing is freed, `x0` is returned. -/
theorem decTop_other {sg8 sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
    (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    (a : Nat) (ha : a + 8 < 2 ^ 64) (m : MemoryState) (f : Nat) (regs : Regs)
    (hr : regs "o1" = some (.addr (.val ⟨UInt64.ofNat a⟩))) {x0v : RuntimeValue}
    (hx : regs "x0" = some x0v)
    (h : a % 2 = 0) (h0 : a ≠ 0) (hs : ScalarAt m a 4 1)
    {t : Nat} (ht : ScalarAt m (a + 7) 1 t) (ht1 : 246 ≤ t) :
    runFrom T call decFnLit.blocks (f + 6) decTop.ops.toList decTop.term regs m = .ok (x0v, m) := by
  have hP : (⟨UInt64.ofNat a⟩ : Pointer).address.toNat = a :=
    UInt64.toNat_ofNat_of_lt (show a < 2 ^ 64 by omega)
  have h' : (UInt64.ofNat a).toBitVec.toNat % 2 = 0 := by
    have : (UInt64.ofNat a).toBitVec.toNat = a := by simpa using hP
    rw [this]; exact h
  have ht8 : t < 256 := by have := ht.1; simpa using this
  have l32 := llvmLoad_i32_of_scalarAt hs h0 hT
  rw [← hP, ptrAt_toNat] at l32
  have l7 := llvmLoad_i8_of_scalarAt ht (by omega) hT8
  have hne : t ≠ 245 := by omega
  simp (maxSteps := 2000000) [decTop, decFnLit, runFrom, execOps, execOp, regs_set_apply,
      castSem, binopSem, Regs.int, LLVM.IntPred.fromNat, blockOf, bindInto, LLVM.Int.and,
      LLVM.Int.icmp, LLVM.IntPred.eval, lowbit_and, h', Id.run, l32, gepSem_lit, l7,
      LLVM.Int.zext, tag_ge (by omega : 245 ≤ t) ht8, tag_eq_iff ht8, hne, hr, hP, h, hx]

/-- **The free path of `pg_dec` for a closure** with `nf` captured arguments: from the loop head on
    a unique closure `a` (count 1, tag 245), `pg_dec` is called through the oracle on each captured
    argument (the memories `M 0 … M nf`), then `pg_free(a)`, then `x0` is returned. -/
theorem decTop_clo {sg8 sg16 sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
    (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) {pa : LLVM.PointerType}
    (hTp : (T .ptr).val = .llvmPointerType pa)
    (a : Nat) (ha : a + 24 + 8 * 65536 < 2 ^ 64) (nf : Nat)
    (M : Nat → MemoryState) (w : Nat → Nat) (r : Nat → RuntimeValue)
    (hw : ∀ k, k < nf → PtrAt (M k) (a + 24 + 8 * k) (w k))
    (hcall : ∀ k, k < nf →
      call (sym "pg_dec") #[.addr (.val ⟨UInt64.ofNat (w k)⟩)] (M k) = .ok (M (k + 1), #[r k]))
    {mf : MemoryState} {rf : RuntimeValue}
    (hfree : call (sym "pg_free") #[.addr (.val ⟨UInt64.ofNat a⟩)] (M nf) = .ok (mf, #[rf]))
    (f : Nat) (regs : Regs) (hr : regs "o1" = some (.addr (.val ⟨UInt64.ofNat a⟩)))
    {x0v : RuntimeValue} (hx : regs "x0" = some x0v)
    (h : a % 2 = 0) (h0 : a ≠ 0) (hs : ScalarAt (M 0) a 4 1)
    (ht : ScalarAt (M 0) (a + 7) 1 245) (hn : HalfAt (M 0) (a + 18) nf) :
    runFrom T call decFnLit.blocks (f + 2 * nf + 3 + 6) decTop.ops.toList decTop.term regs (M 0) =
      .ok (x0v, mf) := by
  have hnf : nf < 65536 := by have := hn.1; simpa using this
  obtain ⟨regs₁, hx₁, ho₁, hk₁, hv₁, ha₁, hpre⟩ := decTop_toKl (call := call) hT8 hT16 hT a ha (M 0)
    (f + 2 * nf + 3) regs hr h h0 hs ht hn
  rw [hpre]
  exact decKl_loop (call := call) hTp (a + 24) (by omega) (by omega) nf hnf M w r hw hcall hfree f
    nf 0 regs₁ (by omega) hk₁ hv₁ ha₁ (by rw [ho₁]; exact hr) (by rw [hx₁]; exact hx)

/-! ## Unique unary chains -/

/-- `cs` are the cells of a unique unary chain from the address `a` in `m`: each cell has count 1,
    a tag below 245, one object field holding the next address; the chain ends in a box. The cells
    are 16 bytes apart from each other. -/
def UChain (m : MemoryState) : List Nat → Nat → Prop
  | [], a => a % 2 = 1
  | c :: cs, a => a = c ∧ c % 2 = 0 ∧ c ≠ 0 ∧ ScalarAt m c 4 1 ∧
      (∃ t, t < 245 ∧ ScalarAt m (c + 7) 1 t) ∧ ScalarAt m (c + 6) 1 1 ∧
      (∀ c' ∈ cs, c + 16 ≤ c' ∨ c' + 16 ≤ c) ∧ ∃ w, PtrAt m (c + 8) w ∧ UChain m cs w

/-- A model `F` of `pg_free` that changes nothing outside the 16 bytes of the freed cell. -/
def FreeFrame (F : MemoryState → Nat → MemoryState) : Prop :=
  ∀ m c b k v, (b + k ≤ c ∨ c + 16 ≤ b) → ScalarAt m b k v → ScalarAt (F m c) b k v

/-- `FreeFrame` is satisfiable: a `pg_free` that changes no byte (the measurement runtime's
    `pg_free` writes only the first word of the cell, the free-list link). -/
theorem freeFrame_id : FreeFrame (fun m _ => m) := fun _ _ _ _ _ _ h => h

/-- The runtime's `pg_free` modelled as a store of the free-list link into the first word of the
    cell satisfies `FreeFrame`. -/
theorem freeFrame_store (L : MemoryState → Nat → MemoryState)
    (hL : ∀ m c, SameOutside m (L m c) c 8) : FreeFrame L := by
  intro m c b k v hd hs
  exact hs.same (hL m c) (by omega)

theorem UChain.frame {F : MemoryState → Nat → MemoryState} (hF : FreeFrame F) {c : Nat} :
    ∀ {m : MemoryState} (cs : List Nat) (a : Nat), (∀ c' ∈ cs, c + 16 ≤ c' ∨ c' + 16 ≤ c) →
      UChain m cs a → UChain (F m c) cs a
  | _, [], _, _, h => h
  | m, c' :: cs, a, hd, ⟨ha, h2, h0, hs, ⟨t, htl, ht⟩, hn, hsep, w, hw, hr⟩ => by
    have hd' := hd c' (by simp)
    refine ⟨ha, h2, h0, hF m c _ _ _ (by omega) hs, ⟨t, htl, hF m c _ _ _ (by omega) ht⟩,
      hF m c _ _ _ (by omega) hn, hsep, w, hF m c _ _ _ (by omega) hw,
      UChain.frame hF cs w (fun c'' h => hd c'' (by simp [h])) hr⟩

/-- `pg_free` on each cell in turn. -/
def freeAll (F : MemoryState → Nat → MemoryState) : MemoryState → List Nat → MemoryState
  | m, [] => m
  | m, c :: cs => freeAll F (F m c) cs

set_option maxHeartbeats 1000000 in
/-- **`pg_dec` on a unique unary chain** frees exactly its cells, in order, and returns. -/
theorem decTop_chain {sg8 sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
    (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) {pa : LLVM.PointerType}
    (hTp : (T .ptr).val = .llvmPointerType pa)
    {F : MemoryState → Nat → MemoryState} (hF : FreeFrame F) (rF : Nat → RuntimeValue)
    (hfree : ∀ m c, call (sym "pg_free") #[.addr (.val ⟨UInt64.ofNat c⟩)] m = .ok (F m c, #[rF c])) :
    ∀ (cs : List Nat) (a : Nat) (m : MemoryState) (f : Nat) (regs : Regs) (x0v : RuntimeValue),
      a < 2 ^ 64 → regs "o1" = some (.addr (.val ⟨UInt64.ofNat a⟩)) → regs "x0" = some x0v →
      UChain m cs a →
      runFrom T call decFnLit.blocks (f + 8 * cs.length + 2) decTop.ops.toList decTop.term regs m =
        .ok (x0v, freeAll F m cs)
  | [], a, m, f, regs, x0v, hlt, hr, hx, h => by
    have h' : a % 2 = 1 := h
    have hP : (⟨UInt64.ofNat a⟩ : Pointer).address.toNat = a := UInt64.toNat_ofNat_of_lt hlt
    have hb := decTop_box (T := T) (call := call) ⟨UInt64.ofNat a⟩ m f regs hr (by rw [hP]; exact h') hx
    simpa [freeAll] using hb
  | c :: cs, a, m, f, regs, x0v, hlt, hr, hx, ⟨ha, h2, h0, hs, ⟨t, htl, ht⟩, hn, hsep, w, hw, hrest⟩ => by
    subst ha
    have hP : (⟨UInt64.ofNat a⟩ : Pointer).address.toNat = a := UInt64.toNat_ofNat_of_lt hlt
    have hwlt : w < 2 ^ 64 := by have := hw.1; simpa using this
    obtain ⟨regs', hx', ho', hstep⟩ := decTop_one (call := call) hT8 hT hTp ⟨UInt64.ofNat a⟩ m
      (f + 8 * cs.length + 2) regs hr (by rw [hP]; exact h2) (by rw [hP]; exact h0) (by rw [hP]; exact hs)
      (t := t) (by rw [hP]; exact ht) htl (by rw [hP]; exact hn) (w := w) (by rw [hP]; exact hw)
      (hfree m a)
    have e : f + 8 * (cs.length + 1) + 2 = f + 8 * cs.length + 2 + 8 := by omega
    simp only [List.length_cons, e]
    rw [hstep]
    exact decTop_chain hT8 hT hTp hF rF hfree cs w (F m a) f regs' x0v hwlt ho' (hx'.trans hx)
      (UChain.frame hF cs w hsep hrest)
/-! ## The ownership invariant -/

/-- The ownership invariant of a memory `m`: a view `m₀` (counted headers at `C`, freed objects
    `D`) on which the persistent-route property `P` holds (for example the variable state of the
    environment), and the counts `Φ c` of the objects of `C`. -/
def OwnInv (C D : List Nat) (P : MemoryState → Prop) (Φ : Nat → Nat) (m : MemoryState) : Prop :=
  ∃ m₀, CountViewD C D m₀ m ∧ HeapInv m₀ ∧ P m₀ ∧ ∀ c ∈ C, ScalarAt m c 4 (Φ c)

/-- The count words of the objects of `C` are 4 bytes apart. -/
def CountsSep (C : List Nat) : Prop := ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → c + 4 ≤ c' ∨ c' + 4 ≤ c

/-- `Φ` with the count of `a` set to `k`. -/
def setCount (Φ : Nat → Nat) (a k : Nat) : Nat → Nat := fun c => if c = a then k else Φ c

/-- **One `pg_inc` under the ownership invariant**: on an object `a` of `C` with count `Φ a`, the
    emitted `pg_inc` returns `a`, adds one to the count of `a` and keeps the invariant for every
    property `P` of the view that is monotone in `Extends`. -/
theorem incFnLit_own {sg : IntegerType.Signedness} (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {C D : List Nat} {P : MemoryState → Prop} (hP : ∀ m₀ m₀', Extends m₀ m₀' → P m₀ → P m₀')
    (hsep : CountsSep C) {Φ : Nat → Nat} (a : Pointer) (hc : a.address.toNat ∈ C)
    (h : a.address.toNat % 2 = 0) (h0 : a.address.toNat ≠ 0)
    (h1 : 1 ≤ Φ a.address.toNat) (hk : Φ a.address.toNat + 1 < 2 ^ 32)
    (m : MemoryState) (hm : OwnInv C D P Φ m) (f : Nat) :
    ∃ m'', runFuncCFG T call (f + 4) incFnLit #[.addr (.val a)] m = .ok (m'', #[.addr (.val a)]) ∧
      OwnInv C D P (setCount Φ a.address.toNat (Φ a.address.toNat + 1)) m'' := by
  obtain ⟨m₀, hv, hinv, hp, hcnt⟩ := hm
  obtain ⟨k, hkk⟩ : ∃ k, Φ a.address.toNat = k + 1 := ⟨Φ a.address.toNat - 1, by omega⟩
  have hs := hcnt _ hc
  rw [hkk] at hs
  obtain ⟨m', hrun, hsc, hso⟩ := incFnLit_count (call := call) hT a m f h h0 hs (by omega)
  refine ⟨m'.popFrame m.depth, hrun, m₀.popFrame m.depth,
    ((hv.depth _).sameOutside hc hso).popFrame _, heapInv_popFrame hinv _,
    hP _ _ (extends_popFrame _ _) hp, fun c hcC => ?_⟩
  unfold setCount
  by_cases hca : c = a.address.toNat
  · subst hca; rw [if_pos rfl, hkk]; exact hsc.mono (extends_popFrame _ _)
  · rw [if_neg hca]
    have hd := hsep c hcC _ hc hca
    have h2 : ScalarAt ({ m with depth := m.depth + 1 } : MemoryState) c 4 (Φ c) :=
      (hcnt c hcC).mono (extends_depth m _)
    exact (h2.same hso (by omega)).mono (extends_popFrame _ _)

/-- **One non-freeing `pg_dec` under the ownership invariant**: on an object `a` of `C` with count
    `Φ a ≥ 2`, the emitted `pg_dec` returns `a`, subtracts one from the count of `a` and keeps
    the invariant. -/
theorem decFnLit_own {sg : IntegerType.Signedness} (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {C D : List Nat} {P : MemoryState → Prop} (hP : ∀ m₀ m₀', Extends m₀ m₀' → P m₀ → P m₀')
    (hsep : CountsSep C) {Φ : Nat → Nat} (a : Pointer) (hc : a.address.toNat ∈ C)
    (h : a.address.toNat % 2 = 0) (h0 : a.address.toNat ≠ 0)
    (h2 : 2 ≤ Φ a.address.toNat) (m : MemoryState) (hm : OwnInv C D P Φ m) (f : Nat) :
    ∃ m'', runFuncCFG T call (f + 6) decFnLit #[.addr (.val a)] m = .ok (m'', #[.addr (.val a)]) ∧
      OwnInv C D P (setCount Φ a.address.toNat (Φ a.address.toNat - 1)) m'' := by
  obtain ⟨m₀, hv, hinv, hp, hcnt⟩ := hm
  obtain ⟨k, hkk⟩ : ∃ k, Φ a.address.toNat = k + 2 := ⟨Φ a.address.toNat - 2, by omega⟩
  have hs := hcnt _ hc
  rw [hkk] at hs
  obtain ⟨m', hrun, hsc, hso⟩ := decFnLit_count (call := call) hT a m f h h0 hs
  refine ⟨m'.popFrame m.depth, hrun, m₀.popFrame m.depth,
    ((hv.depth _).sameOutside hc hso).popFrame _, heapInv_popFrame hinv _,
    hP _ _ (extends_popFrame _ _) hp, fun c hcC => ?_⟩
  unfold setCount
  by_cases hca : c = a.address.toNat
  · subst hca; rw [if_pos rfl, hkk]; exact hsc.mono (extends_popFrame _ _)
  · rw [if_neg hca]
    have hd := hsep c hcC _ hc hca
    have h2 : ScalarAt ({ m with depth := m.depth + 1 } : MemoryState) c 4 (Φ c) :=
      (hcnt c hcC).mono (extends_depth m _)
    exact (h2.same hso (by omega)).mono (extends_popFrame _ _)

theorem setCount_setCount (Φ : Nat → Nat) (a x y : Nat) :
    setCount (setCount Φ a x) a y = setCount Φ a y := by
  funext c; unfold setCount; by_cases h : c = a <;> simp [h]

theorem setCount_self (Φ : Nat → Nat) (a x : Nat) : setCount Φ a x a = x := by
  simp [setCount]

variable {ctx : FnCtx}

/-- **The emitted code of `inc x N` under the ownership invariant**: the `N` calls `pg_inc(q)`, `q`
    holding the counted object `a` (a name made before `n₀`), add `N` to the count of `a` and keep
    the invariant; the registers change only at names made after `n₀`. -/
theorem Triple.incLoopOwn {sg : IntegerType.Signedness} (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {C D : List Nat} {P : MemoryState → Prop} (hP : ∀ m₀ m₀', Extends m₀ m₀' → P m₀ → P m₀')
    (hsep : CountsSep C) {Φ : Nat → Nat} (a : Pointer) (hc : a.address.toNat ∈ C)
    (h : a.address.toNat % 2 = 0) (h0 : a.address.toNat ≠ 0) (fi : Nat)
    (hinc : ∀ args m, call (sym "pg_inc") args m = runFuncCFG T call (fi + 4) incFnLit args m)
    (q : String) (n₀ : Nat) (regs₀ : Regs) (k : Nat) (hk1 : 1 ≤ k) :
    ∀ (l : List Nat) (j : Nat), k + j + l.length < 2 ^ 32 →
      Triple ctx T call (forIn l PUnit.unit (callBody "pg_inc" q))
        (fun n regs m => (n₀ ≤ n ∧ AgreeBelow n₀ regs₀ regs ∧
          OwnInv C D P (setCount Φ a.address.toNat (k + j)) m) ∧
          (regs₀ q = some (.addr (.val a)) ∧ OldName n₀ q))
        (fun _ n regs m => (n₀ ≤ n ∧ AgreeBelow n₀ regs₀ regs ∧
          OwnInv C D P (setCount Φ a.address.toNat (k + j + l.length)) m) ∧
          (regs₀ q = some (.addr (.val a)) ∧ OldName n₀ q))
  | [], j, _ => by
    simp only [List.forIn_nil, List.length_nil, Nat.add_zero]
    exact Triple.conseq (Triple.pure _ _) (fun _ _ _ h => h) (fun _ _ _ _ h => h)
  | x :: l, j, hlen => by
    simp only [List.forIn_cons]
    refine Triple.bind (Q := fun r n regs m => r = .yield PUnit.unit ∧ (n₀ ≤ n ∧
      AgreeBelow n₀ regs₀ regs ∧ OwnInv C D P (setCount Φ a.address.toNat (k + (j + 1))) m) ∧
      (regs₀ q = some (.addr (.val a)) ∧ OldName n₀ q)) ?_ ?_
    · unfold callBody
      refine Triple.bind (Q := fun r n regs m => ∃ i, r = "v" ++ toString i ∧ n₀ ≤ i ∧ n = i + 1 ∧
          AgreeBelow n₀ regs₀ regs ∧ OwnInv C D P (setCount Φ a.address.toNat (k + j)) m ∧
          (regs₀ q = some (.addr (.val a)) ∧ OldName n₀ q))
        (Triple.conseq (Triple.fresh _)
          (fun n r m h => ⟨n, rfl, h.1.1, rfl, h.1.2.1, h.1.2.2, h.2⟩) (fun _ _ _ _ h => h))
        fun r => ?_
      refine Triple.bind (Q := fun _ n regs m => (n₀ ≤ n ∧ AgreeBelow n₀ regs₀ regs ∧
          OwnInv C D P (setCount Φ a.address.toNat (k + (j + 1))) m) ∧
          (regs₀ q = some (.addr (.val a)) ∧ OldName n₀ q))
        ?_ fun _ => Triple.conseq (Triple.pure _ _) (fun n r m h => ⟨rfl, h⟩) (fun _ _ _ _ h => h)
      refine Triple.conseq (Triple.emit _ _) ?_ (fun _ _ _ _ h => h)
      rintro n regs m ⟨i, rfl, hi, rfl, ha, hown, hq, hold⟩
      rw [execOp_call1 (by rw [ha q hold]; exact hq), hinc]
      obtain ⟨m'', hrun, hown'⟩ := incFnLit_own (call := call) (f := fi) hT hP hsep a hc h h0
        (by rw [setCount_self]; omega) (by rw [setCount_self]; simp at hlen; omega) m hown
      rw [hrun]
      simp only [Interp.bind_ok]
      refine OkOrFail.ok ⟨⟨by omega, ha.trans (AgreeBelow.set digitFree_v hi _), ?_⟩, hq, hold⟩
      rw [setCount_setCount, setCount_self] at hown'
      rw [show k + (j + 1) = k + j + 1 by omega]
      exact hown'
    · rintro (b | b)
      · exact Triple.conseq (Triple.pure _ _) (fun n r m h => absurd h.1 (by simp))
          (fun _ _ _ _ h => h)
      · refine Triple.conseq (Triple.incLoopOwn hT hP hsep a hc h h0 fi hinc q n₀ regs₀ k hk1
          l (j + 1) (by simp at hlen ⊢; omega)) (fun n r m h => h.2) (fun _ _ _ _ h => ?_)
        simp only [List.length_cons]
        rw [show k + j + (l.length + 1) = k + (j + 1) + l.length by omega]
        exact h

/-! ## The `inc`/`dec` rules for code -/

/-- The precondition of code under the ownership invariant (straight-line part): the names of the
    emitter's environment are old, the ownership invariant holds with the variable state of `ρ`
    on the view, and the object variables bound in `ρ` hold the addresses `A`. -/
def OPre (R : RtCtx) (C D : List Nat) (env : Compiler.Env) (ρ : IEnv) (A : FVarId → Pointer)
    (Φ : Nat → Nat) : List MBlock → Nat → Regs → MemoryState → Prop :=
  fun _ n regs m => NamesBelow env n ∧ OwnInv C D (fun m₀ => VarState R m₀ env ρ regs) Φ m ∧
    ∀ y q v, env.vars[y]? = some (q, .obj) → ρ.find? y = some v → regs q = some (.addr (.val (A y)))

theorem OwnInv.imp {C D : List Nat} {P P' : MemoryState → Prop} {Φ : Nat → Nat} {m : MemoryState}
    (h : OwnInv C D P Φ m) (hPP : ∀ m₀, P m₀ → P' m₀) : OwnInv C D P' Φ m := by
  obtain ⟨m₀, hv, hinv, hp, hc⟩ := h
  exact ⟨m₀, hv, hinv, hPP m₀ hp, hc⟩

/-- **The `inc` rule of the ownership simulation**: `inc x N` on a variable whose register holds a
    counted object `a` (count `Φ a ≥ 1`) — the `N` emitted calls of `pg_inc` add `N` to the count
    of `a`, and the code continues under the invariant with the new count map. -/
theorem sim_inc_own {sg : IntegerType.Signedness} (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {R : RtCtx} {C D : List Nat} (hsep : CountsSep C) (fi : Nat)
    (hinc : ∀ args m, call (sym "pg_inc") args m = runFuncCFG T call (fi + 4) incFnLit args m)
    {env : Compiler.Env} {ρ : IEnv} {Φ : Nat → Nat} {x : FVarId} {N : Nat} {cc pp : Bool}
    {k : Code .impure} {h : Purity.impure = .impure} {q : String} {A : FVarId → Pointer}
    (hq : env.vars[x]? = some (q, .obj))
    {v : IVal} (hx : ρ.find? x = some v)
    (hc : (A x).address.toNat ∈ C) (h2 : (A x).address.toNat % 2 = 0) (h0 : (A x).address.toNat ≠ 0)
    (h1 : 1 ≤ Φ (A x).address.toNat) (hN : Φ (A x).address.toNat + N < 2 ^ 32)
    (hm : (!cc && pp) = false)
    {Q : RuntimeValue → MemoryState → Prop}
    (ihk : CTriple ctx T call (genCode env k)
      (OPre R C D env ρ A (setCount Φ (A x).address.toNat (Φ (A x).address.toNat + N))) Q) :
    CTriple ctx T call (genCode env (.inc x N cc pp k h)) (OPre R C D env ρ A Φ) Q := by
  rw [genCode]
  refine CTriple.bind_var fun st hst => ?_
  obtain ⟨q', t⟩ := st
  rw [hq] at hst
  obtain ⟨rfl, rfl⟩ : q = q' ∧ RTy.obj = t := by simpa using hst
  simp only [hm, Bool.false_eq_true, ite_false]
  refine CTriple.of_forall (ι := Nat × Regs × MemoryState)
    (Pi := fun i bs n r m => n = i.1 ∧ r = i.2.1 ∧ m = i.2.2 ∧ OPre R C D env ρ A Φ bs n r m)
    (Q := fun _ => Q) (fun _ => ?_)
    (fun bs n r m h => ⟨(n, r, m), ⟨rfl, rfl, rfl, h⟩, fun _ _ h => h⟩)
  rename_i i
  obtain ⟨n₀, regs₀, m₁⟩ := i
  have hself : setCount Φ (A x).address.toNat (Φ (A x).address.toNat + 0) = Φ := by
    funext c; unfold setCount; by_cases hca : c = (A x).address.toNat <;> simp [hca]
  refine CTriple.bind (Q' := fun bs _ n regs m => ((n₀ ≤ n ∧ AgreeBelow n₀ regs₀ regs ∧
      OwnInv C D (fun m₀ => VarState R m₀ env ρ regs₀)
        (setCount Φ (A x).address.toNat (Φ (A x).address.toNat + 0 + N)) m) ∧
      (regs₀ q = some (.addr (.val (A x))) ∧ OldName n₀ q)) ∧ NamesBelow env n₀ ∧
      ∀ y q' v', env.vars[y]? = some (q', .obj) → ρ.find? y = some v' →
        regs₀ q' = some (.addr (.val (A y))))
    (fun bs => ?_) fun _ => ?_
  · rw [Std.Legacy.Range.forIn_eq_forIn_range']
    have hlen : (List.range' [:N].start [:N].size [:N].step).length = N := by
      simp [Std.Legacy.Range.size]
    have hloop := Triple.incLoopOwn (ctx := ctx) (call := call) hT (C := C) (D := D) (Φ := Φ)
      (P := fun m₀ => VarState R m₀ env ρ regs₀)
      (fun _ _ he hv y v hy hfc => by
        obtain ⟨s', t', rv, h1', h2', h3'⟩ := hv y v hy hfc
        exact ⟨s', t', rv, h1', h2', Rv_mono_ext he h3'⟩)
      hsep (A x) hc h2 h0 fi hinc q n₀ regs₀ (Φ (A x).address.toNat) h1 _ 0 (by rw [hlen]; omega)
    rw [hlen] at hloop
    refine Triple.conseq (Triple.frame (NamesBelow env n₀ ∧ ∀ y q' v', env.vars[y]? = some (q', .obj) →
      ρ.find? y = some v' → regs₀ q' = some (.addr (.val (A y)))) hloop) ?_ (fun _ _ _ _ h => h)
    rintro n regs m ⟨rfl, rfl, rfl, hnb, hown, haddr⟩
    refine ⟨⟨⟨Nat.le_refl _, AgreeBelow.refl _ _, by rw [hself]; exact hown⟩,
      haddr x q v hq hx, hnb x q .obj hq⟩, hnb, haddr⟩
  · refine CTriple.conseq ihk ?_ (fun _ _ h => h)
    rintro bs n regs m ⟨⟨⟨hle, hag, hown⟩, -⟩, hnb, haddr⟩
    refine ⟨hnb.mono hle, ?_, fun y q' v' hy hv' => by
      rw [hag q' (hnb y q' .obj hy)]; exact haddr y q' v' hy hv'⟩
    rw [show Φ (A x).address.toNat + 0 + N = Φ (A x).address.toNat + N by omega] at hown
    exact hown.imp fun m₀ hv => hv.mono hnb (Extends.refl _) hag

/-- The emitted code of a non-freeing `dec x N`: the `N` calls `pg_dec(q)` subtract `N` from the
    count of `a`, which stays at least 1. -/
theorem Triple.decLoopOwn {sg : IntegerType.Signedness} (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {C D : List Nat} {P : MemoryState → Prop} (hP : ∀ m₀ m₀', Extends m₀ m₀' → P m₀ → P m₀')
    (hsep : CountsSep C) {Φ : Nat → Nat} (a : Pointer) (hc : a.address.toNat ∈ C)
    (h : a.address.toNat % 2 = 0) (h0 : a.address.toNat ≠ 0) (fi : Nat)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    (q : String) (n₀ : Nat) (regs₀ : Regs) (k : Nat) :
    ∀ (l : List Nat) (j : Nat), j + l.length + 1 ≤ k →
      Triple ctx T call (forIn l PUnit.unit (callBody "pg_dec" q))
        (fun n regs m => (n₀ ≤ n ∧ AgreeBelow n₀ regs₀ regs ∧
          OwnInv C D P (setCount Φ a.address.toNat (k - j)) m) ∧
          (regs₀ q = some (.addr (.val a)) ∧ OldName n₀ q))
        (fun _ n regs m => (n₀ ≤ n ∧ AgreeBelow n₀ regs₀ regs ∧
          OwnInv C D P (setCount Φ a.address.toNat (k - j - l.length)) m) ∧
          (regs₀ q = some (.addr (.val a)) ∧ OldName n₀ q))
  | [], j, _ => by
    simp only [List.forIn_nil, List.length_nil, Nat.sub_zero]
    exact Triple.conseq (Triple.pure _ _) (fun _ _ _ h => h) (fun _ _ _ _ h => h)
  | x :: l, j, hlen => by
    simp only [List.forIn_cons]
    refine Triple.bind (Q := fun r n regs m => r = .yield PUnit.unit ∧ (n₀ ≤ n ∧
      AgreeBelow n₀ regs₀ regs ∧ OwnInv C D P (setCount Φ a.address.toNat (k - (j + 1))) m) ∧
      (regs₀ q = some (.addr (.val a)) ∧ OldName n₀ q)) ?_ ?_
    · unfold callBody
      refine Triple.bind (Q := fun r n regs m => ∃ i, r = "v" ++ toString i ∧ n₀ ≤ i ∧ n = i + 1 ∧
          AgreeBelow n₀ regs₀ regs ∧ OwnInv C D P (setCount Φ a.address.toNat (k - j)) m ∧
          (regs₀ q = some (.addr (.val a)) ∧ OldName n₀ q))
        (Triple.conseq (Triple.fresh _)
          (fun n r m h => ⟨n, rfl, h.1.1, rfl, h.1.2.1, h.1.2.2, h.2⟩) (fun _ _ _ _ h => h))
        fun r => ?_
      refine Triple.bind (Q := fun _ n regs m => (n₀ ≤ n ∧ AgreeBelow n₀ regs₀ regs ∧
          OwnInv C D P (setCount Φ a.address.toNat (k - (j + 1))) m) ∧
          (regs₀ q = some (.addr (.val a)) ∧ OldName n₀ q))
        ?_ fun _ => Triple.conseq (Triple.pure _ _) (fun n r m h => ⟨rfl, h⟩) (fun _ _ _ _ h => h)
      refine Triple.conseq (Triple.emit _ _) ?_ (fun _ _ _ _ h => h)
      rintro n regs m ⟨i, rfl, hi, rfl, ha, hown, hq, hold⟩
      rw [execOp_call1 (by rw [ha q hold]; exact hq), hdec]
      obtain ⟨m'', hrun, hown'⟩ := decFnLit_own (call := call) (f := fi) hT hP hsep a hc h h0
        (by rw [setCount_self]; simp at hlen; omega) m hown
      rw [hrun]
      simp only [Interp.bind_ok]
      refine OkOrFail.ok ⟨⟨by omega, ha.trans (AgreeBelow.set digitFree_v hi _), ?_⟩, hq, hold⟩
      rw [setCount_setCount, setCount_self] at hown'
      rw [show k - (j + 1) = k - j - 1 by omega]
      exact hown'
    · rintro (b | b)
      · exact Triple.conseq (Triple.pure _ _) (fun n r m h => absurd h.1 (by simp))
          (fun _ _ _ _ h => h)
      · refine Triple.conseq (Triple.decLoopOwn hT hP hsep a hc h h0 fi hdec q n₀ regs₀ k
          l (j + 1) (by simp at hlen ⊢; omega)) (fun n r m h => h.2) (fun _ _ _ _ h => ?_)
        simp only [List.length_cons]
        rw [show k - j - (l.length + 1) = k - (j + 1) - l.length by omega]
        exact h

/-- **The rule of a non-freeing `dec` of the ownership simulation**: `dec x N` on a counted object
    `a` with `Φ a > N` subtracts `N` from its count. -/
theorem sim_dec_own {sg : IntegerType.Signedness} (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {R : RtCtx} {C D : List Nat} (hsep : CountsSep C) (fi : Nat)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    {env : Compiler.Env} {ρ : IEnv} {Φ : Nat → Nat} {x : FVarId} {N : Nat} {cc pp : Bool}
    {o : Option Nat} {k : Code .impure} {h : Purity.impure = .impure} {q : String} {A : FVarId → Pointer}
    (hq : env.vars[x]? = some (q, .obj))
    {v : IVal} (hx : ρ.find? x = some v)
    (hc : (A x).address.toNat ∈ C) (h2 : (A x).address.toNat % 2 = 0) (h0 : (A x).address.toNat ≠ 0)
    (hN : N + 1 ≤ Φ (A x).address.toNat)
    {Q : RuntimeValue → MemoryState → Prop}
    (ihk : CTriple ctx T call (genCode env k)
      (OPre R C D env ρ A (setCount Φ (A x).address.toNat (Φ (A x).address.toNat - N))) Q) :
    CTriple ctx T call (genCode env (.dec x N cc pp o k h)) (OPre R C D env ρ A Φ) Q := by
  rw [genCode]
  refine CTriple.bind_var fun st hst => ?_
  obtain ⟨q', t⟩ := st
  rw [hq] at hst
  obtain ⟨rfl, rfl⟩ : q = q' ∧ RTy.obj = t := by simpa using hst
  refine CTriple.of_forall (ι := Nat × Regs × MemoryState)
    (Pi := fun i bs n r m => n = i.1 ∧ r = i.2.1 ∧ m = i.2.2 ∧ OPre R C D env ρ A Φ bs n r m)
    (Q := fun _ => Q) (fun _ => ?_)
    (fun bs n r m h => ⟨(n, r, m), ⟨rfl, rfl, rfl, h⟩, fun _ _ h => h⟩)
  rename_i i
  obtain ⟨n₀, regs₀, m₁⟩ := i
  have hself : setCount Φ (A x).address.toNat (Φ (A x).address.toNat - 0) = Φ := by
    funext c; unfold setCount; by_cases hca : c = (A x).address.toNat <;> simp [hca]
  refine CTriple.bind (Q' := fun bs _ n regs m => ((n₀ ≤ n ∧ AgreeBelow n₀ regs₀ regs ∧
      OwnInv C D (fun m₀ => VarState R m₀ env ρ regs₀)
        (setCount Φ (A x).address.toNat (Φ (A x).address.toNat - 0 - N)) m) ∧
      (regs₀ q = some (.addr (.val (A x))) ∧ OldName n₀ q)) ∧ NamesBelow env n₀ ∧
      ∀ y q' v', env.vars[y]? = some (q', .obj) → ρ.find? y = some v' →
        regs₀ q' = some (.addr (.val (A y))))
    (fun bs => ?_) fun _ => ?_
  · rw [Std.Legacy.Range.forIn_eq_forIn_range']
    have hlen : (List.range' [:N].start [:N].size [:N].step).length = N := by
      simp [Std.Legacy.Range.size]
    have hloop := Triple.decLoopOwn (ctx := ctx) (call := call) hT (C := C) (D := D) (Φ := Φ)
      (P := fun m₀ => VarState R m₀ env ρ regs₀)
      (fun _ _ he hv y v hy hfc => by
        obtain ⟨s', t', rv, h1', h2', h3'⟩ := hv y v hy hfc
        exact ⟨s', t', rv, h1', h2', Rv_mono_ext he h3'⟩)
      hsep (A x) hc h2 h0 fi hdec q n₀ regs₀ (Φ (A x).address.toNat) _ 0 (by rw [hlen]; omega)
    rw [hlen] at hloop
    refine Triple.conseq (Triple.frame (NamesBelow env n₀ ∧ ∀ y q' v', env.vars[y]? = some (q', .obj) →
      ρ.find? y = some v' → regs₀ q' = some (.addr (.val (A y)))) hloop) ?_ (fun _ _ _ _ h => h)
    rintro n regs m ⟨rfl, rfl, rfl, hnb, hown, haddr⟩
    refine ⟨⟨⟨Nat.le_refl _, AgreeBelow.refl _ _, by rw [hself]; exact hown⟩,
      haddr x q v hq hx, hnb x q .obj hq⟩, hnb, haddr⟩
  · refine CTriple.conseq ihk ?_ (fun _ _ h => h)
    rintro bs n regs m ⟨⟨⟨hle, hag, hown⟩, -⟩, hnb, haddr⟩
    refine ⟨hnb.mono hle, ?_, fun y q' v' hy hv' => by
      rw [hag q' (hnb y q' .obj hy)]; exact haddr y q' v' hy hv'⟩
    rw [show Φ (A x).address.toNat - 0 - N = Φ (A x).address.toNat - N by omega] at hown
    exact hown.imp fun m₀ hv => hv.mono hnb (Extends.refl _) hag
/-- The post-condition of code with λpure result `w` under the ownership invariant: the result
    register is related to `w` on the view, and the counts are `Φ`. -/
def OPost (R : RtCtx) (C D : List Nat) (Φ : Nat → Nat) (w : IVal) :
    RuntimeValue → MemoryState → Prop :=
  fun rv m => OwnInv C D (fun m₀ => Rv R m₀ .obj w rv) Φ m

/-- **The `return` rule of the ownership simulation**: the register of `x` is returned, related to
    the value of `x` on the view, with the counts unchanged. -/
theorem sim_ret_own {R : RtCtx} {C D : List Nat} {env : Compiler.Env} {ρ : IEnv}
    {A : FVarId → Pointer} {Φ : Nat → Nat}
    {x : FVarId} {q : String} {w : IVal} (hret : ctx.selfRet = .obj)
    (hq : env.vars[x]? = some (q, .obj)) (hx : ρ.find? x = some w) (hfc : IVal.FirstClass w) :
    CTriple ctx T call (genCode env (.return x)) (OPre R C D env ρ A Φ) (OPost R C D Φ w) := by
  rw [genCode]
  refine CTriple.bind_var fun st hst => ?_
  obtain ⟨v, t⟩ := st
  rw [hq] at hst
  obtain ⟨rfl, rfl⟩ : q = v ∧ RTy.obj = t := by simpa using hst
  refine CTriple.bind_read ?_
  have hco : ∀ t' : RTy, coerce q t' t' = (pure q : GenM String) := by
    intro t'; cases t' <;> simp [coerce]
  rw [hret]
  simp only [hco, pure_bind]
  refine CTriple.conseq (CTriple.ret q _ (OPost R C D Φ w)) ?_ (fun _ _ h => h)
  rintro bs n regs m ⟨-, ⟨m₀, hv, hinv, hvs, hcnt⟩, -⟩
  obtain ⟨s, t, rv, hs, hr, hrel⟩ := hvs x w hx hfc
  rw [hq] at hs; cases hs
  exact ⟨rv, hr, m₀, hv, hinv, hrel, hcnt⟩
/-! ## The ownership simulation for a fragment -/

/-- **The projection rule of the ownership simulation**: `let y := oproj i x; k` where `x` holds a
    constructor value at `A x` whose field `i` is the address `A y`. The two read obligations are
    hypotheses: the field word avoids the RC bytes of `C` (`hC`), and in every state of the
    precondition the memory holds the field word, with the value `A y` (`hread`: the object of `x`
    is not freed). -/
theorem sim_oproj_own {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa)
    {R : RtCtx} [NoKinds R] {C D : List Nat} {env : Compiler.Env} {ρ : IEnv} {A : FVarId → Pointer}
    {Φ : Nat → Nat} {d : LetDecl .impure} {k : Code .impure} {i : Nat} {x : FVarId} {q : String}
    {ci : CtorInfo} {objs : List IVal} {sc : List (Nat × Nat)} {w : IVal}
    (hval : d.value = .oproj i x) (hty : rtyOf d.type = .ok .obj)
    (hq : env.vars[x]? = some (q, .obj)) (hx : ρ.find? x = some (.ctor ci objs sc))
    (hw : objs[i]? = some w) (hfc : IVal.FirstClass w)
    (hC : ∀ c ∈ C, (A x).address.toNat + ctorObjOff i + 8 ≤ c ∨
      c + 6 ≤ (A x).address.toNat + ctorObjOff i)
    (hread : ∀ bs n regs m, OPre R C D env ρ A Φ bs n regs m →
      HeapHolds m ((A x).address.toNat + ctorObjOff i) 8 ∧
      PtrAt m ((A x).address.toNat + ctorObjOff i) (A d.fvarId).address.toNat)
    {Q : RuntimeValue → MemoryState → Prop}
    (ihk : ∀ r, CTriple ctx T call
      (genCode { env with vars := env.vars.insert d.fvarId (r, .obj) } k)
      (OPre R C D { env with vars := env.vars.insert d.fvarId (r, .obj) } ((d.fvarId, w) :: ρ) A Φ) Q) :
    CTriple ctx T call (genCode env (.let d k)) (OPre R C D env ρ A Φ) Q := by
  rw [genCode]
  refine CTriple.bind_read ?_
  dsimp only
  split
  · rename_i f args hfa x' loop heq
    simp only [Prod.mk.injEq] at heq
    rw [hval] at heq; exact absurd heq.1 (by simp)
  · simp only [rty, hty, pure_bind]
    refine CTriple.of_forall (ι := Nat × Regs × MemoryState)
      (Pi := fun i bs n r m => n = i.1 ∧ r = i.2.1 ∧ m = i.2.2 ∧ OPre R C D env ρ A Φ bs n r m)
      (Q := fun _ => Q) (fun i => ?_)
      (fun bs n r m h => ⟨(n, r, m), ⟨rfl, rfl, rfl, h⟩, fun _ _ h => h⟩)
    obtain ⟨n₀, regs₀, m₁⟩ := i
    let fld : Nat := (A x).address.toNat + ctorObjOff i
    let Ψ : List MBlock → Prop := fun bs => OPre R C D env ρ A Φ bs n₀ regs₀ m₁ ∧
      HeapHolds m₁ fld 8 ∧ PtrAt m₁ fld (A d.fvarId).address.toNat
    let Qin : String → Nat → Regs → MemoryState → Prop := fun r n regs m => n₀ ≤ n ∧ OldName n r ∧
      AgreeBelow n₀ regs₀ regs ∧ m = m₁ ∧ regs r = some (.addr (.val (A d.fvarId)))
    refine CTriple.bind (Q' := fun bs r n regs m => Qin r n regs m ∧ Ψ bs) (fun bs => ?_) fun r => ?_
    · rw [hval]
      simp only [genLet, coerce]
      refine Triple.conseq (Triple.frame (Ψ bs) (Triple.bind (Triple.var env x _) fun st =>
        Triple.bind (loadAt_spec (by unfold ctorObjOff; omega) _) fun r => Triple.pure r Qin)) ?_
        (fun _ _ _ _ h => h)
      rintro n regs m ⟨rfl, rfl, rfl, hpre⟩
      obtain ⟨hheap, hptr⟩ := hread bs n regs m hpre
      refine ⟨fun st hst => ?_, hpre, hheap, hptr⟩
      rw [hq] at hst; cases hst
      have hrq := hpre.2.2 x q _ hq hx
      refine ⟨A x, hrq, ?_⟩
      obtain ⟨o, -, -, -, h1, h2, h3⟩ := hheap
      rw [gepPtr_eq (by omega), llvmLoad_ptr_of_wordAt hptr (by simp only [fld, ctorObjOff]; omega) hTp]
      refine OkOrFail.ok ⟨by omega, oldName_new digitFree_v, ?_, rfl, ?_⟩
      · exact (AgreeBelow.set digitFree_a (Nat.le_refl _) _).trans
          (AgreeBelow.set digitFree_v (by omega) _)
      · rw [Regs.set_same]
        simp
    · rw [hval]
      refine CTriple.conseq (ihk r) ?_ (fun _ _ h => h)
      rintro bs n regs m ⟨⟨hle, hold, hag, rfl, hr⟩, hpre, hheap, hptr⟩
      obtain ⟨hnb, ⟨m₀, hv, hinv, hvs, hcnt⟩, haddr⟩ := hpre
      -- the value of the field on the view is `A y`
      have hrq := haddr x q _ hq hx
      obtain ⟨s', t', rv₀, hs', hr₀, hrel₀⟩ := hvs x _ hx trivial
      rw [hq] at hs'; cases hs'
      rw [hrq] at hr₀; cases hr₀
      obtain ⟨P, hP, q', hq', hrw⟩ := field_of_rv hrel₀ hw
      cases hP
      have hq'm := hv.ptrAt hq' hC hheap
      have hlt := hheap
      obtain ⟨o, -, -, -, h1, h2, h3⟩ := hlt
      have e1 := llvmLoad_ptr_of_wordAt hq'm (by simp only [fld, ctorObjOff]; omega) hTp
      have e2 := llvmLoad_ptr_of_wordAt hptr (by simp only [fld, ctorObjOff]; omega) hTp
      rw [e1] at e2
      have hq'lt : q' < 2 ^ 64 := by have := hq'm.1; simpa using this
      have heq : q' = (A d.fvarId).address.toNat := by
        simp at e2
        rw [← e2]; exact (UInt64.toNat_ofNat_of_lt (show q' < 2 ^ 64 from hq'lt)).symm
      rw [heq] at hrw
      have hrel : Rv R m₀ .obj w (.addr (.val (A d.fvarId))) := hrw
      refine ⟨?_, ⟨m₀, hv, hinv, ?_, hcnt⟩, ?_⟩
      · have := namesBelow_let hnb hle hold (x := d.fvarId) (bt := .obj)
        unfold NamesBelow at this ⊢; exact this
      · have := varState_let hvs hnb (Extends.refl _) hag hr hrel (x := d.fvarId)
        unfold VarState at this ⊢; exact this
      · intro y' q'' v' hy' hv'
        simp only [Std.HashMap.getElem?_insert] at hy'
        rw [IEnv.find?_cons] at hv'
        by_cases hyx : (d.fvarId == y') = true
        · simp only [hyx, ite_true, Option.some.injEq, Prod.mk.injEq] at hy'
          obtain ⟨rfl, -⟩ := hy'
          have : d.fvarId = y' := by simpa using hyx
          subst this; exact hr
        · simp only [hyx, Bool.false_eq_true, ite_false] at hy' hv'
          rw [hag q'' (hnb y' q'' .obj hy')]
          exact haddr y' q'' v' hy' hv'
/-- A static fact framed through a `CTriple`. -/
theorem CTriple.frameStatic {g : GenM Unit} {P : List MBlock → Nat → Regs → MemoryState → Prop}
    {Q : RuntimeValue → MemoryState → Prop} (φ : Prop) (h : CTriple ctx T call g P Q) :
    CTriple ctx T call g (fun bs n r m => P bs n r m ∧ φ) (fun rv m => Q rv m ∧ φ) := by
  intro fs ms fs' ms' hr
  obtain ⟨hn, new, term, more, hb, hl, hs⟩ := h fs ms fs' ms' hr
  exact ⟨hn, new, term, more, hb, hl, fun bs hres regs m hp f =>
    (hs bs hres regs m hp.1 f).mono fun s h => ⟨h, hp.2⟩⟩

/-- A tag read of the view is a tag read of the memory when the tag byte avoids the RC bytes and
    the memory holds it. -/
theorem CountViewD.tagAt {C D : List Nat} {m₀ m : MemoryState} (hv : CountViewD C D m₀ m)
    {a k : Nat} (h : TagAt m₀ a k) (hC : ∀ c ∈ C, a + 7 + 1 ≤ c ∨ c + 6 ≤ a + 7)
    (hh : a % 2 = 0 → HeapHolds m (a + 7) 1) : TagAt m a k := by
  rcases h with h | ⟨h2, h0, hs⟩
  · exact .inl h
  · exact .inr ⟨h2, h0, hv.scalarAt hs hC (hh h2)⟩

/-- **The `cases` rule of the ownership simulation** (a discriminant bound to a constructor value
    at `A x`): the tag is read from the memory, and the selected alternative continues under the
    invariant. The read obligation is a hypothesis: the tag byte avoids the RC bytes of `C`, and in
    every state of the precondition the memory holds it (the object is not freed). -/
theorem sim_cases_own {sg8 : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
    {R : RtCtx} [NoKinds R] {C D : List Nat} {env : Compiler.Env} {ρ : IEnv} {A : FVarId → Pointer}
    {Φ : Nat → Nat} {cs : Cases .impure} {q : String} {ci : CtorInfo} {os : List IVal}
    {sc : List (Nat × Nat)} {code₀ : Code .impure}
    (hq : env.vars[cs.discr]? = some (q, .obj)) (hx : ρ.find? cs.discr = some (.ctor ci os sc))
    (hw : ∀ (j k : Nat), (cs.alts[j]?.bind ctorTag?) = some k → k < 2 ^ 64)
    (halt : altForTag cs.alts.toList ci.cidx = some code₀)
    (hC : ∀ c ∈ C, (A cs.discr).address.toNat + 7 + 1 ≤ c ∨ c + 6 ≤ (A cs.discr).address.toNat + 7)
    (hread : ∀ bs n regs m, OPre R C D env ρ A Φ bs n regs m →
      (A cs.discr).address.toNat % 2 = 0 → HeapHolds m ((A cs.discr).address.toNat + 7) 1)
    {Q : RuntimeValue → MemoryState → Prop}
    (halts : ∀ (j : Nat) (h : j < cs.alts.size),
      CTriple ctx T call (genCode env cs.alts[j].getCode)
        (fun bs n regs m => OPre R C D env ρ A Φ bs n regs m ∧ cs.alts[j].getCode = code₀) Q) :
    CTriple ctx T call (genCode env (.cases cs)) (OPre R C D env ρ A Φ) Q := by
  rw [genCode_cases]
  refine CTriple.bind_var fun st hst => ?_
  obtain ⟨p, t⟩ := st
  rw [hq] at hst
  obtain ⟨rfl, rfl⟩ : q = p ∧ RTy.obj = t := by simpa using hst
  refine CTriple.conseq (objCases_spec (fun c => genCode env c) cs q hw
    (fun code bs n regs m => OPre R C D env ρ A Φ bs n regs m ∧ code = code₀) Q
    halts hT8) ?_ (fun _ _ h => h)
  rintro bs n regs m hpre
  obtain ⟨hnb, ⟨m₀, hv, hinv, hvs, hcnt⟩, haddr⟩ := id hpre
  have hrq := haddr cs.discr q _ hq hx
  obtain ⟨s, t', rv, hs, hr, hrel⟩ := hvs cs.discr _ hx trivial
  rw [hq] at hs; cases hs
  rw [hrq] at hr; cases hr
  refine ⟨A cs.discr, hrq, hnb _ _ _ hq, ci.cidx,
    hv.tagAt (tagAt_of_rv hinv hrel) hC (hread bs n regs m hpre), code₀, halt,
    fun n' regs' hn' hag => ⟨⟨hnb.mono hn', ⟨m₀, hv, hinv, hvs.mono hnb (Extends.refl _) hag, hcnt⟩,
      fun y q' v hy hv' => by rw [hag q' (hnb y q' .obj hy)]; exact haddr y q' v hy hv'⟩, rfl⟩⟩

/-- The fragment of the ownership simulation: chains of `inc` and non-freeing `dec` on counted
    objects, projections and `cases` on constructor values (with their read obligations), ending
    in `return`, with the count map `Φ` along the chain (the address of a variable `x` is `A x`). -/
inductive RCSeq (R : RtCtx) (A : FVarId → Pointer) (C D : List Nat) :
    Compiler.Env → IEnv → (Nat → Nat) → Code .impure → Prop
  | ret (env : Compiler.Env) (ρ : IEnv) (Φ : Nat → Nat) (x : FVarId) (q : String) (v : IVal) :
      env.vars[x]? = some (q, .obj) → ρ.find? x = some v → IVal.FirstClass v →
      RCSeq R A C D env ρ Φ (.return x)
  | inc (env : Compiler.Env) (ρ : IEnv) (Φ : Nat → Nat) (x : FVarId) (N : Nat) (cc pp : Bool)
      (k : Code .impure) (h : Purity.impure = .impure) (q : String) (v : IVal) :
      env.vars[x]? = some (q, .obj) → ρ.find? x = some v → (A x).address.toNat ∈ C →
      (A x).address.toNat % 2 = 0 → (A x).address.toNat ≠ 0 → 1 ≤ Φ (A x).address.toNat →
      Φ (A x).address.toNat + N < 2 ^ 32 → (!cc && pp) = false →
      RCSeq R A C D env ρ (setCount Φ (A x).address.toNat (Φ (A x).address.toNat + N)) k →
      RCSeq R A C D env ρ Φ (.inc x N cc pp k h)
  | dec (env : Compiler.Env) (ρ : IEnv) (Φ : Nat → Nat) (x : FVarId) (N : Nat) (cc pp : Bool)
      (o : Option Nat) (k : Code .impure) (h : Purity.impure = .impure) (q : String) (v : IVal) :
      env.vars[x]? = some (q, .obj) → ρ.find? x = some v → (A x).address.toNat ∈ C →
      (A x).address.toNat % 2 = 0 → (A x).address.toNat ≠ 0 → N + 1 ≤ Φ (A x).address.toNat →
      RCSeq R A C D env ρ (setCount Φ (A x).address.toNat (Φ (A x).address.toNat - N)) k →
      RCSeq R A C D env ρ Φ (.dec x N cc pp o k h)
  | oproj (env : Compiler.Env) (ρ : IEnv) (Φ : Nat → Nat) (d : LetDecl .impure) (k : Code .impure)
      (i : Nat) (x : FVarId) (q : String) (ci : CtorInfo) (objs : List IVal) (sc : List (Nat × Nat))
      (w : IVal) :
      d.value = .oproj i x → rtyOf d.type = .ok .obj → env.vars[x]? = some (q, .obj) →
      ρ.find? x = some (.ctor ci objs sc) → objs[i]? = some w → IVal.FirstClass w →
      (∀ c ∈ C, (A x).address.toNat + ctorObjOff i + 8 ≤ c ∨
        c + 6 ≤ (A x).address.toNat + ctorObjOff i) →
      (∀ bs n regs m, OPre R C D env ρ A Φ bs n regs m →
        HeapHolds m ((A x).address.toNat + ctorObjOff i) 8 ∧
        PtrAt m ((A x).address.toNat + ctorObjOff i) (A d.fvarId).address.toNat) →
      (∀ r, RCSeq R A C D { env with vars := env.vars.insert d.fvarId (r, .obj) }
        ((d.fvarId, w) :: ρ) Φ k) →
      RCSeq R A C D env ρ Φ (.let d k)
  | cases (env : Compiler.Env) (ρ : IEnv) (Φ : Nat → Nat) (cs : Cases .impure) (q : String)
      (ci : CtorInfo) (os : List IVal) (sc : List (Nat × Nat)) (code₀ : Code .impure) :
      env.vars[cs.discr]? = some (q, .obj) → ρ.find? cs.discr = some (.ctor ci os sc) →
      (∀ (j k : Nat), (cs.alts[j]?.bind ctorTag?) = some k → k < 2 ^ 64) →
      altForTag cs.alts.toList ci.cidx = some code₀ →
      (∀ c ∈ C, (A cs.discr).address.toNat + 7 + 1 ≤ c ∨ c + 6 ≤ (A cs.discr).address.toNat + 7) →
      (∀ bs n regs m, OPre R C D env ρ A Φ bs n regs m →
        (A cs.discr).address.toNat % 2 = 0 → HeapHolds m ((A cs.discr).address.toNat + 7) 1) →
      (∀ (j : Nat) (h : j < cs.alts.size), RCSeq R A C D env ρ Φ cs.alts[j].getCode) →
      RCSeq R A C D env ρ Φ (.cases cs)

/-- **The ownership simulation for the fragment `RCSeq`** (`inc`, non-freeing `dec`, projections,
    `cases` on constructors, `return`): the compiled code returns a register related on the view to
    the λpure result of the code, under the ownership invariant with the count map at the end. -/
theorem sim_seq_own {sg8 sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
    (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa)
    {R : RtCtx} [NoKinds R] {Pg : IProg} {C D : List Nat} (hsep : CountsSep C) (fi : Nat)
    (hinc : ∀ args m, call (sym "pg_inc") args m = runFuncCFG T call (fi + 4) incFnLit args m)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    (hret : ctx.selfRet = .obj) {A : FVarId → Pointer} :
    ∀ {env : Compiler.Env} {ρ : IEnv} {Φ : Nat → Nat} {c : Code .impure},
      RCSeq R A C D env ρ Φ c →
      CTriple ctx T call (genCode env c) (OPre R C D env ρ A Φ)
        (fun rv m => ∃ Φ' w, (∃ kf, evalCode Pg kf ρ c = .ok w) ∧ OPost R C D Φ' w rv m) := by
  intro env ρ Φ c hc
  induction hc with
  | ret env ρ Φ x q v hq hx hfc =>
    exact CTriple.conseq (sim_ret_own (Φ := Φ) (A := A) hret hq hx hfc) (fun _ _ _ _ h => h)
      (fun rv m h => ⟨Φ, v, ⟨1, by simp [evalCode, hx, Res.ofOption]⟩, h⟩)
  | inc env ρ Φ x N cc pp k h q v hq hx hc h2 h0 h1 hN hm _ ih =>
    refine sim_inc_own hT hsep fi hinc hq hx hc h2 h0 h1 hN hm (CTriple.conseq ih (fun _ _ _ _ h => h) ?_)
    rintro rv m ⟨Φ', w, ⟨kf, hkf⟩, hpost⟩
    exact ⟨Φ', w, ⟨kf + 1, by simp only [evalCode]; exact hkf⟩, hpost⟩
  | dec env ρ Φ x N cc pp o k h q v hq hx hc h2 h0 hN _ ih =>
    refine sim_dec_own hT hsep fi hdec hq hx hc h2 h0 hN (CTriple.conseq ih (fun _ _ _ _ h => h) ?_)
    rintro rv m ⟨Φ', w, ⟨kf, hkf⟩, hpost⟩
    exact ⟨Φ', w, ⟨kf + 1, by simp only [evalCode]; exact hkf⟩, hpost⟩
  | oproj env ρ Φ d k i x q ci objs sc w' hval hty hq hx hw hfc hC hread _ ih =>
    refine sim_oproj_own hTp hval hty hq hx hw hfc hC hread fun r =>
      CTriple.conseq (ih r) (fun _ _ _ _ h => h) ?_
    rintro rv m ⟨Φ', w, ⟨kf, hkf⟩, hpost⟩
    refine ⟨Φ', w, ⟨kf + 2, ?_⟩, hpost⟩
    have hl : evalLet Pg (kf + 1) ρ d.value = .ok w' := by
      rw [hval]; simp [evalLet, hx, hw, Res.ofOption]
    have hk' := evalCode_mono Pg hkf (by simp) (Nat.le_succ kf)
    simp only [evalCode, hl]
    exact hk'
  | cases env ρ Φ cs q ci os sc code₀ hq hx hw halt hC hread _ ih =>
    refine sim_cases_own hT8 hq hx hw halt hC hread fun j hj =>
      CTriple.conseq (CTriple.frameStatic (cs.alts[j].getCode = code₀) (ih j hj))
        (fun _ _ _ _ h => h) ?_
    rintro rv m ⟨⟨Φ', w, ⟨kf, hkf⟩, hpost⟩, he⟩
    rw [he] at hkf
    exact ⟨Φ', w, ⟨kf + 1, by simp [evalCode, hx, tagOf, halt, hkf]⟩, hpost⟩
/-- `RCSeq` is inhabited: `inc x 1; dec x 1; return x` on a counted object with count 1. -/
theorem rcSeq_inc_dec_ret {R : RtCtx} {D : List Nat} {env : Compiler.Env} {ρ : IEnv}
    {A : FVarId → Pointer} {C : List Nat}
    {Φ : Nat → Nat} {x : FVarId} {q : String} {v : IVal} (hq : env.vars[x]? = some (q, .obj))
    (hx : ρ.find? x = some v) (hfc : IVal.FirstClass v) (hc : (A x).address.toNat ∈ C)
    (h2 : (A x).address.toNat % 2 = 0) (h0 : (A x).address.toNat ≠ 0)
    (h1 : Φ (A x).address.toNat = 1) (cc pp : Bool) (hm : (!cc && pp) = false)
    (h : Purity.impure = .impure) :
    RCSeq R A C D env ρ Φ (.inc x 1 cc pp (.dec x 1 cc pp none (.return x) h) h) := by
  refine .inc env ρ Φ x 1 cc pp _ h q v hq hx hc h2 h0 (by omega) (by omega) hm ?_
  refine .dec env ρ _ x 1 cc pp none _ h q v hq hx hc h2 h0 (by simp [setCount, h1]) ?_
  exact .ret env ρ _ x q v hq hx hfc


end PureVeir.Proof
