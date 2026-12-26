module

public import PureVeir.Proof.RCCtorRule
public import PureVeir.Proof.SimPap
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory
import all Veir.Data.LLVM.Int.Basic
import all Lean.Compiler.LCNF.Basic

/-!
# Counted closures

A partial application allocates a closure: header with tag `cloTag = 245`, the function pointer at
`cloFunOff = 8`, the arity and the number of captured arguments as 16-bit values at
`cloArityOff = 16` and `cloNumFixedOff = 18`, the captured arguments from `cloObjOff 0 = 24`.
The counted closures (`CClo`), their frame lemmas and the closure path of the counted `pg_dec`
(`decKlLoop`) are in `RCCount` (the counted heap holds closures, `CAny`); `CClo.newObj` is in
`RCCtorRule`. Here: `allocPap_facts`, `cloInit_facts`: the memory of the run-time model `allocPap` followed by
the counted header store holds a new counted closure with count `1` (the closure analogues of
`allocCtor_facts`, `ctorInit_facts`); `allocPap_view`: the same allocation and stores in the
view keep it a view (as `allocCtor_view`); `papInit_view`: the allocation step of `pap` under the
counted heap (the view extended, `HeapInv`, the closure value related, the new object counted, a
counted closure with count `1`); `CHeap.allocClo`: the counted heap with the new closure (the
captured references move into it); `papOps_spec`: the code of `pap` on any memory runs as
`allocPap` (the closure analogue of `ctorOps_spec`); `decTop_clo_cnt`: the free path of `pg_dec`
from the facts of `CClo`; `CClo.inc`, `CClo.decKeep`: the emitted `pg_inc`, and `pg_dec` above
count `1`, on a counted closure.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

/-! ## A new closure -/

/-- **The memory after `allocPap`** (allocation, persistent header, code pointer, arity, number
    of captured arguments, captured arguments): one new object past every object; the number of
    captured arguments and the captured arguments are stored; no byte outside the object
    changes. -/
theorem allocPap_facts {m m' : MemoryState} {sym : ByteArray} {ar : Nat} {qs : List Pointer}
    {P : Pointer} (h : allocPap m sym ar qs = .ok (m', P)) (hlen : qs.length < 65536) :
    m'.objects = m.objects.push ⟨P.address, cloObjOff qs.length, true, none⟩ ∧
    P.address.toNat + cloObjOff qs.length < 2 ^ 64 ∧
    (∀ o ∈ m.objects, o.base.toNat + o.size < P.address.toNat) ∧ P.address.toNat % 16 = 0 ∧
    65536 ≤ P.address.toNat ∧
    BytesVal m' (P.address.toNat + cloNumFixedOff) 2 qs.length ∧
    (∀ k (hk : k < qs.length), BytesVal m' (P.address.toNat + cloObjOff k) 8 qs[k].address.toNat) ∧
    (∀ b, b < 2 ^ 64 → (b < P.address.toNat ∨ P.address.toNat + cloObjOff qs.length ≤ b) →
      m'.byte (UInt64.ofNat b) = m.byte (UInt64.ofNat b)) ∧
    m'.globals = m.globals ∧ m'.heapLimit = m.heapLimit := by
  simp only [allocPap] at h
  obtain ⟨⟨m1, p1⟩, ha, h⟩ := Interp.bind_eq_ok h
  obtain ⟨m2, hs, h⟩ := Interp.bind_eq_ok h
  simp only at hs h
  obtain ⟨fp, hfp⟩ : ∃ fp, m2.pointerToGlobal sym = some fp := by
    cases hq : m2.pointerToGlobal sym with
    | none => rw [hq] at h; exact absurd h (by simp)
    | some fp => exact ⟨fp, rfl⟩
  rw [hfp] at h
  simp only at h
  obtain ⟨m3, h3, h⟩ := Interp.bind_eq_ok h
  obtain ⟨m4, h4, h⟩ := Interp.bind_eq_ok h
  obtain ⟨m5, h5, h⟩ := Interp.bind_eq_ok h
  obtain ⟨m6, h6, h⟩ := Interp.bind_eq_ok h
  simp only [Interp.pure_eq, Interp.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have hb : cloObjOff qs.length < 2 ^ 64 := by unfold cloObjOff; omega
  have hbn : (UInt64.ofNat (cloObjOff qs.length)).toNat = cloObjOff qs.length :=
    UInt64.toNat_ofNat_of_lt' hb
  obtain ⟨hm1, hlt, hpast, h16, h64k⟩ := alloc_ok ha
  rw [hbn] at hlt
  have hco : cloObjOff qs.length = 24 + 8 * qs.length := rfl
  have hP : p1 = ptrAt p1.address.toNat := by show p1 = ⟨UInt64.ofNat p1.address.toNat⟩; simp
  rw [hP] at hs
  obtain ⟨ho2, hg2, hl2, -⟩ := MemoryState.llvmStore_objects hs
  obtain ⟨ho3, hg3, hl3, -⟩ := MemoryState.llvmStore_objects h3
  obtain ⟨ho4, hg4, hl4, -⟩ := MemoryState.llvmStore_objects h4
  obtain ⟨ho5, hg5, hl5, -⟩ := MemoryState.llvmStore_objects h5
  have hws := storeWords_spec qs h6 (by unfold cloObjOff; omega)
  obtain ⟨ho6, hg6, hb6, hf6⟩ := hws
  have hl6 : m6.heapLimit = m5.heapLimit := storeWords_heapLimit qs h6
  have hPa : ∀ c, c < 2 ^ 64 → (ptrAt c).address.toNat = c := fun c hc => ptrAt_address hc
  have hhw : headerWord cloTag 0 < 2 ^ 64 := headerWord_lt' (by decide) (by decide)
  refine ⟨by rw [ho6, ho5, ho4, ho3, ho2, hm1, hbn], hlt, hpast, h16, h64k, ⟨by omega, fun j hj => ?_⟩,
    fun k hk => ⟨?_, fun j hj => ?_⟩, fun b hb' hd => ?_,
    by rw [hg6, hg5, hg4, hg3, hg2, alloc_globals ha], by rw [hl6, hl5, hl4, hl3, hl2, hm1]⟩
  · simp only [leBytes_length] at hj
    rw [hb6 _ (by unfold cloNumFixedOff; omega) (by left; unfold cloObjOff cloNumFixedOff; omega)]
    rw [llvmStore_int_bytes' (w := 16) (by simp) (by omega) (by unfold cloNumFixedOff; omega) h5
      (by omega)]
    simp [leBytes_getElem]
  · have := qs[k].address.toNat_lt; simpa using this
  · simp only [leBytes_length] at hj
    have := hf6 k hk j (by omega)
    rw [show p1.address.toNat + cloObjOff 0 + 8 * k + j = p1.address.toNat + cloObjOff k + j by
      unfold cloObjOff; omega] at this
    rw [this]; simp [leBytes_getElem]
  · rw [hb6 b hb' (by unfold cloObjOff; omega)]
    rw [llvmStore_byte_other h5 hb' (by rw [hPa _ (by unfold cloNumFixedOff; omega)]; simp [storeBytes]; unfold cloNumFixedOff; omega)
      (by rw [hPa _ (by unfold cloNumFixedOff; omega)]; simp [storeBytes]; unfold cloNumFixedOff; omega)]
    rw [llvmStore_byte_other h4 hb' (by rw [hPa _ (by unfold cloArityOff; omega)]; simp [storeBytes]; unfold cloArityOff; omega)
      (by rw [hPa _ (by unfold cloArityOff; omega)]; simp [storeBytes]; unfold cloArityOff; omega)]
    rw [llvmStore_byte_other h3 hb' (by rw [hPa _ (by unfold cloFunOff; omega)]; simp [storeBytes]; unfold cloFunOff; omega)
      (by rw [hPa _ (by unfold cloFunOff; omega)]; simp [storeBytes]; unfold cloFunOff; omega)]
    rw [llvmStore_byte_other hs hb' (by simp [storeBytes]; rw [ptrAt_address (by omega)]; omega)
      (by rw [ptrAt_address (by omega)]; simp [storeBytes]; omega)]
    exact alloc_byte ha _

/-- The counted closure of `allocPap m sym ar qs` at `P`. -/
def cloEnt (m : MemoryState) (qs : List Pointer) (P : Pointer) : CEnt :=
  ⟨P.address.toNat, qs.map (·.address.toNat), m.objects.size, cloObjOff qs.length⟩

/-- **The new counted closure**: after `allocPap` and the store of the counted header word, the
    object is new (past every object of `m`) and a counted closure with count `1` whose captured
    arguments are the addresses `qs`. -/
theorem cloInit_facts {m m' m'' : MemoryState} {sym : ByteArray} {ar : Nat} {qs : List Pointer}
    {P : Pointer} (h : allocPap m sym ar qs = .ok (m', P)) (hlen : qs.length < 65536)
    (hs : m'.llvmStore (ptrAt P.address.toNat)
      (.int 64 (.val (BitVec.ofNat 64 (RC.initWord cloTag 0 (cloObjOff qs.length))))) = .ok m'') :
    NewObj m m'' (cloEnt m qs P) ∧ CClo m'' (cloEnt m qs P) 1 ∧ m''.heapLimit = m.heapLimit := by
  obtain ⟨hobj, hlt, hpast, h16, h64k, hnf, hfld, hout, hglob, hlim⟩ := allocPap_facts h hlen
  obtain ⟨hc4, -, hc7, hout2, ho2, hg2, hl2⟩ := initStore_bytes (a := P.address.toNat)
    (by decide : cloTag < 256) (by decide : 0 < 256) (by omega) hs
  have hlenm : (qs.map (·.address.toNat)).length = qs.length := List.length_map _
  have hco : cloObjOff qs.length = 24 + 8 * qs.length := rfl
  refine ⟨⟨⟨⟨P.address, cloObjOff qs.length, true, none⟩, by rw [ho2, hobj], rfl, rfl, rfl, rfl⟩, rfl,
    hpast, fun b hb hlt' => ?_, hg2.trans hglob⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hc4, ?_, ?_, ?_, ?_⟩,
    hl2.trans hlim⟩
  · rw [hout2 b hb (.inl hlt'), hout b hb (.inl hlt')]
  · show P.address.toNat % 2 = 0; omega
  · show P.address.toNat ≠ 0; omega
  · show P.address.toNat + 24 + 8 * (qs.map (·.address.toNat)).length < 2 ^ 64
    rw [hlenm]; have := hlt; unfold cloObjOff at this; omega
  · show (qs.map (·.address.toNat)).length < 65536
    rw [hlenm]; exact hlen
  · show 24 + 8 * (qs.map (·.address.toNat)).length ≤ cloObjOff qs.length
    rw [hlenm]; omega
  · refine ⟨⟨P.address, cloObjOff qs.length, true, none⟩, ?_, rfl, rfl, rfl, rfl,
      by show P.address.toNat + cloObjOff qs.length < 2 ^ 64; exact hlt⟩
    show m''.objects[m.objects.size]? = _
    rw [ho2, hobj]; simp
  · intro j o hj hb' hf hl hs'
    show j = m.objects.size
    rw [ho2, hobj, Array.getElem?_push] at hj
    split at hj
    · assumption
    · have := hpast o (Array.mem_of_getElem? hj)
      have hb'' : o.base.toNat = P.address.toNat := hb'
      omega
  · exact hc7
  · show BytesVal m'' (P.address.toNat + cloNumFixedOff) 2 (qs.map (·.address.toNat)).length
    rw [hlenm]
    exact hnf.congr fun j hj => hout2 _ (by unfold cloNumFixedOff; omega) (.inr (by unfold cloNumFixedOff; omega))
  · intro k hk
    simp only [cloEnt, List.getElem_map, List.length_map] at hk ⊢
    exact (hfld k hk).congr fun j hj => hout2 _ (by have := qs[k].address.toNat_lt; unfold cloObjOff; omega)
      (.inr (by unfold cloObjOff; omega))
  · intro j o hj hji _
    show o.base.toNat + o.size ≤ P.address.toNat ∨ _
    rw [ho2, hobj, Array.getElem?_push] at hj
    split at hj
    · exact absurd (by assumption) hji
    · exact .inl (by have := hpast o (Array.mem_of_getElem? hj); omega)

/-- **The counted heap with a new closure** (`CHeap.alloc` for a closure): after `allocPap` and
    the counted header store, the captured references (the addresses `qs`, held outside the heap
    before) move into the new closure, which holds one reference (its address, held outside). -/
theorem CHeap.allocClo {U G : List CEnt} {m m' m'' : MemoryState} {Tk : List Nat} {sym : ByteArray}
    {ar : Nat} {qs : List Pointer} {P : Pointer}
    (h : CHeap U m G (qs.map (·.address.toNat) ++ Tk))
    (hcl : CClosed G (qs.map (·.address.toNat) ++ Tk))
    (hal : allocPap m sym ar qs = .ok (m', P)) (hlen : qs.length < 65536)
    (hs : m'.llvmStore (ptrAt P.address.toNat)
      (.int 64 (.val (BitVec.ofNat 64 (RC.initWord cloTag 0 (cloObjOff qs.length))))) = .ok m'') :
    CHeap (cloEnt m qs P :: U) m'' (cloEnt m qs P :: G) (P.address.toNat :: Tk) ∧
      CClosed (cloEnt m qs P :: G) (P.address.toNat :: Tk) ∧
      total (cloEnt m qs P :: G) (P.address.toNat :: Tk) =
        total G (qs.map (·.address.toNat) ++ Tk) + 1 := by
  obtain ⟨hN, hc, -⟩ := cloInit_facts hal hlen hs
  exact h.allocAny hcl hN rfl (Or.inr hc)

/-- The view resolves the global symbols as the memory (same globals, same bases). -/
theorem CountViewD.pointerToGlobal {C D : List Nat} {m₀ m : MemoryState} (hv : CountViewD C D m₀ m)
    (s : ByteArray) : m₀.pointerToGlobal s = m.pointerToGlobal s := by
  unfold MemoryState.pointerToGlobal
  rw [hv.globals]
  cases hg : m.globals[s]? with
  | none => rfl
  | some i =>
    show (m₀.objects[i]? >>= fun obj => pure (⟨obj.base⟩ : Pointer)) =
      (m.objects[i]? >>= fun obj => pure (⟨obj.base⟩ : Pointer))
    by_cases hi : i < m₀.objects.size
    · rw [hv.objects i hi, Array.getElem?_eq_getElem hi]
      unfold killIf; split <;> rfl
    · have hi' : ¬ i < m.objects.size := by rw [hv.size]; exact hi
      rw [Array.getElem?_eq_none (by omega), Array.getElem?_eq_none (by omega)]

/-- **`allocPap` on the view**: the allocation and the stores of a closure in the memory are the
    same allocation and stores in its view, which stays a view (the closure analogue of
    `allocCtor_view`). -/
theorem allocPap_view {C D : List Nat} {m₀ m m' : MemoryState} (hv : CountViewD C D m₀ m)
    (hl : m₀.heapLimit = m.heapLimit) {sym : ByteArray} {ar : Nat} {qs : List Pointer} {P : Pointer}
    (h : allocPap m sym ar qs = .ok (m', P)) (hlen : qs.length < 65536) :
    ∃ m₀', allocPap m₀ sym ar qs = .ok (m₀', P) ∧
      CountViewD C (D.filter (· < m₀.objects.size)) m₀' m' ∧ m₀'.heapLimit = m'.heapLimit := by
  simp only [allocPap] at h
  obtain ⟨⟨m1, p1⟩, ha, h⟩ := Interp.bind_eq_ok h
  obtain ⟨m2, hs, h⟩ := Interp.bind_eq_ok h
  simp only at hs h
  obtain ⟨fp, hfp⟩ : ∃ fp, m2.pointerToGlobal sym = some fp := by
    cases hq : m2.pointerToGlobal sym with
    | none => rw [hq] at h; exact absurd h (by simp)
    | some fp => exact ⟨fp, rfl⟩
  rw [hfp] at h
  simp only at h
  obtain ⟨m3, h3, h⟩ := Interp.bind_eq_ok h
  obtain ⟨m4, h4, h⟩ := Interp.bind_eq_ok h
  obtain ⟨m5, h5, h⟩ := Interp.bind_eq_ok h
  obtain ⟨m6, h6, h⟩ := Interp.bind_eq_ok h
  simp only [Interp.pure_eq, Interp.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have hb : cloObjOff qs.length < 2 ^ 64 := by unfold cloObjOff; omega
  have hbn : (UInt64.ofNat (cloObjOff qs.length)).toNat = cloObjOff qs.length :=
    UInt64.toNat_ofNat_of_lt' hb
  obtain ⟨hm1, hlt, hpast, h16, h64k⟩ := alloc_ok ha
  rw [hbn] at hlt
  have hco : cloObjOff qs.length = 24 + 8 * qs.length := rfl
  have hnb := hv.nextBase
  have ha₀ : m₀.alloc (UInt64.ofNat (cloObjOff qs.length)) none =
      .ok ({ m₀ with objects := m₀.objects.push (MemoryObject.mk p1.address (UInt64.ofNat (cloObjOff qs.length)).toNat true none) }, p1) := by
    unfold MemoryState.alloc at ha ⊢
    simp only [hnb, hl] at ha ⊢
    split at ha
    · cases ha
    · rename_i hc
      rw [if_neg hc]
      simp only [Interp.pure_eq, Interp.ok.injEq, Prod.mk.injEq] at ha ⊢
      obtain ⟨-, rfl⟩ := ha
      exact ⟨rfl, rfl⟩
  let o : MemoryObject := MemoryObject.mk p1.address (UInt64.ofNat (cloObjOff qs.length)).toNat true none
  have hv1 : CountViewD C (D.filter (· < m₀.objects.size)) { m₀ with objects := m₀.objects.push o } m1 := by
    rw [hm1]; exact hv.push o
  have hlive₀ : LiveHolds ({ m₀ with objects := m₀.objects.push o } : MemoryState) p1.address.toNat
      (cloObjOff qs.length) :=
    ⟨o, Array.mem_push_self, rfl, Nat.le_refl _, by simp [o, hbn], by simp [o, hbn]; omega⟩
  have hP : p1 = ptrAt p1.address.toNat := by show p1 = ⟨UInt64.ofNat p1.address.toNat⟩; simp
  have hPa : ∀ c, c < 2 ^ 64 → (ptrAt c).address.toNat = c := fun c hc => ptrAt_address hc
  -- the header store
  obtain ⟨m₀2, hs₀⟩ := llvmStore_i64_ok (hlive₀.sub (Nat.le_refl _) (by omega)) (by omega)
    (BitVec.ofNat 64 (headerWord cloTag 0))
  rw [← hP] at hs₀
  rw [hP] at hs hs₀
  have hv2 := hv1.store_int (w := 64) (by simp) (by omega) (by omega) hs hs₀
  obtain ⟨ho2, -, hl2, -⟩ := MemoryState.llvmStore_objects hs₀
  have hfp₀ : m₀2.pointerToGlobal sym = some fp := by rw [hv2.pointerToGlobal]; exact hfp
  -- the code pointer, the arity, the number of captured arguments
  have hl2' := hlive₀.congr ho2
  obtain ⟨m₀3, h3₀⟩ := llvmStore_ptr_ok (hl2'.sub (a' := p1.address.toNat + cloFunOff) (n' := 8)
    (by unfold cloFunOff; omega) (by unfold cloFunOff; omega)) (by unfold cloFunOff; omega) fp
  have hv3 := hv2.store_ptr (by unfold cloFunOff; omega) (by unfold cloFunOff; omega) h3 h3₀
  obtain ⟨ho3, -, hl3, -⟩ := MemoryState.llvmStore_objects h3₀
  have hl3' := hl2'.congr ho3
  obtain ⟨m₀4, h4₀⟩ := llvmStore_i16_ok (hl3'.sub (a' := p1.address.toNat + cloArityOff) (n' := 2)
    (by unfold cloArityOff; omega) (by unfold cloArityOff; omega)) (by unfold cloArityOff; omega)
    (BitVec.ofNat 16 ar)
  have hv4 := hv3.store_int (w := 16) (by simp) (by unfold cloArityOff; omega)
    (by unfold cloArityOff; omega) h4 h4₀
  obtain ⟨ho4, -, hl4, -⟩ := MemoryState.llvmStore_objects h4₀
  have hl4' := hl3'.congr ho4
  obtain ⟨m₀5, h5₀⟩ := llvmStore_i16_ok (hl4'.sub (a' := p1.address.toNat + cloNumFixedOff) (n' := 2)
    (by unfold cloNumFixedOff; omega) (by unfold cloNumFixedOff; omega)) (by unfold cloNumFixedOff; omega)
    (BitVec.ofNat 16 qs.length)
  have hv5 := hv4.store_int (w := 16) (by simp) (by unfold cloNumFixedOff; omega)
    (by unfold cloNumFixedOff; omega) h5 h5₀
  obtain ⟨ho5, -, hl5, -⟩ := MemoryState.llvmStore_objects h5₀
  have hl5' := hl4'.congr ho5
  -- the captured arguments
  obtain ⟨m₀6, h6₀, hv6, hl6, hl6m⟩ := storeWords_view qs hv5
    (hl5'.sub (by unfold cloObjOff; omega) (by unfold cloObjOff; omega))
    (by unfold cloObjOff; omega) (by unfold cloObjOff; omega) h6
  refine ⟨m₀6, ?_, hv6, ?_⟩
  · simp only [allocPap, ha₀, Interp.bind_ok]
    rw [← hP] at hs₀
    rw [hs₀]
    simp only [Interp.bind_ok, hfp₀, h3₀, h4₀, h5₀, h6₀]
    rfl
  · obtain ⟨-, -, hl2m, -⟩ := MemoryState.llvmStore_objects hs
    obtain ⟨-, -, hl3m, -⟩ := MemoryState.llvmStore_objects h3
    obtain ⟨-, -, hl4m, -⟩ := MemoryState.llvmStore_objects h4
    obtain ⟨-, -, hl5m, -⟩ := MemoryState.llvmStore_objects h5
    have hl1 : m1.heapLimit = m.heapLimit := by rw [hm1]
    rw [hl6, hl5, hl4, hl3, hl2, hl6m, hl5m, hl4m, hl3m, hl2m, hl1]
    exact hl

/-- The persistent header that `allocPap` stores first is still there at the end (the later
    stores are past it). -/
theorem allocPap_header {m m' : MemoryState} {sym : ByteArray} {ar : Nat} {qs : List Pointer}
    {P : Pointer} (h : allocPap m sym ar qs = .ok (m', P)) (hlen : qs.length < 65536) :
    BytesVal m' P.address.toNat 8 (headerWord cloTag 0) := by
  simp only [allocPap] at h
  obtain ⟨⟨m1, p1⟩, ha, h⟩ := Interp.bind_eq_ok h
  obtain ⟨m2, hs, h⟩ := Interp.bind_eq_ok h
  simp only at hs h
  obtain ⟨fp, hfp⟩ : ∃ fp, m2.pointerToGlobal sym = some fp := by
    cases hq : m2.pointerToGlobal sym with
    | none => rw [hq] at h; exact absurd h (by simp)
    | some fp => exact ⟨fp, rfl⟩
  rw [hfp] at h
  simp only at h
  obtain ⟨m3, h3, h⟩ := Interp.bind_eq_ok h
  obtain ⟨m4, h4, h⟩ := Interp.bind_eq_ok h
  obtain ⟨m5, h5, h⟩ := Interp.bind_eq_ok h
  obtain ⟨m6, h6, h⟩ := Interp.bind_eq_ok h
  simp only [Interp.pure_eq, Interp.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have hb : cloObjOff qs.length < 2 ^ 64 := by unfold cloObjOff; omega
  have hbn : (UInt64.ofNat (cloObjOff qs.length)).toNat = cloObjOff qs.length :=
    UInt64.toNat_ofNat_of_lt' hb
  obtain ⟨-, hlt, -, -, -⟩ := alloc_ok ha
  rw [hbn] at hlt
  have hco : cloObjOff qs.length = 24 + 8 * qs.length := rfl
  have hP : p1 = ptrAt p1.address.toNat := by show p1 = ⟨UInt64.ofNat p1.address.toNat⟩; simp
  rw [hP] at hs
  have hPa : ∀ c, c < 2 ^ 64 → (ptrAt c).address.toNat = c := fun c hc => ptrAt_address hc
  obtain ⟨-, -, hb6, -⟩ := storeWords_spec qs h6 (by unfold cloObjOff; omega)
  have hhw : headerWord cloTag 0 < 2 ^ 64 := headerWord_lt' (by decide) (by decide)
  refine ⟨hhw, fun j hj => ?_⟩
  simp only [leBytes_length] at hj
  have hb' : p1.address.toNat + j < 2 ^ 64 := by omega
  rw [hb6 _ hb' (by left; unfold cloObjOff; omega)]
  rw [llvmStore_byte_other h5 hb' (by rw [hPa _ (by unfold cloNumFixedOff; omega)]; simp [storeBytes]; unfold cloNumFixedOff; omega)
    (by rw [hPa _ (by unfold cloNumFixedOff; omega)]; unfold cloNumFixedOff; omega)]
  rw [llvmStore_byte_other h4 hb' (by rw [hPa _ (by unfold cloArityOff; omega)]; simp [storeBytes]; unfold cloArityOff; omega)
    (by rw [hPa _ (by unfold cloArityOff; omega)]; unfold cloArityOff; omega)]
  rw [llvmStore_byte_other h3 hb' (by rw [hPa _ (by unfold cloFunOff; omega)]; simp [storeBytes]; unfold cloFunOff; omega)
    (by rw [hPa _ (by unfold cloFunOff; omega)]; unfold cloFunOff; omega)]
  rw [llvmStore_int_bytes' (w := 64) (by simp) hhw (by omega) hs (by omega)]
  simp [leBytes_getElem]

/-- **The allocation step of `pap` under the counted heap**: `allocPap` in the memory, then the
    counted header store, for captured arguments related to the values `us` on a view `m₀`: the
    same allocation in the view extends it, keeps `HeapInv`, relates the closure value
    `pap f us` to the new object, and the memory is a view of it with the new object counted;
    the new object is a counted closure with count `1` (`cloInit_facts`). -/
theorem papInit_view {R : RtCtx} {C D : List Nat} {m₀ m m' m'' : MemoryState}
    (hv : CountViewD C D m₀ m) (hl : m₀.heapLimit = m.heapLimit) (hinv : HeapInv m₀)
    {f : Lean.Name} {us : List IVal} {qs : List Pointer} {P : Pointer}
    (hres : ∀ fp, m₀.pointerToGlobal (R.cloSym f) = some fp → m₀.globalAt? fp = some (R.cloSym f))
    (har : R.arity f < 2 ^ 16) (hlen : us.length = qs.length) (hnf : qs.length < 65536)
    (hrel : ∀ k (h1 : k < us.length) (h2 : k < qs.length), RObj R m₀ us[k] qs[k].address.toNat)
    (hltA : us.length < R.arity f)
    (h : allocPap m (R.cloSym f) (R.arity f) qs = .ok (m', P))
    (hs : m'.llvmStore (ptrAt P.address.toNat)
      (.int 64 (.val (BitVec.ofNat 64 (RC.initWord cloTag 0 (cloObjOff qs.length))))) = .ok m'') :
    ∃ m₀', CountViewD (P.address.toNat :: C) (D.filter (· < m₀.objects.size)) m₀' m'' ∧
      HeapInv m₀' ∧ Extends m₀ m₀' ∧ RObj R m₀' (.pap f us) P.address.toNat ∧
      NewObj m m'' (cloEnt m qs P) ∧ CClo m'' (cloEnt m qs P) 1 ∧ m''.heapLimit = m.heapLimit := by
  obtain ⟨m₀', h₀, hv', -⟩ := allocPap_view hv hl h hnf
  obtain ⟨hext, hinv', hrv⟩ := alloc_pap_spec (R := R) hinv hres har hlen (by omega) hrel hltA h₀
  have hhdr := allocPap_header h₀ hnf
  obtain ⟨hN, hc, hlim⟩ := cloInit_facts h hnf hs
  have hlt : P.address.toNat + 8 ≤ 2 ^ 64 := by have := hc.lt; simp only [cloEnt] at this; omega
  exact ⟨m₀', hv'.init (by decide) (by decide) hlt hhdr hs, hinv', hext, hrv, hN, hc, hlim⟩

variable {T : MTy → TypeAttr} {call : CallOracle}

/-- **The emitted `pg_dec` frees a counted closure with count `1`**: from the loop head, with the
    calls of `pg_dec` on the captured arguments as the memories `M k` (each keeping the closure's
    field words) and `pg_free` on the closure, the run returns (`decTop_clo` with the facts of
    `CClo` on `M 0`). The frame of the inner calls (that they keep the fields) is a premise,
    as in `decTop_clo`; under the counted heap it would follow from the invariant (no captured
    argument reaches the closure when its count is `1`). -/
theorem decTop_clo_cnt {sg8 sg16 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) {pa : LLVM.PointerType}
    (hTp : (T .ptr).val = .llvmPointerType pa) {e : CEnt} (M : Nat → MemoryState)
    (hc : CClo (M 0) e 1) (hroom : e.a + 24 + 8 * 65536 < 2 ^ 64) (r : Nat → RuntimeValue)
    (hw : ∀ k (h : k < e.ws.length), PtrAt (M k) (e.a + 24 + 8 * k) e.ws[k])
    (hcall : ∀ k (h : k < e.ws.length),
      call (sym "pg_dec") #[.addr (.val ⟨UInt64.ofNat e.ws[k]⟩)] (M k) = .ok (M (k + 1), #[r k]))
    {mf : MemoryState} {rf : RuntimeValue}
    (hfree : call (sym "pg_free") #[.addr (.val ⟨UInt64.ofNat e.a⟩)] (M e.ws.length) = .ok (mf, #[rf]))
    (f : Nat) (regs : Regs) (hr : regs "o1" = some (.addr (.val ⟨UInt64.ofNat e.a⟩)))
    {x0v : RuntimeValue} (hx : regs "x0" = some x0v) :
    runFrom T call decFnLit.blocks (f + 2 * e.ws.length + 3 + 6) decTop.ops.toList decTop.term regs
      (M 0) = .ok (x0v, mf) := by
  obtain ⟨hs, ht, hn, -⟩ := hc.decFacts
  exact decTop_clo hT8 hT16 hT hTp e.a hroom e.ws.length M (fun k => e.ws.getD k 0) r
    (fun k hk => by
      have e1 : e.ws.getD k 0 = e.ws[k] := by simp [List.getD_eq_getElem?_getD, hk]
      rw [e1]; exact hw k hk)
    (fun k hk => by
      have e1 : e.ws.getD k 0 = e.ws[k] := by simp [List.getD_eq_getElem?_getD, hk]
      rw [e1]; exact hcall k hk) hfree f regs hr hx hc.even
    hc.ne0 hs ht hn

/-- **`pg_inc` on a counted closure**: the emitted `pg_inc` on a counted closure with count
    `k + 1` returns, and the closure is a counted closure with count `k + 2` afterwards (the
    per-object step of `incCall_spec` for closures). -/
theorem CClo.inc {sg : IntegerType.Signedness} (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {m : MemoryState} {e : CEnt} {k : Nat} (hc : CClo m e (k + 1)) (hk : k + 2 < 2 ^ 32) (f : Nat) :
    ∃ m'', runFuncCFG T call (f + 4) incFnLit #[.addr (.val ⟨UInt64.ofNat e.a⟩)] m =
        .ok (m'', #[.addr (.val ⟨UInt64.ofNat e.a⟩)]) ∧ CClo m'' e (k + 2) := by
  have hlt := hc.lt
  have hP : (⟨UInt64.ofNat e.a⟩ : Pointer).address.toNat = e.a :=
    UInt64.toNat_ofNat_of_lt (show e.a < 2 ^ 64 by omega)
  obtain ⟨hs, -, -, -⟩ := hc.decFacts
  rw [← hP] at hs
  obtain ⟨m', hrun, hsc, hso⟩ := incFnLit_count (call := call) hT ⟨UInt64.ofNat e.a⟩ m f
    (by rw [hP]; exact hc.even) (by rw [hP]; exact hc.ne0) hs hk
  rw [hP] at hsc hso
  have hc1 : CClo ({ m with depth := m.depth + 1 } : MemoryState) e (k + 1) :=
    (DFrame.depth [] m _).cClo hc (by simp) (by simp)
  have hc2 : CClo m' e (k + 2) := hc1.setCount hso (BytesVal.of_scalarAt hsc)
  exact ⟨m'.popFrame m.depth, hrun, (DFrame.popFrame [] m' _).cClo hc2 (by simp) (by simp)⟩

/-- **`pg_dec` on a counted closure that is not freed**: the emitted `pg_dec` on a counted closure
    with count `k + 2` returns, and the closure is a counted closure with count `k + 1`
    afterwards. -/
theorem CClo.decKeep {sg : IntegerType.Signedness} (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {m : MemoryState} {e : CEnt} {k : Nat} (hc : CClo m e (k + 2)) (f : Nat) :
    ∃ m'', runFuncCFG T call (f + 6) decFnLit #[.addr (.val ⟨UInt64.ofNat e.a⟩)] m =
        .ok (m'', #[.addr (.val ⟨UInt64.ofNat e.a⟩)]) ∧ CClo m'' e (k + 1) := by
  have hlt := hc.lt
  have hP : (⟨UInt64.ofNat e.a⟩ : Pointer).address.toNat = e.a :=
    UInt64.toNat_ofNat_of_lt (show e.a < 2 ^ 64 by omega)
  obtain ⟨hs, -, -, -⟩ := hc.decFacts
  rw [← hP] at hs
  obtain ⟨m', hrun, hsc, hso⟩ := decFnLit_count (call := call) hT ⟨UInt64.ofNat e.a⟩ m f
    (by rw [hP]; exact hc.even) (by rw [hP]; exact hc.ne0) hs
  rw [hP] at hsc hso
  have hc1 : CClo ({ m with depth := m.depth + 1 } : MemoryState) e (k + 2) :=
    (DFrame.depth [] m _).cClo hc (by simp) (by simp)
  have hc2 : CClo m' e (k + 1) := hc1.setCount hso (BytesVal.of_scalarAt hsc)
  exact ⟨m'.popFrame m.depth, hrun, (DFrame.popFrame [] m' _).cClo hc2 (by simp) (by simp)⟩

variable {ctx : FnCtx}

/-! ## The code of `pap` on any memory -/

/-- The state of the loop over the captured arguments on any memory: after the allocation, the
    header and the code pointer, arity and count stores (`mh`), the arguments `0 … k − 1` stored. -/
def CloInvE (n₀ : Nat) (regs₀ : Regs) (mh : MemoryState) (p : String) (P : Pointer)
    (qs : List Pointer) (nf k : Nat) : Nat → Regs → MemoryState → Prop :=
  fun n regs m => n₀ ≤ n ∧ OldName n p ∧ regs p = some (.addr (.val P)) ∧
    AgreeBelow n₀ regs₀ regs ∧ LiveHolds mh P.address.toNat (cloObjOff nf) ∧
    0 < P.address.toNat ∧ storeWords mh (P.address.toNat + cloObjOff 0) (qs.take k) = .ok m

/-- One iteration of the loop over the captured arguments on any memory. -/
theorem cloBodyE_spec {env : Compiler.Env} {args : Array (Arg .impure)} {n₀ : Nat} {regs₀ : Regs}
    {qs : List Pointer} {mh : MemoryState} {p : String}
    {P : Pointer} (k : Nat) (hk : k < args.size) (hobj : ObjArg env args[k]) :
    Triple ctx T call (do
        let a ← argAs env args[k] .obj
        storeAt a .ptr p (cloObjOff k)
        pure (ForInStep.yield PUnit.unit))
      (fun n regs m => CloInvE n₀ regs₀ mh p P qs args.size k n regs m ∧ ArgsRegs env n₀ regs₀ args qs)
      (fun r n regs m => r = .yield PUnit.unit ∧ CloInvE n₀ regs₀ mh p P qs args.size (k + 1) n regs m ∧
        ArgsRegs env n₀ regs₀ args qs) := by
  refine Triple.conseq (Triple.bind (argAs_spec hobj _) fun a =>
    Triple.bind (storeAt_spec (by unfold cloObjOff; omega) _) fun _ =>
      Triple.pure (ForInStep.yield PUnit.unit) _) ?_ (fun _ _ _ _ h => h)
  intro n regs m ⟨hI, hA⟩
  have hA₀ := hA
  obtain ⟨hql, hA'⟩ := hA
  have hkq : k < qs.length := by omega
  obtain ⟨x, s, hx, hs, hold, hrs⟩ := hA' k hk hkq
  obtain ⟨hn0, hp, hpP, hag0, hlive, hpos, hsw⟩ := hI
  constructor
  · intro x' hx' s' hs'
    rw [hx] at hx'; cases hx'
    rw [hs] at hs'; cases hs'
    have hrs' : regs s = some (.addr (.val qs[k])) := by rw [hag0 s hold]; exact hrs
    refine ⟨P, hpP, .addr (.val qs[k]), ?_, ?_⟩
    · rw [Regs.set_other _ _ ((hold.mono hn0).ne digitFree_a (Nat.le_refl _))]; exact hrs'
    have hlt : P.address.toNat + 24 + 8 * args.size < 2 ^ 64 := by
      have := hlive.lt; unfold cloObjOff at this; omega
    have hoff : P.address.toNat + cloObjOff k + 8 ≤ P.address.toNat + cloObjOff args.size := by
      unfold cloObjOff; omega
    rw [gepPtr_eq (by unfold cloObjOff; omega)]
    have htk : (qs.take k).length = k := by simp; omega
    obtain ⟨ho, -, -, -⟩ := storeWords_spec (qs.take k) hsw (by rw [htk]; unfold cloObjOff; omega)
    have hl8 : LiveHolds m (P.address.toNat + cloObjOff k) 8 :=
      (hlive.congr ho).sub (by unfold cloObjOff; omega) hoff
    obtain ⟨m', hm'⟩ := llvmStore_ptr_ok hl8 (by unfold cloObjOff; omega) qs[k]
    rw [hm']
    refine OkOrFail.ok ⟨rfl, ⟨by omega, hp.mono (by omega), ?_, ?_, hlive, hpos, ?_⟩, hA₀⟩
    · rw [Regs.set_other _ _ (hp.ne digitFree_a (Nat.le_refl _))]; exact hpP
    · exact hag0.trans (AgreeBelow.set digitFree_a (by omega) _)
    · rw [List.take_add_one, List.getElem?_eq_getElem hkq, Option.toList_some, storeWords_append, hsw]
      simp only [Interp.bind_ok, htk]
      rw [show P.address.toNat + cloObjOff 0 + 8 * k = P.address.toNat + cloObjOff k by
        unfold cloObjOff; omega]
      exact hm'
  · intro hnf
    exact absurd hx (hnf x)

/-- The memory after `allocPap`'s steps up to its argument stores. -/
def PapHeadE (m₁ : MemoryState) (s : String) (ar nf : Nat) (P : Pointer) (mh : MemoryState) : Prop :=
  ∃ (m₂ m₃ : MemoryState) (fp : Pointer) (m₄ m₅ : MemoryState),
    m₁.alloc (UInt64.ofNat (cloObjOff nf)) none = .ok (m₂, P) ∧
    m₂.llvmStore P (.int 64 (.val (BitVec.ofNat 64 (headerWord cloTag 0)))) = .ok m₃ ∧
    m₃.pointerToGlobal (sym s) = some fp ∧
    m₃.llvmStore (ptrAt (P.address.toNat + cloFunOff)) (.addr (.val fp)) = .ok m₄ ∧
    m₄.llvmStore (ptrAt (P.address.toNat + cloArityOff)) (.int 16 (.val (BitVec.ofNat 16 ar))) = .ok m₅ ∧
    m₅.llvmStore (ptrAt (P.address.toNat + cloNumFixedOff)) (.int 16 (.val (BitVec.ofNat 16 nf))) = .ok mh

/-- **The code of `pap` on any memory**: `genLet env (.pap f args) .obj`, for a declaration `f`
    with more parameters than `args`, the arguments object variables holding the pointers `qs`,
    runs as `allocPap m₁ (sym s) |ps| qs` with `s` the closure symbol of `f`, the result register
    (a new name) holding the new object (the closure analogue of `ctorOps_spec`). -/
theorem papOps_spec (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m)
    {Pg : IProg} (hprog : ctx.prog = Pg) {env : Compiler.Env} {f : Name} {fd : Decl .impure}
    {ps : List RTy} {rt : RTy} (hsig : SigT Pg f fd ps rt) {args : Array (Arg .impure)}
    {n₀ : Nat} {regs₀ : Regs} {m₁ : MemoryState} {qs : List Pointer}
    (hO : ∀ k (hk : k < args.size), ObjArg env args[k]) (hlt : args.size < ps.length)
    (hnf : args.size < 65536) :
    Triple ctx T call (genLet env (.pap f args) .obj)
      (fun n regs m => n = n₀ ∧ regs = regs₀ ∧ m = m₁ ∧ ArgsRegs env n₀ regs₀ args qs)
      (fun r n regs m => n₀ ≤ n ∧ OldName n r ∧ AgreeBelow n₀ regs₀ regs ∧
        ∃ P, regs r = some (.addr (.val P)) ∧
          allocPap m₁ (sym (mangle (nameStr f) ++ "._clo")) ps.length qs = .ok (m, P)) := by
  simp only [genLet]
  refine Triple.bind_det (sigOf_runT hprog hsig) ?_
  dsimp only
  split
  · rename_i hge; exact absurd hge (by simp; omega)
  have hadd : ∀ (g : Name) (Q : Unit → Nat → Regs → MemoryState → Prop),
      Triple ctx T call (addRef g) (Q ()) Q := fun g Q => by unfold addRef; exact Triple.modifyMod _ Q
  have haddc : ∀ (g : Name) (Q : Unit → Nat → Regs → MemoryState → Prop),
      Triple ctx T call (addClo g) (Q ()) Q := fun g Q => by unfold addClo; exact Triple.modifyMod _ Q
  refine Triple.bind (hadd f (fun _ => _)) fun _ => Triple.bind (haddc f (fun _ => _)) fun _ => ?_
  let s := mangle (nameStr f) ++ "._clo"
  -- the state after the allocation and the persistent header
  let A : String → Nat → Regs → MemoryState → Prop := fun p n regs m =>
    ∃ (P : Pointer) (m₂ : MemoryState), m₁.alloc (UInt64.ofNat (cloObjOff args.size)) none = .ok (m₂, P) ∧
      m₂.llvmStore P (.int 64 (.val (BitVec.ofNat 64 (headerWord cloTag 0)))) = .ok m ∧
      regs p = some (.addr (.val P)) ∧ OldName n p ∧ n₀ ≤ n ∧ AgreeBelow n₀ regs₀ regs ∧
      LiveHolds m P.address.toNat (cloObjOff args.size) ∧ 0 < P.address.toNat ∧
      ArgsRegs env n₀ regs₀ args qs
  refine Triple.bind (Triple.conseq (allocObj_spec hcall A) ?_ (fun _ _ _ _ h => h)) fun p => ?_
  · rintro n regs m ⟨rfl, rfl, rfl, hA⟩ m₂ P ha
    obtain ⟨hm1, hlt64, -, -, h64k⟩ := alloc_ok ha
    have hbn : (UInt64.ofNat (cloObjOff args.size)).toNat = cloObjOff args.size :=
      UInt64.toNat_ofNat_of_lt' (by unfold cloObjOff; simp only [UInt64.size]; omega)
    rw [hbn] at hlt64
    have hlive : LiveHolds m₂ P.address.toNat (cloObjOff args.size) := by
      refine ⟨⟨P.address, (UInt64.ofNat (cloObjOff args.size)).toNat, true, none⟩,
        by rw [hm1]; exact Array.mem_push_self, rfl, Nat.le_refl _, ?_, ?_⟩
      · simp only [hbn]; unfold cloObjOff at *; omega
      · simp only [hbn]; unfold cloObjOff at *; omega
    have hP : P = ptrAt P.address.toNat := by show P = ⟨UInt64.ofNat P.address.toNat⟩; simp
    obtain ⟨m₃, hm₃⟩ := llvmStore_i64_ok (hlive.sub (Nat.le_refl _) (by unfold cloObjOff; omega))
      (by omega) (BitVec.ofInt 64 (headerWord cloTag 0))
    rw [← hP] at hm₃
    simp only [cInt]
    rw [hm₃]
    have ho3 := (MemoryState.llvmStore_objects hm₃).1
    refine OkOrFail.ok ⟨P, m₂, ha, by simpa [bitVec_ofInt_natCast] using hm₃, ?_,
      oldName_new digitFree_o |>.mono (by omega), by omega, ?_, hlive.congr ho3, by omega, hA⟩
    · have hne' : nm "o" (n + 1) ≠ nm "c" (n + 2) := fun he => by
        have := fresh_ne digitFree_o digitFree_c he; omega
      rw [Regs.set_other _ _ hne', Regs.set_same]
    · exact ((AgreeBelow.set digitFree_c (Nat.le_refl _) _).trans
        (AgreeBelow.set digitFree_o (by omega) _)).trans (AgreeBelow.set digitFree_c (by omega) _)
  -- the loop invariant: the header steps done, `k` arguments stored
  let I : Nat → Nat → Regs → MemoryState → Prop := fun k n regs m =>
    ∃ X : Pointer × MemoryState, PapHeadE m₁ s ps.length args.size X.1 X.2 ∧
      CloInvE n₀ regs₀ X.2 p X.1 qs args.size k n regs m ∧ ArgsRegs env n₀ regs₀ args qs
  have key : Triple ctx T call (papHead p s ps.length args.size >>= fun _ =>
      (forIn' [:args.size] PUnit.unit (fun k h _ => do
        let a ← argAs env args[k] .obj
        storeAt a .ptr p (cloObjOff k)
        pure (ForInStep.yield PUnit.unit)) >>= fun _ => coerce p .obj .obj))
      (A p)
      (fun r n regs m => n₀ ≤ n ∧ OldName n r ∧ AgreeBelow n₀ regs₀ regs ∧
        ∃ P, regs r = some (.addr (.val P)) ∧ allocPap m₁ (sym s) ps.length qs = .ok (m, P)) := by
    refine Triple.bind (Triple.of_run (papHead_run p s ps.length args.size) (A p) (fun _ => I 0) ?_)
      fun _ => ?_
    · rintro n regs m ⟨P, m₂, ha, hh, hpP, hold, hn0, hag0, hlive, hpos, hA⟩
      have hlt64 := hlive.lt
      cases hfp : m.pointerToGlobal (sym s) with
      | none =>
        refine .inl ⟨none, ?_⟩
        simp [papHeadOps, execOps_cons, execOp, hfp]
      | some fp =>
        rw [papHead_exec hpP hold hfp]
        have h8 : P.address.toNat + 8 < 2 ^ 64 := by unfold cloObjOff at hlt64; omega
        have h16 : P.address.toNat + 16 < 2 ^ 64 := by unfold cloObjOff at hlt64; omega
        have h18 : P.address.toNat + 18 < 2 ^ 64 := by unfold cloObjOff at hlt64; omega
        rw [gepPtr_eq h8, gepPtr_eq h16, gepPtr_eq h18]
        obtain ⟨m₃, hm₃⟩ := llvmStore_ptr_ok (hlive.sub (a' := P.address.toNat + 8) (n' := 8)
          (by omega) (by unfold cloObjOff; omega)) (by omega) fp
        rw [hm₃]
        have ho3 := (MemoryState.llvmStore_objects hm₃).1
        obtain ⟨m₄, hm₄⟩ := llvmStore_i16_ok ((hlive.congr ho3).sub (a' := P.address.toNat + 16) (n' := 2)
          (by omega) (by unfold cloObjOff; omega)) (by omega) (BitVec.ofInt 16 ps.length)
        simp only [cInt, Interp.bind_ok]
        rw [hm₄]
        have ho4 := (MemoryState.llvmStore_objects hm₄).1
        obtain ⟨m₅, hm₅⟩ := llvmStore_i16_ok (((hlive.congr ho3).congr ho4).sub
          (a' := P.address.toNat + 18) (n' := 2) (by omega) (by unfold cloObjOff; omega)) (by omega)
          (BitVec.ofInt 16 args.size)
        simp only [Interp.bind_ok]
        rw [hm₅]
        have ho5 := (MemoryState.llvmStore_objects hm₅).1
        refine OkOrFail.ok ⟨(P, m₅), ⟨m₂, m, fp, m₃, m₄, ha, hh, hfp, hm₃,
          by simpa [bitVec_ofInt_natCast, cloArityOff] using hm₄,
          by simpa [bitVec_ofInt_natCast, cloNumFixedOff] using hm₅⟩,
          ⟨by omega, hold.mono (by omega), ?_, ?_, ((hlive.congr ho3).congr ho4).congr ho5, hpos, rfl⟩, hA⟩
        · simp only [papRegs]
          rw [Regs.set_other _ _ (hold.ne digitFree_a (by omega)), Regs.set_other _ _ (hold.ne digitFree_c (by omega)),
            Regs.set_other _ _ (hold.ne digitFree_a (by omega)), Regs.set_other _ _ (hold.ne digitFree_c (by omega)),
            Regs.set_other _ _ (hold.ne digitFree_a (by omega)), Regs.set_other _ _ (hold.ne digitFree_f' (by omega))]
          exact hpP
        · simp only [papRegs]
          exact (((((hag0.trans (AgreeBelow.set digitFree_f' (by omega) _)).trans
            (AgreeBelow.set digitFree_a (by omega) _)).trans (AgreeBelow.set digitFree_c (by omega) _)).trans
            (AgreeBelow.set digitFree_a (by omega) _)).trans (AgreeBelow.set digitFree_c (by omega) _)).trans
            (AgreeBelow.set digitFree_a (by omega) _)
    refine Triple.bind (Triple.forRange I args.size _ fun k hk => ?_) fun _ => ?_
    · refine Triple.conseq (Triple.exists (ι := Pointer × MemoryState)
        (P := fun X n regs m => PapHeadE m₁ s ps.length args.size X.1 X.2 ∧
          (CloInvE n₀ regs₀ X.2 p X.1 qs args.size k n regs m ∧ ArgsRegs env n₀ regs₀ args qs))
        (Q := fun X r n regs m => PapHeadE m₁ s ps.length args.size X.1 X.2 ∧
          (r = .yield PUnit.unit ∧ CloInvE n₀ regs₀ X.2 p X.1 qs args.size (k + 1) n regs m ∧
            ArgsRegs env n₀ regs₀ args qs))
        fun X => Triple.conseq (Triple.frame _ (cloBodyE_spec (ctx := ctx) (T := T) (call := call)
            (mh := X.2) (p := p) (P := X.1) k hk.upper (hO k hk.upper)))
          (fun n r m h => ⟨h.2, h.1⟩) (fun _ _ _ _ h => ⟨h.2, h.1⟩)) ?_ ?_
      · rintro n r m ⟨X, h1, h2, h3⟩
        exact ⟨X, h1, h2, h3⟩
      · rintro a n r m ⟨X, h1, rfl, h2, h3⟩
        exact ⟨rfl, X, h1, h2, h3⟩
    · simp only [coerce]
      refine Triple.conseq (Triple.pure p _) ?_ (fun _ _ _ _ h => h)
      rintro n regs m ⟨⟨P, mh⟩, ⟨m₂, m₃, fp, m₄, m₅, ha, hh, hfp, h3, h4, h5⟩,
        ⟨hn0, hp, hpP, hag0, -, -, hsw⟩, hA⟩
      refine ⟨hn0, hp, hag0, P, hpP, ?_⟩
      have htake : qs.take args.size = qs := List.take_of_length_le (Nat.le_of_eq hA.1)
      rw [htake] at hsw
      have hql : qs.length = args.size := hA.1
      simp only [allocPap, hql, ha, Interp.bind_ok, hh, hfp, h3, h4, h5, hsw]
      rfl
  exact key

end PureVeir.Proof
