module

public import PureVeir.Proof.Store
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation

/-!
# Allocation and initialisation of objects

The memory operations that the emitter generates for `let x := ctor i ys` (with fields) and for
`let x := pap f ys` (`PureVeir/Compiler/Emit.lean`, `genLet`, `allocObj`), as functions on VeIR's
`MemoryState`:

* `allocCtor m i qs`: `pg_alloc(ctorBytes size usize ssize)`, the store of the header word
  `headerWord cidx size` at offset 0, the stores of the field pointers `qs` at `ctorObjOff k`;
* `allocPap m fp arity qs`: `pg_alloc(cloObjOff |qs|)`, the header `headerWord 245 0`, the code
  pointer `fp` (the result of `llvm.mlir.addressof @f._clo`) at 8, the `i16` arity at 16, the
  `i16` number of fixed arguments at 18, the argument pointers at `cloObjOff k`.

`alloc_ctor_spec` and `alloc_pap_spec`: if the fields are related to λpure values in the memory
before the allocation, the result is related to the constructor value `ctor i vs []` (as
`evalLet` builds it) or to the partial application `pap f us`, in a memory that extends the
memory before, with the invariant kept. The scalar fields (`uset`/`sset` after the allocation)
are not covered here.

That the interpretation of the emitted operations computes these functions is not proved in this
row (see the report: the operations are those of `genLet`, one `llvm.call @pg_alloc`, one
`llvm.store` per word, one `getelementptr` per offset).
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean.Compiler.LCNF

theorem Interp.bind_eq_ok {α β : Type} {x : Interp α} {f : α → Interp β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | ok a => exact ⟨a, rfl, h⟩
  | ub _ => cases h
  | fail _ => cases h

/-- The stores of the pointers `qs` at the consecutive words from `a`. -/
def storeWords (m : MemoryState) (a : Nat) : List Pointer → Interp MemoryState
  | [] => pure m
  | q :: qs => do
    let m ← m.llvmStore (ptrAt a) (.addr (.val q))
    storeWords m (a + 8) qs

theorem ptrAt_add {a j : Nat} (ha : a < 2 ^ 64) :
    (ptrAt a).address + j.toUInt64 = UInt64.ofNat (a + j) := by
  rw [UInt64.ofNat_add_toUInt64, ptrAt, UInt64.toNat_ofNat_of_lt' ha]

theorem storeWords_spec : ∀ (qs : List Pointer) {m m' : MemoryState} {a : Nat},
    storeWords m a qs = .ok m' → a + 8 * qs.length < 2 ^ 64 →
    m'.objects = m.objects ∧ m'.globals = m.globals ∧
    (∀ b, b < 2 ^ 64 → (b < a ∨ a + 8 * qs.length ≤ b) →
      m'.byte (UInt64.ofNat b) = m.byte (UInt64.ofNat b)) ∧
    (∀ k (hk : k < qs.length) j, j < 8 →
      m'.byte (UInt64.ofNat (a + 8 * k + j)) = ⟨UInt8.ofNat (qs[k].address.toNat / 2 ^ (8 * j)), 0⟩)
  | [], m, m', a, h, _ => by
    simp only [storeWords, Interp.pure_eq, Interp.ok.injEq] at h
    subst h
    exact ⟨rfl, rfl, fun _ _ _ => rfl, fun k hk => absurd hk (by simp)⟩
  | q :: qs, m, m', a, h, hlen => by
    simp only [storeWords] at h
    obtain ⟨m1, h1, h2⟩ := Interp.bind_eq_ok h
    simp only [List.length_cons] at hlen
    obtain ⟨ho, hg, hb, hw⟩ := storeWords_spec qs h2 (by omega)
    obtain ⟨ho1, hg1, -, -⟩ := MemoryState.llvmStore_objects h1
    have ha : a < 2 ^ 64 := by omega
    have hpa : (ptrAt a).address.toNat = a := ptrAt_address ha
    refine ⟨ho.trans ho1, hg.trans hg1, fun b hb64 hbr => ?_, fun k hk j hj => ?_⟩
    · rw [hb b hb64 (by simp only [List.length_cons] at hbr; omega)]
      exact llvmStore_byte_other h1 hb64 (by rw [hpa]; simp [storeBytes]; omega)
        (by rw [hpa]; simp only [storeBytes, List.length_cons] at hbr ⊢; omega)
    · cases k with
      | zero =>
        rw [hb _ (by omega) (by omega)]
        have := llvmStore_ptr_bytes h1 hj
        rw [ptrAt_add ha] at this
        simpa using this
      | succ k =>
        have := hw k (by simpa using hk) j hj
        rw [show a + 8 * (k + 1) + j = a + 8 + 8 * k + j by omega]
        simpa using this

/-- A store of a `w`-bit number `n < 2^w` writes its `w / 8` little-endian bytes. -/
theorem llvmStore_int_bytes' {m m' : MemoryState} {a w n : Nat}
    (hw : w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64) (hn : n < 2 ^ w) (ha : a < 2 ^ 64)
    (hs : m.llvmStore (ptrAt a) (.int w (.val (BitVec.ofNat w n))) = .ok m') {j : Nat}
    (hj : j < w / 8) : m'.byte (UInt64.ofNat (a + j)) = ⟨UInt8.ofNat (n / 2 ^ (8 * j)), 0⟩ := by
  have := llvmStore_int_bytes hw hs hj
  rw [ptrAt_add ha, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at this
  exact this

/-- Extension from the bytes: the objects and symbols are unchanged and so are the bytes of the
    heap objects of `m₀`. -/
theorem Extends.of_bytes {m₀ m m' : MemoryState} (he : Extends m₀ m)
    (ho : m'.objects = m.objects) (hg : m'.globals = m.globals)
    (hb : ∀ a, HeapHolds m₀ a 1 → m'.byte (UInt64.ofNat a) = m.byte (UInt64.ofNat a)) :
    Extends m₀ m' := by
  refine ⟨fun i o hi hf => by rw [ho]; exact he.objects i o hi hf,
    fun a ha => (hb a ha).trans (he.bytes a ha), fun p s hp => ?_, hg.trans he.globals⟩
  have : m'.globalAt? p = m.globalAt? p := by unfold MemoryState.globalAt? MemoryState.pointerToGlobal; rw [ho, hg]
  rw [this]; exact he.globalAt p s hp

theorem HeapHolds.lt {m : MemoryState} {a n : Nat} (h : HeapHolds m a n) : a + n < 2 ^ 64 := by
  obtain ⟨o, -, -, -, -, h2, h3⟩ := h; omega

/-! ## Constructor objects -/

/-- `let x := ctor i ys` with fields (`genLet`, `allocObj`): allocation, header, object fields. -/
def allocCtor (m : MemoryState) (i : CtorInfo) (qs : List Pointer) :
    Interp (MemoryState × Pointer) := do
  let (m, p) ← m.alloc (UInt64.ofNat (ctorBytes i.size i.usize i.ssize)) none
  let m ← m.llvmStore p (.int 64 (.val (BitVec.ofNat 64 (headerWord i.cidx i.size))))
  let m ← storeWords m (p.address.toNat + ctorObjOff 0) qs
  return (m, p)

/-- The call `pg_alloc(n)` is the allocation of `allocCtor`/`allocPap`. -/
theorem pgAlloc_eq (m : MemoryState) (n : Nat) :
    pgAlloc #[.int 64 (.val (BitVec.ofNat 64 n))] m = (do
      let (m, p) ← m.alloc (UInt64.ofNat n) none
      return (m, #[.addr (.val p)])) := rfl

theorem headerWord_lt' {tag other : Nat} (ht : tag < 256) (ho : other < 256) :
    headerWord tag other < 2 ^ 64 := by
  unfold headerWord; omega

/-- Constructors, for a new object placed as `AllocAt` states:
    the header store and the field stores establish `HeaderAt`, `PtrAt` of the fields, and `Rv` of
    the constructor value `ctor i vs []`. -/
theorem alloc_ctor_specAt {R : RtCtx} {m m1 m2 m3 : MemoryState} {i : CtorInfo} {vs : List IVal}
    {qs : List Pointer} {p1 : Pointer} (hinv : HeapInv m) (htag : i.cidx < 256)
    (hsz : i.size < 256) (hb : ctorBytes i.size i.usize i.ssize < 2 ^ 64)
    (hlen : vs.length = i.size) (hqs : qs.length = i.size)
    (hrel : ∀ k (h1 : k < vs.length) (h2 : k < qs.length), RObj R m vs[k] qs[k].address.toNat)
    (ha : AllocAt m (UInt64.ofNat (ctorBytes i.size i.usize i.ssize)).toNat m1 p1)
    (hs : m1.llvmStore p1 (.int 64 (.val (BitVec.ofNat 64 (headerWord i.cidx i.size)))) = .ok m2)
    (hw : storeWords m2 (p1.address.toNat + ctorObjOff 0) qs = .ok m3)
    (hfd : ctorHasFields i = true) (hp : CtorPlain R i := by exact NoKinds.plain _) :
    Extends m m3 ∧ HeapInv m3 ∧ Rv R m3 .obj (.ctor i vs []) (.addr (.val p1)) := by
  have hn : (UInt64.ofNat (ctorBytes i.size i.usize i.ssize)).toNat =
      ctorBytes i.size i.usize i.ssize := UInt64.toNat_ofNat_of_lt' hb
  obtain ⟨he1, hinv1⟩ := extends_allocAt hinv ha
  have hhold : HeapHolds m1 p1.address.toNat (ctorBytes i.size i.usize i.ssize) := by
    have := allocAt_heapHolds ha; rwa [hn] at this
  obtain ⟨-, hlt, hpast, h16, -⟩ := ha
  rw [hn] at hlt hpast
  generalize hadef : p1.address.toNat = a at hhold hlt hpast hw h16
  have hpa : p1 = ptrAt a := by
    rw [← hadef]; show p1 = ⟨UInt64.ofNat p1.address.toNat⟩; simp
  have hcb : ctorBytes i.size i.usize i.ssize = 8 + 8 * i.size + 8 * i.usize + i.ssize := rfl
  -- the header store
  have he2 : Extends m m2 := extends_llvmStoreD he1 hs (by simp [storeBytes]; omega)
    (fun b hb' => by
      obtain ⟨o, ho, hl, -, h1, h2, -⟩ := hb'
      have := hpast o ho hl; simp only [storeBytes]; omega)
  have hhold2 : HeapHolds m2 a (ctorBytes i.size i.usize i.ssize) := hhold.of_llvmStore hs
  obtain ⟨ho3, hg3, hb3, hw3⟩ := storeWords_spec qs hw (by rw [hqs]; simp [ctorObjOff]; omega)
  have he3 : Extends m m3 := he2.of_bytes ho3 hg3 fun b hb' => hb3 b (by
      obtain ⟨o, -, -, -, -, h2, h3⟩ := hb'; omega) (by
      obtain ⟨o, ho, hl, -, h1, h2, -⟩ := hb'
      have := hpast o ho hl; simp [ctorObjOff]; omega)
  have hhold3 : HeapHolds m3 a (ctorBytes i.size i.usize i.ssize) := by
    unfold HeapHolds; rw [ho3]; exact hhold2
  have hinv3 : HeapInv m3 := by
    have := hinv1.of_llvmStore hs
    unfold HeapInv GlobalsInRange at this ⊢; rw [ho3, hg3]; exact this
  refine ⟨he3, hinv3, ?_⟩
  show RObj R m3 (.ctor i vs []) p1.address.toNat
  rw [hadef]
  rw [RObj_ctor (hp _ _)]
  refine .inr ⟨⟨htag, hsz, ⟨headerWord_lt' htag hsz, hhold3.sub (by omega) (by simp; omega),
    fun j hj => ?_⟩, by omega⟩, hhold3, hlen, ?_, fun key v hk => by simp at hk, hfd⟩
  · -- header bytes: written by the header store, left by the field stores
    simp only [leBytes_length] at hj
    rw [hb3 _ (by omega) (.inl (by simp [ctorObjOff]; omega)), leBytes_getElem]
    rw [hpa] at hs
    exact llvmStore_int_bytes' (by simp) (headerWord_lt' htag hsz) (by omega) hs (by omega)
  · rw [RFields_iff]
    intro k hk
    have hkq : k < qs.length := by omega
    refine ⟨qs[k].address.toNat, ⟨UInt64.toNat_lt _, ?_, fun j hj => ?_⟩,
      RObj_mono_ext he3 _ _ (hrel k hk hkq)⟩
    · simp only [leBytes_length]
      exact hhold3.sub (by simp [ctorObjOff]; omega) (by simp [ctorObjOff]; omega)
    · simp only [leBytes_length] at hj
      rw [leBytes_getElem, ← hw3 k hkq j hj]

/-- Constructors: allocation and initialisation establish `HeaderAt`, `PtrAt` of the
    fields, and `Rv` of the constructor value `ctor i vs []` (`alloc_ctor_specAt` at VeIR's
    allocation). -/
theorem alloc_ctor_spec {R : RtCtx} {m m' : MemoryState} {i : CtorInfo} {vs : List IVal}
    {qs : List Pointer} {p : Pointer} (hinv : HeapInv m) (htag : i.cidx < 256)
    (hsz : i.size < 256) (hb : ctorBytes i.size i.usize i.ssize < 2 ^ 64)
    (hlen : vs.length = i.size) (hqs : qs.length = i.size)
    (hrel : ∀ k (h1 : k < vs.length) (h2 : k < qs.length), RObj R m vs[k] qs[k].address.toNat)
    (h : allocCtor m i qs = .ok (m', p)) (hfd : ctorHasFields i = true)
    (hp : CtorPlain R i := by exact NoKinds.plain _) :
    Extends m m' ∧ HeapInv m' ∧ Rv R m' .obj (.ctor i vs []) (.addr (.val p)) := by
  simp only [allocCtor] at h
  obtain ⟨⟨m1, p1⟩, ha, h⟩ := Interp.bind_eq_ok h
  obtain ⟨m2, hs, h⟩ := Interp.bind_eq_ok h
  obtain ⟨m3, hw, h⟩ := Interp.bind_eq_ok h
  simp only [Interp.pure_eq, Interp.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  simp only at hs hw
  exact alloc_ctor_specAt hinv htag hsz hb hlen hqs hrel (allocAt_of_alloc ha) hs hw hfd hp

/-! ## Closures -/

/-- `let x := pap f ys` (`genLet`): allocation of `cloObjOff |ys|` bytes, the header
    `headerWord 245 0`, `m_fun` (the pointer that `llvm.mlir.addressof @f._clo` yields), the `i16`
    arity and number of fixed arguments, the argument pointers. -/
def allocPap (m : MemoryState) (sym : ByteArray) (arity : Nat) (qs : List Pointer) :
    Interp (MemoryState × Pointer) := do
  let (m, p) ← m.alloc (UInt64.ofNat (cloObjOff qs.length)) none
  let m ← m.llvmStore p (.int 64 (.val (BitVec.ofNat 64 (headerWord cloTag 0))))
  let some fp := m.pointerToGlobal sym | .fail none
  let m ← m.llvmStore (ptrAt (p.address.toNat + cloFunOff)) (.addr (.val fp))
  let m ← m.llvmStore (ptrAt (p.address.toNat + cloArityOff))
    (.int 16 (.val (BitVec.ofNat 16 arity)))
  let m ← m.llvmStore (ptrAt (p.address.toNat + cloNumFixedOff))
    (.int 16 (.val (BitVec.ofNat 16 qs.length)))
  let m ← storeWords m (p.address.toNat + cloObjOff 0) qs
  return (m, p)

/-- `store_fresh` for a store whose bytes are disjoint from the live heap objects of `m₀` (row
    the allocator-split development). -/
theorem store_freshD {m₀ m m' : MemoryState} (he : Extends m₀ m) {b : Nat} {v : RuntimeValue}
    (hs : m.llvmStore (ptrAt b) v = .ok m') (hb : b + storeBytes v ≤ 2 ^ 64) (hb' : b < 2 ^ 64)
    (hfresh : ∀ c, HeapHolds m₀ c 1 → c < b ∨ b + storeBytes v ≤ c) :
    Extends m₀ m' ∧ m'.objects = m.objects ∧ m'.globals = m.globals ∧
      (∀ c, c < 2 ^ 64 → (c < b ∨ b + storeBytes v ≤ c) →
        m'.byte (UInt64.ofNat c) = m.byte (UInt64.ofNat c)) := by
  have hpa : (ptrAt b).address.toNat = b := ptrAt_address hb'
  obtain ⟨ho, hg, -, -⟩ := MemoryState.llvmStore_objects hs
  refine ⟨extends_llvmStoreD he hs (by rw [hpa]; exact hb) (fun c hc => by rw [hpa]; exact hfresh c hc),
    ho, hg, fun c hc hd => llvmStore_byte_other hs hc (by rw [hpa]; exact hb) (by rw [hpa]; exact hd)⟩

/-- A store at `ptrAt b` into bytes past the heap objects of `m₀`, inside the object `[a, a + n)`
    held in `m`: the extension of `m₀`, the objects and the bytes outside `[b, b + len)` are kept. -/
theorem store_fresh {m₀ m m' : MemoryState} (he : Extends m₀ m) {b : Nat} {v : RuntimeValue}
    (hs : m.llvmStore (ptrAt b) v = .ok m') (hb : b + storeBytes v ≤ 2 ^ 64) (hb' : b < 2 ^ 64)
    (hfresh : ∀ c, HeapHolds m₀ c 1 → c < b) :
    Extends m₀ m' ∧ m'.objects = m.objects ∧ m'.globals = m.globals ∧
      (∀ c, c < 2 ^ 64 → (c < b ∨ b + storeBytes v ≤ c) →
        m'.byte (UInt64.ofNat c) = m.byte (UInt64.ofNat c)) := by
  have hpa : (ptrAt b).address.toNat = b := ptrAt_address hb'
  obtain ⟨ho, hg, -, -⟩ := MemoryState.llvmStore_objects hs
  refine ⟨extends_llvmStore he hs (by rw [hpa]; exact hb) (fun c hc => by rw [hpa]; exact hfresh c hc),
    ho, hg, fun c hc hd => llvmStore_byte_other hs hc (by rw [hpa]; exact hb) (by rw [hpa]; exact hd)⟩

/-- Closures, for a new object placed as `AllocAt` states: the
    header and field stores establish `ClosureAt` and `Rv` of the partial application `pap f us`. -/
theorem alloc_pap_specAt {R : RtCtx} {m m1 m2 m3 m4 m5 m6 : MemoryState} {f : Lean.Name}
    {us : List IVal} {qs : List Pointer} {p1 fp : Pointer} (hinv : HeapInv m)
    (hres : ∀ fp, m.pointerToGlobal (R.cloSym f) = some fp →
      m.globalAt? fp = some (R.cloSym f))
    (har : R.arity f < 2 ^ 16) (hlen : us.length = qs.length) (hnf : qs.length < 2 ^ 16)
    (hrel : ∀ k (h1 : k < us.length) (h2 : k < qs.length), RObj R m us[k] qs[k].address.toNat)
    (hltA : us.length < R.arity f)
    (ha : AllocAt m (UInt64.ofNat (cloObjOff qs.length)).toNat m1 p1)
    (hs2 : m1.llvmStore p1 (.int 64 (.val (BitVec.ofNat 64 (headerWord cloTag 0)))) = .ok m2)
    (hfp : m2.pointerToGlobal (R.cloSym f) = some fp)
    (hs3 : m2.llvmStore (ptrAt (p1.address.toNat + cloFunOff)) (.addr (.val fp)) = .ok m3)
    (hs4 : m3.llvmStore (ptrAt (p1.address.toNat + cloArityOff))
      (.int 16 (.val (BitVec.ofNat 16 (R.arity f)))) = .ok m4)
    (hs5 : m4.llvmStore (ptrAt (p1.address.toNat + cloNumFixedOff))
      (.int 16 (.val (BitVec.ofNat 16 qs.length))) = .ok m5)
    (hs6 : storeWords m5 (p1.address.toNat + cloObjOff 0) qs = .ok m6) :
    Extends m m6 ∧ HeapInv m6 ∧ Rv R m6 .obj (.pap f us) (.addr (.val p1)) := by
  have hb : cloObjOff qs.length < 2 ^ 64 := by simp [cloObjOff]; omega
  have hn : (UInt64.ofNat (cloObjOff qs.length)).toNat = cloObjOff qs.length :=
    UInt64.toNat_ofNat_of_lt' hb
  obtain ⟨he1, hinv1⟩ := extends_allocAt hinv ha
  have hhold : HeapHolds m1 p1.address.toNat (cloObjOff qs.length) := by
    have := allocAt_heapHolds ha; rwa [hn] at this
  obtain ⟨hm1, hlt, hpast, h16, -⟩ := id ha
  rw [hn] at hlt hpast
  generalize hadef : p1.address.toNat = a at hhold hlt hpast hs3 hs4 hs5 hs6 h16
  have hpa : p1 = ptrAt a := by
    rw [← hadef]; show p1 = ⟨UInt64.ofNat p1.address.toNat⟩; simp
  rw [hpa] at hs2
  have hco : cloObjOff qs.length = 24 + 8 * qs.length := rfl
  have hfresh : ∀ c, HeapHolds m c 1 → c < a ∨ a + cloObjOff qs.length ≤ c := fun c hc => by
    obtain ⟨o, ho, hl, -, h1, h2, -⟩ := hc; have := hpast o ho hl; omega
  -- the five stores
  obtain ⟨he2, ho2, hg2, hb2⟩ := store_freshD he1 hs2 (by simp [storeBytes]; omega) (by omega)
    fun c hc => by have := hfresh c hc; simp [storeBytes]; omega
  obtain ⟨he3, ho3, hg3, hb3⟩ := store_freshD he2 hs3 (by simp [storeBytes, cloFunOff]; omega) (by simp [cloFunOff]; omega)
    fun c hc => by have := hfresh c hc; simp [storeBytes, cloFunOff]; omega
  obtain ⟨he4, ho4, hg4, hb4⟩ := store_freshD he3 hs4 (by simp [storeBytes, cloArityOff]; omega) (by simp [cloArityOff]; omega)
    fun c hc => by have := hfresh c hc; simp [storeBytes, cloArityOff]; omega
  obtain ⟨he5, ho5, hg5, hb5⟩ := store_freshD he4 hs5
    (by simp [storeBytes, cloNumFixedOff]; omega) (by simp [cloNumFixedOff]; omega)
    fun c hc => by have := hfresh c hc; simp [storeBytes, cloNumFixedOff]; omega
  obtain ⟨ho6, hg6, hb6, hw6⟩ := storeWords_spec qs hs6 (by simp [cloObjOff]; omega)
  have he6 : Extends m m6 := he5.of_bytes ho6 hg6 fun c hc => hb6 c (by
      obtain ⟨o, -, -, -, -, h2, h3⟩ := hc; omega) (by
      have := hfresh c hc; simp [cloObjOff]; omega)
  have hobj : m6.objects = m.objects.push { base := p1.address, size := cloObjOff qs.length, frame := none } := by
    rw [ho6, ho5, ho4, ho3, ho2, hm1, hn]
  have hglob : m6.globals = m.globals := by rw [hg6, hg5, hg4, hg3, hg2, hm1]
  have hhold6 : HeapHolds m6 a (cloObjOff qs.length) := by
    unfold HeapHolds; rw [ho6, ho5, ho4, ho3, ho2]; exact hhold
  have hinv6 : HeapInv m6 := by
    unfold HeapInv GlobalsInRange; rw [hobj, hglob]
    refine ⟨fun s i hs => ?_, fun o ho => ?_⟩
    · have := hinv.1 s i hs; simp; omega
    · simp only [Array.mem_push] at ho
      rcases ho with ho | rfl
      · exact hinv.2 o ho
      · have := ha.2.2.2.2
        simp; omega
  -- `fp` resolves to the companion symbol, before and after
  have hfp' : m.pointerToGlobal (R.cloSym f) = some fp := by
    have : m2.pointerToGlobal (R.cloSym f) = m.pointerToGlobal (R.cloSym f) := by
      unfold MemoryState.pointerToGlobal
      rw [hg2, ho2, hm1]
      cases hgl : m.globals[R.cloSym f]? with
      | none => simp
      | some i =>
        have hi := hinv.1 _ i hgl
        simp [Array.getElem?_push_lt hi, Array.getElem?_eq_getElem hi]
    rw [← this]; exact hfp
  have hga : m6.globalAt? fp = some (R.cloSym f) := he6.globalAt _ _ (hres fp hfp')
  have hlt64 : a + 24 + 8 * qs.length < 2 ^ 64 := by omega
  refine ⟨he6, hinv6, ?_⟩
  show RObj R m6 (.pap f us) p1.address.toNat
  rw [hadef, RObj]
  refine ⟨⟨⟨by decide, by decide, ⟨headerWord_lt' (by decide) (by decide),
      hhold6.sub (by omega) (by simp [cloObjOff]; omega), fun j hj => ?_⟩, by omega⟩,
    ⟨fp.address.toNat, ⟨UInt64.toNat_lt _, hhold6.sub (by simp [cloFunOff]) (by simp [cloObjOff, cloFunOff]; omega),
      fun j hj => ?_⟩, by simpa using hga⟩,
    ⟨by omega, hhold6.sub (by simp [cloArityOff]) (by simp [cloObjOff, cloArityOff]; omega), fun j hj => ?_⟩,
    ⟨by rw [hlen]; omega, hhold6.sub (by simp [cloNumFixedOff]) (by simp [cloObjOff, cloNumFixedOff]; omega), fun j hj => ?_⟩,
    hhold6.sub (Nat.le_refl _) (by rw [hlen]; omega)⟩, ?_, hltA⟩
  · simp only [leBytes_length] at hj
    rw [leBytes_getElem, hb6 _ (by simp only [cloFunOff, cloArityOff, cloNumFixedOff] at *; omega) (.inl (by simp [cloObjOff]; omega)),
      hb5 _ (by simp only [cloFunOff, cloArityOff, cloNumFixedOff] at *; omega) (.inl (by simp [cloNumFixedOff]; omega)),
      hb4 _ (by simp only [cloFunOff, cloArityOff, cloNumFixedOff] at *; omega) (.inl (by simp [cloArityOff]; omega)),
      hb3 _ (by simp only [cloFunOff, cloArityOff, cloNumFixedOff] at *; omega) (.inl (by simp [cloFunOff]; omega))]
    exact llvmStore_int_bytes' (by simp) (headerWord_lt' (by decide) (by decide)) (by omega) hs2
      (by omega)
  · simp only [leBytes_length] at hj
    rw [leBytes_getElem, hb6 _ (by simp only [cloFunOff, cloArityOff, cloNumFixedOff] at *; omega) (.inl (by simp [cloObjOff, cloFunOff]; omega)),
      hb5 _ (by simp only [cloFunOff, cloArityOff, cloNumFixedOff] at *; omega) (.inl (by simp [cloNumFixedOff, cloFunOff]; omega)),
      hb4 _ (by simp only [cloFunOff, cloArityOff, cloNumFixedOff] at *; omega) (.inl (by simp [cloArityOff, cloFunOff]; omega))]
    have := llvmStore_ptr_bytes hs3 hj
    rwa [ptrAt_add (by simp [cloFunOff]; omega)] at this
  · simp only [leBytes_length] at hj
    rw [leBytes_getElem, hb6 _ (by simp only [cloFunOff, cloArityOff, cloNumFixedOff] at *; omega) (.inl (by simp [cloObjOff, cloArityOff]; omega)),
      hb5 _ (by simp only [cloFunOff, cloArityOff, cloNumFixedOff] at *; omega) (.inl (by simp [cloNumFixedOff, cloArityOff]; omega))]
    exact llvmStore_int_bytes' (by simp) (by omega) (by simp [cloArityOff]; omega) hs4 (by omega)
  · simp only [leBytes_length] at hj
    rw [leBytes_getElem, hb6 _ (by simp only [cloFunOff, cloArityOff, cloNumFixedOff] at *; omega) (.inl (by simp [cloObjOff, cloNumFixedOff]; omega)), hlen]
    exact llvmStore_int_bytes' (by simp) (by omega) (by simp [cloNumFixedOff]; omega) hs5 (by omega)
  · rw [RFields_iff]
    intro k hk
    have hkq : k < qs.length := by omega
    refine ⟨qs[k].address.toNat, ⟨UInt64.toNat_lt _, ?_, fun j hj => ?_⟩,
      RObj_mono_ext he6 _ _ (hrel k hk hkq)⟩
    · simp only [leBytes_length]
      exact hhold6.sub (by simp [cloObjOff]; omega) (by simp [cloObjOff]; omega)
    · simp only [leBytes_length] at hj
      rw [leBytes_getElem, ← hw6 k hkq j hj]

/-- Closures: allocation and initialisation establish `ClosureAt` and `Rv` of the
    partial application `pap f us`, given that `llvm.mlir.addressof` of the companion symbol
    yields a pointer at which `globalAt?` finds that symbol. -/
theorem alloc_pap_spec {R : RtCtx} {m m' : MemoryState} {f : Lean.Name} {us : List IVal}
    {qs : List Pointer} {p : Pointer} (hinv : HeapInv m)
    (hres : ∀ fp, m.pointerToGlobal (R.cloSym f) = some fp →
      m.globalAt? fp = some (R.cloSym f))
    (har : R.arity f < 2 ^ 16) (hlen : us.length = qs.length) (hnf : qs.length < 2 ^ 16)
    (hrel : ∀ k (h1 : k < us.length) (h2 : k < qs.length), RObj R m us[k] qs[k].address.toNat)
    (hltA : us.length < R.arity f)
    (h : allocPap m (R.cloSym f) (R.arity f) qs = .ok (m', p)) :
    Extends m m' ∧ HeapInv m' ∧ Rv R m' .obj (.pap f us) (.addr (.val p)) := by
  simp only [allocPap] at h
  obtain ⟨⟨m1, p1⟩, ha, h⟩ := Interp.bind_eq_ok h
  obtain ⟨m2, hs2, h⟩ := Interp.bind_eq_ok h
  simp only at hs2 h
  obtain ⟨fp, hfp⟩ : ∃ fp, m2.pointerToGlobal (R.cloSym f) = some fp := by
    cases hq : m2.pointerToGlobal (R.cloSym f) with
    | none => rw [hq] at h; cases h
    | some fp => exact ⟨fp, rfl⟩
  rw [hfp] at h
  simp only at h
  obtain ⟨m3, hs3, h⟩ := Interp.bind_eq_ok h
  obtain ⟨m4, hs4, h⟩ := Interp.bind_eq_ok h
  obtain ⟨m5, hs5, h⟩ := Interp.bind_eq_ok h
  obtain ⟨m6, hs6, h⟩ := Interp.bind_eq_ok h
  simp only [Interp.pure_eq, Interp.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact alloc_pap_specAt hinv hres har hlen hnf hrel hltA (allocAt_of_alloc ha) hs2 hfp hs3 hs4 hs5
    hs6

end PureVeir.Proof
