module

public import PureVeir.Proof.Apply
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation
import all Veir.IR.Attribute
import all Veir.Data.Pointer.Basic

/-!
# `pg_apply_1` has no undefined behaviour

The form of the theorem that the back-end theorem needs (design §2.6, §3.5 (i)): under the hypotheses
of `pg_apply_1_spec`, and if the companion of `f` has no UB on a related argument array
(`CloSpecT`), the run of `pg_apply_1` is a failure (out of memory, or a failure of the callee)
or returns one pointer realising the result of `applyVal` (`pg_apply_1_total`). The progress
lemmas: stores into live objects, `b8` loads, `copyLoop` over live bytes.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean.Compiler.LCNF

/-- No UB. -/
def NoUB {α : Type} (x : Interp α) : Prop := ∀ op, x ≠ .ub op

/-- A failure, or a result with the property `Q`. -/
def OkOrFail {α : Type} (x : Interp α) (Q : α → Prop) : Prop :=
  (∃ op, x = .fail op) ∨ ∃ a, x = .ok a ∧ Q a

theorem NoUB.bind {α β : Type} {x : Interp α} {f : α → Interp β} (hx : NoUB x)
    (hf : ∀ a, x = .ok a → NoUB (f a)) : NoUB (x >>= f) := by
  intro op h
  cases hxe : x with
  | ok a => rw [hxe] at h; exact hf a hxe op h
  | ub op' => exact hx op' hxe
  | fail op' => rw [hxe] at h; cases h

theorem NoUB.ok {α : Type} (a : α) : NoUB (Interp.ok a) := fun _ h => by cases h

theorem NoUB.fail {α : Type} (op : Option OperationPtr) : NoUB (Interp.fail op : Interp α) :=
  fun _ h => by cases h

theorem okOrFail_of_noUB {α : Type} {x : Interp α} {Q : α → Prop} (h : NoUB x)
    (hq : ∀ a, x = .ok a → Q a) : OkOrFail x Q := by
  cases hx : x with
  | ok a => exact .inr ⟨a, rfl, hq a hx⟩
  | ub op => exact absurd hx (h op)
  | fail op => exact .inl ⟨op, rfl⟩

/-! ## Progress of the memory operations -/

theorem LiveHolds.checkAccess {m : MemoryState} {a n : Nat} (h : LiveHolds m a n)
    (hn : n < 2 ^ 64) : m.checkAccess (ptrAt a) (UInt64.ofNat n) = .ok () := by
  obtain ⟨o, ho, hl, h1, h2, h3⟩ := h
  apply MemoryState.checkAccess_ok_of_holds ho hl
  simp only [MemoryObject.holds, decide_eq_true_eq]
  rw [ptrAt_address (by omega), UInt64.toNat_ofNat_of_lt' hn]; omega

theorem LiveHolds.of_heapHolds {m : MemoryState} {a n : Nat} (h : HeapHolds m a n) :
    LiveHolds m a n := by
  obtain ⟨o, ho, hl, -, h1, h2, h3⟩ := h; exact ⟨o, ho, hl, h1, h2, h3⟩

theorem LiveHolds.sub {m : MemoryState} {a n a' n' : Nat} (h : LiveHolds m a n)
    (h1 : a ≤ a') (h2 : a' + n' ≤ a + n) : LiveHolds m a' n' := by
  obtain ⟨o, ho, hl, h3, h4, h5⟩ := h
  exact ⟨o, ho, hl, by omega, by omega, h5⟩

theorem LiveHolds.congr {m m' : MemoryState} (ho : m'.objects = m.objects) {a n : Nat}
    (h : LiveHolds m a n) : LiveHolds m' a n := by
  unfold LiveHolds; rw [ho]; exact h

theorem LiveHolds.lt {m : MemoryState} {a n : Nat} (h : LiveHolds m a n) : a + n < 2 ^ 64 := by
  obtain ⟨o, -, -, -, h2, h3⟩ := h; omega

theorem ptrAt_ne_null {a : Nat} (ha : a < 2 ^ 64) (h0 : a ≠ 0) : ptrAt a ≠ .null := by
  intro h
  have := congrArg (fun p : Pointer => p.address.toNat) h
  simp only [Pointer.null] at this
  rw [ptrAt_address ha] at this
  exact h0 (by simpa using this)

theorem store_ok_of_check {m : MemoryState} {p : Pointer} {val poison : ByteArray}
    {h : poison.size = val.size} (hc : m.checkAccess p val.size.toUInt64 = .ok ()) :
    ∃ m', m.store p val poison h = .ok m' := by
  rw [MemoryState.store_eq, hc]; exact ⟨_, rfl⟩

/-- A store of an `i16` into a live object. -/
theorem llvmStore_i16_ok {m : MemoryState} {a : Nat} (h : LiveHolds m a 2) (h0 : a ≠ 0)
    (v : BitVec 16) : ∃ m', m.llvmStore (ptrAt a) (.int 16 (.val v)) = .ok m' := by
  rw [MemoryState.llvmStore_int_val (ptrAt_ne_null (by have := h.lt; omega) h0) (by simp)]
  apply store_ok_of_check
  rw [bitsBytes_size]
  exact h.checkAccess (by decide)

/-- A store of a pointer into a live object. -/
theorem llvmStore_ptr_ok {m : MemoryState} {a : Nat} (h : LiveHolds m a 8) (h0 : a ≠ 0)
    (q : Pointer) : ∃ m', m.llvmStore (ptrAt a) (.addr (.val q)) = .ok m' := by
  unfold MemoryState.llvmStore
  simp only [ptrAt_ne_null (by have := h.lt; omega) h0, ite_false, MemoryState.storeByte64]
  apply store_ok_of_check
  rw [uint64_toByteArrayLE_size]
  exact h.checkAccess (by decide)

theorem addBytes_eq_ptrAt (p : Pointer) (i : Nat) :
    p.addBytes i = ptrAt (p.address.toNat + i) := by
  show (⟨p.address + i.toUInt64⟩ : Pointer) = ⟨UInt64.ofNat (p.address.toNat + i)⟩
  rw [UInt64.ofNat_add_toUInt64]

/-- A `b8` load from a live object. -/
theorem llvmLoad_b8_ok {m : MemoryState} {a : Nat} (h : LiveHolds m a 1) (h0 : a ≠ 0) :
    ∃ b, m.llvmLoad (ptrAt a) byte8Type = .ok (.byte 8 b) := by
  have hc := h.checkAccess (by decide)
  unfold MemoryState.llvmLoad
  simp only [ptrAt_ne_null (by have := h.lt; omega) h0, ite_false]
  have hty : byte8Type.val = .byteType ⟨8⟩ := rfl
  rw [hty]
  simp only [MemoryState.loadByte, Nat.reduceMod, ne_eq, not_true_eq_false, ite_false]
  unfold MemoryState.loadPoison MemoryState.load
  rw [show ((8 / 8 : Nat).toUInt64) = UInt64.ofNat 1 from rfl, hc]
  exact ⟨_, rfl⟩

/-- A `b8` store into a live object. -/
theorem llvmStore_b8_ok {m : MemoryState} {a : Nat} (h : LiveHolds m a 1) (h0 : a ≠ 0)
    (b : Data.LLVM.Byte 8) : ∃ m', m.llvmStore (ptrAt a) (.byte 8 b) = .ok m' := by
  unfold MemoryState.llvmStore
  simp only [ptrAt_ne_null (by have := h.lt; omega) h0, ite_false]
  apply store_ok_of_check
  simpa using h.checkAccess (by decide)

/-- `copyLoop` over bytes of live objects at nonzero addresses returns. -/
theorem copyLoop_ok (dst src : Pointer) : ∀ (l : List Nat) (m : MemoryState),
    (∀ i ∈ l, LiveHolds m (dst.address.toNat + i) 1 ∧ LiveHolds m (src.address.toNat + i) 1 ∧
      dst.address.toNat + i ≠ 0 ∧ src.address.toNat + i ≠ 0) →
    ∃ m', copyLoop dst src l m = .ok m'
  | [], m, _ => ⟨m, rfl⟩
  | i :: is, m, h => by
    obtain ⟨hd, hs, hd0, hs0⟩ := h i (by simp)
    obtain ⟨b, hb⟩ := llvmLoad_b8_ok hs hs0
    obtain ⟨m1, hm1⟩ := llvmStore_b8_ok hd hd0 b
    have ho := (MemoryState.llvmStore_objects hm1).1
    obtain ⟨m', hm'⟩ := copyLoop_ok dst src is m1 fun j hj => by
      obtain ⟨a1, a2, a3, a4⟩ := h j (by simp [hj])
      exact ⟨a1.congr ho, a2.congr ho, a3, a4⟩
    refine ⟨m', ?_⟩
    simp only [copyLoop, addBytes_eq_ptrAt, hb, Interp.bind_ok, hm1]
    exact hm'

theorem HeapInv.base_pos {m : MemoryState} (hinv : HeapInv m) {a n : Nat}
    (h : HeapHolds m a n) (hn : 0 < n) : a ≠ 0 := by
  obtain ⟨o, ho, -, -, h1, h2, -⟩ := h
  have := (hinv.2 o ho).2 (by omega)
  omega

/-! ## The total form -/

/-- The specification of the companion `f._clo` without UB: on a related argument array, and
    when `callDecl` returns `w`, the call has no UB, and a call that returns returns a pointer
    realising `w`. -/
def CloSpecT (R : RtCtx) (P : IProg) (call : CallOracle) (f : Lean.Name) (n : Nat) : Prop :=
  ∀ (m₀ : MemoryState) (arr : Pointer) (vs : List IVal) (w : IVal),
    HeapInv m₀ → vs.length = R.arity f → ArgsAt R m₀ arr.address.toNat vs →
    callDecl P n f vs = .ok w →
    NoUB (call (R.cloSym f) #[.addr (.val arr)] m₀) ∧
    ∀ m₁ rs, call (R.cloSym f) #[.addr (.val arr)] m₀ = .ok (m₁, rs) →
      Extends m₀ m₁ ∧ HeapInv m₁ ∧ ∃ r, rs = #[.addr (.val r)] ∧ RObj R m₁ w r.address.toNat

theorem CloSpecT.cloSpec {R : RtCtx} {P : IProg} {call : CallOracle} {f : Lean.Name} {n : Nat}
    (h : CloSpecT R P call f n) : CloSpec R P call f n :=
  fun m₀ m₁ arr vs rs w hinv hl ha hc hs => (h m₀ arr vs w hinv hl ha hs).2 m₁ rs hc

/-- Total form: under the hypotheses of `pg_apply_1_spec`, with the companion of `f`
    without UB (`CloSpecT`), `pg_apply_1` fails or returns one pointer realising the result of
    `applyVal`. -/
theorem pg_apply_1_total {R : RtCtx} {P : IProg} {call : CallOracle} {n : Nat}
    {ty16 tyPtr : TypeAttr} {sg : IntegerType.Signedness} {pa : LLVM.PointerType}
    (h16 : ty16.val = .integerType ⟨16, sg⟩) (hptr : tyPtr.val = .llvmPointerType pa)
    {m : MemoryState} {f : Lean.Name} {us : List IVal} {v w : IVal} {c x : Pointer}
    (hinv : HeapInv m) (hc : RObj R m (.pap f us) c.address.toNat)
    (hx : RObj R m v x.address.toNat)
    (hlt : us.length < R.arity f) (har : R.arity f < 2 ^ 16)
    (hP : P.arity? f = some (R.arity f)) (hspec : CloSpecT R P call f n)
    (hsrc : applyVal P (n + 1) (.pap f us) [v] = .ok w) :
    OkOrFail (applyOneFn call ty16 tyPtr #[.addr (.val c), .addr (.val x)] m)
      fun (m', rs) => Extends m m' ∧ HeapInv m' ∧
        ∃ r, rs = #[.addr (.val r)] ∧ RObj R m' w r.address.toNat := by
  refine okOrFail_of_noUB ?_ fun ⟨m', rs⟩ hrun =>
    pg_apply_1_spec h16 hptr hinv hc hx hlt har hP hspec.cloSpec hrun hsrc
  -- no UB
  simp only [applyOneFn]
  refine NoUB.bind ?_ fun _ _ => NoUB.ok _
  have hed := extends_depth m (m.depth + 1)
  have hinvd := heapInv_depth hinv (m.depth + 1)
  generalize ({ m with depth := m.depth + 1 } : MemoryState) = md at hed hinvd
  have hcd := RObj_mono_ext hed _ _ hc
  have hxd := RObj_mono_ext hed _ _ hx
  rw [RObj] at hcd
  obtain ⟨hclo, hfs, -⟩ := hcd
  have hclo' := hclo
  obtain ⟨-, -, hari, hnfi, hcH⟩ := hclo
  have hco : ∀ k, cloObjOff k = 24 + 8 * k := fun _ => rfl
  have hc1 := hco us.length
  have hC0 : c.address.toNat ≠ 0 := hinvd.base_pos hcH (by rw [hco]; omega)
  have hClt := hcH.lt
  simp only [applyOneBody]
  rw [llvmLoad_i16_of_halfAt hari (by simp [cloArityOff]) h16,
    llvmLoad_i16_of_halfAt hnfi (by simp [cloNumFixedOff]) h16]
  simp only [Interp.bind_ok]
  have hart : (BitVec.ofNat 16 (R.arity f)).toNat = R.arity f := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt har
  have hnft : (BitVec.ofNat 16 us.length).toNat = us.length := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  simp only [hart, hnft]
  split
  · -- partial application
    rename_i hcase
    refine NoUB.bind (fun op h => MemoryState.alloc_ne_ub _ _ _ op h) fun ⟨m1, d⟩ ha => ?_
    have hsz : cloObjOff us.length + 8 < 2 ^ 64 := by rw [hco]; omega
    have hn : (UInt64.ofNat (cloObjOff us.length + 8)).toNat = cloObjOff us.length + 8 :=
      UInt64.toNat_ofNat_of_lt' hsz
    have hhold1 := alloc_heapHolds ha
    rw [hn] at hhold1
    obtain ⟨hm1, hlt1, hpast, -, harena⟩ := alloc_ok ha
    rw [hn] at hlt1
    have hCD : c.address.toNat + cloObjOff us.length < d.address.toNat := by
      obtain ⟨o, ho, -, -, h1, h2, -⟩ := hcH
      have := hpast o ho; omega
    have hcH1 : HeapHolds m1 c.address.toNat (cloObjOff us.length) := hcH.mono (extends_alloc hinvd ha).1
    obtain ⟨m2, hm⟩ : ∃ m2, m1.memcpy d c (cloObjOff us.length) = .ok m2 := by
      rw [memcpy_eq _ _ _ _ (by omega)]
      apply copyLoop_ok
      intro i hi
      simp [List.mem_range'] at hi
      exact ⟨(LiveHolds.of_heapHolds hhold1).sub (by omega) (by omega),
        (LiveHolds.of_heapHolds hcH1).sub (by omega) (by omega), by omega, by omega⟩
    have ho2 := (copyLoop_spec d c _ (by rwa [memcpy_eq _ _ _ _ (by omega)] at hm)
      List.nodup_range' (fun i hi => by simp [List.mem_range'] at hi; omega)
      (fun i hi j hj => by simp [List.mem_range'] at hi hj; omega)).1
    rw [hm]
    simp only [Interp.bind_ok]
    have hl2 : LiveHolds m2 d.address.toNat (cloObjOff us.length + 8) :=
      (LiveHolds.of_heapHolds hhold1).congr ho2
    obtain ⟨m3, hs3⟩ := llvmStore_i16_ok (a := d.address.toNat + cloNumFixedOff) (hl2.sub (by simp [cloNumFixedOff]) (by simp [cloNumFixedOff]; omega))
      (by simp [cloNumFixedOff]) (BitVec.ofNat 16 (us.length + 1))
    rw [hs3]
    simp only [Interp.bind_ok]
    obtain ⟨m4, hs4⟩ := llvmStore_ptr_ok (a := d.address.toNat + cloObjOff us.length) ((hl2.congr (MemoryState.llvmStore_objects hs3).1).sub
      (by omega) (by omega)) (by omega) x
    rw [hs4]
    exact NoUB.ok _
  · -- saturated application
    rename_i hcase
    have hsat : us.length + 1 = R.arity f := by omega
    have hc0 := hco 0
    refine NoUB.bind (fun op h => MemoryState.alloc_ne_ub _ _ _ op h) fun ⟨m1, arr⟩ ha => ?_
    have hsz : 8 * R.arity f < 2 ^ 64 := by omega
    have hn : (UInt64.ofNat (8 * R.arity f)).toNat = 8 * R.arity f := UInt64.toNat_ofNat_of_lt' hsz
    obtain ⟨hm1, hlt1, hpast, -, harena⟩ := alloc_ok ha
    rw [hn] at hlt1
    have hlive1 : LiveHolds m1 arr.address.toNat (8 * R.arity f) := by
      rw [hm1]
      exact ⟨_, Array.mem_push_self, rfl, Nat.le_refl _, by simp only [hn]; omega,
        by simp only [hn]; omega⟩
    have hCA : c.address.toNat + cloObjOff us.length < arr.address.toNat := by
      obtain ⟨o, ho, -, -, h1, h2, -⟩ := hcH
      have := hpast o ho; omega
    have hcH1 : HeapHolds m1 c.address.toNat (cloObjOff us.length) := hcH.mono (extends_alloc hinvd ha).1
    have hsrcA : (ptrAt (c.address.toNat + cloObjOff 0)).address.toNat = c.address.toNat + cloObjOff 0 :=
      ptrAt_address (by omega)
    obtain ⟨m2, hm⟩ : ∃ m2, m1.memcpy arr (ptrAt (c.address.toNat + cloObjOff 0)) (8 * us.length) = .ok m2 := by
      rw [memcpy_eq _ _ _ _ (by rw [hsrcA]; omega)]
      apply copyLoop_ok
      intro i hi
      simp [List.mem_range'] at hi
      rw [hsrcA]
      exact ⟨hlive1.sub (by omega) (by omega),
        (LiveHolds.of_heapHolds hcH1).sub (by omega) (by omega), by omega,
        by simp [hco]⟩
    have ho2 := (copyLoop_spec arr _ _ (by rwa [memcpy_eq _ _ _ _ (by rw [hsrcA]; omega)] at hm)
      List.nodup_range' (fun i hi => by simp [List.mem_range'] at hi; rw [hsrcA]; omega)
      (fun i hi j hj => by simp [List.mem_range'] at hi hj; rw [hsrcA]; omega)).1
    rw [hm]
    simp only [Interp.bind_ok]
    obtain ⟨m3, hs3⟩ := llvmStore_ptr_ok (a := arr.address.toNat + 8 * us.length) ((hlive1.congr ho2).sub (by omega) (by omega))
      (by omega) x
    rw [hs3]
    simp only [Interp.bind_ok]
    obtain ⟨he3, hinv3, hargs⟩ := apply_full_pre hinvd hclo' hfs hxd hsat har ha hm hs3
    obtain ⟨-, ⟨fp0, hfp0, hga⟩, -, -, -⟩ := hclo'.mono he3
    rw [llvmLoad_ptr_of_wordAt hfp0 (by simp [cloFunOff]) hptr]
    simp only [Interp.bind_ok, hga]
    have hsrc' := applyVal_pap_sat hP hsat hsrc
    obtain ⟨hnub, hok⟩ := hspec m3 arr (us ++ [v]) w hinv3 (by simp [hsat]) hargs hsrc'
    refine NoUB.bind hnub fun ⟨m4, rs⟩ hcall => ?_
    obtain ⟨-, -, r, rfl, -⟩ := hok m4 rs hcall
    exact NoUB.ok _

end PureVeir.Proof
