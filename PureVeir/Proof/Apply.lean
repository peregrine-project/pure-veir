module

public import PureVeir.Proof.Memcpy
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation

/-!
# `pg_apply_1` against `applyVal`

`applyOneBody` is the body of the generated helper `pg_apply_1(c, x)` (`applyFn`,
`PureVeir/Compiler/Emit.lean`) as a function on VeIR's memory with the call oracle `call`:

```
ar := load i16 (c + 16); nf := load i16 (c + 18)
if nf + 1 < ar:  d := pg_alloc(8 nf + 32); memcpy(d, c, 8 nf + 24);
                 store i16 (nf + 1) at d + 18; store x at d + 8 nf + 24; return d
else:            a := alloca(8 ar); memcpy(a, c + 24, 8 nf); store x at a + 8 nf;
                 fp := load ptr (c + 8); return call fp(a)
```

and `applyOneFn` is the function: the body at depth `+1`, then the return to the depth of the
call (`interpretFunction`). A poison arity or number of fixed arguments is UB (the `cond_br` on
the comparison).

`pg_apply_1_spec` (partial correctness, with fuel as in λpure's `applyVal`): if `c` realises
`pap f us`, `x` realises `v`, the oracle satisfies `CloSpec` for `f._clo` at fuel `n` (a
saturated call with an argument array realising `vs` returns a value realising
`callDecl P n f vs`), the run of `pg_apply_1` returns, and `applyVal P (n + 1) (pap f us) [v]`
returns `w`, then the result realises `w` in a memory that extends the memory of the call.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean.Compiler.LCNF

/-- The body of `pg_apply_1(c, x)` on memory operations (`applyFn`). `ty16` and `tyPtr` are the
    types `i16` and `!llvm.ptr` of the loads. -/
def applyOneBody (call : CallOracle) (ty16 tyPtr : TypeAttr) (c x : Pointer) (m : MemoryState) :
    Interp (MemoryState × RuntimeValue) := do
  let .int 16 (.val ar) ← m.llvmLoad (ptrAt (c.address.toNat + cloArityOff)) ty16 | .ub none
  let .int 16 (.val nf) ← m.llvmLoad (ptrAt (c.address.toNat + cloNumFixedOff)) ty16 | .ub none
  if nf.toNat + 1 < ar.toNat then
    let (m, d) ← m.alloc (UInt64.ofNat (cloObjOff nf.toNat + 8)) none
    let m ← m.memcpy d c (cloObjOff nf.toNat)
    let m ← m.llvmStore (ptrAt (d.address.toNat + cloNumFixedOff))
      (.int 16 (.val (BitVec.ofNat 16 (nf.toNat + 1))))
    let m ← m.llvmStore (ptrAt (d.address.toNat + cloObjOff nf.toNat)) (.addr (.val x))
    return (m, .addr (.val d))
  else
    let (m, arr) ← m.alloc (UInt64.ofNat (8 * ar.toNat)) (some m.depth)
    let m ← m.memcpy arr (ptrAt (c.address.toNat + cloObjOff 0)) (8 * nf.toNat)
    let m ← m.llvmStore (ptrAt (arr.address.toNat + 8 * nf.toNat)) (.addr (.val x))
    let .addr (.val fp) ← m.llvmLoad (ptrAt (c.address.toNat + cloFunOff)) tyPtr | .ub none
    let some s := m.globalAt? fp | .ub none
    let (m, rs) ← call s #[.addr (.val arr)] m
    let [r] := rs.toList | .fail none
    return (m, r)

/-- `pg_apply_1` as a function: the body one call deeper, then the return (`interpretFunction`). -/
def applyOneFn (call : CallOracle) (ty16 tyPtr : TypeAttr) (args : Array RuntimeValue)
    (m : MemoryState) : Interp (MemoryState × Array RuntimeValue) :=
  match args.toList with
  | [.addr (.val c), .addr (.val x)] => do
    let (m', r) ← applyOneBody call ty16 tyPtr c x { m with depth := m.depth + 1 }
    return (m'.popFrame m.depth, #[r])
  | _ => .fail none

/-- A live object (of any frame) holds the `n` bytes from `a`, below `2^64`. -/
def LiveHolds (m : MemoryState) (a n : Nat) : Prop :=
  ∃ o ∈ m.objects, o.live = true ∧ o.base.toNat ≤ a ∧ a + n ≤ o.base.toNat + o.size ∧
    o.base.toNat + o.size < 2 ^ 64

/-- The argument array of a saturated call: the words from `arr` are pointers realising `vs`. -/
def ArgsAt (R : RtCtx) (m : MemoryState) (arr : Nat) (vs : List IVal) : Prop :=
  LiveHolds m arr (8 * vs.length) ∧
    ∀ k (hk : k < vs.length), ∃ q, q < 2 ^ 64 ∧
      (∀ j < 8, m.byte (UInt64.ofNat (arr + 8 * k + j)) = ⟨UInt8.ofNat (q / 2 ^ (8 * j)), 0⟩) ∧
      RObj R m vs[k] q

/-- The specification of the companion `f._clo` at fuel `n`, as the oracle runs it: a call with
    an argument array realising `vs` (of the arity of `f`) that returns, returns one pointer
    realising the result of `callDecl P n f vs`, in a memory that extends the memory of the call
    and keeps the invariant. This is the hypothesis on the callee. -/
def CloSpec (R : RtCtx) (P : IProg) (call : CallOracle) (f : Lean.Name) (n : Nat) : Prop :=
  ∀ (m₀ m₁ : MemoryState) (arr : Pointer) (vs : List IVal) (rs : Array RuntimeValue) (w : IVal),
    HeapInv m₀ → vs.length = R.arity f → ArgsAt R m₀ arr.address.toNat vs →
    call (R.cloSym f) #[.addr (.val arr)] m₀ = .ok (m₁, rs) → callDecl P n f vs = .ok w →
    Extends m₀ m₁ ∧ HeapInv m₁ ∧ ∃ r, rs = #[.addr (.val r)] ∧ RObj R m₁ w r.address.toNat

/-! ## Depth and return -/

theorem extends_depth (m : MemoryState) (d : Nat) : Extends m { m with depth := d } :=
  ⟨fun _ _ h _ => h, fun _ _ => rfl, fun _ _ h => h, rfl⟩

theorem heapInv_depth {m : MemoryState} (h : HeapInv m) (d : Nat) :
    HeapInv { m with depth := d } := h

/-- The return from a call keeps every heap object, its bytes and the symbols. -/
theorem extends_popFrame (m : MemoryState) (d : Nat) : Extends m (m.popFrame d) := by
  refine ⟨fun i o hi hf => ?_, fun _ _ => rfl, fun p s hp => ?_, rfl⟩
  · exact MemoryState.popFrame_getElem?_of_ne hi (by simp [hf])
  · have : (m.popFrame d).globalAt? p = m.globalAt? p := by
      refine globalAt?_of_bases (by unfold MemoryState.popFrame; rfl) (fun s' i _ => ?_) p
      unfold MemoryState.popFrame
      simp only [Array.getElem?_map]
      cases m.objects[i]? with
      | none => rfl
      | some o => by_cases h : o.frame = some (d + 1) <;> simp [h]
    rw [this]; exact hp

theorem heapInv_popFrame {m : MemoryState} (h : HeapInv m) (d : Nat) :
    HeapInv (m.popFrame d) := by
  refine ⟨fun s i hs => ?_, fun o ho => ?_⟩
  · simpa [MemoryState.popFrame] using h.1 s i (by simpa [MemoryState.popFrame] using hs)
  · simp only [MemoryState.popFrame, Array.mem_map] at ho
    obtain ⟨o', ho', rfl⟩ := ho
    have := h.2 o' ho'
    split <;> simpa

/-! ## Copied bytes -/

theorem bytesAt_transfer {m m' : MemoryState} {a a' : Nat} {bs : List UInt8}
    (h : BytesAt m a bs) (hh : HeapHolds m' a' bs.length)
    (hc : ∀ i < bs.length, ∀ v, m.byte (UInt64.ofNat (a + i)) = ⟨v, 0⟩ →
      m'.byte (UInt64.ofNat (a' + i)) = ⟨v, 0⟩) : BytesAt m' a' bs :=
  ⟨hh, fun i hi => hc i hi _ (h.2 i hi)⟩

theorem scalarAt_transfer {m m' : MemoryState} {a a' k w : Nat}
    (h : ScalarAt m a k w) (hh : HeapHolds m' a' k)
    (hc : ∀ i < k, ∀ v, m.byte (UInt64.ofNat (a + i)) = ⟨v, 0⟩ →
      m'.byte (UInt64.ofNat (a' + i)) = ⟨v, 0⟩) : ScalarAt m' a' k w :=
  ⟨h.1, bytesAt_transfer h.2 (by simpa using hh) (fun i hi => hc i (by simpa using hi))⟩

theorem ClosureAt.heapHolds {m : MemoryState} {p : Nat} {s : ByteArray} {ar nf : Nat}
    (h : ClosureAt m p s ar nf) : HeapHolds m p (cloObjOff nf) := h.2.2.2.2

theorem alloc_byte {m m' : MemoryState} {n : UInt64} {fr : Option Nat} {p : Pointer}
    (h : m.alloc n fr = .ok (m', p)) (a : UInt64) : m'.byte a = m.byte a := by
  obtain ⟨rfl, -⟩ := alloc_ok h; rfl

theorem alloc_globals {m m' : MemoryState} {n : UInt64} {fr : Option Nat} {p : Pointer}
    (h : m.alloc n fr = .ok (m', p)) : m'.globals = m.globals := by
  obtain ⟨rfl, -⟩ := alloc_ok h; rfl

/-- The `partial` branch of `pg_apply_1`: the copy of the closure with `nf + 1` fixed arguments
    realises `pap f (us ++ [v])`. -/
theorem apply_partial {R : RtCtx} {m m1 m2 m3 m4 : MemoryState} {f : Lean.Name}
    {us : List IVal} {v : IVal} {c x d : Pointer}
    (hinv : HeapInv m) (hclo : ClosureAt m c.address.toNat (R.cloSym f) (R.arity f) us.length)
    (hfs : RFields R m us (c.address.toNat + cloObjOff 0)) (hx : RObj R m v x.address.toNat)
    (hnf : us.length + 1 < R.arity f) (har : R.arity f < 2 ^ 16)
    (ha : m.alloc (UInt64.ofNat (cloObjOff us.length + 8)) none = .ok (m1, d))
    (hm : m1.memcpy d c (cloObjOff us.length) = .ok m2)
    (hs3 : m2.llvmStore (ptrAt (d.address.toNat + cloNumFixedOff))
      (.int 16 (.val (BitVec.ofNat 16 (us.length + 1)))) = .ok m3)
    (hs4 : m3.llvmStore (ptrAt (d.address.toNat + cloObjOff us.length)) (.addr (.val x)) = .ok m4) :
    Extends m m4 ∧ HeapInv m4 ∧ RObj R m4 (.pap f (us ++ [v])) d.address.toNat := by
  set_option maxHeartbeats 800000 in
  have hco : ∀ k, cloObjOff k = 24 + 8 * k := fun _ => rfl
  have hsz : cloObjOff us.length + 8 < 2 ^ 64 := by rw [hco]; omega
  have hn : (UInt64.ofNat (cloObjOff us.length + 8)).toNat = cloObjOff us.length + 8 :=
    UInt64.toNat_ofNat_of_lt' hsz
  obtain ⟨he1, hinv1⟩ := extends_alloc hinv ha
  have hhold1 := alloc_heapHolds ha
  rw [hn] at hhold1
  obtain ⟨hm1, hlt, hpast, h16, -⟩ := alloc_ok ha
  rw [hn] at hlt
  generalize hD : d.address.toNat = D at hhold1 hlt hpast hs3 hs4 h16
  generalize hC : c.address.toNat = C at hclo hfs
  have hc1 := hco us.length
  have hc0 := hco 0
  have hcH := hclo.heapHolds
  -- the closure `c` is an object of `m`, before `D`
  have hCD : C + cloObjOff us.length < D := by
    obtain ⟨o, ho, -, -, h1, h2, -⟩ := hcH
    have := hpast o ho; omega
  have hfresh : ∀ b, HeapHolds m b 1 → b < D := fun b hb => by
    obtain ⟨o, ho, -, -, h1, h2, -⟩ := hb; have := hpast o ho; omega
  -- the copy
  rw [memcpy_eq _ _ _ _ (by rw [hD, hC]; omega)] at hm
  obtain ⟨ho2, hg2, hb2, hcp2⟩ := copyLoop_spec d c _ hm List.nodup_range'
    (fun i hi => by simp [List.mem_range'] at hi; rw [hD, hC]; omega)
    (fun i hi j hj => by simp [List.mem_range'] at hi hj; rw [hD, hC]; omega)
  have he2 : Extends m m2 := he1.of_bytes ho2 hg2 fun b hb => hb2 b (by
    obtain ⟨o, -, -, -, h1, h2, h3⟩ := hb; omega) (fun i hi => by
      have := hfresh b hb; simp [List.mem_range'] at hi; rw [hD]; omega)
  obtain ⟨he3, ho3, hg3, hb3⟩ := store_fresh he2 hs3 (by simp [storeBytes, cloNumFixedOff]; omega)
    (by simp [cloNumFixedOff]; omega) fun b hb => by have := hfresh b hb; simp [cloNumFixedOff]; omega
  obtain ⟨he4, ho4, hg4, hb4⟩ := store_fresh he3 hs4 (by simp [storeBytes]; rw [hco]; omega)
    (by rw [hco]; omega) fun b hb => by have := hfresh b hb; rw [hco]; omega
  have hhold4 : HeapHolds m4 D (cloObjOff us.length + 8) := by
    unfold HeapHolds; rw [ho4, ho3, ho2]; exact hhold1
  have hinv4 : HeapInv m4 := by
    have h2 : HeapInv m2 := by unfold HeapInv GlobalsInRange; rw [ho2, hg2]; exact hinv1
    exact HeapInv.of_llvmStore hs4 (HeapInv.of_llvmStore hs3 h2)
  -- a clean byte of `c` at offset `i` (outside `m_num_fixed`) is at offset `i` of `d`
  have hcopy : ∀ i < cloObjOff us.length, (i < 18 ∨ 20 ≤ i) → ∀ w,
      m.byte (UInt64.ofNat (C + i)) = ⟨w, 0⟩ → m4.byte (UInt64.ofNat (D + i)) = ⟨w, 0⟩ := by
    intro i hi hi' w hw
    rw [hb4 _ (by omega) (.inl (by rw [hco] at hi ⊢; omega)),
      hb3 _ (by omega) (by simp [cloNumFixedOff, storeBytes]; omega)]
    have := hcp2 i (by simp [List.mem_range']; exact hi) w (by rw [hC, alloc_byte ha]; exact hw)
    rwa [hD] at this
  obtain ⟨hhd, ⟨fp, hfp, hga⟩, hari, hnfi, -⟩ := hclo
  refine ⟨he4, hinv4, ?_⟩
  rw [RObj]
  refine ⟨⟨⟨hhd.1, hhd.2.1, scalarAt_transfer hhd.2.2.1 (hhold4.sub (by omega) (by rw [hco]; omega))
      fun i hi w hw => hcopy i (by rw [hco]; omega) (by omega) w hw, by omega⟩,
    ⟨fp, scalarAt_transfer hfp (hhold4.sub (by simp [cloFunOff]) (by simp [cloFunOff]; rw [hco]; omega))
      (fun i hi w hw => by
        have := hcopy (cloFunOff + i) (by simp [cloFunOff]; rw [hco]; omega) (by simp [cloFunOff]; omega) w
          (by rw [← Nat.add_assoc]; exact hw)
        rwa [← Nat.add_assoc] at this), he4.globalAt _ _ hga⟩,
    scalarAt_transfer hari (hhold4.sub (by simp [cloArityOff]) (by simp [cloArityOff]; rw [hco]; omega))
      (fun i hi w hw => by
        have := hcopy (cloArityOff + i) (by simp [cloArityOff]; rw [hco]; omega) (by simp [cloArityOff]; omega) w
          (by rw [← Nat.add_assoc]; exact hw)
        rwa [← Nat.add_assoc] at this),
    ⟨by simp; omega, hhold4.sub (by simp [cloNumFixedOff]) (by simp [cloNumFixedOff]; rw [hco]; omega),
      fun j hj => ?_⟩,
    hhold4.sub (Nat.le_refl _) (by simp [hco]; omega)⟩, ?_, by simp; omega⟩
  · -- `m_num_fixed`: the store of `nf + 1`
    simp only [leBytes_length] at hj
    rw [leBytes_getElem, hb4 _ (by simp [cloNumFixedOff]; omega)
      (.inl (by simp [cloNumFixedOff]; rw [hco]; omega)), List.length_append, List.length_singleton]
    exact llvmStore_int_bytes' (by simp) (by omega) (by simp [cloNumFixedOff]; omega) hs3 (by omega)
  · -- the arguments: those of `c`, then `x`
    rw [RFields_iff] at hfs ⊢
    intro k hk
    simp only [List.length_append, List.length_singleton] at hk
    rcases Nat.lt_or_ge k us.length with hk' | hk'
    · obtain ⟨q, hq, hr⟩ := hfs k hk'
      refine ⟨q, scalarAt_transfer hq (hhold4.sub (by simp [hco]; omega) (by simp [hco]; omega))
        (fun i hi w hw => ?_), by
          rw [List.getElem_append_left hk']; exact RObj_mono_ext he4 _ _ hr⟩
      have := hcopy (cloObjOff 0 + 8 * k + i) (by simp [hco]; omega) (by simp [hco]; omega) w
        (by rw [show C + (cloObjOff 0 + 8 * k + i) = C + cloObjOff 0 + 8 * k + i by omega]; exact hw)
      rwa [show D + (cloObjOff 0 + 8 * k + i) = D + cloObjOff 0 + 8 * k + i by omega] at this
    · have hk2 : k = us.length := by omega
      subst hk2
      refine ⟨x.address.toNat, ⟨UInt64.toNat_lt _, hhold4.sub (by simp [hco]; omega) (by simp [hco]; omega),
        fun j hj => ?_⟩, by simpa using RObj_mono_ext he4 _ _ hx⟩
      simp only [leBytes_length] at hj
      rw [leBytes_getElem]
      have := llvmStore_ptr_bytes hs4 hj
      rw [ptrAt_add (by rw [hco]; omega)] at this
      rw [show D + cloObjOff 0 + 8 * us.length + j = D + cloObjOff us.length + j by simp [hco]; omega]
      exact this

/-- The `full` branch of `pg_apply_1`, up to the indirect call: the argument array realises
    `us ++ [v]` in a memory that extends `m` and keeps the invariant. -/
theorem apply_full_pre {R : RtCtx} {m m1 m2 m3 : MemoryState} {f : Lean.Name} {us : List IVal}
    {v : IVal} {c x arr : Pointer}
    (hinv : HeapInv m) (hclo : ClosureAt m c.address.toNat (R.cloSym f) (R.arity f) us.length)
    (hfs : RFields R m us (c.address.toNat + cloObjOff 0)) (hx : RObj R m v x.address.toNat)
    (hsat : us.length + 1 = R.arity f) (har : R.arity f < 2 ^ 16)
    {fr : Option Nat}
    (ha : m.alloc (UInt64.ofNat (8 * R.arity f)) fr = .ok (m1, arr))
    (hm : m1.memcpy arr (ptrAt (c.address.toNat + cloObjOff 0)) (8 * us.length) = .ok m2)
    (hs3 : m2.llvmStore (ptrAt (arr.address.toNat + 8 * us.length)) (.addr (.val x)) = .ok m3) :
    Extends m m3 ∧ HeapInv m3 ∧ ArgsAt R m3 arr.address.toNat (us ++ [v]) := by
  have hco : ∀ k, cloObjOff k = 24 + 8 * k := fun _ => rfl
  have hc0 := hco 0
  have hc1 := hco us.length
  have hcH := hclo.heapHolds
  obtain ⟨he1, hinv1⟩ := extends_alloc hinv ha
  obtain ⟨hm1, hlt, hpast, -⟩ := alloc_ok ha
  have hsz : 8 * R.arity f < 2 ^ 64 := by omega
  have hn : (UInt64.ofNat (8 * R.arity f)).toNat = 8 * R.arity f := UInt64.toNat_ofNat_of_lt' hsz
  rw [hn] at hlt
  have hlive1 : LiveHolds m1 arr.address.toNat (8 * R.arity f) := by
    rw [hm1]
    exact ⟨_, Array.mem_push_self, rfl, Nat.le_refl _, by simp only [hn]; omega,
      by simp only [hn]; omega⟩
  generalize hA : arr.address.toNat = A at hlive1 hlt hpast hs3
  generalize hC : c.address.toNat = C at hclo hfs hcH hm
  have hCA : C + cloObjOff us.length < A := by
    obtain ⟨o, ho, -, -, h1, h2, -⟩ := hcH
    have := hpast o ho; omega
  have hfresh : ∀ b, HeapHolds m b 1 → b < A := fun b hb => by
    obtain ⟨o, ho, -, -, h1, h2, -⟩ := hb; have := hpast o ho; omega
  have hsrcA : (ptrAt (C + cloObjOff 0)).address.toNat = C + cloObjOff 0 :=
    ptrAt_address (by omega)
  rw [memcpy_eq _ _ _ _ (by rw [hA, hsrcA]; omega)] at hm
  obtain ⟨ho2, hg2, hb2, hcp2⟩ := copyLoop_spec arr _ _ hm List.nodup_range'
    (fun i hi => by simp [List.mem_range'] at hi; rw [hA, hsrcA]; omega)
    (fun i hi j hj => by simp [List.mem_range'] at hi hj; rw [hA, hsrcA]; omega)
  have he2 : Extends m m2 := he1.of_bytes ho2 hg2 fun b hb => hb2 b (by
    obtain ⟨o, -, -, -, h1, h2, h3⟩ := hb; omega) (fun i hi => by
      have := hfresh b hb; simp [List.mem_range'] at hi; rw [hA]; omega)
  obtain ⟨he3, ho3, hg3, hb3⟩ := store_fresh he2 hs3 (by simp [storeBytes]; omega)
    (by omega) fun b hb => by have := hfresh b hb; omega
  have hinv3 : HeapInv m3 := by
    have h2 : HeapInv m2 := by unfold HeapInv GlobalsInRange; rw [ho2, hg2]; exact hinv1
    exact HeapInv.of_llvmStore hs3 h2
  -- the argument array
  have hargs : ArgsAt R m3 arr.address.toNat (us ++ [v]) := by
    rw [hA]
    refine ⟨by
      unfold LiveHolds; rw [ho3, ho2]
      simp only [List.length_append, List.length_singleton]; rw [hsat]; exact hlive1, ?_⟩
    intro k hk
    simp only [List.length_append, List.length_singleton] at hk
    rcases Nat.lt_or_ge k us.length with hk' | hk'
    · obtain ⟨q, hq, hr⟩ := (RFields_iff us _).mp hfs k hk'
      refine ⟨q, by simpa using hq.1, fun j hj => ?_, by
        rw [List.getElem_append_left hk']; exact RObj_mono_ext he3 _ _ hr⟩
      rw [hb3 _ (by omega) (.inl (by omega))]
      have := hcp2 (8 * k + j) (by simp [List.mem_range']; omega) _ (by
        rw [hsrcA, alloc_byte ha, show C + cloObjOff 0 + (8 * k + j) = C + cloObjOff 0 + 8 * k + j by omega]
        have := hq.2.2 j (by simpa using hj)
        rw [leBytes_getElem] at this
        exact this)
      rwa [hA, show A + (8 * k + j) = A + 8 * k + j by omega] at this
    · have hk2 : k = us.length := by omega
      subst hk2
      refine ⟨x.address.toNat, UInt64.toNat_lt _, fun j hj => ?_, by simpa using RObj_mono_ext he3 _ _ hx⟩
      have := llvmStore_ptr_bytes hs3 hj
      rwa [ptrAt_add (by omega)] at this
  rw [hA] at hargs
  exact ⟨he3, hinv3, hargs⟩

/-- The `full` branch of `pg_apply_1`: the argument array realises `us ++ [v]`, and the indirect
    call through `m_fun` runs the companion of `f`, whose specification gives the result. -/
theorem apply_full {R : RtCtx} {P : IProg} {call : CallOracle} {n : Nat} {tyPtr : TypeAttr}
    {pa : LLVM.PointerType} (hty : tyPtr.val = .llvmPointerType pa)
    {m m1 m2 m3 m4 : MemoryState} {f : Lean.Name} {us : List IVal} {v w : IVal}
    {c x arr fp : Pointer} {s : ByteArray} {rs : Array RuntimeValue}
    (hinv : HeapInv m) (hclo : ClosureAt m c.address.toNat (R.cloSym f) (R.arity f) us.length)
    (hfs : RFields R m us (c.address.toNat + cloObjOff 0)) (hx : RObj R m v x.address.toNat)
    (hsat : us.length + 1 = R.arity f) (har : R.arity f < 2 ^ 16) (hspec : CloSpec R P call f n)
    {fr : Option Nat}
    (ha : m.alloc (UInt64.ofNat (8 * R.arity f)) fr = .ok (m1, arr))
    (hm : m1.memcpy arr (ptrAt (c.address.toNat + cloObjOff 0)) (8 * us.length) = .ok m2)
    (hs3 : m2.llvmStore (ptrAt (arr.address.toNat + 8 * us.length)) (.addr (.val x)) = .ok m3)
    (hl : m3.llvmLoad (ptrAt (c.address.toNat + cloFunOff)) tyPtr = .ok (.addr (.val fp)))
    (hg : m3.globalAt? fp = some s)
    (hc : call s #[.addr (.val arr)] m3 = .ok (m4, rs))
    (hsrc : callDecl P n f (us ++ [v]) = .ok w) :
    Extends m m4 ∧ HeapInv m4 ∧ ∃ r, rs = #[.addr (.val r)] ∧ RObj R m4 w r.address.toNat := by
  obtain ⟨he3, hinv3, hargs⟩ := apply_full_pre hinv hclo hfs hx hsat har ha hm hs3
  obtain ⟨-, ⟨fp0, hfp0, hga⟩, -, -, -⟩ := hclo.mono he3
  rw [llvmLoad_ptr_of_wordAt hfp0 (by simp [cloFunOff]) hty] at hl
  cases hl
  rw [hga] at hg
  cases hg
  obtain ⟨he4, hinv4, r, hrs, hr⟩ := hspec m3 m4 arr (us ++ [v]) rs w hinv3
    (by simp [hsat]) hargs hc hsrc
  exact ⟨he3.trans he4, hinv4, r, hrs, hr⟩

theorem applyVal_nil_ok {P : IProg} {n : Nat} {r w : IVal} (h : applyVal P n r [] = .ok w) :
    r = w := by
  cases n with
  | zero => simp [applyVal] at h
  | succ n => rw [applyVal_nil] at h; cases h; rfl

/-- The saturating case of `applyVal` on a partial application with one more argument. -/
theorem applyVal_pap_sat {P : IProg} {n : Nat} {f : Lean.Name} {us : List IVal} {v w : IVal}
    {ar : Nat} (har : P.arity? f = some ar) (hsat : us.length + 1 = ar)
    (h : applyVal P (n + 1) (.pap f us) [v] = .ok w) : callDecl P n f (us ++ [v]) = .ok w := by
  simp only [applyVal, har, List.length_append, List.length_singleton] at h
  rw [if_neg (by omega)] at h
  have ht : (us ++ [v]).take ar = us ++ [v] := List.take_of_length_le (by simp; omega)
  have hd : (us ++ [v]).drop ar = [] := List.drop_of_length_le (by simp; omega)
  rw [ht, hd] at h
  cases hc : callDecl P n f (us ++ [v]) with
  | ok r =>
    rw [hc] at h
    exact congrArg Res.ok (applyVal_nil_ok h)
  | stuck => rw [hc] at h; cases h
  | timeout => rw [hc] at h; cases h

/-- `pg_apply_1` against `applyVal`. If `c` realises the partial application
    `pap f us` and `x` realises `v` in `m`, the companion of `f` satisfies its specification at
    fuel `n`, the run of `pg_apply_1` (`applyOneFn`) returns, and `applyVal` at fuel `n + 1`
    returns `w`, then `pg_apply_1` returns one pointer realising `w`, in a memory that extends
    `m` and keeps the invariant. Both cases: partial application (`nf + 1 < arity`) and
    saturating application. -/
theorem pg_apply_1_spec {R : RtCtx} {P : IProg} {call : CallOracle} {n : Nat}
    {ty16 tyPtr : TypeAttr} {sg : IntegerType.Signedness} {pa : LLVM.PointerType}
    (h16 : ty16.val = .integerType ⟨16, sg⟩) (hptr : tyPtr.val = .llvmPointerType pa)
    {m m' : MemoryState} {f : Lean.Name} {us : List IVal} {v w : IVal} {c x : Pointer}
    {rs : Array RuntimeValue}
    (hinv : HeapInv m) (hc : RObj R m (.pap f us) c.address.toNat)
    (hx : RObj R m v x.address.toNat)
    (hlt : us.length < R.arity f) (har : R.arity f < 2 ^ 16)
    (hP : P.arity? f = some (R.arity f)) (hspec : CloSpec R P call f n)
    (hrun : applyOneFn call ty16 tyPtr #[.addr (.val c), .addr (.val x)] m = .ok (m', rs))
    (hsrc : applyVal P (n + 1) (.pap f us) [v] = .ok w) :
    Extends m m' ∧ HeapInv m' ∧ ∃ r, rs = #[.addr (.val r)] ∧ RObj R m' w r.address.toNat := by
  simp only [applyOneFn] at hrun
  obtain ⟨⟨mb, r⟩, hb, hrun⟩ := Interp.bind_eq_ok hrun
  simp only [Interp.pure_eq, Interp.ok.injEq, Prod.mk.injEq] at hrun
  obtain ⟨rfl, rfl⟩ := hrun
  -- the body runs one call deeper
  have hed := extends_depth m (m.depth + 1)
  have hinvd := heapInv_depth hinv (m.depth + 1)
  generalize hmd : ({ m with depth := m.depth + 1 } : MemoryState) = md at hed hinvd hb
  have hcd := RObj_mono_ext hed _ _ hc
  have hxd := RObj_mono_ext hed _ _ hx
  rw [RObj] at hcd
  obtain ⟨hclo, hfs, -⟩ := hcd
  obtain ⟨-, -, hari, hnfi, -⟩ := hclo
  simp only [applyOneBody] at hb
  rw [llvmLoad_i16_of_halfAt hari (by simp [cloArityOff]) h16,
    llvmLoad_i16_of_halfAt hnfi (by simp [cloNumFixedOff]) h16] at hb
  simp only [Interp.bind_ok] at hb
  have hart : (BitVec.ofNat 16 (R.arity f)).toNat = R.arity f := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt har
  have hnft : (BitVec.ofNat 16 us.length).toNat = us.length := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  rw [hart, hnft] at hb
  have hpop := extends_popFrame mb m.depth
  by_cases hcase : us.length + 1 < R.arity f
  · -- partial application
    rw [if_pos hcase] at hb
    obtain ⟨⟨m1, d⟩, ha, hb⟩ := Interp.bind_eq_ok hb
    obtain ⟨m2, hm, hb⟩ := Interp.bind_eq_ok hb
    obtain ⟨m3, hs3, hb⟩ := Interp.bind_eq_ok hb
    obtain ⟨m4, hs4, hb⟩ := Interp.bind_eq_ok hb
    simp only [Interp.pure_eq, Interp.ok.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    have hw : w = .pap f (us ++ [v]) := by
      rw [applyVal_pap_partial P n f us [v] (R.arity f) (by simp) hP
        (by simp; omega)] at hsrc
      cases hsrc; rfl
    subst hw
    obtain ⟨he4, hinv4, hr⟩ := apply_partial hinvd (by
      obtain ⟨h1, h2, h3, h4, h5⟩ := (RObj_mono_ext hed _ _ hc).1; exact ⟨h1, h2, h3, h4, h5⟩)
      hfs hxd hcase har ha hm hs3 hs4
    exact ⟨hed.trans (he4.trans hpop), heapInv_popFrame hinv4 _, d, rfl,
      RObj_mono_ext hpop _ _ hr⟩
  · -- saturated application
    rw [if_neg hcase] at hb
    have hsat : us.length + 1 = R.arity f := by omega
    obtain ⟨⟨m1, arr⟩, ha, hb⟩ := Interp.bind_eq_ok hb
    obtain ⟨m2, hm, hb⟩ := Interp.bind_eq_ok hb
    obtain ⟨m3, hs3, hb⟩ := Interp.bind_eq_ok hb
    obtain ⟨vf, hl, hb⟩ := Interp.bind_eq_ok hb
    match vf, hl, hb with
    | .addr (.val fp), hl, hb =>
      simp only at hb
      cases hgs : m3.globalAt? fp with
      | none => rw [hgs] at hb; cases hb
      | some s =>
        rw [hgs] at hb
        simp only at hb
        obtain ⟨⟨m4, rs4⟩, hcall, hb⟩ := Interp.bind_eq_ok hb
        simp only at hb
        match hr4 : rs4.toList, hb with
        | [r4], hb =>
          simp only [Interp.pure_eq, Interp.ok.injEq, Prod.mk.injEq] at hb
          obtain ⟨rfl, rfl⟩ := hb
          have hsrc' := applyVal_pap_sat hP hsat hsrc
          obtain ⟨he4, hinv4, q, hq, hr⟩ := apply_full hptr hinvd
            (RObj_mono_ext hed _ _ hc).1 hfs hxd hsat har hspec ha hm hs3 hl hgs hcall hsrc'
          subst hq
          simp only [List.toList_toArray] at hr4
          cases hr4
          exact ⟨hed.trans (he4.trans hpop), heapInv_popFrame hinv4 _, q, rfl,
            RObj_mono_ext hpop _ _ hr⟩
        | [], hb => simp at hb
        | _ :: _ :: _, hb => simp at hb
    | .addr .poison, _, hb => simp at hb
    | .int _ _, _, hb => simp at hb
    | .byte _ _, _, hb => simp at hb
    | .reg _, _, hb => simp at hb
    | .felt _ _, _, hb => simp at hb
    | .float _ _, _, hb => simp at hb
    | .vec _ _, _, hb => simp at hb
    | .ioAddr _, _, hb => simp at hb

end PureVeir.Proof
