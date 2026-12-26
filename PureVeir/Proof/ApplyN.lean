module

public import PureVeir.Proof.NoUB
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation

/-!
# `pg_apply_n` against `applyVal`

`applyNBody` is the body of the emitted `pg_apply_n(c, n, args)` (`applyNFn`,
`PureVeir/Compiler/Emit.lean`; the literal `applyNFnLit`) as a function on VeIR's memory with the
call oracle `call`, as the run-time model `applyOneBody` for `pg_apply_1`:

```
ar := load i16 (c + 16); nf := load i16 (c + 18); rem := ar - nf
n < rem:  d := pg_alloc(8 nf + 24 + 8 n); memcpy(d, c, 8 nf + 24); store i16 (nf + n) at d + 18;
          memcpy(d + 8 nf + 24, args, 8 n); return d
n = rem:  a := alloca(8 ar); memcpy(a, c + 24, 8 nf); memcpy(a + 8 nf, args, 8 n);
          return m_fun(a)
n > rem:  rest := pg_alloc(8 (n - rem)); memcpy(rest, args + 8 rem, 8 (n - rem));
          a := alloca(8 ar); memcpy(a, c + 24, 8 nf); memcpy(a + 8 nf, args, 8 rem);
          r := m_fun(a); return pg_apply_n(r, n - rem, rest)
```

(In the over-application the model requires the result `r` of the saturated call to be a pointer,
as the call operation of VeIR does.)

(`memcpy` of length 0 does nothing, as the emitted operation.) A closure with `ar ≤ nf` makes the
model fail (`pg_apply_n` is only called on closures that take more arguments), as does a count
`n ≥ 2^61` (an argument array of `2^64` bytes or more; below it the byte counts of the emitted
64-bit arithmetic do not wrap). `applyNFnM` is the
function: the body at depth `+1`, then the return.

The words of an argument array are copied by `memcpy`; `copy_words` gives the bytes after the
copy, `argsAt_copy` the argument array after the copy.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean.Compiler.LCNF

/-- `memcpy` as the emitted operation runs it: nothing for length 0. -/
def mcopy (m : MemoryState) (dst src : Pointer) (len : Nat) : Interp MemoryState :=
  if len = 0 then .ok m else m.memcpy dst src len

/-- The body of `pg_apply_n(c, n, args)` on memory operations. -/
def applyNBody (call : CallOracle) (ty16 tyPtr : TypeAttr) (c : Pointer) (n : Nat) (args : Pointer)
    (m : MemoryState) : Interp (MemoryState × RuntimeValue) := do
  let .int 16 (.val ar) ← m.llvmLoad (ptrAt (c.address.toNat + cloArityOff)) ty16 | .ub none
  let .int 16 (.val nf) ← m.llvmLoad (ptrAt (c.address.toNat + cloNumFixedOff)) ty16 | .ub none
  if ar.toNat ≤ nf.toNat ∨ 2 ^ 61 ≤ n then .fail none
  else
  let rem := ar.toNat - nf.toNat
  if n < rem then
    let (m, d) ← m.alloc (UInt64.ofNat (cloObjOff nf.toNat + 8 * n)) none
    let m ← m.memcpy d c (cloObjOff nf.toNat)
    let m ← m.llvmStore (ptrAt (d.address.toNat + cloNumFixedOff))
      (.int 16 (.val (BitVec.ofNat 16 (nf.toNat + n))))
    let m ← mcopy m (ptrAt (d.address.toNat + cloObjOff nf.toNat)) args (8 * n)
    return (m, .addr (.val d))
  else
    let (m, rest) ← if rem < n then do
        let (m, rest) ← m.alloc (UInt64.ofNat (8 * (n - rem))) none
        let m ← mcopy m rest (ptrAt (args.address.toNat + 8 * rem)) (8 * (n - rem))
        pure (m, some rest)
      else pure (m, none)
    let (m, arr) ← m.alloc (UInt64.ofNat (8 * ar.toNat)) (some m.depth)
    let m ← mcopy m arr (ptrAt (c.address.toNat + cloObjOff 0)) (8 * nf.toNat)
    let m ← mcopy m (ptrAt (arr.address.toNat + 8 * nf.toNat)) args (8 * rem)
    let .addr (.val fp) ← m.llvmLoad (ptrAt (c.address.toNat + cloFunOff)) tyPtr | .ub none
    let some s := m.globalAt? fp | .ub none
    let (m, rs) ← call s #[.addr (.val arr)] m
    let [r] := rs.toList | .fail none
    match rest with
    | none => return (m, r)
    | some rest =>
      let .addr (.val q) := r | .fail none
      let (m, rs) ← call (sym "pg_apply_n")
        #[.addr (.val q), .int 64 (.val (BitVec.ofNat 64 (n - rem))), .addr (.val rest)] m
      let [r] := rs.toList | .fail none
      return (m, r)

/-- `pg_apply_n` as a function: the body one call deeper, then the return. -/
def applyNFnM (call : CallOracle) (ty16 tyPtr : TypeAttr) (args : Array RuntimeValue)
    (m : MemoryState) : Interp (MemoryState × Array RuntimeValue) :=
  match args.toList with
  | [.addr (.val c), .int 64 (.val n), .addr (.val a)] => do
    let (m', r) ← applyNBody call ty16 tyPtr c n.toNat a { m with depth := m.depth + 1 }
    return (m'.popFrame m.depth, #[r])
  | _ => .fail none

/-! ## Copied words -/

theorem mcopy_eq (m : MemoryState) (dst src : Pointer) (len : Nat)
    (hov : ¬(dst.address.toNat ≠ src.address.toNat ∧ dst.address.toNat < src.address.toNat + len ∧
      src.address.toNat < dst.address.toNat + len)) :
    mcopy m dst src len = copyLoop dst src (List.range' 0 len) m := by
  unfold mcopy
  split
  · rename_i h; subst h; rfl
  · exact memcpy_eq m dst src len hov

/-- A copy of `len` bytes between disjoint ranges below `2^64`: the objects and the globals are
    those of `m`, the bytes outside the destination are those of `m`, and the clean bytes of the
    source are copied. -/
theorem copy_words {m m' : MemoryState} {dst src : Pointer} {len : Nat}
    (hm : mcopy m dst src len = .ok m')
    (hdisj : dst.address.toNat + len ≤ src.address.toNat ∨ src.address.toNat + len ≤ dst.address.toNat)
    (hd : dst.address.toNat + len < 2 ^ 64) (hs : src.address.toNat + len < 2 ^ 64) :
    m'.objects = m.objects ∧ m'.globals = m.globals ∧
    (∀ b, b < 2 ^ 64 → (b < dst.address.toNat ∨ dst.address.toNat + len ≤ b) →
      m'.byte (UInt64.ofNat b) = m.byte (UInt64.ofNat b)) ∧
    (∀ i < len, ∀ v, m.byte (UInt64.ofNat (src.address.toNat + i)) = ⟨v, 0⟩ →
      m'.byte (UInt64.ofNat (dst.address.toNat + i)) = ⟨v, 0⟩) := by
  rw [mcopy_eq _ _ _ _ (by omega)] at hm
  obtain ⟨ho, hg, hb, hc⟩ := copyLoop_spec dst src _ hm List.nodup_range'
    (fun i hi => by simp [List.mem_range'] at hi; omega)
    (fun i hi j hj => by simp [List.mem_range'] at hi hj; omega)
  exact ⟨ho, hg, fun b hb1 hb2 => hb b hb1 fun i hi => by simp [List.mem_range'] at hi; omega,
    fun i hi v hv => hc i (by simp [List.mem_range']; exact hi) v hv⟩

/-- A copy that can run: both ranges are live, not at address 0. -/
theorem mcopy_ok {m : MemoryState} {dst src : Pointer} {len : Nat}
    (hdisj : dst.address.toNat + len ≤ src.address.toNat ∨ src.address.toNat + len ≤ dst.address.toNat)
    (hd : LiveHolds m dst.address.toNat len) (hs : LiveHolds m src.address.toNat len)
    (hd0 : dst.address.toNat ≠ 0) (hs0 : src.address.toNat ≠ 0) : ∃ m', mcopy m dst src len = .ok m' := by
  rw [mcopy_eq _ _ _ _ (by omega)]
  apply copyLoop_ok
  intro i hi
  simp [List.mem_range'] at hi
  exact ⟨hd.sub (by omega) (by omega), hs.sub (by omega) (by omega), by omega, by omega⟩

/-! ## Argument arrays -/

/-- The words of an argument array: pointers realising `vs`, without the bounds. -/
def WordsAt (R : RtCtx) (m : MemoryState) (arr : Nat) (vs : List IVal) : Prop :=
  ∀ k (hk : k < vs.length), ∃ q, q < 2 ^ 64 ∧
    (∀ j < 8, m.byte (UInt64.ofNat (arr + 8 * k + j)) = ⟨UInt8.ofNat (q / 2 ^ (8 * j)), 0⟩) ∧
    RObj R m vs[k] q

theorem ArgsAt.words {R : RtCtx} {m : MemoryState} {arr : Nat} {vs : List IVal}
    (h : ArgsAt R m arr vs) : WordsAt R m arr vs := h.2

theorem WordsAt.drop {R : RtCtx} {m : MemoryState} {arr : Nat} {vs : List IVal}
    (h : WordsAt R m arr vs) (r : Nat) : WordsAt R m (arr + 8 * r) (vs.drop r) := by
  intro k hk
  simp only [List.length_drop] at hk
  obtain ⟨q, hq, hb, hr⟩ := h (r + k) (by omega)
  refine ⟨q, hq, fun j hj => ?_, by rw [List.getElem_drop]; exact hr⟩
  rw [show arr + 8 * r + 8 * k + j = arr + 8 * (r + k) + j by omega]
  exact hb j hj

theorem WordsAt.take {R : RtCtx} {m : MemoryState} {arr : Nat} {vs : List IVal}
    (h : WordsAt R m arr vs) (r : Nat) : WordsAt R m arr (vs.take r) := by
  intro k hk
  simp only [List.length_take] at hk
  obtain ⟨q, hq, hb, hr⟩ := h k (by omega)
  exact ⟨q, hq, hb, by rw [List.getElem_take]; exact hr⟩

/-- The words realising `us` from `a`, then the words realising `vs` from `a + 8 |us|`. -/
theorem WordsAt.append {R : RtCtx} {m : MemoryState} {a : Nat} {us vs : List IVal}
    (hu : WordsAt R m a us) (hv : WordsAt R m (a + 8 * us.length) vs) : WordsAt R m a (us ++ vs) := by
  intro k hk
  simp only [List.length_append] at hk
  rcases Nat.lt_or_ge k us.length with h | h
  · obtain ⟨q, hq, hb, hr⟩ := hu k h
    exact ⟨q, hq, hb, by rw [List.getElem_append_left h]; exact hr⟩
  · obtain ⟨q, hq, hb, hr⟩ := hv (k - us.length) (by omega)
    refine ⟨q, hq, fun j hj => ?_, by rw [List.getElem_append_right h]; exact hr⟩
    rw [show a + 8 * k + j = a + 8 * us.length + 8 * (k - us.length) + j by omega]
    exact hb j hj

/-- The words realising `vs` are kept by a memory that extends `m` and keeps their bytes. -/
theorem WordsAt.transfer {R : RtCtx} {m m' : MemoryState} {a a' : Nat} {vs : List IVal}
    (h : WordsAt R m a vs) (he : Extends m m')
    (hc : ∀ i < 8 * vs.length, ∀ v, m.byte (UInt64.ofNat (a + i)) = ⟨v, 0⟩ →
      m'.byte (UInt64.ofNat (a' + i)) = ⟨v, 0⟩) : WordsAt R m' a' vs := by
  intro k hk
  obtain ⟨q, hq, hb, hr⟩ := h k hk
  refine ⟨q, hq, fun j hj => ?_, RObj_mono_ext he _ _ hr⟩
  have := hc (8 * k + j) (by omega) _ (by rw [← Nat.add_assoc]; exact hb j hj)
  rwa [← Nat.add_assoc] at this

/-- `RFields` as words. -/
theorem wordsAt_of_rfields {R : RtCtx} {m : MemoryState} {a : Nat} {us : List IVal}
    (h : RFields R m us a) : WordsAt R m a us := by
  intro k hk
  obtain ⟨q, hq, hr⟩ := (RFields_iff us a).mp h k hk
  refine ⟨q, hq.1, fun j hj => ?_, hr⟩
  have := hq.2.2 j (by simpa using hj)
  rw [leBytes_getElem] at this
  exact this

/-- Words in a heap object are fields. -/
theorem rfields_of_wordsAt {R : RtCtx} {m : MemoryState} {a : Nat} {vs : List IVal}
    (h : WordsAt R m a vs) (hh : HeapHolds m a (8 * vs.length)) : RFields R m vs a := by
  rw [RFields_iff]
  intro k hk
  obtain ⟨q, hq, hb, hr⟩ := h k hk
  refine ⟨q, ⟨by simpa using hq, hh.sub (by omega) (by simp only [leBytes_length]; omega), fun j hj => ?_⟩, hr⟩
  simp only [leBytes_length] at hj
  rw [leBytes_getElem]
  exact hb j hj

/-! ## The partial branch -/

/-- The `partial` branch of `pg_apply_n`: the copy of the closure with the `|vs|` arguments of the
    array appended realises `pap f (us ++ vs)`. -/
theorem applyN_partial {R : RtCtx} {m m1 m2 m3 m4 : MemoryState} {f : Lean.Name}
    {us vs : List IVal} {c a d : Pointer}
    (hinv : HeapInv m) (hclo : ClosureAt m c.address.toNat (R.cloSym f) (R.arity f) us.length)
    (hfs : RFields R m us (c.address.toNat + cloObjOff 0)) (hargs : ArgsAt R m a.address.toNat vs)
    (hnf : us.length + vs.length < R.arity f) (har : R.arity f < 2 ^ 16)
    (ha : m.alloc (UInt64.ofNat (cloObjOff us.length + 8 * vs.length)) none = .ok (m1, d))
    (hm : m1.memcpy d c (cloObjOff us.length) = .ok m2)
    (hs3 : m2.llvmStore (ptrAt (d.address.toNat + cloNumFixedOff))
      (.int 16 (.val (BitVec.ofNat 16 (us.length + vs.length)))) = .ok m3)
    (hm4 : mcopy m3 (ptrAt (d.address.toNat + cloObjOff us.length)) a (8 * vs.length) = .ok m4) :
    Extends m m4 ∧ HeapInv m4 ∧ RObj R m4 (.pap f (us ++ vs)) d.address.toNat := by
  have hco : ∀ k, cloObjOff k = 24 + 8 * k := fun _ => rfl
  have hsz : cloObjOff us.length + 8 * vs.length < 2 ^ 64 := by rw [hco]; omega
  have hn : (UInt64.ofNat (cloObjOff us.length + 8 * vs.length)).toNat =
      cloObjOff us.length + 8 * vs.length := UInt64.toNat_ofNat_of_lt' hsz
  obtain ⟨he1, hinv1⟩ := extends_alloc hinv ha
  have hhold1 := alloc_heapHolds ha
  rw [hn] at hhold1
  obtain ⟨hm1, hlt, hpast, h16, -⟩ := alloc_ok ha
  rw [hn] at hlt
  have hAl := hargs.1.lt
  have hApast : a.address.toNat + 8 * vs.length < d.address.toNat := by
    obtain ⟨o, ho, -, h1, h2, -⟩ := hargs.1
    have := hpast o ho; omega
  have hcH := hclo.heapHolds
  have hCD : c.address.toNat + cloObjOff us.length < d.address.toNat := by
    obtain ⟨o, ho, -, -, h1, h2, -⟩ := hcH
    have := hpast o ho; omega
  generalize hD : d.address.toNat = D at hhold1 hlt hpast hs3 hm4 h16 hApast hCD
  generalize hC : c.address.toNat = C at hclo hfs hcH hCD
  generalize hA : a.address.toNat = A at hargs hAl hApast
  have hc1 := hco us.length
  have hc0 := hco 0
  have hfresh : ∀ b, HeapHolds m b 1 → b < D := fun b hb => by
    obtain ⟨o, ho, -, -, h1, h2, -⟩ := hb; have := hpast o ho; omega
  -- the copy of the closure
  rw [memcpy_eq _ _ _ _ (by rw [hD, hC]; omega)] at hm
  obtain ⟨ho2, hg2, hb2, hcp2⟩ := copyLoop_spec d c _ hm List.nodup_range'
    (fun i hi => by simp [List.mem_range'] at hi; rw [hD, hC]; omega)
    (fun i hi j hj => by simp [List.mem_range'] at hi hj; rw [hD, hC]; omega)
  have he2 : Extends m m2 := he1.of_bytes ho2 hg2 fun b hb => hb2 b (by
    obtain ⟨o, -, -, -, h1, h2, h3⟩ := hb; omega) (fun i hi => by
      have := hfresh b hb; simp [List.mem_range'] at hi; rw [hD]; omega)
  obtain ⟨he3, ho3, hg3, hb3⟩ := store_fresh he2 hs3 (by simp [storeBytes, cloNumFixedOff]; omega)
    (by simp [cloNumFixedOff]; omega) fun b hb => by have := hfresh b hb; simp [cloNumFixedOff]; omega
  -- the copy of the arguments
  have hdst : (ptrAt (D + cloObjOff us.length)).address.toNat = D + cloObjOff us.length :=
    ptrAt_address (by omega)
  obtain ⟨ho4, hg4, hb4, hcp4⟩ := copy_words hm4 (by rw [hdst, hA]; omega) (by rw [hdst]; omega)
    (by rw [hA]; omega)
  rw [hdst] at hb4
  rw [hdst, hA] at hcp4
  have he4 : Extends m m4 := he3.of_bytes ho4 hg4 fun b hb => hb4 b (by
    obtain ⟨o, -, -, -, h1, h2, h3⟩ := hb; omega) (.inl (by have := hfresh b hb; omega))
  have hhold4 : HeapHolds m4 D (cloObjOff us.length + 8 * vs.length) := by
    unfold HeapHolds; rw [ho4, ho3, ho2]; exact hhold1
  have hinv4 : HeapInv m4 := by
    have h2 : HeapInv m2 := by unfold HeapInv GlobalsInRange; rw [ho2, hg2]; exact hinv1
    have h3 := HeapInv.of_llvmStore hs3 h2
    unfold HeapInv GlobalsInRange; rw [ho4, hg4]; exact h3
  -- a clean byte of `c` at offset `i` (outside `m_num_fixed`) is at offset `i` of `d`
  have hcopy : ∀ i < cloObjOff us.length, (i < 18 ∨ 20 ≤ i) → ∀ w,
      m.byte (UInt64.ofNat (C + i)) = ⟨w, 0⟩ → m4.byte (UInt64.ofNat (D + i)) = ⟨w, 0⟩ := by
    intro i hi hi' w hw
    rw [hb4 _ (by omega) (.inl (by rw [hco] at hi ⊢; omega)),
      hb3 _ (by omega) (by simp [cloNumFixedOff, storeBytes]; omega)]
    have := hcp2 i (by simp [List.mem_range'] at hi ⊢; exact hi) w (by rw [hC, alloc_byte ha]; exact hw)
    rwa [hD] at this
  -- the words of the arguments of `c`, then of the array
  have hwu : WordsAt R m4 (D + cloObjOff 0) us :=
    (wordsAt_of_rfields hfs).transfer he4 fun i hi w hw => by
      have := hcopy (cloObjOff 0 + i) (by rw [hco, hco]; omega) (by rw [hco]; omega) w
        (by rw [← Nat.add_assoc]; exact hw)
      rwa [← Nat.add_assoc] at this
  have hwv : WordsAt R m4 (D + cloObjOff 0 + 8 * us.length) vs := by
    refine hargs.words.transfer he4 fun i hi w hw => ?_
    have h1 : m3.byte (UInt64.ofNat (A + i)) = ⟨w, 0⟩ := by
      rw [hb3 _ (by omega) (.inl (by simp [cloNumFixedOff]; omega)), ← hw]
      rw [hb2 _ (by omega) (fun j hj => by simp [List.mem_range'] at hj; rw [hD]; omega)]
      rw [alloc_byte ha]
    have := hcp4 i hi w h1
    rwa [show D + cloObjOff 0 + 8 * us.length + i = D + cloObjOff us.length + i by rw [hco, hco]; omega]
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
  · -- `m_num_fixed`: the store of `nf + n`
    simp only [leBytes_length] at hj
    rw [leBytes_getElem, hb4 _ (by simp [cloNumFixedOff]; omega)
      (.inl (by simp [cloNumFixedOff]; rw [hco]; omega)), List.length_append]
    exact llvmStore_int_bytes' (by simp) (by omega) (by simp [cloNumFixedOff]; omega) hs3 (by omega)
  · -- the arguments: those of `c`, then those of the array
    exact rfields_of_wordsAt (hwu.append hwv) (hhold4.sub (by simp [hco]) (by simp [hco]; omega))

/-! ## The saturated call and the rest -/

/-- An argument array in the heap is kept by an extension of the memory. -/
theorem ArgsAt.mono_heap {R : RtCtx} {m m' : MemoryState} {a : Nat} {vs : List IVal}
    (h : ArgsAt R m a vs) (hh : HeapHolds m a (8 * vs.length)) (he : Extends m m') :
    ArgsAt R m' a vs := by
  refine ⟨LiveHolds.of_heapHolds (hh.mono he), fun k hk => ?_⟩
  obtain ⟨q, hq, hb, hr⟩ := h.2 k hk
  refine ⟨q, hq, fun j hj => ?_, RObj_mono_ext he _ _ hr⟩
  rw [he.bytes _ (hh.sub (by omega) (by omega))]
  exact hb j hj

/-- The array of the saturated call: `alloca(8 ar)`, the `|us|` fixed arguments of `c`, then the
    first `r` words of the argument array `a`, with `|us| + r = ar`; it realises
    `us ++ vs.take r`. -/
theorem applyN_sat_pre {R : RtCtx} {m m1 m2 m3 : MemoryState} {f : Lean.Name} {us vs : List IVal}
    {c a arr : Pointer} {r : Nat}
    (hinv : HeapInv m) (hclo : ClosureAt m c.address.toNat (R.cloSym f) (R.arity f) us.length)
    (hfs : RFields R m us (c.address.toNat + cloObjOff 0)) (hargs : ArgsAt R m a.address.toNat vs)
    (hsat : us.length + r = R.arity f) (hr : r ≤ vs.length) (har : R.arity f < 2 ^ 16)
    {fr : Option Nat}
    (ha : m.alloc (UInt64.ofNat (8 * R.arity f)) fr = .ok (m1, arr))
    (hm : mcopy m1 arr (ptrAt (c.address.toNat + cloObjOff 0)) (8 * us.length) = .ok m2)
    (hm3 : mcopy m2 (ptrAt (arr.address.toNat + 8 * us.length)) a (8 * r) = .ok m3) :
    Extends m m3 ∧ HeapInv m3 ∧ ArgsAt R m3 arr.address.toNat (us ++ vs.take r) := by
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
  have hAl := hargs.1.lt
  have hApast : a.address.toNat + 8 * vs.length < arr.address.toNat := by
    obtain ⟨o, ho, -, h1, h2, -⟩ := hargs.1
    have := hpast o ho; omega
  have hCA : c.address.toNat + cloObjOff us.length < arr.address.toNat := by
    obtain ⟨o, ho, -, -, h1, h2, -⟩ := hcH
    have := hpast o ho; omega
  generalize hX : arr.address.toNat = X at hlive1 hlt hpast hm3 hApast hCA
  generalize hC : c.address.toNat = C at hclo hfs hcH hm hCA
  generalize hA : a.address.toNat = A at hargs hAl hApast
  have hfresh : ∀ b, HeapHolds m b 1 → b < X := fun b hb => by
    obtain ⟨o, ho, -, -, h1, h2, -⟩ := hb; have := hpast o ho; omega
  -- the fixed arguments
  have hsrc : (ptrAt (C + cloObjOff 0)).address.toNat = C + cloObjOff 0 := ptrAt_address (by omega)
  obtain ⟨ho2, hg2, hb2, hcp2⟩ := copy_words hm (by rw [hX, hsrc]; omega) (by rw [hX]; omega)
    (by rw [hsrc]; omega)
  rw [hX] at hb2 hcp2
  rw [hsrc] at hcp2
  have he2 : Extends m m2 := he1.of_bytes ho2 hg2 fun b hb => hb2 b (by
    obtain ⟨o, -, -, -, h1, h2, h3⟩ := hb; omega) (.inl (hfresh b hb))
  -- the arguments of the array
  have hdst : (ptrAt (X + 8 * us.length)).address.toNat = X + 8 * us.length := ptrAt_address (by omega)
  obtain ⟨ho3, hg3, hb3, hcp3⟩ := copy_words hm3 (by rw [hdst, hA]; omega) (by rw [hdst]; omega)
    (by rw [hA]; omega)
  rw [hdst] at hb3
  rw [hdst, hA] at hcp3
  have he3 : Extends m m3 := he2.of_bytes ho3 hg3 fun b hb => hb3 b (by
    obtain ⟨o, -, -, -, h1, h2, h3⟩ := hb; omega) (.inl (by have := hfresh b hb; omega))
  have hinv3 : HeapInv m3 := by
    unfold HeapInv GlobalsInRange; rw [ho3, hg3, ho2, hg2]; exact hinv1
  refine ⟨he3, hinv3, ⟨by
      unfold LiveHolds; rw [ho3, ho2]
      simp only [List.length_append, List.length_take, Nat.min_eq_left hr]
      rw [show 8 * (us.length + r) = 8 * R.arity f by omega]; exact hlive1, ?_⟩⟩
  have hwu : WordsAt R m3 X us := (wordsAt_of_rfields hfs).transfer he3 fun i hi w hw => by
    rw [hb3 _ (by omega) (.inl (by omega))]
    exact hcp2 i hi w (by rw [alloc_byte ha]; exact hw)
  have hwv : WordsAt R m3 (X + 8 * us.length) (vs.take r) := by
    refine (hargs.words.take r).transfer he3 fun i hi w hw => ?_
    simp only [List.length_take, Nat.min_eq_left hr] at hi
    refine hcp3 i hi w ?_
    rw [hb2 _ (by omega) (.inl (by omega)), alloc_byte ha]
    exact hw
  exact hwu.append hwv

/-- The rest of an over-application: `pg_alloc(8 k)` and the last `k = |vs| - r` words of the
    argument array copied there; it realises `vs.drop r`, in the heap, and the argument array is
    kept. -/
theorem applyN_rest {R : RtCtx} {m m1 m2 : MemoryState} {vs : List IVal} {a rest : Pointer}
    {r : Nat} (hinv : HeapInv m) (hargs : ArgsAt R m a.address.toNat vs) (hr : r < vs.length)
    (ha : m.alloc (UInt64.ofNat (8 * (vs.length - r))) none = .ok (m1, rest))
    (hm : mcopy m1 rest (ptrAt (a.address.toNat + 8 * r)) (8 * (vs.length - r)) = .ok m2) :
    Extends m m2 ∧ HeapInv m2 ∧ ArgsAt R m2 rest.address.toNat (vs.drop r) ∧
      HeapHolds m2 rest.address.toNat (8 * (vs.drop r).length) ∧ ArgsAt R m2 a.address.toNat vs := by
  have hAl := hargs.1.lt
  have hsz : 8 * (vs.length - r) < 2 ^ 64 := by omega
  have hn : (UInt64.ofNat (8 * (vs.length - r))).toNat = 8 * (vs.length - r) :=
    UInt64.toNat_ofNat_of_lt' hsz
  obtain ⟨he1, hinv1⟩ := extends_alloc hinv ha
  have hhold1 := alloc_heapHolds ha
  rw [hn] at hhold1
  obtain ⟨hm1, hlt, hpast, -⟩ := alloc_ok ha
  rw [hn] at hlt
  have hApast : a.address.toNat + 8 * vs.length < rest.address.toNat := by
    obtain ⟨o, ho, -, h1, h2, -⟩ := hargs.1
    have := hpast o ho; omega
  generalize hX : rest.address.toNat = X at hhold1 hlt hpast hApast
  generalize hA : a.address.toNat = A at hargs hAl hApast hm
  have hfresh : ∀ b, HeapHolds m b 1 → b < X := fun b hb => by
    obtain ⟨o, ho, -, -, h1, h2, -⟩ := hb; have := hpast o ho; omega
  have hsrc : (ptrAt (A + 8 * r)).address.toNat = A + 8 * r := ptrAt_address (by omega)
  obtain ⟨ho2, hg2, hb2, hcp2⟩ := copy_words hm (by rw [hX, hsrc]; omega) (by rw [hX]; omega)
    (by rw [hsrc]; omega)
  rw [hX] at hb2 hcp2
  rw [hsrc] at hcp2
  have he2 : Extends m m2 := he1.of_bytes ho2 hg2 fun b hb => hb2 b (by
    obtain ⟨o, -, -, -, h1, h2, h3⟩ := hb; omega) (.inl (hfresh b hb))
  have hinv2 : HeapInv m2 := by unfold HeapInv GlobalsInRange; rw [ho2, hg2]; exact hinv1
  have hhold2 : HeapHolds m2 X (8 * (vs.drop r).length) := by
    unfold HeapHolds; rw [ho2]; simp only [List.length_drop]; exact hhold1
  -- the argument array is below `rest`: its bytes are kept
  have hkeep : ∀ i < 8 * vs.length, m2.byte (UInt64.ofNat (A + i)) = m.byte (UInt64.ofNat (A + i)) := by
    intro i hi
    rw [hb2 _ (by omega) (.inl (by omega)), alloc_byte ha]
  have hargs2 : ArgsAt R m2 A vs := ⟨by unfold LiveHolds; rw [ho2, hm1]; exact
      (show LiveHolds { m with objects := m.objects.push _ } A _ from by
        obtain ⟨o, ho, h1, h2, h3, h4⟩ := hargs.1
        exact ⟨o, Array.mem_push_of_mem _ ho, h1, h2, h3, h4⟩),
    hargs.words.transfer he2 fun i hi w hw => by rw [hkeep i hi]; exact hw⟩
  refine ⟨he2, hinv2, ⟨LiveHolds.of_heapHolds hhold2, ?_⟩, hhold2, hargs2⟩
  refine (hargs.words.drop r).transfer he2 fun i hi w hw => ?_
  simp only [List.length_drop] at hi
  refine hcp2 i (by omega) w ?_
  rw [alloc_byte ha]; exact hw

/-! ## `applyVal` on several arguments -/

theorem applyVal_pap_of_ok {P : IProg} {n : Nat} {v : IVal} {x : IVal} {xs : List IVal} {w : IVal}
    (h : applyVal P (n + 1) v (x :: xs) = .ok w) :
    ∃ f us ar, v = .pap f us ∧ P.arity? f = some ar := by
  cases v with
  | pap f us =>
    cases har : P.arity? f with
    | none => simp [applyVal, har] at h
    | some ar => exact ⟨f, us, ar, rfl, har⟩
  | _ => simp [applyVal] at h

/-- A saturating or over-application: the call of `f` on the first `ar` arguments, then the
    application of the result to the rest, one fuel lower. -/
theorem applyVal_pap_ge {P : IProg} {n : Nat} {f : Lean.Name} {us vs : List IVal} {w : IVal}
    {ar : Nat} (hvs : vs ≠ []) (har : P.arity? f = some ar) (hlt : us.length < ar)
    (hge : ar ≤ us.length + vs.length) (h : applyVal P (n + 1) (.pap f us) vs = .ok w) :
    ∃ r, callDecl P n f (us ++ vs.take (ar - us.length)) = .ok r ∧
      applyVal P n r (vs.drop (ar - us.length)) = .ok w := by
  obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil hvs
  simp only [applyVal, har] at h
  rw [if_neg (by simp; omega)] at h
  have ht : (us ++ x :: xs).take ar = us ++ (x :: xs).take (ar - us.length) := by
    rw [List.take_append]; congr 1; exact List.take_of_length_le (by omega)
  have hd : (us ++ x :: xs).drop ar = (x :: xs).drop (ar - us.length) := by
    rw [List.drop_append]; rw [List.drop_of_length_le (by omega), List.nil_append]
  rw [ht, hd] at h
  cases hc : callDecl P n f (us ++ (x :: xs).take (ar - us.length)) with
  | ok r => rw [hc] at h; exact ⟨r, rfl, h⟩
  | stuck => rw [hc] at h; cases h
  | timeout => rw [hc] at h; cases h

theorem okOrFail_bind {γ δ : Type} {x : Interp γ} {f : γ → Interp δ} {Q : γ → Prop}
    {R : δ → Prop} (hx : OkOrFail x Q) (hf : ∀ a, Q a → OkOrFail (f a) R) :
    OkOrFail (x >>= f) R := by
  rcases hx with ⟨op, rfl⟩ | ⟨a, rfl, ha⟩
  · exact .inl ⟨op, rfl⟩
  · exact hf a ha

theorem okOrFail_ok {γ : Type} {a : γ} {Q : γ → Prop} (h : Q a) : OkOrFail (.ok a) Q :=
  .inr ⟨a, rfl, h⟩

theorem okOrFail_alloc (m : MemoryState) (n : UInt64) (fr : Option Nat) :
    OkOrFail (m.alloc n fr) (fun r => m.alloc n fr = .ok r) := by
  cases h : m.alloc n fr with
  | ok r => exact .inr ⟨r, rfl, rfl⟩
  | ub op => exact absurd h (MemoryState.alloc_ne_ub m n fr op)
  | fail op => exact .inl ⟨op, rfl⟩

/-! ## The total form -/

/-- The specification of the oracle at `@"pg_apply_n"` at fuel `k`: on a pointer realising `v`, the
    count `|vs|` and an argument array realising `vs ≠ []`, when `applyVal` returns `w`, the call
    fails or returns one pointer realising `w`, in a memory that extends the memory of the call
    and keeps the invariant. -/
def ApplyNCoreSpec (R : RtCtx) (P : IProg) (call : CallOracle) (k : Nat) : Prop :=
  ∀ (m : MemoryState) (v : IVal) (vs : List IVal) (w : IVal) (c a : Pointer),
    HeapInv m → RObj R m v c.address.toNat → ArgsAt R m a.address.toNat vs → vs ≠ [] →
    applyVal P (k + 1) v vs = .ok w →
    OkOrFail (call (sym "pg_apply_n")
        #[.addr (.val c), .int 64 (.val (BitVec.ofNat 64 vs.length)), .addr (.val a)] m)
      fun r => Extends m r.1 ∧ HeapInv r.1 ∧ ∃ q, r.2 = #[.addr (.val q)] ∧ RObj R r.1 w q.address.toNat

theorem argsAt_depth {R : RtCtx} {m : MemoryState} {a : Nat} {vs : List IVal} (h : ArgsAt R m a vs)
    (d : Nat) : ArgsAt R { m with depth := d } a vs :=
  ⟨h.1, fun k hk => by
    obtain ⟨q, hq, hb, hr⟩ := h.2 k hk
    exact ⟨q, hq, hb, RObj_mono_ext (extends_depth m d) _ _ hr⟩⟩

set_option maxHeartbeats 1600000 in
/-- The body of `pg_apply_n` on a closure realising `v` and an argument array realising
    `vs ≠ []` fails or returns a pointer realising `applyVal P (k + 1) v vs`, when the companions
    satisfy `CloSpecT` at fuel `k` and the oracle at `@"pg_apply_n"` satisfies `ApplyNCoreSpec` at
    fuel `k - 1`. -/
theorem applyNBody_total {R : RtCtx} {P : IProg} {call : CallOracle} {k : Nat}
    {ty16 tyPtr : TypeAttr} {sg : IntegerType.Signedness} {pa : LLVM.PointerType}
    (h16 : ty16.val = .integerType ⟨16, sg⟩) (hptr : tyPtr.val = .llvmPointerType pa)
    (hRar : ∀ g ar, P.arity? g = some ar → R.arity g = ar)
    (har : ∀ g ar, P.arity? g = some ar → ar < 2 ^ 16)
    (hclo : ∀ g, CloSpecT R P call g k) (hrec : ∀ k', k = k' + 1 → ApplyNCoreSpec R P call k')
    {m : MemoryState} {v : IVal} {vs : List IVal} {w : IVal} {c a : Pointer}
    (hinv : HeapInv m) (hc : RObj R m v c.address.toNat) (hargs : ArgsAt R m a.address.toNat vs)
    (hne : vs ≠ []) (hsrc : applyVal P (k + 1) v vs = .ok w) :
    OkOrFail (applyNBody call ty16 tyPtr c vs.length a m) fun r =>
      Extends m r.1 ∧ HeapInv r.1 ∧ ∃ q, r.2 = .addr (.val q) ∧ RObj R r.1 w q.address.toNat := by
  obtain ⟨x, xs, hvs⟩ := List.exists_cons_of_ne_nil hne
  obtain ⟨f, us, ar, rfl, hP⟩ := applyVal_pap_of_ok (hvs ▸ hsrc)
  have harf := har f ar hP
  have hRf := hRar f ar hP
  subst hRf
  rw [RObj] at hc
  obtain ⟨hclo', hfs, hlt⟩ := hc
  have hclo'' := hclo'
  obtain ⟨-, -, hari, hnfi, hcH⟩ := hclo''
  have hco : ∀ k, cloObjOff k = 24 + 8 * k := fun _ => rfl
  have hc1 := hco us.length
  have hC0 : c.address.toNat ≠ 0 := hinv.base_pos hcH (by rw [hco]; omega)
  have hClt := hcH.lt
  have hAl := hargs.1.lt
  have hA0 : a.address.toNat ≠ 0 := by
    obtain ⟨o, ho, -, h1, h2, -⟩ := hargs.1
    have hpos : 0 < vs.length := by rw [hvs]; simp
    have := (hinv.2 o ho).2 (by omega)
    omega
  simp only [applyNBody]
  rw [llvmLoad_i16_of_halfAt hari (by simp [cloArityOff]) h16,
    llvmLoad_i16_of_halfAt hnfi (by simp [cloNumFixedOff]) h16]
  simp only [Interp.bind_ok]
  have hart : (BitVec.ofNat 16 (R.arity f)).toNat = R.arity f := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt harf
  have hnft : (BitVec.ofNat 16 us.length).toNat = us.length := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  simp only [hart, hnft]
  rw [if_neg (by omega)]
  by_cases hcase : vs.length < R.arity f - us.length
  · -- partial application
    rw [if_pos hcase]
    have hw : w = .pap f (us ++ vs) := by
      rw [applyVal_pap_partial P k f us vs _ hne hP (by simp; omega)] at hsrc
      cases hsrc; rfl
    subst hw
    refine okOrFail_bind (okOrFail_alloc _ _ _) fun ⟨m1, d⟩ ha => ?_
    simp only
    have hsz : cloObjOff us.length + 8 * vs.length < 2 ^ 64 := by rw [hco]; omega
    have hn : (UInt64.ofNat (cloObjOff us.length + 8 * vs.length)).toNat =
        cloObjOff us.length + 8 * vs.length := UInt64.toNat_ofNat_of_lt' hsz
    have hhold1 := alloc_heapHolds ha
    rw [hn] at hhold1
    obtain ⟨hm1, hlt1, hpast, -, -⟩ := alloc_ok ha
    rw [hn] at hlt1
    have hCD : c.address.toNat + cloObjOff us.length < d.address.toNat := by
      obtain ⟨o, ho, -, -, h1, h2, -⟩ := hcH
      have := hpast o ho; omega
    have hAD : a.address.toNat + 8 * vs.length < d.address.toNat := by
      obtain ⟨o, ho, -, h1, h2, -⟩ := hargs.1
      have := hpast o ho; omega
    have hcH1 : HeapHolds m1 c.address.toNat (cloObjOff us.length) := hcH.mono (extends_alloc hinv ha).1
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
    have hl2 : LiveHolds m2 d.address.toNat (cloObjOff us.length + 8 * vs.length) :=
      (LiveHolds.of_heapHolds hhold1).congr ho2
    obtain ⟨m3, hs3⟩ := llvmStore_i16_ok (a := d.address.toNat + cloNumFixedOff)
      (hl2.sub (by simp [cloNumFixedOff]) (by simp [cloNumFixedOff]; omega))
      (by simp [cloNumFixedOff]) (BitVec.ofNat 16 (us.length + vs.length))
    rw [hs3]
    simp only [Interp.bind_ok]
    have ho3 := (MemoryState.llvmStore_objects hs3).1
    have hdst : (ptrAt (d.address.toNat + cloObjOff us.length)).address.toNat =
        d.address.toNat + cloObjOff us.length := ptrAt_address (by omega)
    have hlA : LiveHolds m3 a.address.toNat (8 * vs.length) := by
      have := hargs.1
      unfold LiveHolds at this ⊢
      rw [ho3, ho2, hm1]
      obtain ⟨o, ho, h1, h2, h3, h4⟩ := this
      exact ⟨o, Array.mem_push_of_mem _ ho, h1, h2, h3, h4⟩
    obtain ⟨m4, hm4⟩ := mcopy_ok (m := m3) (dst := ptrAt (d.address.toNat + cloObjOff us.length))
      (src := a) (len := 8 * vs.length) (by rw [hdst]; omega)
      (by rw [hdst]; exact (hl2.congr ho3).sub (by omega) (by rw [hco]; omega)) hlA
      (by rw [hdst]; omega) hA0
    rw [hm4]
    simp only [Interp.pure_eq]
    obtain ⟨he, hinv', hr⟩ := applyN_partial hinv hclo' hfs hargs (by omega) harf ha hm hs3 hm4
    exact okOrFail_ok ⟨he, hinv', d, rfl, hr⟩
  · rw [if_neg hcase]
    have hge : R.arity f ≤ us.length + vs.length := by omega
    obtain ⟨r', hcd, hrest⟩ := applyVal_pap_ge hne hP hlt hge hsrc
    generalize hrem : R.arity f - us.length = rem at hcd hrest hcase ⊢
    have hsat : us.length + rem = R.arity f := by omega
    have hr : rem ≤ vs.length := by omega
    -- the saturated call on a memory `m'` with the closure and the argument array
    have satCall : ∀ (m' : MemoryState) {β : Type} (K : MemoryState → RuntimeValue → Interp β)
        (Q : β → Prop), HeapInv m' → Extends m m' → ArgsAt R m' a.address.toNat vs →
        (∀ m'' q, Extends m' m'' → HeapInv m'' → RObj R m'' r' q.address.toNat →
          OkOrFail (K m'' (.addr (.val q))) Q) →
        OkOrFail (do
          let (m, arr) ← m'.alloc (UInt64.ofNat (8 * R.arity f)) (some m'.depth)
          let m ← mcopy m arr (ptrAt (c.address.toNat + cloObjOff 0)) (8 * us.length)
          let m ← mcopy m (ptrAt (arr.address.toNat + 8 * us.length)) a (8 * rem)
          let .addr (.val fp) ← m.llvmLoad (ptrAt (c.address.toNat + cloFunOff)) tyPtr | .ub none
          let some s := m.globalAt? fp | .ub none
          let (m, rs) ← call s #[.addr (.val arr)] m
          let [r] := rs.toList | .fail none
          K m r) Q := by
      intro m' β K Q hinv' he' hargs' hK
      have hc0 := hco 0
      have hclo1 := hclo'.mono he'
      have hfs1 := RFields_mono_ext he' us _ hfs
      have hcH1 := hclo1.heapHolds
      refine okOrFail_bind (okOrFail_alloc _ _ _) fun ⟨m1, arr⟩ ha => ?_
      simp only
      have hsz : 8 * R.arity f < 2 ^ 64 := by omega
      have hn : (UInt64.ofNat (8 * R.arity f)).toNat = 8 * R.arity f := UInt64.toNat_ofNat_of_lt' hsz
      obtain ⟨hm1, hlt1, hpast, -, -⟩ := alloc_ok ha
      rw [hn] at hlt1
      have hlive1 : LiveHolds m1 arr.address.toNat (8 * R.arity f) := by
        rw [hm1]
        exact ⟨_, Array.mem_push_self, rfl, Nat.le_refl _, by simp only [hn]; omega,
          by simp only [hn]; omega⟩
      have hCA : c.address.toNat + cloObjOff us.length < arr.address.toNat := by
        obtain ⟨o, ho, -, -, h1, h2, -⟩ := hcH1
        have := hpast o ho; omega
      have hAA : a.address.toNat + 8 * vs.length < arr.address.toNat := by
        obtain ⟨o, ho, -, h1, h2, -⟩ := hargs'.1
        have := hpast o ho; omega
      have hcH1' : HeapHolds m1 c.address.toNat (cloObjOff us.length) :=
        hcH1.mono (extends_alloc hinv' ha).1
      have hsrcA : (ptrAt (c.address.toNat + cloObjOff 0)).address.toNat = c.address.toNat + cloObjOff 0 :=
        ptrAt_address (by omega)
      have hA0' : arr.address.toNat ≠ 0 := by
        have := (extends_alloc hinv' ha).2.2 _ (by rw [hm1]; exact Array.mem_push_self)
        simp only [hn] at this
        have := this.2 (by omega)
        omega
      obtain ⟨m2, hm2⟩ := mcopy_ok (m := m1) (dst := arr) (src := ptrAt (c.address.toNat + cloObjOff 0))
        (len := 8 * us.length) (by rw [hsrcA]; omega) (hlive1.sub (by omega) (by omega))
        (by rw [hsrcA]; exact (LiveHolds.of_heapHolds hcH1').sub (by omega) (by rw [hco]; omega))
        hA0' (by rw [hsrcA]; omega)
      rw [hm2]
      simp only [Interp.bind_ok]
      have ho2 := (copy_words hm2 (by rw [hsrcA]; omega) (by omega) (by rw [hsrcA]; omega)).1
      have hdst : (ptrAt (arr.address.toNat + 8 * us.length)).address.toNat =
          arr.address.toNat + 8 * us.length := ptrAt_address (by omega)
      have hlA : LiveHolds m2 a.address.toNat (8 * vs.length) := by
        have := hargs'.1
        unfold LiveHolds at this ⊢
        rw [ho2, hm1]
        obtain ⟨o, ho, h1, h2, h3, h4⟩ := this
        exact ⟨o, Array.mem_push_of_mem _ ho, h1, h2, h3, h4⟩
      obtain ⟨m3, hm3⟩ := mcopy_ok (m := m2) (dst := ptrAt (arr.address.toNat + 8 * us.length))
        (src := a) (len := 8 * rem) (by rw [hdst]; omega)
        (by rw [hdst]; exact (hlive1.congr ho2).sub (by omega) (by omega)) (hlA.sub (by omega) (by omega))
        (by rw [hdst]; omega) hA0
      rw [hm3]
      simp only [Interp.bind_ok]
      obtain ⟨he3, hinv3, hargs3⟩ := applyN_sat_pre hinv' hclo1 hfs1 hargs' hsat hr harf ha hm2 hm3
      obtain ⟨-, ⟨fp0, hfp0, hga⟩, -, -, -⟩ := hclo1.mono he3
      rw [llvmLoad_ptr_of_wordAt hfp0 (by simp [cloFunOff]) hptr]
      simp only [Interp.bind_ok, hga]
      obtain ⟨hnub, hok⟩ := hclo f m3 arr (us ++ vs.take rem) r' hinv3
        (by simp [List.length_take, Nat.min_eq_left hr]; omega) hargs3 hcd
      have hcallOK : OkOrFail (call (R.cloSym f) #[.addr (.val arr)] m3) fun x =>
          Extends m3 x.1 ∧ HeapInv x.1 ∧ ∃ q, x.2 = #[.addr (.val q)] ∧ RObj R x.1 r' q.address.toNat :=
        okOrFail_of_noUB hnub fun x hx => hok x.1 x.2 hx
      refine okOrFail_bind hcallOK fun ⟨m4, rs⟩ ⟨he4, hinv4, q, hrs, hq⟩ => ?_
      simp only at hrs
      subst hrs
      exact hK m4 q (he3.trans he4) hinv4 hq
    by_cases hover : rem < vs.length
    · -- over-application: the rest in the heap, the saturated call, then `pg_apply_n` on the rest
      rw [if_pos hover]
      have hdne : vs.drop rem ≠ [] := by
        intro h; have := congrArg List.length h; simp at this; omega
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := by
        cases k with
        | zero =>
          obtain ⟨y, ys, hy⟩ := List.exists_cons_of_ne_nil hdne
          rw [hy] at hrest; simp [applyVal] at hrest
        | succ k' => exact ⟨k', rfl⟩
      refine okOrFail_bind (okOrFail_alloc _ _ _) fun ⟨m1, rest⟩ ha => ?_
      simp only
      have hsz : 8 * (vs.length - rem) < 2 ^ 64 := by omega
      have hn : (UInt64.ofNat (8 * (vs.length - rem))).toNat = 8 * (vs.length - rem) :=
        UInt64.toNat_ofNat_of_lt' hsz
      have hhold1 := alloc_heapHolds ha
      rw [hn] at hhold1
      obtain ⟨hm1, hlt1, hpast, -, -⟩ := alloc_ok ha
      rw [hn] at hlt1
      have hAR : a.address.toNat + 8 * vs.length < rest.address.toNat := by
        obtain ⟨o, ho, -, h1, h2, -⟩ := hargs.1
        have := hpast o ho; omega
      have hsrcR : (ptrAt (a.address.toNat + 8 * rem)).address.toNat = a.address.toNat + 8 * rem :=
        ptrAt_address (by omega)
      have hR0 : rest.address.toNat ≠ 0 := by omega
      have hlA1 : LiveHolds m1 a.address.toNat (8 * vs.length) := by
        have := hargs.1
        unfold LiveHolds at this ⊢
        rw [hm1]
        obtain ⟨o, ho, h1, h2, h3, h4⟩ := this
        exact ⟨o, Array.mem_push_of_mem _ ho, h1, h2, h3, h4⟩
      obtain ⟨m2, hmr⟩ := mcopy_ok (m := m1) (dst := rest) (src := ptrAt (a.address.toNat + 8 * rem))
        (len := 8 * (vs.length - rem)) (by rw [hsrcR]; omega) (LiveHolds.of_heapHolds hhold1)
        (by rw [hsrcR]; exact hlA1.sub (by omega) (by omega)) hR0 (by rw [hsrcR]; omega)
      rw [hmr]
      simp only [Interp.bind_ok, Interp.pure_eq]
      obtain ⟨he2, hinv2, hargsR, hholdR, hargs2⟩ := applyN_rest hinv hargs hover ha hmr
      have hlenD : (vs.drop rem).length = vs.length - rem := by simp
      exact satCall m2 (fun m4 r => match r with
          | .addr (.val q) => do
            let x ← call (sym "pg_apply_n")
              #[.addr (.val q), .int 64 (.val (BitVec.ofNat 64 (vs.length - rem))), .addr (.val rest)] m4
            match x.snd.toList with
            | [r] => pure (x.fst, r)
            | _ => .fail none
          | _ => .fail none) _ hinv2 he2 hargs2 fun m4 q he4 hinv4 hq => by
        have hrecS := hrec k' rfl m4 r' (vs.drop rem) w q rest hinv4 hq
          (hargsR.mono_heap hholdR he4) hdne hrest
        rw [hlenD] at hrecS
        refine okOrFail_bind hrecS fun ⟨m5, rs⟩ ⟨he5, hinv5, q', hrs, hq'⟩ => ?_
        simp only at hrs
        subst hrs
        exact okOrFail_ok ⟨(he2.trans he4).trans he5, hinv5, q', rfl, hq'⟩
    · -- exactly the missing arguments
      rw [if_neg hover]
      have hdrop : vs.drop rem = [] := List.drop_of_length_le (by omega)
      rw [hdrop] at hrest
      have hw := applyVal_nil_ok hrest
      subst hw
      simp only [Interp.pure_eq, Interp.bind_ok]
      exact satCall m (fun m4 r => pure (m4, r)) _ hinv (Extends.refl _) hargs
        fun m4 q he4 hinv4 hq => okOrFail_ok ⟨he4, hinv4, q, rfl, hq⟩

/-- **`pg_apply_n_total`**: the run-time model `pg_apply_1_total` for `pg_apply_n`. The model
    `applyNFnM` on a closure realising `v`, the count `|vs|` and an argument array realising
    `vs ≠ []` fails or returns one pointer realising `applyVal P (k + 1) v vs`, when the companions
    satisfy `CloSpecT` at fuel `k` and the oracle at `@"pg_apply_n"` satisfies `ApplyNCoreSpec` at
    fuel `k - 1` (the recursion of an over-application). -/
theorem pg_apply_n_total {R : RtCtx} {P : IProg} {call : CallOracle} {k : Nat}
    {ty16 tyPtr : TypeAttr} {sg : IntegerType.Signedness} {pa : LLVM.PointerType}
    (h16 : ty16.val = .integerType ⟨16, sg⟩) (hptr : tyPtr.val = .llvmPointerType pa)
    (hRar : ∀ g ar, P.arity? g = some ar → R.arity g = ar)
    (har : ∀ g ar, P.arity? g = some ar → ar < 2 ^ 16)
    (hclo : ∀ g, CloSpecT R P call g k) (hrec : ∀ k', k = k' + 1 → ApplyNCoreSpec R P call k')
    {m : MemoryState} {v : IVal} {vs : List IVal} {w : IVal} {c a : Pointer}
    (hinv : HeapInv m) (hc : RObj R m v c.address.toNat) (hargs : ArgsAt R m a.address.toNat vs)
    (hne : vs ≠ []) (hsrc : applyVal P (k + 1) v vs = .ok w) :
    OkOrFail (applyNFnM call ty16 tyPtr
        #[.addr (.val c), .int 64 (.val (BitVec.ofNat 64 vs.length)), .addr (.val a)] m)
      fun r => Extends m r.1 ∧ HeapInv r.1 ∧ ∃ q, r.2 = #[.addr (.val q)] ∧ RObj R r.1 w q.address.toNat := by
  have hAl := hargs.1.lt
  have hlen : (BitVec.ofNat 64 vs.length).toNat = vs.length := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  simp only [applyNFnM, List.toList_toArray]
  rw [hlen]
  have hed := extends_depth m (m.depth + 1)
  refine okOrFail_bind (applyNBody_total h16 hptr hRar har hclo hrec (heapInv_depth hinv _)
    (RObj_mono_ext hed _ _ hc) (argsAt_depth hargs _) hne hsrc) fun ⟨m', r⟩ ⟨he, hinv', q, hr, hq⟩ => ?_
  simp only at hr
  subst hr
  exact okOrFail_ok ⟨(hed.trans he).trans (extends_popFrame _ _), heapInv_popFrame hinv' _, q, rfl,
    RObj_mono_ext (extends_popFrame _ _) _ _ hq⟩

/-- `ApplyNCoreSpec` from the model: an oracle that runs `applyNFnM` at `@"pg_apply_n"`. -/
theorem applyNCoreSpec_of_model {R : RtCtx} {P : IProg} {call call' : CallOracle} {k : Nat}
    {ty16 tyPtr : TypeAttr} {sg : IntegerType.Signedness} {pa : LLVM.PointerType}
    (h16 : ty16.val = .integerType ⟨16, sg⟩) (hptr : tyPtr.val = .llvmPointerType pa)
    (hlink : ∀ args m, call' (sym "pg_apply_n") args m = applyNFnM call ty16 tyPtr args m)
    (hRar : ∀ g ar, P.arity? g = some ar → R.arity g = ar)
    (har : ∀ g ar, P.arity? g = some ar → ar < 2 ^ 16)
    (hclo : ∀ g, CloSpecT R P call g k) (hrec : ∀ k', k = k' + 1 → ApplyNCoreSpec R P call k') :
    ApplyNCoreSpec R P call' k := by
  intro m v vs w c a hinv hc hargs hne hsrc
  rw [hlink]
  exact pg_apply_n_total h16 hptr hRar har hclo hrec hinv hc hargs hne hsrc

/-! ## The wrappers `pg_apply_w<k>` -/

/-- The pointers of a list of runtime values, if all are pointers. -/
def ptrsOf : List RuntimeValue → Option (List Pointer)
  | [] => some []
  | .addr (.val p) :: rs => (ptrsOf rs).map (p :: ·)
  | _ :: _ => none

theorem ptrsOf_map (xs : List Pointer) :
    ptrsOf (xs.map fun p => RuntimeValue.addr (.val p)) = some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ptrsOf, ih]

/-- `pg_apply_w<k>(c, x₁, …, xₖ)` on memory operations (`applyWrapLit k`): one frame deeper, the
    `k` pointers in a stack array, `pg_apply_n(c, k, array)`, the frame popped (it fails for an
    array of `2^64` bytes or more). -/
def applyWrapM (call : CallOracle) (k : Nat) (args : Array RuntimeValue) (m : MemoryState) :
    Interp (MemoryState × Array RuntimeValue) :=
  match args.toList with
  | .addr (.val c) :: rest =>
    match ptrsOf rest with
    | some xs =>
      if xs.length = k ∧ 8 * k < 2 ^ 64 then do
        let (m1, arr) ← ({ m with depth := m.depth + 1 } : MemoryState).alloc (UInt64.ofNat (8 * k))
          (some (m.depth + 1))
        let m2 ← storeWords m1 arr.address.toNat xs
        let (m3, rs) ← call (sym "pg_apply_n")
          #[.addr (.val c), .int 64 (.val (BitVec.ofNat 64 k)), .addr (.val arr)] m2
        let [r] := rs.toList | .fail none
        return (m3.popFrame m.depth, #[r])
      else .fail none
    | none => .fail none
  | _ => .fail none

theorem storeWords_ok : ∀ (qs : List Pointer) (m : MemoryState) (a : Nat),
    LiveHolds m a (8 * qs.length) → a ≠ 0 → ∃ m', storeWords m a qs = .ok m'
  | [], m, _, _, _ => ⟨m, rfl⟩
  | q :: qs, m, a, h, ha => by
    obtain ⟨m1, h1⟩ := llvmStore_ptr_ok (h.sub (Nat.le_refl _) (by simp; omega)) ha q
    have ho1 := (MemoryState.llvmStore_objects h1).1
    obtain ⟨m', h'⟩ := storeWords_ok qs m1 (a + 8) ((h.congr ho1).sub (by omega) (by simp; omega))
      (by omega)
    exact ⟨m', by simp only [storeWords, h1, Interp.bind_ok]; exact h'⟩

/-- The wrapper's array: the stored pointers realise `vs`. -/
theorem wrap_array {R : RtCtx} {m m1 m2 : MemoryState} {vs : List IVal} {xs : List Pointer}
    {arr : Pointer} {fr : Option Nat} (hinv : HeapInv m)
    (hxs : ∀ k (h1 : k < vs.length) (h2 : k < xs.length), RObj R m vs[k] xs[k].address.toNat)
    (hlen : xs.length = vs.length) (hsz : 8 * vs.length < 2 ^ 64)
    (ha : m.alloc (UInt64.ofNat (8 * vs.length)) fr = .ok (m1, arr))
    (hs : storeWords m1 arr.address.toNat xs = .ok m2) :
    Extends m m2 ∧ HeapInv m2 ∧ ArgsAt R m2 arr.address.toNat vs := by
  obtain ⟨he1, hinv1⟩ := extends_alloc hinv ha
  obtain ⟨hm1, hlt, hpast, -⟩ := alloc_ok ha
  have hn : (UInt64.ofNat (8 * vs.length)).toNat = 8 * vs.length := UInt64.toNat_ofNat_of_lt' hsz
  rw [hn] at hlt
  have hlive1 : LiveHolds m1 arr.address.toNat (8 * vs.length) := by
    rw [hm1]
    exact ⟨_, Array.mem_push_self, rfl, Nat.le_refl _, by simp only [hn]; omega,
      by simp only [hn]; omega⟩
  obtain ⟨ho2, hg2, hb2, hw2⟩ := storeWords_spec xs hs (by omega)
  have he2 : Extends m m2 := he1.of_bytes ho2 hg2 fun b hb => hb2 b (by
    obtain ⟨o, -, -, -, h1, h2, h3⟩ := hb; omega) (.inl (by
      obtain ⟨o, ho, -, -, h1, h2, -⟩ := hb; have := hpast o ho; omega))
  have hinv2 : HeapInv m2 := by unfold HeapInv GlobalsInRange; rw [ho2, hg2]; exact hinv1
  refine ⟨he2, hinv2, hlive1.congr ho2, fun k hk => ?_⟩
  refine ⟨xs[k].address.toNat, UInt64.toNat_lt _, fun j hj => hw2 k (by omega) j hj, ?_⟩
  exact RObj_mono_ext he2 _ _ (hxs k hk (by omega))

end PureVeir.Proof
