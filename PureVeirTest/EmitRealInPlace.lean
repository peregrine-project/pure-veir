import PureVeirTest.EmitRealWitness
import PureVeir.Proof.EmitReal.Shared
import PureVeir.Proof.EmitReal.CHeapX

/-!
# An update in place by the count word

The witness `rtX` (`EmitRealWitness.lean`) copies on every update. Here every update of the models,
`lean_array_push`, `fset`, `set`, `fswap`, `swap` and `pop`, works in place when the array is
exclusive, as Lean's runtime does (`lean_ensure_exclusive_array`): the count word `m_rc` of the
array object is `1`, the indices are in bounds (for `push`: the capacity is above the size; for
`pop`: the array is not empty) and the heap object of the array starts at the array's address;
otherwise it copies (`pushW`, `fsetW`, `setW`, `swapWW`, `popW`). `pushIP_spec`, `fsetIP_spec`,
`setIP_spec`, `swapIP_spec`, `popIP_spec`: they meet the models, whose condition `UpdOk` is
`Unreached ∨ ArrShared`: with count `1` the array is not shared (`unreached_of_one`), so the frame
of the stores comes from `Unreached` (`storeWord_ip`, `InPlaceAt.trans`, `inplace_extendsX`).
`rtXIP`: the oracle `rtX` with these entry points; `rtXIP_models`: it meets `RtModelsX`.
-/

open Lean PureVeir.Impure PureVeir.Compiler PureVeir.Proof Veir Veir.Data
open PureVeirTest.RtWitness PureVeirTest.EmitRealWitness

namespace PureVeirTest.EmitRealInPlace

/-- The memory has a live heap object, without a frame, based at `a`, of at least `n` bytes. -/
def baseObj (m : MemoryState) (a n : Nat) : Bool :=
  m.objects.any fun o => o.base.toNat == a && o.live && o.frame == none &&
    decide (a + n ≤ o.base.toNat + o.size) && decide (o.base.toNat + o.size < 2 ^ 64)

theorem baseObj_spec {m : MemoryState} {a n : Nat} (h : baseObj m a n = true) :
    ∃ o ∈ m.objects, o.base.toNat = a ∧ o.live = true ∧ o.frame = none ∧
      a + n ≤ o.base.toNat + o.size ∧ o.base.toNat + o.size < 2 ^ 64 := by
  unfold baseObj at h
  obtain ⟨o, ho, h⟩ := Array.any_eq_true'.mp h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨o, ho, h1, h2, h3, h4, h5⟩

/-- The store of the element word `k` of the array at `a`, in place. -/
def storeIP (m : MemoryState) (a v : Pointer) (k : Nat) :
    Interp (MemoryState × Array RuntimeValue) := do
  let m' ← m.llvmStore (ptrAt (adr a + arrDataOff k)) (.int 64 (.val (BitVec.ofNat 64 (adr v))))
  return (m', #[.addr (.val a)])

/-- `lean_array_fset (own a, b i, own v)`: in place when the count word is `1` (exclusive), the
    index in bounds and the array's heap object based at `a`; else by copy. -/
def fsetIP (args : Array RuntimeValue) (m : MemoryState) :
    Interp (MemoryState × Array RuntimeValue) :=
  match args.toList with
  | [.addr (.val a), .addr (.val i), .addr (.val v)] =>
    if readLE m (adr a) 4 = 1 ∧ decIdx (adr i) < readLE m (adr a + 8) 8 ∧
        baseObj m (adr a) (arrDataOff (decIdx (adr i) + 1)) = true then
      storeIP m a v (decIdx (adr i))
    else fsetW args m
  | _ => .fail none

/-- A four-byte scalar is read back by `readLE`. -/
theorem readLE_scalar4 {m : MemoryState} {a c : Nat} (h : ScalarAt m a 4 c) : readLE m a 4 = c := by
  obtain ⟨hc, -, hb⟩ := h
  rw [readLE_eq 4 a c fun i hi => by
    have := hb i (by simp; exact hi)
    rw [leBytes_getElem] at this; exact this]
  exact Nat.mod_eq_of_lt hc

/-- With count word `1` the array is not shared, so `UpdOk` is `Unreached`. -/
theorem unreached_of_one {R : RtCtx} {E : REnc} {I : IntRep} {T : List Nat} {m : MemoryState}
    {a : Nat} (hc1 : readLE m a 4 = 1) (hu : UpdOk R E I T m a) : Unreached R E I T m a := by
  rcases hu with hu | ⟨c, hsc, hc⟩
  · exact hu
  · exact absurd ((readLE_scalar4 hsc).symm.trans hc1) hc

/-- **The store of an element in place**: in bounds, in a heap object based at the array, for an
    array unreached from `T`: the frame `ExtendsX T`, and the array object with the element set. -/
theorem storeIP_spec (R : RtCtx) (E : REnc) (I : IntRep) {T : List Nat} {m : MemoryState}
    {a v : Pointer} {ps : List Nat} {k : Nat} (hinv : HeapInv m) (hobj : ArrObjAt m (adr a) ps)
    (hk1 : k < ps.length) (hb : baseObj m (adr a) (arrDataOff (k + 1)) = true)
    (hun : Unreached R E I T m (adr a)) :
    OkOrFail (storeIP m a v k) fun r => ExtendsX R E I T m r.1 ∧ HeapInv r.1 ∧
      ∃ p : Pointer, r.2 = #[ptrV p] ∧ ArrObjAt r.1 (adr p) (ps.set k (adr v)) := by
  obtain ⟨hev, h7, h6, hsz, cap, hcap, hcw, hhh, hel⟩ := hobj
  obtain ⟨o, ho, hob, hol, hof, hos, holt⟩ := baseObj_spec hb
  unfold arrDataOff at hos
  have hlive : LiveHolds m (adr a + arrDataOff k) 8 :=
    ⟨o, ho, hol, by unfold arrDataOff; omega, by unfold arrDataOff; omega, holt⟩
  have h0 : adr a + arrDataOff k ≠ 0 := by unfold arrDataOff; omega
  obtain ⟨m', hs⟩ := llvmStore_i64_ok hlive h0 (BitVec.ofNat 64 (adr v))
  unfold storeIP
  rw [hs]
  have hvlt : adr v < 2 ^ 64 := UInt64.toNat_lt _
  have hsb : storeBytes (.int 64 (.val (BitVec.ofNat 64 (adr v)))) = 8 := rfl
  have hpa : (ptrAt (adr a + arrDataOff k)).address.toNat = adr a + arrDataOff k :=
    ptrAt_address (by unfold arrDataOff; omega)
  have hother : ∀ x, x < 2 ^ 64 → (x < adr a + arrDataOff k ∨ adr a + arrDataOff k + 8 ≤ x) →
      m'.byte (UInt64.ofNat x) = m.byte (UInt64.ofNat x) := fun x hx hd =>
    llvmStore_byte_other hs hx (by rw [hsb, hpa]; unfold arrDataOff; omega)
      (by rw [hsb, hpa]; exact hd)
  have hobjs := (MemoryState.llvmStore_objects hs).1
  have hglob := (MemoryState.llvmStore_objects hs).2.1
  -- the store changes only bytes of the array's object
  have hip : InPlaceAt m m' (adr a) := by
    refine ⟨hobjs, fun p s hp => by rw [globalAt_of_objects hobjs hglob p]; exact hp, hglob,
      fun b hb' => ?_⟩
    refine ⟨o, ho, hob, ?_, ?_⟩ <;>
    · apply Classical.byContradiction
      intro hcon
      apply hb'
      have := hother b.toNat (UInt64.toNat_lt _) (by unfold arrDataOff at *; omega)
      simpa using this
  refine .inr ⟨_, rfl, inplace_extendsX hip hun, HeapInv.of_llvmStore hs hinv, a, rfl, ?_⟩
  -- the array object after the store
  have hkeep : ∀ {y n w : Nat}, ScalarAt m y n w →
      (y + n ≤ adr a + arrDataOff k ∨ adr a + arrDataOff k + 8 ≤ y) → ScalarAt m' y n w :=
    fun {y n w} h hd => ScalarAt.of_bytes hobjs h fun j hj => by
      have := h.2.1.lt
      simp only [leBytes_length] at this
      exact hother (y + j) (by omega) (by omega)
  refine ⟨hev, hkeep h7 (.inl (by unfold arrDataOff; omega)),
    hkeep h6 (.inl (by unfold arrDataOff; omega)), ?_, cap, by simpa using hcap,
    hkeep hcw (.inl (by unfold arrDataOff; omega)), hhh.of_llvmStore hs, fun j hj => ?_⟩
  · rw [List.length_set]; exact hkeep hsz (.inl (by unfold arrDataOff; omega))
  · simp only [List.length_set] at hj
    by_cases hjk : j = k
    · subst hjk
      simp only [List.getElem_set_self]
      exact ⟨by simpa using hvlt, (hhh.of_llvmStore hs).sub (by unfold arrDataOff; omega)
        (by simp only [leBytes_length]; unfold arrDataOff at *; omega), fun i hi => by
          simp only [leBytes_length] at hi
          rw [leBytes_getElem]
          exact llvmStore_int_bytes' (by simp) hvlt (by unfold arrDataOff; omega) hs hi⟩
    · rw [List.getElem_set_ne (Ne.symm hjk)]
      refine hkeep (hel j hj) ?_
      unfold arrDataOff
      rcases Nat.lt_or_gt_of_ne hjk with h | h
      · left; omega
      · right; omega

/-- **The in-place `lean_array_fset` meets the model.** -/
theorem fsetIP_spec (R : RtCtx) (E : REnc) (I : IntRep) : ArrFSetX R E I fsetIP := by
  intro i v k m₀ hk T m a ps hinv hobj hu
  simp only [fsetIP, ptrV, Array.toList_append, List.cons_append, List.nil_append]
  obtain ⟨hrw, hps, hlen⟩ := readWords_eq hobj
  rw [readLE_word hobj.2.2.2.1]
  split
  · rename_i hc
    obtain ⟨hc1, hk1, hb⟩ := hc
    have hkk : decIdx (adr i) = k := by
      rcases decIdx_cases hk with h | ⟨h1, -⟩
      · exact h
      · omega
    rw [hkk] at hk1 hb ⊢
    rw [if_pos hk1]
    exact storeIP_spec R E I hinv hobj hk1 hb (unreached_of_one hc1 hu)
  · exact fsetW_spec R E I i v k m₀ hk T m a ps hinv hobj hu

/-- `lean_array_set (own a, b i, own v)`: in place when exclusive and in bounds, else by copy
    (`setW`; out of bounds the array unchanged). -/
def setIP (args : Array RuntimeValue) (m : MemoryState) :
    Interp (MemoryState × Array RuntimeValue) :=
  match args.toList with
  | [.addr (.val a), .addr (.val i), .addr (.val v)] =>
    if readLE m (adr a) 4 = 1 ∧ decIdx (adr i) < readLE m (adr a + 8) 8 ∧
        baseObj m (adr a) (arrDataOff (decIdx (adr i) + 1)) = true then
      storeIP m a v (decIdx (adr i))
    else setW args m
  | _ => .fail none

/-- **The in-place `lean_array_set` meets the model.** -/
theorem setIP_spec (R : RtCtx) (E : REnc) (I : IntRep) : ArrSetX R E I setIP := by
  intro i v k m₀ hk T m a ps hinv hobj hu
  simp only [setIP, ptrV, Array.toList_append, List.cons_append, List.nil_append]
  obtain ⟨hrw, hps, hlen⟩ := readWords_eq hobj
  rw [readLE_word hobj.2.2.2.1]
  split
  · rename_i hc
    obtain ⟨hc1, hk1, hb⟩ := hc
    have hkk : decIdx (adr i) = k := by
      rcases decIdx_cases hk with h | ⟨h1, -⟩
      · exact h
      · omega
    rw [hkk] at hk1 hb ⊢
    exact storeIP_spec R E I hinv hobj hk1 hb (unreached_of_one hc1 hu)
  · exact setW_spec R E I i v k m₀ hk T m a ps hinv hobj hu

/-! ## A word stored in place, `pop` and `swap` in place -/

/-- `m` differs from `m'` at most in bytes of objects based at `a`: in-place changes compose. -/
theorem InPlaceAt.trans {m m₁ m₂ : MemoryState} {a : Nat} (h₁ : InPlaceAt m m₁ a)
    (h₂ : InPlaceAt m₁ m₂ a) : InPlaceAt m m₂ a := by
  refine ⟨h₂.objects.trans h₁.objects, fun p s hp => h₂.globalAt p s (h₁.globalAt p s hp),
    h₂.globals.trans h₁.globals, fun b hb => ?_⟩
  by_cases h : m₁.byte b = m.byte b
  · obtain ⟨o, ho, h1, h2, h3⟩ := h₂.bytes b (by rw [h]; exact hb)
    exact ⟨o, by rw [← h₁.objects]; exact ho, h1, h2, h3⟩
  · exact h₁.bytes b h

/-- **A word stored in place**: in a live heap object based at `a` that holds the eight bytes
    from `a + off`, the store returns, changes only bytes of that object and writes the word. -/
theorem storeWord_ip {m : MemoryState} {a off w : Nat} (hinv : HeapInv m)
    (hb : baseObj m a (off + 8) = true) (h0 : a + off ≠ 0) (hw : w < 2 ^ 64) :
    ∃ m', m.llvmStore (ptrAt (a + off)) (.int 64 (.val (BitVec.ofNat 64 w))) = .ok m' ∧
      InPlaceAt m m' a ∧ HeapInv m' ∧ m'.objects = m.objects ∧ WordAt m' (a + off) w ∧
      ∀ x, x < 2 ^ 64 → (x < a + off ∨ a + off + 8 ≤ x) →
        m'.byte (UInt64.ofNat x) = m.byte (UInt64.ofNat x) := by
  obtain ⟨o, ho, hob, hol, hof, hos, holt⟩ := baseObj_spec hb
  have hlive : LiveHolds m (a + off) 8 := ⟨o, ho, hol, by omega, by omega, holt⟩
  obtain ⟨m', hs⟩ := llvmStore_i64_ok hlive h0 (BitVec.ofNat 64 w)
  have hsb : storeBytes (.int 64 (.val (BitVec.ofNat 64 w))) = 8 := rfl
  have hpa : (ptrAt (a + off)).address.toNat = a + off := ptrAt_address (by omega)
  have hother : ∀ x, x < 2 ^ 64 → (x < a + off ∨ a + off + 8 ≤ x) →
      m'.byte (UInt64.ofNat x) = m.byte (UInt64.ofNat x) := fun x hx hd =>
    llvmStore_byte_other hs hx (by rw [hsb, hpa]; omega) (by rw [hsb, hpa]; exact hd)
  have hobjs := (MemoryState.llvmStore_objects hs).1
  have hglob := (MemoryState.llvmStore_objects hs).2.1
  refine ⟨m', hs, ⟨hobjs, fun p s hp => by rw [globalAt_of_objects hobjs hglob p]; exact hp,
    hglob, fun b hb' => ?_⟩, HeapInv.of_llvmStore hs hinv, hobjs, ?_, hother⟩
  · refine ⟨o, ho, hob, ?_, ?_⟩ <;>
    · apply Classical.byContradiction
      intro hcon
      apply hb'
      have := hother b.toNat (UInt64.toNat_lt _) (by omega)
      simpa using this
  · exact ⟨by simpa using hw, ⟨o, by rw [hobjs]; exact ho, hol, hof, by omega,
      by simp only [leBytes_length]; omega, holt⟩, fun i hi => by
        simp only [leBytes_length] at hi
        rw [leBytes_getElem]
        exact llvmStore_int_bytes' (by simp) hw (by omega) hs hi⟩

/-- `lean_array_pop (own a)`: in place when exclusive and not empty (the size word decremented;
    the runtime also decrements the popped element's count, which no relation reads), else by
    copy (`popW`). -/
def popIP (args : Array RuntimeValue) (m : MemoryState) :
    Interp (MemoryState × Array RuntimeValue) :=
  match args.toList with
  | [.addr (.val a)] =>
    if readLE m (adr a) 4 = 1 ∧ 0 < readLE m (adr a + 8) 8 ∧ baseObj m (adr a) 16 = true then do
      let m' ← m.llvmStore (ptrAt (adr a + 8))
        (.int 64 (.val (BitVec.ofNat 64 (readLE m (adr a + 8) 8 - 1))))
      return (m', #[.addr (.val a)])
    else popW args m
  | _ => .fail none

/-- **The in-place `lean_array_pop` meets the model.** -/
theorem popIP_spec (R : RtCtx) (E : REnc) (I : IntRep) : ArrPopX R E I popIP := by
  intro T m a ps hinv hobj hu
  simp only [popIP, ptrV, Array.toList_append, List.nil_append, List.append_nil]
  obtain ⟨hrw, hps, hlen⟩ := readWords_eq hobj
  have hobj' := hobj
  obtain ⟨hev, h7, h6, hsz, cap, hcap, hcw, hhh, hel⟩ := hobj'
  rw [readLE_word hsz]
  split
  · rename_i hc
    obtain ⟨hc1, hn, hb⟩ := hc
    have hun := unreached_of_one hc1 hu
    have h0 : adr a + 8 ≠ 0 := by omega
    obtain ⟨m', hs, hip, hinv', hobjs, hw, hother⟩ :=
      storeWord_ip (off := 8) (w := ps.length - 1) hinv hb h0 (by omega)
    rw [hs]
    refine .inr ⟨_, rfl, inplace_extendsX hip hun, hinv', a, rfl, ?_⟩
    have hkeep : ∀ {y n w : Nat}, ScalarAt m y n w → (y + n ≤ adr a + 8 ∨ adr a + 16 ≤ y) →
        ScalarAt m' y n w :=
      fun {y n w} h hd => ScalarAt.of_bytes hobjs h fun j hj => by
        have := h.2.1.lt
        simp only [leBytes_length] at this
        exact hother (y + j) (by omega) (by omega)
    refine ⟨hev, hkeep h7 (.inl (by omega)), hkeep h6 (.inl (by omega)), ?_, cap,
      by simp; omega, hkeep hcw (.inr (by omega)), HeapHolds.of_objects hobjs hhh,
      fun j hj => ?_⟩
    · simpa [List.length_dropLast] using hw
    · simp only [List.length_dropLast] at hj
      rw [List.getElem_dropLast]
      exact hkeep (hel j (by omega)) (.inr (by unfold arrDataOff; omega))
  · exact popW_spec R E I T m a ps hinv hobj hu

/-- `lean_array_fswap`, `lean_array_swap (own a, b i, b j)`: in place when exclusive and both
    indices in bounds (two word stores), else by copy (`swapWW`). -/
def swapIP (args : Array RuntimeValue) (m : MemoryState) :
    Interp (MemoryState × Array RuntimeValue) :=
  match args.toList with
  | [.addr (.val a), .addr (.val i), .addr (.val j)] =>
    let k := decIdx (adr i)
    let l := decIdx (adr j)
    let n := readLE m (adr a + 8) 8
    if readLE m (adr a) 4 = 1 ∧ k < n ∧ l < n ∧
        baseObj m (adr a) (arrDataOff (max k l + 1)) = true then do
      let x := readLE m (adr a + arrDataOff k) 8
      let y := readLE m (adr a + arrDataOff l) 8
      let m1 ← m.llvmStore (ptrAt (adr a + arrDataOff k)) (.int 64 (.val (BitVec.ofNat 64 y)))
      let m2 ← m1.llvmStore (ptrAt (adr a + arrDataOff l)) (.int 64 (.val (BitVec.ofNat 64 x)))
      return (m2, #[.addr (.val a)])
    else swapWW args m
  | _ => .fail none

theorem baseObj_mono {m : MemoryState} {a n n' : Nat} (h : baseObj m a n = true) (hn : n' ≤ n) :
    baseObj m a n' = true := by
  obtain ⟨o, ho, h1, h2, h3, h4, h5⟩ := baseObj_spec h
  unfold baseObj
  exact Array.any_eq_true'.mpr ⟨o, ho, by simp [h1, h2, h3]; omega⟩

theorem baseObj_of_objects {m m' : MemoryState} {a n : Nat} (ho : m'.objects = m.objects)
    (h : baseObj m a n = true) : baseObj m' a n = true := by
  unfold baseObj at *; rw [ho]; exact h

/-- **The in-place swap meets the model** (`lean_array_fswap` and `lean_array_swap`). -/
theorem swapIP_spec (R : RtCtx) (E : REnc) (I : IntRep) : ArrSwapX R E I swapIP := by
  intro i j k l m₀ hk hl T m a ps hinv hobj hu
  simp only [swapIP, ptrV, Array.toList_append, List.cons_append, List.nil_append]
  obtain ⟨hrw, hps, hlen⟩ := readWords_eq hobj
  have hobj' := hobj
  obtain ⟨hev, h7, h6, hsz, cap, hcap, hcw, hhh, hel⟩ := hobj'
  rw [readLE_word hsz]
  split
  · rename_i hc
    obtain ⟨hc1, hk1, hl1, hb⟩ := hc
    have hkk : decIdx (adr i) = k := by
      rcases decIdx_cases hk with h | ⟨h1, -⟩
      · exact h
      · omega
    have hll : decIdx (adr j) = l := by
      rcases decIdx_cases hl with h | ⟨h1, -⟩
      · exact h
      · omega
    simp only [hkk, hll] at hk1 hl1 hb ⊢
    have hun := unreached_of_one hc1 hu
    rw [readLE_word (hel k hk1), readLE_word (hel l hl1)]
    have hx : ps[k] < 2 ^ 64 := hps _ (List.getElem_mem hk1)
    have hy : ps[l] < 2 ^ 64 := hps _ (List.getElem_mem hl1)
    obtain ⟨m1, hs1, hip1, hinv1, hobjs1, hw1, hoth1⟩ :=
      storeWord_ip (off := arrDataOff k) (w := ps[l]) hinv
        (baseObj_mono hb (by unfold arrDataOff; omega)) (by unfold arrDataOff; omega) hy
    obtain ⟨m2, hs2, hip2, hinv2, hobjs2, hw2, hoth2⟩ :=
      storeWord_ip (off := arrDataOff l) (w := ps[k]) hinv1
        (baseObj_of_objects hobjs1 (baseObj_mono hb (by unfold arrDataOff; omega)))
        (by unfold arrDataOff; omega) hx
    rw [hs1]
    simp only [Interp.bind_ok]
    rw [hs2]
    refine .inr ⟨_, rfl, inplace_extendsX (InPlaceAt.trans hip1 hip2) hun, hinv2, a, rfl, ?_⟩
    have hobjs : m2.objects = m.objects := hobjs2.trans hobjs1
    have hother : ∀ x, x < 2 ^ 64 → (x < adr a + arrDataOff k ∨ adr a + arrDataOff k + 8 ≤ x) →
        (x < adr a + arrDataOff l ∨ adr a + arrDataOff l + 8 ≤ x) →
        m2.byte (UInt64.ofNat x) = m.byte (UInt64.ofNat x) := fun x hx h1 h2 => by
      rw [hoth2 x hx h2, hoth1 x hx h1]
    have hkeep : ∀ {y n w : Nat}, ScalarAt m y n w → y + n ≤ adr a + 24 → ScalarAt m2 y n w :=
      fun {y n w} h hd => ScalarAt.of_bytes hobjs h fun t ht => by
        have := h.2.1.lt
        simp only [leBytes_length] at this
        exact hother (y + t) (by omega) (.inl (by unfold arrDataOff; omega))
          (.inl (by unfold arrDataOff; omega))
    have hsw : swapW k l ps = (ps.set k ps[l]).set l ps[k] := by
      unfold swapW
      rw [List.getElem?_eq_getElem hk1, List.getElem?_eq_getElem hl1]
    rw [hsw]
    refine ⟨hev, hkeep h7 (by omega), hkeep h6 (by omega), ?_, cap, by simpa using hcap,
      hkeep hcw (by omega), HeapHolds.of_objects hobjs hhh, fun t ht => ?_⟩
    · rw [List.length_set, List.length_set]; exact hkeep hsz (by omega)
    · simp only [List.length_set] at ht
      by_cases htl : t = l
      · subst htl
        simp only [List.getElem_set_self]
        exact hw2
      · rw [List.getElem_set_ne (Ne.symm htl)]
        by_cases htk : t = k
        · subst htk
          simp only [List.getElem_set_self]
          refine ScalarAt.of_bytes hobjs2 hw1 fun u hu => hoth2 _ (by
            have := hw1.2.1.lt; simp only [leBytes_length] at this; omega) ?_
          unfold arrDataOff
          rcases Nat.lt_or_gt_of_ne htl with h | h
          · left; omega
          · right; omega
        · rw [List.getElem_set_ne (Ne.symm htk)]
          refine ScalarAt.of_bytes hobjs (hel t ht) fun u hu => hother _ (by
            have := (hel t ht).2.1.lt; simp only [leBytes_length] at this; omega) ?_ ?_
          · unfold arrDataOff
            rcases Nat.lt_or_gt_of_ne htk with h | h
            · left; omega
            · right; omega
          · unfold arrDataOff
            rcases Nat.lt_or_gt_of_ne htl with h | h
            · left; omega
            · right; omega
  · exact swapWW_spec R E I _ rfl i j k l m₀ hk hl T m a ps hinv hobj hu

/-- `lean_array_push (own a, own v)`: in place when exclusive and the capacity is above the size
    (the element word stored at the size, then the size word incremented), else by copy
    (`pushW`). -/
def pushIP (args : Array RuntimeValue) (m : MemoryState) :
    Interp (MemoryState × Array RuntimeValue) :=
  match args.toList with
  | [.addr (.val a), .addr (.val v)] =>
    let n := readLE m (adr a + 8) 8
    if readLE m (adr a) 4 = 1 ∧ n < readLE m (adr a + 16) 8 ∧
        baseObj m (adr a) (arrDataOff (n + 1)) = true then do
      let m1 ← m.llvmStore (ptrAt (adr a + arrDataOff n)) (.int 64 (.val (BitVec.ofNat 64 (adr v))))
      let m2 ← m1.llvmStore (ptrAt (adr a + 8)) (.int 64 (.val (BitVec.ofNat 64 (n + 1))))
      return (m2, #[.addr (.val a)])
    else pushW args m
  | _ => .fail none

/-- **The in-place `lean_array_push` meets the model.** -/
theorem pushIP_spec (R : RtCtx) (E : REnc) (I : IntRep) : ArrPushX R E I pushIP := by
  intro v T m a ps hinv hobj hu
  simp only [pushIP, ptrV, Array.toList_append, List.cons_append, List.nil_append]
  obtain ⟨hrw, hps, hlen⟩ := readWords_eq hobj
  have hobj' := hobj
  obtain ⟨hev, h7, h6, hsz, cap, hcap, hcw, hhh, hel⟩ := hobj'
  rw [readLE_word hsz, readLE_word hcw]
  split
  · rename_i hc
    obtain ⟨hc1, hn, hb⟩ := hc
    have hun := unreached_of_one hc1 hu
    have hvlt : adr v < 2 ^ 64 := UInt64.toNat_lt _
    obtain ⟨m1, hs1, hip1, hinv1, hobjs1, hw1, hoth1⟩ :=
      storeWord_ip (off := arrDataOff ps.length) (w := adr v) hinv hb
        (by unfold arrDataOff; omega) hvlt
    obtain ⟨m2, hs2, hip2, hinv2, hobjs2, hw2, hoth2⟩ :=
      storeWord_ip (off := 8) (w := ps.length + 1) hinv1
        (baseObj_of_objects hobjs1 (baseObj_mono hb (by unfold arrDataOff; omega)))
        (by omega) (by omega)
    rw [hs1]
    simp only [Interp.bind_ok]
    rw [hs2]
    refine .inr ⟨_, rfl, inplace_extendsX (InPlaceAt.trans hip1 hip2) hun, hinv2, a, rfl, ?_⟩
    have hobjs : m2.objects = m.objects := hobjs2.trans hobjs1
    have hkeep : ∀ {y n w : Nat}, ScalarAt m y n w → y + n ≤ adr a + 8 → ScalarAt m2 y n w :=
      fun {y n w} h hd => ScalarAt.of_bytes hobjs h fun t ht => by
        have := h.2.1.lt
        simp only [leBytes_length] at this
        rw [hoth2 (y + t) (by omega) (.inl (by omega)),
          hoth1 (y + t) (by omega) (.inl (by unfold arrDataOff; omega))]
    have hcw2 : WordAt m2 (adr a + 16) cap := ScalarAt.of_bytes hobjs hcw fun t ht => by
      have := hcw.2.1.lt
      simp only [leBytes_length] at this
      rw [hoth2 (adr a + 16 + t) (by omega) (.inr (by omega)),
        hoth1 (adr a + 16 + t) (by omega) (.inl (by unfold arrDataOff; omega))]
    refine ⟨hev, hkeep h7 (by omega), hkeep h6 (by omega), by simpa using hw2, cap,
      by simp; omega, hcw2, HeapHolds.of_objects hobjs hhh, fun j hj => ?_⟩
    simp only [List.length_append, List.length_cons, List.length_nil] at hj
    by_cases hjn : j = ps.length
    · subst hjn
      simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem_cons_zero]
      exact ScalarAt.of_bytes hobjs2 hw1 fun t ht => by
        have := hw1.2.1.lt
        simp only [leBytes_length] at this
        exact hoth2 _ (by omega) (.inr (by unfold arrDataOff; omega))
    · have hj' : j < ps.length := by omega
      rw [List.getElem_append_left hj']
      exact ScalarAt.of_bytes hobjs (hel j hj') fun t ht => by
        have := (hel j hj').2.1.lt
        simp only [leBytes_length] at this
        rw [hoth2 _ (by omega) (.inr (by unfold arrDataOff; omega)),
          hoth1 _ (by omega) (.inl (by unfold arrDataOff; omega))]
  · exact pushW_spec R E I v T m a ps hinv hobj hu

/-! ## The oracle -/

/-- The in-place entry points, by symbol. -/
def ipTable : List (ByteArray × (Array RuntimeValue → MemoryState →
    Interp (MemoryState × Array RuntimeValue))) :=
  [(sym "lean_array_push", pushIP), (sym "lean_array_fset", fsetIP), (sym "lean_array_set", setIP),
   (sym "lean_array_fswap", swapIP), (sym "lean_array_swap", swapIP),
   (sym "lean_array_pop", popIP)]

/-- `rtX` with the in-place updates `lean_array_push`, `fset`, `set`, `fswap`, `swap`, `pop`. -/
def rtXIP : CallOracle := fun s => (ipTable.lookup s).getD (rtX s)

theorem rtXIP_eq {s : String} (hs : ipTable.lookup (sym s) = none) : rtXIP (sym s) = rtX (sym s) := by
  simp only [rtXIP, hs, Option.getD_none]

theorem rtXIP_ip {s : String} {f : Array RuntimeValue → MemoryState →
    Interp (MemoryState × Array RuntimeValue)} (hs : ipTable.lookup (sym s) = some f) :
    rtXIP (sym s) = f := by
  simp only [rtXIP, hs, Option.getD_some]

/-- **The oracle with the in-place updates meets the models.** -/
theorem rtXIP_models (R : RtCtx) (E : REnc) : RtModelsX R E intSmall rtXIP where
  arrFSet := by rw [rtXIP_ip (f := fsetIP) rfl]; exact fsetIP_spec R E intSmall
  arrSet := by rw [rtXIP_ip (f := setIP) rfl]; exact setIP_spec R E intSmall
  arrFSwap := by rw [rtXIP_ip (f := swapIP) rfl]; exact swapIP_spec R E intSmall
  arrSwap := by rw [rtXIP_ip (f := swapIP) rfl]; exact swapIP_spec R E intSmall
  arrPop := by rw [rtXIP_ip (f := popIP) rfl]; exact popIP_spec R E intSmall
  arrSize := by rw [rtXIP_eq (by decide)]; exact (rtX_models R E).arrSize
  arrFGet := by rw [rtXIP_eq (by decide)]; exact (rtX_models R E).arrFGet
  arrGet := by rw [rtXIP_eq (by decide)]; exact (rtX_models R E).arrGet
  arrPush := by rw [rtXIP_ip (f := pushIP) rfl]; exact pushIP_spec R E intSmall
  arrEmpty := by rw [rtXIP_eq (by decide)]; exact (rtX_models R E).arrEmpty
  arrRepl := by rw [rtXIP_eq (by decide)]; exact (rtX_models R E).arrRepl
  intOfNat := by rw [rtXIP_eq (by decide)]; exact (rtX_models R E).intOfNat
  intNegSucc := by rw [rtXIP_eq (by decide)]; exact (rtX_models R E).intNegSucc
  intAdd := by rw [rtXIP_eq (by decide)]; exact (rtX_models R E).intAdd
  intSub := by rw [rtXIP_eq (by decide)]; exact (rtX_models R E).intSub
  intMul := by rw [rtXIP_eq (by decide)]; exact (rtX_models R E).intMul
  intNeg := by rw [rtXIP_eq (by decide)]; exact (rtX_models R E).intNeg
  intEDiv := by rw [rtXIP_eq (by decide)]; exact (rtX_models R E).intEDiv
  intEMod := by rw [rtXIP_eq (by decide)]; exact (rtX_models R E).intEMod
  intTDiv := by rw [rtXIP_eq (by decide)]; exact (rtX_models R E).intTDiv
  intTMod := by rw [rtXIP_eq (by decide)]; exact (rtX_models R E).intTMod
  intDivExact := by rw [rtXIP_eq (by decide)]; exact (rtX_models R E).intDivExact
  intDecEq := by rw [rtXIP_eq (by decide)]; exact (rtX_models R E).intDecEq
  intDecLt := by rw [rtXIP_eq (by decide)]; exact (rtX_models R E).intDecLt
  intDecLe := by rw [rtXIP_eq (by decide)]; exact (rtX_models R E).intDecLe
  intDecNonneg := by rw [rtXIP_eq (by decide)]; exact (rtX_models R E).intDecNonneg
  intNatAbs := by rw [rtXIP_eq (by decide)]; exact (rtX_models R E).intNatAbs

/-! ## A counted heap with an array entry -/

/-- **A counted heap with an array entry**: the memory after `lean_mk_empty_array_with_capacity`
    (the witness `mkEmptyW`) with the new array object as its one counted entry (count `0`, no
    reference held). -/
theorem cheapX_mkEmpty {m : MemoryState} (hinv : HeapInv m)
    {r : MemoryState × Array RuntimeValue} (h : mkObj3 m arrTag 0 0 = .ok r) :
    ∃ p : Pointer, r.2 = #[.addr (.val p)] ∧
      CHeapX [⟨adr p, [], m.objects.size, 24⟩] r.1 [⟨adr p, [], m.objects.size, 24⟩] [] := by
  obtain ⟨m1, p, ha, hr2, hobj⟩ := mkObj3_objects h
  obtain ⟨hm1, hlt, hpast, -, -⟩ := alloc_ok ha
  have hspec := mkObj3_spec (t := arrTag) (w1 := 0) (w2 := 0) hinv (by decide) (by decide) (by decide)
  rw [h] at hspec
  rcases hspec with ⟨e, he⟩ | ⟨r', hr', hra, p', hp', hhd, hho, hsz, hcap⟩
  · cases he
  cases hr'
  rw [hr2] at hp'
  simp only [Array.mk.injEq, List.cons.injEq, RuntimeValue.addr.injEq, LLVM.Ptr.val.injEq,
    and_true] at hp'
  subst hp'
  have h24 : (UInt64.ofNat 24).toNat = 24 := rfl
  have hoi : r.1.objects[m.objects.size]? =
      some ({ base := p.address, size := 24, frame := none } : MemoryObject) := by
    rw [hobj, hm1, h24]; simp
  have hexcl : ∀ (j : Nat) (o : MemoryObject), r.1.objects[j]? = some o → j ≠ m.objects.size →
      0 < o.size → o.base.toNat + o.size ≤ adr p ∨ adr p + 24 ≤ o.base.toNat := by
    intro j o hj hji _
    rw [hobj, hm1] at hj
    simp only at hj
    have hjl : j < m.objects.size := by
      rcases Nat.lt_or_ge j m.objects.size with hl | hl
      · exact hl
      · rcases Nat.lt_or_ge j (m.objects.size + 1) with hl' | hl'
        · exact absurd (by omega) hji
        · rw [Array.getElem?_eq_none (by simp; omega)] at hj; cases hj
    rw [Array.getElem?_push_lt hjl] at hj
    have hmem : o ∈ m.objects := by rw [← Option.some.inj hj]; exact Array.getElem_mem hjl
    have := hpast o hmem
    left; show o.base.toNat + o.size ≤ p.address.toNat; omega
  have hcarr : CArr r.1 ⟨adr p, [], m.objects.size, 24⟩ 0 := by
    refine ⟨?_, ⟨_, hoi, rfl, rfl, rfl, rfl, by simp only [h24] at hlt; exact hlt⟩, ?_,
      BytesVal.of_scalarAt hhd.count_zero,
      ⟨hhd.2.2.2, tagByte hhd, otherByte hhd, hsz, 0, Nat.le_refl _, hcap, hho,
        fun k hk => absurd hk (Nat.not_lt_zero _)⟩, fun cap hc => ?_, hexcl⟩
    · exact heapHolds_ne_zero hra.heap hho (by omega)
    · intro j o hj hb hf hl hs
      apply Classical.byContradiction
      intro hne
      have := hexcl j o hj hne hs
      dsimp only at hb; omega
    · have := PtrAt.unique hc hcap
      subst this
      simp [arrDataOff]
  refine ⟨p, hr2, ⟨⟨by simp, by simp, by simp⟩, by simp, by simp, ?_, by simp, ?_⟩⟩
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    subst he
    have : refs [⟨adr p, [], m.objects.size, 24⟩] [] (adr p) = 0 := by simp [refs]
    rw [this]
    exact .inr (.inr hcarr)
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    subst he
    exact ⟨_, hoi, rfl, rfl⟩

end PureVeirTest.EmitRealInPlace
