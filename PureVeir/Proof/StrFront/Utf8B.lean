module

public import PureVeir.Proof.StrFront.Utf8
import all PureVeir.Compiler.StrSrc
import all Init.Prelude
import all Init.Data.String.Basic
import all Init.Data.String.Decode
import all Init.Data.String.Modify
import all Init.Data.String.Compare
import all Init.Data.String.Pattern.Memcmp
import all Init.Data.ByteArray.Lex

/-!
# More of Lean's operations on strings, on the bytes

The operations that the slices of Lean's library use: `extract` between valid positions, the byte at a position, `Pos.set`, the
comparison of two parts (`memcmpStr`), and `String.compare`.
-/

@[expose] public section

namespace PureVeir.Proof.StrFront

open PureVeir.Compiler

theorem ext_bytes (b : ByteArray) (i j : Nat) :
    (b.extract i j).data.toList.map (·.toNat) = slN (b.data.toList.map (·.toNat)) i j := by
  simp [slN, List.extract_eq_take_drop]

/-- **`String.extract`** between valid positions. -/
theorem posExtract_bytes {s : String} (b e : s.Pos) :
    bytesS (String.extract b e) = slN (bytesS s) b.offset.byteIdx e.offset.byteIdx := by
  rw [bytesS, String.toByteArray_extract, ext_bytes]; rfl

/-- **`String.getUTF8Byte`**. -/
theorem byte_bytes {s : String} {p : String.Pos.Raw} (h : p < s.rawEndPos) : (s.getUTF8Byte p h).toNat = atN (bytesS s) p.byteIdx := by
  have h' : p.byteIdx < s.toByteArray.data.toList.length := h
  rw [atN, bytesS, List.getElem?_map, List.getElem?_eq_getElem h']; rfl

/-! ## `Pos.set` -/

/-- The bytes with the character `c` at the position `p`. -/
def setN (bs : List Nat) (p c : Nat) : List Nat := bs.take p ++ encN c ++ bs.drop (p + widN bs p)

theorem set_one {bs : List Nat} {p : Nat} (h : p < bs.length) (c : Nat) : bs.set p c = bs.take p ++ [c] ++ bs.drop (p + 1) := by
  rw [List.set_eq_take_append_cons_drop, ite_eq_left h, List.append_assoc]; rfl

theorem pos_lt {s : String} {p : Nat} (h : (⟨p⟩ : String.Pos.Raw).IsValid s) (h' : (⟨⟨p⟩, h⟩ : s.Pos) ≠ s.endPos) :
    p < (bytesS s).length := by
  have := String.Pos.byteIdx_lt_utf8ByteSize ⟨⟨p⟩, h⟩ h'
  rw [bytesS_size] at this; exact this

theorem encN_one {c : Char} (h : c.utf8Size = 1) : c.toNat < 128 := by
  have := encN_len c
  rw [h] at this
  unfold encN at this
  split at this
  · assumption
  · repeat' split at this
    all_goals simp at this

theorem bytesS_singleton (c : Char) : bytesS (String.singleton c) = encN c.toNat := by
  rw [bytesS, String.toByteArray_singleton, bytes_flat]; simp [flat]

/-- **`String.Pos.set`**. -/
theorem posSet_bytes {s : String} {p : Nat} (h : (⟨p⟩ : String.Pos.Raw).IsValid s) (h' : (⟨⟨p⟩, h⟩ : s.Pos) ≠ s.endPos) (c : Char) :
    bytesS (String.Pos.set ⟨⟨p⟩, h⟩ c h') = setN (bytesS s) p c.toNat := by
  have hw : (String.Pos.get ⟨⟨p⟩, h⟩ h').utf8Size = widN (bytesS s) p := by
    have h1 := posNext_bytes h h'
    rw [String.Pos.byteIdx_offset_next] at h1
    exact Nat.add_left_cancel h1
  unfold String.Pos.set
  split
  · rename_i hc
    have h1 := encN_one hc.1
    have h2 : widN (bytesS s) p = 1 := by rw [← hw, ← String.Pos.utf8ByteSize_byte]; exact hc.2
    rw [setN, h2, encN, ite_eq_left h1, ← set_one (pos_lt h h')]
    have hl : p < s.toByteArray.data.size := by
      have := pos_lt h h'
      rwa [bytesS, List.length_map, Array.length_toList] at this
    show ((s.toByteArray.data.set p c.toUInt8 hl).toList).map _ = _
    rw [Array.toList_set, List.map_set, bytesS]
    congr 1
    show c.toNat % 256 = _
    omega
  · rw [bytesS_append, bytesS_append, bytesS_singleton, setN]
    congr 1
    · congr 1
      rw [bytesS, String.Slice.toByteArray_copy, ext_bytes, slN]
      show ((bytesS s).drop 0).take (0 + p - 0) = _
      simp
    · rw [bytesS, String.Slice.toByteArray_copy, ext_bytes, slN]
      show ((bytesS s).drop (0 + (String.Pos.next ⟨⟨p⟩, h⟩ h').offset.byteIdx)).take _ = _
      rw [posNext_bytes, Nat.zero_add]
      apply List.take_of_length_le
      have e1 : (s.sliceFrom (String.Pos.next ⟨⟨p⟩, h⟩ h')).startInclusive.offset.byteIdx = p + widN (bytesS s) p := by
        show 0 + (String.Pos.next ⟨⟨p⟩, h⟩ h').offset.byteIdx = _
        rw [posNext_bytes, Nat.zero_add]
      have e2 : (s.sliceFrom (String.Pos.next ⟨⟨p⟩, h⟩ h')).endExclusive.offset.byteIdx = (bytesS s).length := by
        rw [← bytesS_size]; rfl
      rw [e1, e2, List.length_drop]
      exact Nat.le_refl _

/-! ## Comparisons -/

theorem cmp_list : ∀ l l' : List UInt8, List.compareLex compare l l' =
    if l.map (·.toNat) < l'.map (·.toNat) then .lt else if l'.map (·.toNat) < l.map (·.toNat) then .gt else .eq
  | [], [] => by simp
  | [], _ :: _ => by simp [List.compareLex]
  | _ :: _, [] => by simp [List.compareLex]
  | a :: l, b :: l' => by
    rw [List.compareLex_cons_cons, cmp_list l l']
    simp only [List.map_cons, List.cons_lt_cons_iff]
    show (compareOfLessAndEq a b).then _ = _
    unfold compareOfLessAndEq
    generalize l.map (·.toNat) = m
    generalize l'.map (·.toNat) = m'
    by_cases h : a < b
    · have hP : a.toNat < b.toNat ∨ a.toNat = b.toNat ∧ m < m' := .inl (UInt8.lt_iff_toNat_lt.1 h)
      rw [ite_eq_left h, ite_eq_left hP]; rfl
    · have h1 : ¬ a.toNat < b.toNat := fun h' => h (UInt8.lt_iff_toNat_lt.2 h')
      rw [ite_eq_right h]
      by_cases e : a = b
      · subst e
        simp
      · have h2 : a.toNat ≠ b.toNat := fun h' => e (UInt8.toNat_inj.1 h')
        have hP : ¬ (a.toNat < b.toNat ∨ a.toNat = b.toNat ∧ m < m') := fun h => h.elim h1 fun h => h2 h.1
        have hP' : b.toNat < a.toNat ∨ b.toNat = a.toNat ∧ m' < m := .inl (by omega)
        rw [ite_eq_right e, ite_eq_right hP, ite_eq_left hP']; rfl

/-- **`String.compare`**. -/
theorem compare_bytes (s t : String) : String.compare s t =
    if bytesS s < bytesS t then .lt else if bytesS t < bytesS s then .gt else .eq := by
  show Array.compareLex compare s.toByteArray.data t.toByteArray.data = _
  rw [Array.compareLex_eq_compareLex_toList, cmp_list]; rfl

theorem slN_cons {bs : List Nat} {i j : Nat} (h : i < j) (hj : j ≤ bs.length) : slN bs i j = atN bs i :: slN bs (i + 1) j := by
  rw [slN, List.drop_eq_getElem_cons (by omega), show j - i = (j - (i + 1)) + 1 by omega, List.take_succ_cons, slN, atN,
    List.getElem?_eq_getElem (by omega)]; rfl

open String.Slice.Pattern.Internal in
private theorem memcmp_go {l r : String} {a b : String.Pos.Raw} {n : Nat} (h1 : a.increaseBy n ≤ l.rawEndPos)
    (h2 : b.increaseBy n ≤ r.rawEndPos) : ∀ k i, n - i = k → i ≤ n → (memcmpStrCompare.go l r a b n h1 h2 i = .eq ↔
      slN (bytesS l) (a.byteIdx + i) (a.byteIdx + n) = slN (bytesS r) (b.byteIdx + i) (b.byteIdx + n)) := by
  have e1 : a.byteIdx + n ≤ (bytesS l).length := by rw [← bytesS_size]; exact h1
  have e2 : b.byteIdx + n ≤ (bytesS r).length := by rw [← bytesS_size]; exact h2
  intro k
  induction k with
  | zero =>
    intro i hk hi
    rw [memcmpStrCompare.go.eq_def, dite_eq_right (by omega)]
    obtain rfl : i = n := by omega
    simp [slN]
  | succ k ih =>
    intro i hk hi
    rw [memcmpStrCompare.go.eq_def, dite_eq_left (by omega), slN_cons (i := a.byteIdx + i) (by omega) e1,
      slN_cons (i := b.byteIdx + i) (by omega) e2, List.cons.injEq]
    simp only
    rw [Ordering.then_eq_eq, ih (i + 1) (by omega) (by omega)]
    refine and_congr ?_ Iff.rfl
    rw [Std.compare_eq_iff_eq, ← UInt8.toNat_inj, byte_bytes, byte_bytes]; exact Iff.rfl

/-- **`memcmpStr`**: the comparison of two parts of the same length. -/
theorem memcmp_bytes {l r : String} {a b : String.Pos.Raw} {n : Nat} (h1 : a.increaseBy n ≤ l.rawEndPos)
    (h2 : b.increaseBy n ≤ r.rawEndPos) : String.Slice.Pattern.Internal.memcmpStr l r a b n h1 h2 =
      (slN (bytesS l) a.byteIdx (a.byteIdx + n) == slN (bytesS r) b.byteIdx (b.byteIdx + n)) := by
  have := memcmp_go h1 h2 _ 0 rfl (Nat.zero_le _)
  rw [Bool.eq_iff_iff, beq_iff_eq]
  show (String.Slice.Pattern.Internal.memcmpStrCompare.go l r a b n h1 h2 0 == .eq) = true ↔ _
  rw [beq_iff_eq]; exact this

end PureVeir.Proof.StrFront
