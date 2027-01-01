module

public import PureVeir.Compiler.StrSrc
import all PureVeir.Compiler.StrSrc
import all Init.Prelude
import all Init.Data.String.Basic
import all Init.Data.String.Decode
import all Init.Data.String.Compare
import all Init.Data.ByteArray.Lex
import all Init.Data.Repr

/-!
# Lean's operations on strings, on the bytes of the string

`bytesS s`: the UTF-8 bytes of `s` as numbers. For each operation of Lean on strings there is a function on lists of numbers
and the theorem that it gives the same result: `getN`, `widN`, `exN`, `lenN`, `reprN`, `ltN`. The functions on lists are the
meaning of the code in `Compiler/StrSrc.lean`; this file has no program.
-/

@[expose] public section

namespace PureVeir.Proof.StrFront

open PureVeir.Compiler

/-! ## The bytes -/

/-- The UTF-8 bytes of a character. -/
def encN (c : Nat) : List Nat :=
  if c < 128 then [c]
  else if c < 2048 then [192 + c / 64, 128 + c % 64]
  else if c < 65536 then [224 + c / 4096, 128 + c / 64 % 64, 128 + c % 64]
  else [240 + c / 262144, 128 + c / 4096 % 64, 128 + c / 64 % 64, 128 + c % 64]

def flat (cs : List Char) : List Nat := cs.flatMap fun c => encN c.toNat
def bytesS (s : String) : List Nat := s.toByteArray.data.toList.map (·.toNat)

theorem char_lt (c : Char) : c.toNat < 1114112 := by
  have := c.valid
  simp only [UInt32.isValidChar, Nat.isValidChar] at this
  show c.val.toNat < _
  omega

theorem encN_char (c : Char) : (String.utf8EncodeChar c).map (·.toNat) = encN c.toNat := by
  have h := char_lt c
  have h' : c.val.toNat = c.toNat := rfl
  unfold String.utf8EncodeChar encN
  simp only [h']
  generalize c.toNat = n at *
  repeat' split
  all_goals first
    | (exfalso; omega)
    | (simp only [List.map_cons, List.map_nil, UInt8.toNat_ofNat', List.cons.injEq, and_true]; omega)

theorem bytes_flat (cs : List Char) : cs.utf8Encode.data.toList.map (·.toNat) = flat cs := by
  simp only [List.utf8Encode, flat, List.map_flatMap, encN_char]

theorem bytesS_eq (s : String) : bytesS s = flat s.toList := by
  rw [bytesS, ← String.utf8Encode_toList, bytes_flat]

theorem bytesS_ofList (cs : List Char) : bytesS (String.ofList cs) = flat cs := bytes_flat cs

theorem flat_cons (c : Char) (cs : List Char) : flat (c :: cs) = encN c.toNat ++ flat cs := by simp [flat]
theorem flat_append (cs ds : List Char) : flat (cs ++ ds) = flat cs ++ flat ds := by simp [flat]

theorem bytesS_append (s t : String) : bytesS (s ++ t) = bytesS s ++ bytesS t := by
  simp [bytesS, String.toByteArray_append]
theorem bytesS_push (s : String) (c : Char) : bytesS (s.push c) = bytesS s ++ encN c.toNat := by
  rw [bytesS_eq, bytesS_eq, String.toList_push, flat_append]; simp [flat]
theorem bytesS_size (s : String) : s.utf8ByteSize = (bytesS s).length := by
  rw [bytesS, List.length_map, Array.length_toList]; rfl

theorem toNat_inj : ∀ {l l' : List UInt8}, l.map (·.toNat) = l'.map (·.toNat) → l = l'
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: l, b :: l', h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [UInt8.toNat_inj.1 h.1, toNat_inj h.2]

theorem bytesS_inj {s t : String} (h : bytesS s = bytesS t) : s = t := by
  apply String.toByteArray_inj.1
  have := toNat_inj h
  cases hs : s.toByteArray with | mk a =>
  cases ht : t.toByteArray with | mk b =>
  rw [hs, ht] at this
  cases a; cases b
  simp only at this
  rw [this]

theorem bytesS_beq (s t : String) : (s == t) = (bytesS s == bytesS t) := by
  by_cases h : s = t
  · subst h; simp
  · rw [beq_eq_false_iff_ne.2 h, beq_eq_false_iff_ne.2 fun h' => h (bytesS_inj h')]

theorem encN_len (c : Char) : (encN c.toNat).length = c.utf8Size := by
  rw [← encN_char, List.length_map, String.length_utf8EncodeChar]

/-! ## The first byte and the others -/

/-- The byte `i`, or `0`. -/
def atN (bs : List Nat) (i : Nat) : Nat := bs[i]?.getD 0

theorem atN_right {l l' : List Nat} {i : Nat} (h : l.length ≤ i) : atN (l ++ l') i = atN l' (i - l.length) := by
  rw [atN, atN, List.getElem?_append_right h]
theorem atN_left {l l' : List Nat} {i : Nat} (h : i < l.length) : atN (l ++ l') i = atN l i := by
  rw [atN, atN, List.getElem?_append_left h]

theorem encN_pos (c : Nat) : 0 < (encN c).length := by unfold encN; split <;> (try split) <;> (try split) <;> simp

/-- The bytes after the first one are between `128` and `191`. -/
theorem encN_tail {c i : Nat} (h0 : 0 < i) (h : i < (encN c).length) : 128 ≤ atN (encN c) i ∧ atN (encN c) i < 192 := by
  unfold encN at h ⊢
  split at h
  · simp only [List.length_cons, List.length_nil] at h; omega
  · rename_i h1
    rw [ite_eq_right h1]
    split at h
    · rename_i h2
      rw [ite_eq_left h2]
      simp only [List.length_cons, List.length_nil] at h
      obtain rfl : i = 1 := by omega
      simp only [atN, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]; omega
    · rename_i h2
      rw [ite_eq_right h2]
      split at h
      · rename_i h3
        rw [ite_eq_left h3]
        simp only [List.length_cons, List.length_nil] at h
        have : i = 1 ∨ i = 2 := by omega
        rcases this with rfl | rfl <;>
          simp only [atN, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some] <;> omega
      · rename_i h3
        rw [ite_eq_right h3]
        simp only [List.length_cons, List.length_nil] at h
        have : i = 1 ∨ i = 2 ∨ i = 3 := by omega
        rcases this with rfl | rfl | rfl <;>
          simp only [atN, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some] <;> omega

theorem encN_head {c : Nat} : atN (encN c) 0 < 128 ∨ 192 ≤ atN (encN c) 0 := by
  unfold encN atN
  split <;> (try split) <;> (try split) <;> simp only [List.getElem?_cons_zero, Option.getD_some] <;> omega

/-! ## `get` and `next` -/

/-- The character at the position `p`, `'A'` at a position that is not valid. -/
def getN (bs : List Nat) (p : Nat) : Nat :=
  if p < bs.length then
    if atN bs p < 128 then atN bs p
    else if atN bs p < 192 then 65
    else if atN bs p < 224 then atN bs p % 32 * 64 + atN bs (p + 1) % 64
    else if atN bs p < 240 then (atN bs p % 16 * 64 + atN bs (p + 1) % 64) * 64 + atN bs (p + 2) % 64
    else ((atN bs p % 8 * 64 + atN bs (p + 1) % 64) * 64 + atN bs (p + 2) % 64) * 64 + atN bs (p + 3) % 64
  else 65

/-- The number of bytes from the position `p` to the next one. -/
def widN (bs : List Nat) (p : Nat) : Nat :=
  if p < bs.length then
    if atN bs p < 192 then 1 else if atN bs p < 224 then 2 else if atN bs p < 240 then 3 else 4
  else 1

theorem getN_head (c : Char) (l : List Nat) : getN (encN c.toNat ++ l) 0 = c.toNat := by
  have hc := char_lt c
  generalize c.toNat = c at *
  unfold getN
  rw [ite_eq_left (by have := encN_pos c; simp only [List.length_append]; omega)]
  unfold encN atN
  split
  · simp only [List.cons_append, List.nil_append, List.getElem?_cons_zero, Option.getD_some]
    rw [ite_eq_left (by omega)]
  · split
    · simp only [List.cons_append, List.nil_append, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Nat.zero_add]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]; omega
    · split
      · simp only [List.cons_append, List.nil_append, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Nat.zero_add]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]; omega
      · simp only [List.cons_append, List.nil_append, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Nat.zero_add]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; omega

theorem widN_head (c : Char) (l : List Nat) : widN (encN c.toNat ++ l) 0 = (encN c.toNat).length := by
  have hc := char_lt c
  generalize c.toNat = c at *
  unfold widN
  rw [ite_eq_left (by have := encN_pos c; simp only [List.length_append]; omega)]
  unfold encN atN
  split
  · simp only [List.cons_append, List.nil_append, List.getElem?_cons_zero, Option.getD_some, List.length_cons, List.length_nil]
    rw [ite_eq_left (by omega)]
  · split
    · simp only [List.cons_append, List.nil_append, List.getElem?_cons_zero, Option.getD_some, List.length_cons, List.length_nil]
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    · split
      · simp only [List.cons_append, List.nil_append, List.getElem?_cons_zero, Option.getD_some, List.length_cons, List.length_nil]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      · simp only [List.cons_append, List.nil_append, List.getElem?_cons_zero, Option.getD_some, List.length_cons, List.length_nil]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

theorem getN_right {l l' : List Nat} {p : Nat} (h : l.length ≤ p) : getN (l ++ l') p = getN l' (p - l.length) := by
  unfold getN
  rw [atN_right h, atN_right (i := p + 1) (by omega), atN_right (i := p + 2) (by omega), atN_right (i := p + 3) (by omega),
    show p + 1 - l.length = p - l.length + 1 by omega, show p + 2 - l.length = p - l.length + 2 by omega,
    show p + 3 - l.length = p - l.length + 3 by omega]
  simp only [List.length_append, show (p < l.length + l'.length) = (p - l.length < l'.length) from propext (by omega)]

theorem getN_mid {c : Char} {l : List Nat} {p : Nat} (h0 : 0 < p) (h : p < (encN c.toNat).length) :
    getN (encN c.toNat ++ l) p = 65 := by
  have := encN_tail h0 h
  unfold getN
  rw [atN_left h, ite_eq_left (by simp only [List.length_append]; omega), ite_eq_right (by omega), ite_eq_left (by omega)]

theorem widN_right {l l' : List Nat} {p : Nat} (h : l.length ≤ p) : widN (l ++ l') p = widN l' (p - l.length) := by
  unfold widN
  rw [atN_right h]
  simp only [List.length_append, show (p < l.length + l'.length) = (p - l.length < l'.length) from propext (by omega)]

theorem widN_mid {c : Char} {l : List Nat} {p : Nat} (h0 : 0 < p) (h : p < (encN c.toNat).length) :
    widN (encN c.toNat ++ l) p = 1 := by
  have := encN_tail h0 h
  unfold widN
  rw [atN_left h, ite_eq_left (by simp only [List.length_append]; omega), ite_eq_left (by omega)]

open String.Pos.Raw in
theorem getAux_past : ∀ (cs : List Char) (i p : Nat), p < i → utf8GetAux cs ⟨i⟩ ⟨p⟩ = 'A'
  | [], _, _, _ => rfl
  | c :: cs, i, p, h => by
    rw [utf8GetAux, ite_eq_right (by simp only [String.Pos.Raw.mk.injEq]; omega)]
    exact getAux_past cs (i + c.utf8Size) p (by omega)

open String.Pos.Raw in
theorem getAux_eq : ∀ (cs : List Char) (i p : Nat), i ≤ p → (utf8GetAux cs ⟨i⟩ ⟨p⟩).toNat = getN (flat cs) (p - i) ∧
    (utf8GetAux cs ⟨i⟩ ⟨p⟩).utf8Size = widN (flat cs) (p - i)
  | [], _, _, _ => by constructor <;> rfl
  | c :: cs, i, p, h => by
    have hl := encN_len c
    rw [utf8GetAux, flat_cons]
    by_cases hp : i = p
    · subst hp
      rw [ite_eq_left rfl, Nat.sub_self, getN_head, widN_head, hl]; exact ⟨rfl, rfl⟩
    · rw [ite_eq_right (by simp only [String.Pos.Raw.mk.injEq]; omega)]
      show (utf8GetAux cs ⟨i + c.utf8Size⟩ ⟨p⟩).toNat = _ ∧ (utf8GetAux cs ⟨i + c.utf8Size⟩ ⟨p⟩).utf8Size = _
      by_cases h' : i + c.utf8Size ≤ p
      · rw [getN_right (by omega), widN_right (by omega), hl, show p - i - c.utf8Size = p - (i + c.utf8Size) by omega]
        exact getAux_eq cs _ p h'
      · rw [getAux_past _ _ _ (by omega), getN_mid (by omega) (by omega), widN_mid (by omega) (by omega)]; exact ⟨rfl, rfl⟩

/-- **`String.Pos.Raw.get`** on the bytes. -/
theorem get_bytes (s : String) (p : Nat) : (String.Pos.Raw.get s ⟨p⟩).toNat = getN (bytesS s) p := by
  rw [bytesS_eq]; exact (getAux_eq s.toList 0 p (Nat.zero_le _)).1
/-- **`String.Pos.Raw.next`** on the bytes. -/
theorem next_bytes (s : String) (p : Nat) : (String.Pos.Raw.next s ⟨p⟩).byteIdx = p + widN (bytesS s) p := by
  rw [bytesS_eq]
  show p + (String.Pos.Raw.get s ⟨p⟩).utf8Size = _
  rw [show (String.Pos.Raw.get s ⟨p⟩).utf8Size = _ from (getAux_eq s.toList 0 p (Nat.zero_le _)).2]; rfl

theorem atEnd_bytes (s : String) (p : Nat) : String.Pos.Raw.atEnd s ⟨p⟩ = decide ((bytesS s).length ≤ p) := by
  rw [← bytesS_size]; rfl

/-! ## `decodeChar` and `Pos.next` -/

theorem decode_bytes {s : String} {p : Nat} (h : (s.toByteArray.utf8DecodeChar? p).isSome) :
    (String.decodeChar s p h).toNat = getN (bytesS s) p ∧ (String.decodeChar s p h).utf8Size = widN (bytesS s) p := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 h
  have e : String.decodeChar s p h = c := by simp [String.decodeChar, ByteArray.utf8DecodeChar, hc]
  rw [e]
  have h1 := hc
  rw [ByteArray.utf8DecodeChar?_eq_utf8DecodeChar?_extract] at h1
  have h2 := congrArg (fun b : ByteArray => b.data.toList.map (·.toNat)) (ByteArray.eq_of_utf8DecodeChar?_eq_some h1)
  have hp := ByteArray.lt_size_of_isSome_utf8DecodeChar? h
  have hp' : p < (bytesS s).length := by rw [← bytesS_size]; exact hp
  have h3 : (bytesS s).drop p = encN c.toNat ++
      ((s.toByteArray.extract p s.toByteArray.size).extract c.utf8Size (s.toByteArray.extract p s.toByteArray.size).size).data.toList.map (·.toNat) := by
    rw [← encN_char]
    have e1 : (s.toByteArray.extract p s.toByteArray.size).data.toList.map (·.toNat) = (bytesS s).drop p := by
      rw [ByteArray.data_extract, Array.toList_extract, bytesS, List.extract_eq_take_drop, ← List.map_drop, List.take_of_length_le]
      simp
    rw [← e1]
    simpa using h2
  have h4 : bytesS s = (bytesS s).take p ++ (bytesS s).drop p := (List.take_append_drop _ _).symm
  have hl : ((bytesS s).take p).length = p := by rw [List.length_take]; omega
  rw [h4, getN_right (by omega), widN_right (by omega), hl, Nat.sub_self, h3, getN_head, widN_head, encN_len]
  exact ⟨rfl, rfl⟩

theorem posNext_bytes {s : String} {p : Nat} (h : (⟨p⟩ : String.Pos.Raw).IsValid s) (h' : (⟨⟨p⟩, h⟩ : s.Pos) ≠ s.endPos) :
    (String.Pos.next ⟨⟨p⟩, h⟩ h').offset.byteIdx = p + widN (bytesS s) p := by
  rw [String.Pos.byteIdx_offset_next]
  have h1 : (s.toByteArray.utf8DecodeChar? p).isSome := by
    rcases String.Pos.Raw.isValid_iff_isSome_utf8DecodeChar?.1 h with h1 | h1
    · exact absurd (String.Pos.ext h1) h'
    · exact h1
  have e : String.Pos.get ⟨⟨p⟩, h⟩ h' = String.decodeChar s p h1 := by
    unfold String.Pos.get String.Slice.Pos.get
    congr 1
    show 0 + p = p
    omega
  rw [e, (decode_bytes h1).2]

/-! ## `extract` -/

/-- The bytes from `i` to `j`. -/
def slN (bs : List Nat) (i j : Nat) : List Nat := (bs.drop i).take (j - i)

/-- Nothing from a position that is not valid, all to an end that is not valid. -/
def exN (bs : List Nat) (b e : Nat) : List Nat :=
  if e ≤ b then [] else if atN bs b / 64 = 2 then [] else if atN bs e / 64 = 2 then slN bs b bs.length else slN bs b e

theorem encN_head2 (c : Char) (l : List Nat) : atN (encN c.toNat ++ l) 0 / 64 ≠ 2 := by
  rw [atN_left (encN_pos _)]
  have := encN_head (c := c.toNat)
  omega
theorem encN_tail2 {c : Char} {l : List Nat} {i : Nat} (h0 : 0 < i) (h : i < (encN c.toNat).length) :
    atN (encN c.toNat ++ l) i / 64 = 2 := by
  rw [atN_left h]
  have := encN_tail h0 h
  omega

open String.Pos.Raw.extract in
theorem go₂_past : ∀ (cs : List Char) (i e : Nat), e < i → go₂ cs ⟨i⟩ ⟨e⟩ = cs
  | [], _, _, _ => rfl
  | c :: cs, i, e, h => by
    rw [go₂, ite_eq_right (by simp only [String.Pos.Raw.mk.injEq]; omega)]
    exact congrArg _ (go₂_past cs (i + c.utf8Size) e (by omega))

open String.Pos.Raw.extract in
theorem go₂_eq : ∀ (cs : List Char) (i e : Nat), i ≤ e →
    flat (go₂ cs ⟨i⟩ ⟨e⟩) = if atN (flat cs) (e - i) / 64 = 2 then flat cs else (flat cs).take (e - i)
  | [], _, _, _ => by simp [go₂, flat, atN]
  | c :: cs, i, e, h => by
    have hl := encN_len c
    rw [go₂]
    by_cases hp : i = e
    · subst hp
      rw [ite_eq_left rfl, Nat.sub_self, flat_cons, ite_eq_right (encN_head2 _ _)]; rfl
    · rw [ite_eq_right (by simp only [String.Pos.Raw.mk.injEq]; omega), flat_cons, flat_cons]
      show _ ++ flat (go₂ cs ⟨i + c.utf8Size⟩ ⟨e⟩) = _
      by_cases h' : i + c.utf8Size ≤ e
      · rw [go₂_eq cs _ e h', atN_right (by omega), hl, show e - i - c.utf8Size = e - (i + c.utf8Size) by omega]
        split
        · rfl
        · rw [List.take_append, List.take_of_length_le (l := encN c.toNat) (by omega), hl, show e - i - c.utf8Size = e - (i + c.utf8Size) by omega]
      · rw [go₂_past _ _ _ (by omega), ite_eq_left (encN_tail2 (by omega) (by omega))]

open String.Pos.Raw.extract in
theorem go₁_past : ∀ (cs : List Char) (i b e : Nat), b < i → go₁ cs ⟨i⟩ ⟨b⟩ ⟨e⟩ = []
  | [], _, _, _, _ => rfl
  | c :: cs, i, b, e, h => by
    rw [go₁, ite_eq_right (by simp only [String.Pos.Raw.mk.injEq]; omega)]
    exact go₁_past cs (i + c.utf8Size) b e (by omega)

open String.Pos.Raw.extract in
theorem go₁_eq : ∀ (cs : List Char) (i b e : Nat), i ≤ b → b < e →
    flat (go₁ cs ⟨i⟩ ⟨b⟩ ⟨e⟩) = exN (flat cs) (b - i) (e - i)
  | [], _, _, _, _, _ => by simp [go₁, flat, exN, slN]
  | c :: cs, i, b, e, h, hb => by
    have hl := encN_len c
    rw [go₁]
    by_cases hp : i = b
    · subst hp
      have h2 : atN (flat (c :: cs)) 0 / 64 ≠ 2 := by rw [flat_cons]; exact encN_head2 _ _
      rw [ite_eq_left rfl, go₂_eq _ _ _ (by omega), exN, Nat.sub_self, ite_eq_right (show ¬ e - i ≤ 0 by omega), ite_eq_right h2]
      simp [slN]
    · rw [ite_eq_right (by simp only [String.Pos.Raw.mk.injEq]; omega)]
      show flat (go₁ cs ⟨i + c.utf8Size⟩ ⟨b⟩ ⟨e⟩) = _
      rw [flat_cons]
      by_cases h' : i + c.utf8Size ≤ b
      · rw [go₁_eq cs _ b e h' hb]
        simp only [exN]
        rw [atN_right (i := b - i) (by omega), atN_right (i := e - i) (by omega), hl,
          show b - i - c.utf8Size = b - (i + c.utf8Size) by omega, show e - i - c.utf8Size = e - (i + c.utf8Size) by omega,
          ite_eq_right (show ¬ e - i ≤ b - i by omega), ite_eq_right (show ¬ e - (i + c.utf8Size) ≤ b - (i + c.utf8Size) by omega)]
        have hd : (encN c.toNat ++ flat cs).drop (b - i) = (flat cs).drop (b - (i + c.utf8Size)) := by
          rw [List.drop_append, List.drop_of_length_le (by omega), hl, List.nil_append,
            show b - i - c.utf8Size = b - (i + c.utf8Size) by omega]
        simp only [slN, hd, List.length_append, hl]
        rw [show c.utf8Size + (flat cs).length - (b - i) = (flat cs).length - (b - (i + c.utf8Size)) by omega,
          show e - i - (b - i) = e - (i + c.utf8Size) - (b - (i + c.utf8Size)) by omega]
      · rw [go₁_past _ _ _ _ (by omega), exN, ite_eq_right (by omega), ite_eq_left (encN_tail2 (by omega) (by omega))]; rfl

/-- **`String.Pos.Raw.extract`** on the bytes. -/
theorem extract_bytes (s : String) (b e : Nat) : bytesS (String.Pos.Raw.extract s ⟨b⟩ ⟨e⟩) = exN (bytesS s) b e := by
  rw [String.Pos.Raw.extract]
  by_cases h : e ≤ b
  · rw [ite_eq_left (show (⟨b⟩ : String.Pos.Raw).byteIdx ≥ (⟨e⟩ : String.Pos.Raw).byteIdx from h), exN, ite_eq_left h]; rfl
  · rw [ite_eq_right (show ¬ (⟨b⟩ : String.Pos.Raw).byteIdx ≥ (⟨e⟩ : String.Pos.Raw).byteIdx from h), bytesS_ofList, bytesS_eq]
    exact go₁_eq _ 0 b e (Nat.zero_le _) (by omega)

/-! ## `length`, `<` and the decimal digits -/

/-- The bytes that begin a character. -/
def lenN (bs : List Nat) : Nat := bs.countP fun b => b / 64 != 2

theorem lenN_enc (c : Nat) : lenN (encN c) = 1 := by
  have h : ∀ x, x < 64 → (128 + x) / 64 = 2 := fun x hx => by omega
  have h' : ∀ x, (192 + x) / 64 ≠ 2 := fun x => by omega
  unfold encN lenN
  split
  · simp only [List.countP_cons, List.countP_nil]; rw [ite_eq_left (by simp; omega)]
  · split
    · simp [h _ (Nat.mod_lt _ (by omega : 0 < 64)), h']
    · split
      · simp [h _ (Nat.mod_lt _ (by omega : 0 < 64)), show ∀ x, (224 + x) / 64 ≠ 2 from fun x => by omega]
      · simp [h _ (Nat.mod_lt _ (by omega : 0 < 64)), show ∀ x, (240 + x) / 64 ≠ 2 from fun x => by omega]

/-- **`String.length`** on the bytes. -/
theorem length_bytes (s : String) : s.length = lenN (bytesS s) := by
  rw [bytesS_eq, ← String.length_toList]
  induction s.toList with
  | nil => rfl
  | cons c cs ih =>
    rw [flat_cons, lenN, List.countP_append]
    have := lenN_enc c.toNat
    unfold lenN at this ih
    rw [this, List.length_cons, ih]; omega

/-- **`ByteArray.copySlice`** on the bytes. -/
theorem copyN_eq (a b : ByteArray) (i j n : Nat) (x : Bool) :
    (a.copySlice i b j n x).data.toList.map (·.toNat) =
      copyN (a.data.toList.map (·.toNat)) i (b.data.toList.map (·.toNat)) j n := by
  simp only [ByteArray.copySlice, copyN, Array.toList_append, Array.toList_extract, List.extract_eq_take_drop, List.map_append,
    List.map_take, List.map_drop, List.length_map, Array.length_toList, List.drop_zero, Nat.sub_zero, Nat.add_sub_cancel_left]
  congr 1
  rw [List.take_of_length_le (by simp)]

theorem lt_map :∀ (l l' : List UInt8), l < l' ↔ l.map (·.toNat) < l'.map (·.toNat)
  | [], [] => by simp
  | [], _ :: _ => by simp
  | _ :: _, [] => by simp
  | a :: l, b :: l' => by
    simp only [List.map_cons, List.cons_lt_cons_iff, UInt8.lt_iff_toNat_lt, UInt8.toNat_inj, lt_map l l']

/-- **The order of strings** is that of the bytes. -/
theorem lt_bytes (s t : String) : s < t ↔ bytesS s < bytesS t := by
  rw [bytesS, bytesS, ← lt_map, Array.lt_toList]; exact Iff.rfl

theorem digit_toNat {n : Nat} (h : n < 10) : encN (Nat.digitChar n).toNat = [48 + n] := by
  have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem repr_def (n : Nat) : bytesS (Nat.repr n) = flat (Nat.toDigits 10 n) := bytesS_ofList _

theorem repr_small {n : Nat} (h : n < 10) : bytesS (Nat.repr n) = [48 + n] := by
  rw [repr_def, Nat.toDigits_of_lt_base h, flat_cons, digit_toNat h]; rfl
theorem repr_step {n : Nat} (h : 10 ≤ n) : bytesS (Nat.repr n) = bytesS (Nat.repr (n / 10)) ++ [48 + n % 10] := by
  rw [repr_def, repr_def, Nat.toDigits_of_base_le (by omega) h, flat_append, flat_cons, digit_toNat (Nat.mod_lt _ (by omega))]; rfl

end PureVeir.Proof.StrFront
