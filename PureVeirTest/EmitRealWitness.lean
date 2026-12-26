import PureVeirTest.RtWitness
import PureVeir.Proof.EmitReal.Models

/-!
# A runtime that meets `RtModelsX` and returns

`RtModelsX` (the models of the `Array` and `Int` entry points, `Models.lean`) holds for the
failing oracle (`RtModelsX.ofFail`). This file gives an oracle `rtX` on VeIR's memory that returns
on every entry point of the models, up to the failures listed below, and meets them
(`rtX_models`), for every value context `R` and encodings `E`, at the integer representation
`intSmall` (no big-integer object: an `Int` word is the box of a small integer):

* the `Int` entry points on small integers: `lean_int_add`, `sub`, `mul`, `neg`, `ediv`, `emod`,
  `div`, `mod`, `div_exact` (the box of the result when it is small, a failure otherwise), the
  comparisons `lean_int_dec_eq`, `dec_lt`, `dec_le`, `dec_nonneg` (a C `bool`),
  `lean_nat_to_int`, `lean_int_neg_succ_of_nat` (on boxed numbers) and `lean_nat_abs`;
* the reads of an array object: `lean_array_get_size`, `lean_array_fget`, `lean_array_get`;
* `lean_mk_empty_array_with_capacity`: a new array object of capacity `0` (24 bytes, header tag
  `246`, size and capacity `0`), by `pg_alloc`'s allocation and three `i64` stores;
* the updates of an array by copy: `lean_array_push` (`pushW`, `pushW_spec`: a new array object of
  capacity `n + 1`, the `n` element words of the argument and the pushed word, `storeWords`),
  `lean_array_set`, `fset`, `fswap`, `swap`, `pop` (`newArrW`, `updW`: a new array object of the
  updated words; an index that is a number object is past the end), and `lean_mk_array` on a boxed
  count (`replW`); a copy extends the memory, so the frame `ExtendsX` holds for every `T`.

It fails where the allocation fails, on objects of `2^63` bytes or more, on integers outside
`[-2^31, 2^31)` (no big-integer object) and on `lean_mk_array` with a number object as count; it
never updates in place. It is not Lean's runtime; it shows that the models are satisfiable by an
oracle that returns on the entries above (`rtX_add`: a run that returns).

`coverX_mkEmpty`: the memory after the empty array's allocation is covered (`CoverX`,
`Frame.lean`) by the entry of the new array object, for the addresses reachable from it: a cover
with an array entry, besides the empty cover `coverX_boxes`.
-/

open Lean PureVeir.Impure PureVeir.Compiler PureVeir.Proof Veir Veir.Data
open PureVeirTest.RtWitness

namespace PureVeirTest.EmitRealWitness

/-! ## Small integers -/

/-- No big-integer object: every `Int` word is the box of a small integer. -/
def intSmall : IntRep := ⟨fun _ _ _ => False, fun _ h => h⟩

/-- The integer of the box of a small integer (`lean_scalar_to_int`). -/
def intOfWord (w : Nat) : Int :=
  if w / 2 % 2 ^ 32 < 2 ^ 31 then ((w / 2 % 2 ^ 32 : Nat) : Int)
  else ((w / 2 % 2 ^ 32 : Nat) : Int) - 2 ^ 32

theorem intOfWord_box {z : Int} (hz : SmallInt z) : intOfWord (intBoxWord z) = z := by
  unfold intOfWord intBoxWord
  unfold SmallInt at hz
  have h1 : (2 * (z % 2 ^ 32).toNat + 1) / 2 % 2 ^ 32 = (z % 2 ^ 32).toNat := by omega
  rw [h1]
  split <;> omega

theorem intBoxWord_lt (z : Int) : intBoxWord z < 2 ^ 64 := by
  unfold intBoxWord; omega

theorem adr_ptrAt_box (z : Int) : adr (ptrAt (intBoxWord z)) = intBoxWord z :=
  ptrAt_address (intBoxWord_lt z)

theorem intObj_small {m : MemoryState} {a : Nat} {z : Int} (h : IntObj intSmall m a z) :
    SmallInt z ∧ a = intBoxWord z := by
  rcases h with h | ⟨-, h⟩
  · exact h
  · exact h.elim

instance (z : Int) : Decidable (SmallInt z) := by unfold SmallInt; infer_instance

/-- The box of a small integer result, a failure otherwise. -/
def retInt (m : MemoryState) (r : Int) : Interp (MemoryState × Array RuntimeValue) :=
  if SmallInt r then .ok (m, #[ptrV (ptrAt (intBoxWord r))]) else .fail none

/-- A binary `Int` entry point on small integers. -/
def int2W (op : Int → Int → Int) (args : Array RuntimeValue) (m : MemoryState) :
    Interp (MemoryState × Array RuntimeValue) :=
  match args.toList with
  | [.addr (.val a), .addr (.val b)] => retInt m (op (intOfWord (adr a)) (intOfWord (adr b)))
  | _ => .fail none

/-- A unary `Int` entry point on small integers. -/
def int1W (op : Int → Int) (args : Array RuntimeValue) (m : MemoryState) :
    Interp (MemoryState × Array RuntimeValue) :=
  match args.toList with
  | [.addr (.val a)] => retInt m (op (intOfWord (adr a)))
  | _ => .fail none

/-- The C `bool` of a test. -/
def boolW (b : Bool) : RuntimeValue := .int 8 (.val (BitVec.ofNat 8 (if b then 1 else 0)))

/-- A binary `Int` comparison. -/
def cmp2W (rel : Int → Int → Bool) (args : Array RuntimeValue) (m : MemoryState) :
    Interp (MemoryState × Array RuntimeValue) :=
  match args.toList with
  | [.addr (.val a), .addr (.val b)] => .ok (m, #[boolW (rel (intOfWord (adr a)) (intOfWord (adr b)))])
  | _ => .fail none

/-- A unary `Int` test. -/
def cmp1W (rel : Int → Bool) (args : Array RuntimeValue) (m : MemoryState) :
    Interp (MemoryState × Array RuntimeValue) :=
  match args.toList with
  | [.addr (.val a)] => .ok (m, #[boolW (rel (intOfWord (adr a)))])
  | _ => .fail none

/-- An integer from a boxed number (a failure on a number object). -/
def ofNatW (op : Nat → Int) (args : Array RuntimeValue) (m : MemoryState) :
    Interp (MemoryState × Array RuntimeValue) :=
  match args.toList with
  | [.addr (.val a)] => if adr a % 2 = 1 then retInt m (op (adr a / 2)) else .fail none
  | _ => .fail none

/-- `lean_nat_abs` on a small integer: the box of the absolute value. -/
def natAbsW (args : Array RuntimeValue) (m : MemoryState) :
    Interp (MemoryState × Array RuntimeValue) :=
  match args.toList with
  | [.addr (.val a)] => .ok (m, #[ptrV (ptrAt (boxWord (intOfWord (adr a)).natAbs))])
  | _ => .fail none

/-! ## The `Int` models -/

section
variable (R : RtCtx)

theorem retInt_spec {m : MemoryState} (hinv : HeapInv m) (r : Int) :
    OkOrFail (retInt m r) fun x =>
      RtAlloc m x.1 ∧ ∃ p : Pointer, x.2 = #[ptrV p] ∧ IntObj intSmall x.1 (adr p) r := by
  unfold retInt
  split
  · rename_i hr
    exact .inr ⟨_, rfl, RtAlloc.refl hinv, _, rfl, .inl ⟨hr, adr_ptrAt_box r⟩⟩
  · exact .inl ⟨none, rfl⟩

theorem int2W_spec (op : Int → Int → Int) : IntFn2X intSmall (int2W op) op := by
  intro m a b y z hinv ha hb
  obtain ⟨hy, hay⟩ := intObj_small ha
  obtain ⟨hz, hbz⟩ := intObj_small hb
  have h := retInt_spec hinv (op y z)
  simp only [int2W, ptrV, List.toList_toArray] at h ⊢
  rw [hay, hbz, intOfWord_box hy, intOfWord_box hz]
  exact h

theorem int1W_spec (op : Int → Int) : IntFn1X intSmall (int1W op) op := by
  intro m a z hinv ha
  obtain ⟨hz, haz⟩ := intObj_small ha
  have h := retInt_spec hinv (op z)
  simp only [int1W, ptrV, List.toList_toArray] at h ⊢
  rw [haz, intOfWord_box hz]
  exact h

theorem cmp2W_spec (rel : Int → Int → Bool) : IntCmp2X intSmall (cmp2W rel) rel := by
  intro m a b y z _ ha hb
  obtain ⟨hy, hay⟩ := intObj_small ha
  obtain ⟨hz, hbz⟩ := intObj_small hb
  refine .inr ⟨_, by simp only [cmp2W, ptrV, List.toList_toArray]; rfl, rfl, ?_⟩
  simp only [boolW]
  rw [hay, hbz, intOfWord_box hy, intOfWord_box hz]

theorem cmp1W_spec (rel : Int → Bool) : IntCmp1X intSmall (cmp1W rel) rel := by
  intro m a z _ ha
  obtain ⟨hz, haz⟩ := intObj_small ha
  refine .inr ⟨_, by simp only [cmp1W, ptrV, List.toList_toArray]; rfl, rfl, ?_⟩
  simp only [boolW]
  rw [haz, intOfWord_box hz]

theorem ofNatW_spec (op : Nat → Int) : IntOfNatX R intSmall (ofNatW op) op := by
  intro m a n hinv ha
  simp only [ofNatW, ptrV, List.toList_toArray]
  rcases ha with ⟨_, han⟩ | ⟨_, hat⟩
  · have h2 : adr a % 2 = 1 := by rw [han]; unfold boxWord; omega
    have h3 : adr a / 2 = n := by rw [han]; unfold boxWord; omega
    rw [if_pos h2, h3]
    exact retInt_spec hinv (op n)
  · have h2 : adr a % 2 = 0 := (R.nat.tag hat).2.1
    rw [if_neg (by omega)]
    exact .inl ⟨none, rfl⟩

theorem natAbsW_spec : IntNatAbsX R intSmall natAbsW := by
  intro m a z hinv ha
  obtain ⟨hz, haz⟩ := intObj_small ha
  unfold SmallInt at hz
  have hlt : z.natAbs < 2 ^ 63 := by omega
  refine .inr ⟨_, by simp only [natAbsW, ptrV, List.toList_toArray]; rfl, RtAlloc.refl hinv, _, rfl, ?_⟩
  rw [haz, intOfWord_box ⟨hz.1, hz.2⟩]
  exact .inl ⟨hlt, ptrAt_address (by unfold boxWord; omega)⟩

end

/-! ## Reading an array object -/

/-- `lean_array_get_size`: the box of the size word (a failure from `2^63` on). -/
def sizeW (args : Array RuntimeValue) (m : MemoryState) :
    Interp (MemoryState × Array RuntimeValue) :=
  match args.toList with
  | [.addr (.val a)] =>
    let n := readLE m (adr a + 8) 8
    if n < 2 ^ 63 then .ok (m, #[ptrV (ptrAt (boxWord n))]) else .fail none
  | _ => .fail none

/-- `lean_array_fget`: the element word at a boxed index. -/
def fgetW (args : Array RuntimeValue) (m : MemoryState) :
    Interp (MemoryState × Array RuntimeValue) :=
  match args.toList with
  | [.addr (.val a), .addr (.val i)] =>
    if adr i % 2 = 1 then .ok (m, #[ptrV (ptrAt (readLE m (adr a + arrDataOff (adr i / 2)) 8))])
    else .fail none
  | _ => .fail none

/-- `lean_array_get`: the element word at a boxed index below the size, the default otherwise. -/
def getW (args : Array RuntimeValue) (m : MemoryState) :
    Interp (MemoryState × Array RuntimeValue) :=
  match args.toList with
  | [.addr (.val d), .addr (.val a), .addr (.val i)] =>
    if adr i % 2 = 1 then
      if adr i / 2 < readLE m (adr a + 8) 8 then
        .ok (m, #[ptrV (ptrAt (readLE m (adr a + arrDataOff (adr i / 2)) 8))])
      else .ok (m, #[ptrV d])
    else .fail none
  | _ => .fail none

theorem wordAt_lt {m : MemoryState} {a w : Nat} (h : WordAt m a w) : w < 2 ^ 64 := h.1

section
variable (R : RtCtx) (E : REnc) (I : IntRep)

theorem sizeW_spec : ArrSizeX R E I sizeW := by
  intro T m a ps hinv hobj
  obtain ⟨_, _, _, hsz, -⟩ := hobj
  have hr := readLE_word hsz
  simp only [sizeW, ptrV, List.toList_toArray, hr]
  split
  · rename_i hlt
    exact .inr ⟨_, rfl, ExtendsX.refl R E I T m, hinv, _, rfl,
      .inl ⟨hlt, ptrAt_address (by unfold boxWord; omega)⟩⟩
  · exact .inl ⟨none, rfl⟩

/-- The box of a number decodes to it; a number object has an even address. -/
theorem natObj_box {N : NatRep} {m : MemoryState} {a k : Nat} (h : NatObj N m a k) :
    (a % 2 = 1 ∧ a / 2 = k) ∨ a % 2 = 0 := by
  rcases h with ⟨_, rfl⟩ | ⟨_, h⟩
  · left; unfold boxWord; omega
  · exact .inr (N.tag h).2.1

theorem fgetW_spec : ArrFGetX R E I fgetW := by
  intro T m a i ps k hinv hobj hi hk
  obtain ⟨_, _, _, _, cap, _, _, _, hel⟩ := hobj
  simp only [fgetW, ptrV, List.toList_toArray]
  rcases natObj_box hi with ⟨h1, h2⟩ | h1
  · rw [if_pos h1, h2]
    have hw := hel k hk
    rw [readLE_word hw]
    refine .inr ⟨_, rfl, ExtendsX.refl R E I T m, hinv, _, rfl, ?_⟩
    rw [show adr (ptrAt ps[k]) = ps[k] from ptrAt_address (wordAt_lt hw), List.getElem?_eq_getElem hk]
  · rw [if_neg (by omega)]
    exact .inl ⟨none, rfl⟩

theorem getW_spec : ArrGetX R E I getW := by
  intro T m d a i ps k hinv hobj hi
  obtain ⟨_, _, _, hsz, cap, _, _, _, hel⟩ := hobj
  simp only [getW, ptrV, List.toList_toArray]
  rcases natObj_box hi with ⟨h1, h2⟩ | h1
  · rw [if_pos h1, h2, readLE_word hsz]
    split
    · rename_i hk
      have hw := hel k hk
      rw [readLE_word hw]
      refine .inr ⟨_, rfl, ExtendsX.refl R E I T m, hinv, _, rfl, ?_⟩
      rw [show adr (ptrAt ps[k]) = ps[k] from ptrAt_address (wordAt_lt hw), List.getElem?_eq_getElem hk]; rfl
    · rename_i hk
      refine .inr ⟨_, rfl, ExtendsX.refl R E I T m, hinv, _, rfl, ?_⟩
      rw [List.getElem?_eq_none (by omega)]; rfl
  · rw [if_neg (by omega)]
    exact .inl ⟨none, rfl⟩

end

/-! ## A new empty array object -/

/-- Allocation of a 24-byte object with the header of tag `t` and the words `w1`, `w2`. -/
def mkObj3 (m : MemoryState) (t w1 w2 : Nat) : Interp (MemoryState × Array RuntimeValue) := do
  let (m1, p) ← m.alloc (UInt64.ofNat 24) none
  let m2 ← m1.llvmStore (ptrAt p.address.toNat) (.int 64 (.val (BitVec.ofNat 64 (headerWord t 0))))
  let m3 ← m2.llvmStore (ptrAt (p.address.toNat + 8)) (.int 64 (.val (BitVec.ofNat 64 w1)))
  let m4 ← m3.llvmStore (ptrAt (p.address.toNat + 16)) (.int 64 (.val (BitVec.ofNat 64 w2)))
  return (m4, #[.addr (.val p)])

/-- `mkObj3` fails only where the allocation fails; otherwise it returns the object (`mkNat_spec'`
    with the tag and the words as parameters). -/
theorem mkObj3_spec {m : MemoryState} {t w1 w2 : Nat} (hinv : HeapInv m) (ht : t < 256)
    (h1 : w1 < 2 ^ 64) (h2 : w2 < 2 ^ 64) :
    OkOrFail (mkObj3 m t w1 w2) fun r => RtAlloc m r.1 ∧ ∃ p' : Pointer, r.2 = #[.addr (.val p')] ∧
      HeaderAt r.1 p'.address.toNat t 0 ∧ HeapHolds r.1 p'.address.toNat 24 ∧
      WordAt r.1 (p'.address.toNat + 8) w1 ∧ WordAt r.1 (p'.address.toNat + 16) w2 := by
  unfold mkObj3
  cases ha : m.alloc (UInt64.ofNat 24) none with
  | ub e => exact absurd ha (alloc_not_ub _ _ _ _)
  | fail e => exact .inl ⟨e, by simp⟩
  | ok r =>
    obtain ⟨m1, p⟩ := r
    have h24 : (UInt64.ofNat 24).toNat = 24 := rfl
    obtain ⟨hm1, hlt, hpast, h16, harena⟩ := alloc_ok ha
    rw [h24] at hlt
    obtain ⟨he1, hinv1⟩ := extends_alloc hinv ha
    have hhold1 : HeapHolds m1 p.address.toNat 24 := by have := alloc_heapHolds ha; rwa [h24] at this
    generalize hadef : p.address.toNat = a at hlt hpast h16 harena hhold1
    have hlive1 : ∀ j, j + 8 ≤ 24 → LiveHolds m1 (a + j) 8 := fun j hj => by
      obtain ⟨o, ho, hl, -, h3, h4, h5⟩ := hhold1
      exact ⟨o, ho, hl, by omega, by omega, h5⟩
    obtain ⟨m2, hs2⟩ := llvmStore_i64_ok (hlive1 0 (by omega)) (by omega)
      (BitVec.ofNat 64 (headerWord t 0))
    have ho2 := MemoryState.llvmStore_objects hs2
    have hlive2 : ∀ j, j + 8 ≤ 24 → LiveHolds m2 (a + j) 8 := fun j hj => by
      unfold LiveHolds; rw [ho2.1]; exact hlive1 j hj
    obtain ⟨m3, hs3⟩ := llvmStore_i64_ok (hlive2 8 (by omega)) (by omega) (BitVec.ofNat 64 w1)
    have ho3 := MemoryState.llvmStore_objects hs3
    have hlive3 : ∀ j, j + 8 ≤ 24 → LiveHolds m3 (a + j) 8 := fun j hj => by
      unfold LiveHolds; rw [ho3.1]; exact hlive2 j hj
    obtain ⟨m4, hs4⟩ := llvmStore_i64_ok (hlive3 16 (by omega)) (by omega) (BitVec.ofNat 64 w2)
    have ho4 := MemoryState.llvmStore_objects hs4
    refine .inr ⟨(m4, #[.addr (.val p)]), ?_, ?_⟩
    · simp only [Interp.bind_ok]
      rw [hadef, show a = a + 0 from rfl, hs2]
      simp only [Interp.bind_ok, hs3, hs4]; rfl
    have ha64 : ∀ j, j ≤ 24 → (ptrAt (a + j)).address.toNat = a + j := fun j hj =>
      ptrAt_address (by omega)
    have hsb : ∀ v : BitVec 64, storeBytes (.int 64 (.val v)) = 8 := fun v => rfl
    have hb4 : ∀ x, x < a → m4.byte (UInt64.ofNat x) = m.byte (UInt64.ofNat x) := by
      intro x hx
      rw [llvmStore_byte_other hs4 (by omega) (by rw [hsb, ha64 16 (by omega)]; omega)
          (.inl (by rw [ha64 16 (by omega)]; omega)),
        llvmStore_byte_other hs3 (by omega) (by rw [hsb, ha64 8 (by omega)]; omega)
          (.inl (by rw [ha64 8 (by omega)]; omega)),
        llvmStore_byte_other hs2 (by omega) (by rw [hsb, ha64 0 (by omega)]; omega)
          (.inl (by rw [ha64 0 (by omega)]; omega)), hm1]
      rfl
    have hfresh : ∀ x, HeapHolds m x 1 → x < a := fun x hx => by
      obtain ⟨o, ho, -, -, h3, h4, -⟩ := hx
      have := hpast o ho; omega
    have he2 : Extends m m2 := extends_llvmStore he1 hs2 (by rw [hsb, ha64 0 (by omega)]; omega)
      (fun x hx => by rw [ha64 0 (by omega)]; have := hfresh x hx; omega)
    have he3 : Extends m m3 := extends_llvmStore he2 hs3 (by rw [hsb, ha64 8 (by omega)]; omega)
      (fun x hx => by rw [ha64 8 (by omega)]; have := hfresh x hx; omega)
    have he4 : Extends m m4 := extends_llvmStore he3 hs4 (by rw [hsb, ha64 16 (by omega)]; omega)
      (fun x hx => by rw [ha64 16 (by omega)]; have := hfresh x hx; omega)
    have hinv4 : HeapInv m4 := ((hinv1.of_llvmStore hs2).of_llvmStore hs3).of_llvmStore hs4
    have hhold4 : HeapHolds m4 a 24 :=
      ((hhold1.of_llvmStore hs2).of_llvmStore hs3).of_llvmStore hs4
    have hobj4 : m4.objects = m1.objects := ho4.1.trans (ho3.1.trans ho2.1)
    have hw : ∀ (j v : Nat), j + 8 ≤ 24 → v < 2 ^ 64 →
        (∀ i, i < 8 → m4.byte (UInt64.ofNat (a + j + i)) = ⟨UInt8.ofNat (v / 2 ^ (8 * i)), 0⟩) →
        WordAt m4 (a + j) v := fun j v hj hv hb =>
      ⟨hv, hhold4.sub (by omega) (by simp; omega), fun i hi => by
        simp only [leBytes_length] at hi
        rw [leBytes_getElem]; exact hb i hi⟩
    have hhdr : WordAt m4 a (headerWord t 0) := by
      have := hw 0 (headerWord t 0) (by omega) (headerWord_lt' ht (by decide)) fun i hi => by
        rw [llvmStore_byte_other hs4 (by omega) (by rw [hsb, ha64 16 (by omega)]; omega)
            (.inl (by rw [ha64 16 (by omega)]; omega)),
          llvmStore_byte_other hs3 (by omega) (by rw [hsb, ha64 8 (by omega)]; omega)
            (.inl (by rw [ha64 8 (by omega)]; omega))]
        exact llvmStore_int_bytes' (by simp) (headerWord_lt' ht (by decide)) (by omega) hs2 hi
      simpa using this
    have hlo : WordAt m4 (a + 8) w1 :=
      hw 8 _ (by omega) h1 fun i hi => by
        rw [llvmStore_byte_other hs4 (by omega) (by rw [hsb, ha64 16 (by omega)]; omega)
            (.inl (by rw [ha64 16 (by omega)]; omega))]
        exact llvmStore_int_bytes' (by simp) h1 (by omega) hs3 hi
    have hhi : WordAt m4 (a + 16) w2 :=
      hw 16 _ (by omega) h2 fun i hi =>
        llvmStore_int_bytes' (by simp) h2 (by omega) hs4 hi
    refine ⟨⟨he4, hinv4, fun i o hi => ?_, fun x ⟨o, ho, hl, h3, h4⟩ => ?_, ?_⟩, p, rfl, ?_⟩
    · rw [hobj4, hm1]
      have hlt' : i < m.objects.size := by
        rcases Nat.lt_or_ge i m.objects.size with h | h
        · exact h
        · rw [Array.getElem?_eq_none h] at hi; cases hi
      simp only
      rw [Array.getElem?_push_lt hlt', ← Array.getElem?_eq_getElem hlt']; exact hi
    · exact hb4 x (by have := hpast o ho; omega)
    · rw [ho4.2.2.2, ho3.2.2.2, ho2.2.2.2, hm1]
    · rw [hadef]
      exact ⟨⟨ht, by decide, hhdr, by omega⟩, hhold4, hlo, hhi⟩

/-- The `m_other` byte of a header. -/
theorem otherByte {m : MemoryState} {q t o : Nat} (h : HeaderAt m q t o) :
    ScalarAt m (q + 6) 1 o := by
  obtain ⟨ht, ho, ⟨-, hh, hbytes⟩, -⟩ := h
  refine ⟨by simpa using ho, ?_, ?_⟩
  · obtain ⟨ob, hm, hl, hf, h1, h2, h3⟩ := hh
    simp only [leBytes_length] at h2
    exact ⟨ob, hm, hl, hf, by omega, by simp; omega, h3⟩
  · intro i hi
    simp only [leBytes_length] at hi
    obtain rfl : i = 0 := by omega
    have := hbytes 6 (by simp)
    simp only [Nat.add_zero, leBytes_getElem] at this ⊢
    rw [this]
    congr 1; simp only [headerWord, Nat.mul_zero, Nat.pow_zero, Nat.div_one]
    apply UInt8.toNat_inj.mp; simp; omega

/-- `lean_mk_empty_array_with_capacity`: an array object of capacity `0`. -/
def mkEmptyW (_ : Array RuntimeValue) (m : MemoryState) :
    Interp (MemoryState × Array RuntimeValue) :=
  mkObj3 m arrTag 0 0

theorem mkEmptyW_spec (R : RtCtx) (E : REnc) (I : IntRep) : ArrEmptyX R E I mkEmptyW := by
  intro T m c n hinv _
  refine OkOrFail.mono (mkObj3_spec hinv (by decide) (by decide) (by decide)) ?_
  rintro r ⟨hra, p, hp, hhd, hho, hsz, hcap⟩
  refine ⟨hra.ext.toX R E I T, hra.heap, p, hp, hhd.2.2.2, tagByte hhd, otherByte hhd, hsz,
    0, Nat.le_refl _, hcap, hho, fun k hk => absurd hk (Nat.not_lt_zero _)⟩

/-! ## A cover with an array entry -/

/-- The objects of `mkObj3`'s memory: the allocation's, the stores keep them. -/
theorem mkObj3_objects {m : MemoryState} {t w1 w2 : Nat} {r : MemoryState × Array RuntimeValue}
    (h : mkObj3 m t w1 w2 = .ok r) : ∃ m1 p, m.alloc (UInt64.ofNat 24) none = .ok (m1, p) ∧
      r.2 = #[.addr (.val p)] ∧ r.1.objects = m1.objects := by
  unfold mkObj3 at h
  cases ha : m.alloc (UInt64.ofNat 24) none with
  | ub e => rw [ha] at h; cases h
  | fail e => rw [ha] at h; cases h
  | ok x =>
    obtain ⟨m1, p⟩ := x
    rw [ha] at h
    simp only [Interp.bind_ok] at h
    cases h2 : m1.llvmStore (ptrAt p.address.toNat)
        (.int 64 (.val (BitVec.ofNat 64 (headerWord t 0)))) with
    | ub e => rw [h2] at h; cases h
    | fail e => rw [h2] at h; cases h
    | ok m2 =>
      rw [h2] at h
      simp only [Interp.bind_ok] at h
      cases h3 : m2.llvmStore (ptrAt (p.address.toNat + 8)) (.int 64 (.val (BitVec.ofNat 64 w1))) with
      | ub e => rw [h3] at h; cases h
      | fail e => rw [h3] at h; cases h
      | ok m3 =>
        rw [h3] at h
        simp only [Interp.bind_ok] at h
        cases h4 : m3.llvmStore (ptrAt (p.address.toNat + 16)) (.int 64 (.val (BitVec.ofNat 64 w2))) with
        | ub e => rw [h4] at h; cases h
        | fail e => rw [h4] at h; cases h
        | ok m4 =>
          rw [h4] at h
          cases h
          exact ⟨m1, p, rfl, rfl, ((MemoryState.llvmStore_objects h4).1.trans
            (MemoryState.llvmStore_objects h3).1).trans (MemoryState.llvmStore_objects h2).1⟩

theorem scalar1_unique {m : MemoryState} {a v v' : Nat} (h : ScalarAt m a 1 v)
    (h' : ScalarAt m a 1 v') : v = v' := by
  have e := h.2.2 0 (by simp)
  have e' := h'.2.2 0 (by simp)
  rw [e] at e'
  simp only [leBytes_getElem, MemoryByte.mk.injEq] at e'
  have hv := h.1
  have hv' := h'.1
  simp at hv hv'
  have := congrArg UInt8.toNat e'.1
  simp [UInt8.toNat_ofNat] at this
  omega

/-- **A cover with an array entry**: the memory after `lean_mk_empty_array_with_capacity` (the
    witness `mkEmptyW`) is covered by the entry of the new array object, for every value context
    and the addresses reachable from it. -/
theorem coverX_mkEmpty (R : RtCtx) {m : MemoryState} (hinv : HeapInv m)
    {r : MemoryState × Array RuntimeValue} (h : mkObj3 m arrTag 0 0 = .ok r) :
    ∃ p : Pointer, r.2 = #[.addr (.val p)] ∧
      CoverX R intSmall r.1 [⟨adr p, [], m.objects.size, 24⟩]
        (CReach [⟨adr p, [], m.objects.size, 24⟩] [adr p]) := by
  obtain ⟨m1, p, ha, hr2, hobj⟩ := mkObj3_objects h
  obtain ⟨hm1, hlt, hpast, -, -⟩ := alloc_ok ha
  have hspec := mkObj3_spec (t := arrTag) (w1 := 0) (w2 := 0) hinv (by decide) (by decide) (by decide)
  rw [h] at hspec
  rcases hspec with ⟨e, he⟩ | ⟨r', hr', -, p', hp', hhd, -, hsz, -⟩
  · cases he
  cases hr'
  rw [hr2] at hp'
  simp only [Array.mk.injEq, List.cons.injEq, RuntimeValue.addr.injEq, LLVM.Ptr.val.injEq,
    and_true] at hp'
  subst hp'
  have hreach : ∀ x, CReach [⟨adr p, [], m.objects.size, 24⟩] [adr p] x → x = adr p := by
    intro x hx
    cases hx with
    | root hx => simpa using hx
    | field he _ hq => simp at he; subst he; simp at hq
  have h24 : (UInt64.ofNat 24).toNat = 24 := rfl
  refine ⟨p, hr2, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro x hx; right; simp [hreach x hx]
  · intro e he _ q hq; simp at he; subst he; simp at hq
  · intro e he; simp at he; subst he
    refine ⟨Nat.zero_lt_succ 23, { base := p.address, size := 24, frame := none }, ?_, rfl, rfl⟩
    rw [hobj, hm1, h24]; simp
  · intro e he j o hj hji _; simp at he; subst he
    rw [hobj, hm1] at hj
    simp only at hj hji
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
  · intro e he c n j q hc hj _; simp at he; subst he
    have := PtrAt.unique hc.2.2.1 hhd.2.2.1
    have h1 := hc.1; have h2 := hc.2.1
    simp only [headerWord, arrTag] at this
    omega
  · intro e he nf j q hc _ _ _; simp at he; subst he
    have := PtrAt.unique hc.2.2.1 hhd.2.2.1
    simp only [headerWord, arrTag, cloTag] at this
    omega
  · intro e he ps hps x hx; simp at he; subst he
    have := PtrAt.unique hps.2.2.2.1 hsz
    rw [List.length_eq_zero_iff.mp this] at hx
    simp at hx
  · intro e he n m' _ _ _ hn; simp at he; subst he
    have := scalar1_unique (R.nat.tag hn).2.2 (tagByte hhd)
    simp [arrTag] at this
  · intro a z _ hz; exact hz.elim

/-! ## A copying `lean_array_push` -/

/-- The stores of the words `ws` from `base`, one `i64` each. -/
def storeWords (m : MemoryState) (base : Nat) : List Nat → Interp MemoryState
  | [] => .ok m
  | w :: ws => do
    let m' ← m.llvmStore (ptrAt base) (.int 64 (.val (BitVec.ofNat 64 w)))
    storeWords m' (base + 8) ws

/-- The stores into bytes of a live heap object past every object of `m₀` return, keep the
    extension of `m₀`, write the words, and keep every other byte. -/
theorem storeWords_spec {m₀ : MemoryState} : ∀ (ws : List Nat) (m : MemoryState) (base : Nat),
    HeapInv m → Extends m₀ m → HeapHolds m base (8 * ws.length) → base ≠ 0 →
    (∀ x, HeapHolds m₀ x 1 → x < base) → (∀ w ∈ ws, w < 2 ^ 64) →
    ∃ m', storeWords m base ws = .ok m' ∧ HeapInv m' ∧ Extends m₀ m' ∧ m'.objects = m.objects ∧
      (∀ k (hk : k < ws.length), WordAt m' (base + 8 * k) ws[k]) ∧
      (∀ x, x < 2 ^ 64 → (x < base ∨ base + 8 * ws.length ≤ x) →
        m'.byte (UInt64.ofNat x) = m.byte (UInt64.ofNat x))
  | [], m, base, hinv, he, _, _, _, _ =>
    ⟨m, rfl, hinv, he, rfl, fun k hk => absurd hk (by simp), fun _ _ _ => rfl⟩
  | w :: ws, m, base, hinv, he, hh, h0, hfr, hw => by
    have hlt := hh.lt
    simp only [List.length_cons] at hlt hh
    have hwl : w < 2 ^ 64 := hw w (by simp)
    obtain ⟨m1, hs⟩ := llvmStore_i64_ok
      (LiveHolds.of_heapHolds (hh.sub (Nat.le_refl _) (by omega))) h0 (BitVec.ofNat 64 w)
    have hsb : storeBytes (.int 64 (.val (BitVec.ofNat 64 w))) = 8 := rfl
    have hb64 : (ptrAt base).address.toNat = base := ptrAt_address (by omega)
    have he1 : Extends m₀ m1 := extends_llvmStore he hs (by rw [hsb, hb64]; omega)
      (fun x hx => by rw [hb64]; exact hfr x hx)
    have hinv1 := hinv.of_llvmStore hs
    have hh1 : HeapHolds m1 (base + 8) (8 * ws.length) :=
      (hh.of_llvmStore hs).sub (by omega) (by omega)
    obtain ⟨m', hst, hinv', he', ho', hws, hby⟩ := storeWords_spec ws m1 (base + 8) hinv1 he1 hh1
      (by omega) (fun x hx => by have := hfr x hx; omega) (fun w' hw' => hw w' (by simp [hw']))
    refine ⟨m', by simp only [storeWords, hs, Interp.bind_ok]; exact hst, hinv', he',
      ho'.trans (MemoryState.llvmStore_objects hs).1, ?_, ?_⟩
    · intro k hk
      cases k with
      | zero =>
        have hw1 : WordAt m1 base w := ⟨by simpa using hwl,
          (hh.of_llvmStore hs).sub (Nat.le_refl _) (by simp; omega), fun i hi => by
            simp only [leBytes_length] at hi
            rw [leBytes_getElem]; exact llvmStore_int_bytes' (by simp) hwl (by omega) hs hi⟩
        simp only [Nat.mul_zero, Nat.add_zero, List.getElem_cons_zero]
        exact ScalarAt.of_bytes ho' hw1 fun j hj => hby (base + j) (by omega) (.inl (by omega))
      | succ k =>
        have := hws k (by simpa using hk)
        simpa [show base + 8 * (k + 1) = base + 8 + 8 * k by omega] using this
    · intro x hx hd
      simp only [List.length_cons] at hd
      rw [hby x hx (by omega)]
      exact llvmStore_byte_other hs hx (by rw [hsb, hb64]; omega) (by rw [hsb, hb64]; omega)

/-- Allocation of an object of `S` bytes with the header of tag `t` and the words `w1`, `w2`. -/
def mkObjS (m : MemoryState) (S t w1 w2 : Nat) : Interp (MemoryState × Array RuntimeValue) := do
  let (m1, p) ← m.alloc (UInt64.ofNat S) none
  let m2 ← m1.llvmStore (ptrAt p.address.toNat) (.int 64 (.val (BitVec.ofNat 64 (headerWord t 0))))
  let m3 ← m2.llvmStore (ptrAt (p.address.toNat + 8)) (.int 64 (.val (BitVec.ofNat 64 w1)))
  let m4 ← m3.llvmStore (ptrAt (p.address.toNat + 16)) (.int 64 (.val (BitVec.ofNat 64 w2)))
  return (m4, #[.addr (.val p)])

/-- `mkObjS` fails only where the allocation fails; otherwise it returns the object, past every
    object of `m`. -/
theorem mkObjS_spec {m : MemoryState} {S t w1 w2 : Nat} (hinv : HeapInv m) (hS24 : 24 ≤ S)
    (hSlt : S < 2 ^ 64) (ht : t < 256) (h1 : w1 < 2 ^ 64) (h2 : w2 < 2 ^ 64) :
    OkOrFail (mkObjS m S t w1 w2) fun r => RtAlloc m r.1 ∧ ∃ p' : Pointer, r.2 = #[.addr (.val p')] ∧
      HeaderAt r.1 p'.address.toNat t 0 ∧ HeapHolds r.1 p'.address.toNat S ∧
      WordAt r.1 (p'.address.toNat + 8) w1 ∧ WordAt r.1 (p'.address.toNat + 16) w2 ∧
      (∀ x, HeapHolds m x 1 → x < p'.address.toNat) ∧ 65536 ≤ p'.address.toNat := by
  unfold mkObjS
  cases ha : m.alloc (UInt64.ofNat S) none with
  | ub e => exact absurd ha (alloc_not_ub _ _ _ _)
  | fail e => exact .inl ⟨e, by simp⟩
  | ok r =>
    obtain ⟨m1, p⟩ := r
    have h24 : (UInt64.ofNat S).toNat = S := UInt64.toNat_ofNat_of_lt' hSlt
    obtain ⟨hm1, hlt, hpast, h16, harena⟩ := alloc_ok ha
    rw [h24] at hlt
    obtain ⟨he1, hinv1⟩ := extends_alloc hinv ha
    have hhold1 : HeapHolds m1 p.address.toNat S := by have := alloc_heapHolds ha; rwa [h24] at this
    generalize hadef : p.address.toNat = a at hlt hpast h16 harena hhold1
    have hlive1 : ∀ j, j + 8 ≤ S → LiveHolds m1 (a + j) 8 := fun j hj => by
      obtain ⟨o, ho, hl, -, h3, h4, h5⟩ := hhold1
      exact ⟨o, ho, hl, by omega, by omega, h5⟩
    obtain ⟨m2, hs2⟩ := llvmStore_i64_ok (hlive1 0 (by omega)) (by omega)
      (BitVec.ofNat 64 (headerWord t 0))
    have ho2 := MemoryState.llvmStore_objects hs2
    have hlive2 : ∀ j, j + 8 ≤ S → LiveHolds m2 (a + j) 8 := fun j hj => by
      unfold LiveHolds; rw [ho2.1]; exact hlive1 j hj
    obtain ⟨m3, hs3⟩ := llvmStore_i64_ok (hlive2 8 (by omega)) (by omega) (BitVec.ofNat 64 w1)
    have ho3 := MemoryState.llvmStore_objects hs3
    have hlive3 : ∀ j, j + 8 ≤ S → LiveHolds m3 (a + j) 8 := fun j hj => by
      unfold LiveHolds; rw [ho3.1]; exact hlive2 j hj
    obtain ⟨m4, hs4⟩ := llvmStore_i64_ok (hlive3 16 (by omega)) (by omega) (BitVec.ofNat 64 w2)
    have ho4 := MemoryState.llvmStore_objects hs4
    refine .inr ⟨(m4, #[.addr (.val p)]), ?_, ?_⟩
    · simp only [Interp.bind_ok]
      rw [hadef, show a = a + 0 from rfl, hs2]
      simp only [Interp.bind_ok, hs3, hs4]; rfl
    have ha64 : ∀ j, j ≤ S → (ptrAt (a + j)).address.toNat = a + j := fun j hj =>
      ptrAt_address (by omega)
    have hsb : ∀ v : BitVec 64, storeBytes (.int 64 (.val v)) = 8 := fun v => rfl
    have hb4 : ∀ x, x < a → m4.byte (UInt64.ofNat x) = m.byte (UInt64.ofNat x) := by
      intro x hx
      rw [llvmStore_byte_other hs4 (by omega) (by rw [hsb, ha64 16 (by omega)]; omega)
          (.inl (by rw [ha64 16 (by omega)]; omega)),
        llvmStore_byte_other hs3 (by omega) (by rw [hsb, ha64 8 (by omega)]; omega)
          (.inl (by rw [ha64 8 (by omega)]; omega)),
        llvmStore_byte_other hs2 (by omega) (by rw [hsb, ha64 0 (by omega)]; omega)
          (.inl (by rw [ha64 0 (by omega)]; omega)), hm1]
      rfl
    have hfresh : ∀ x, HeapHolds m x 1 → x < a := fun x hx => by
      obtain ⟨o, ho, -, -, h3, h4, -⟩ := hx
      have := hpast o ho; omega
    have he2 : Extends m m2 := extends_llvmStore he1 hs2 (by rw [hsb, ha64 0 (by omega)]; omega)
      (fun x hx => by rw [ha64 0 (by omega)]; have := hfresh x hx; omega)
    have he3 : Extends m m3 := extends_llvmStore he2 hs3 (by rw [hsb, ha64 8 (by omega)]; omega)
      (fun x hx => by rw [ha64 8 (by omega)]; have := hfresh x hx; omega)
    have he4 : Extends m m4 := extends_llvmStore he3 hs4 (by rw [hsb, ha64 16 (by omega)]; omega)
      (fun x hx => by rw [ha64 16 (by omega)]; have := hfresh x hx; omega)
    have hinv4 : HeapInv m4 := ((hinv1.of_llvmStore hs2).of_llvmStore hs3).of_llvmStore hs4
    have hhold4 : HeapHolds m4 a S :=
      ((hhold1.of_llvmStore hs2).of_llvmStore hs3).of_llvmStore hs4
    have hobj4 : m4.objects = m1.objects := ho4.1.trans (ho3.1.trans ho2.1)
    have hw : ∀ (j v : Nat), j + 8 ≤ S → v < 2 ^ 64 →
        (∀ i, i < 8 → m4.byte (UInt64.ofNat (a + j + i)) = ⟨UInt8.ofNat (v / 2 ^ (8 * i)), 0⟩) →
        WordAt m4 (a + j) v := fun j v hj hv hb =>
      ⟨hv, hhold4.sub (by omega) (by simp; omega), fun i hi => by
        simp only [leBytes_length] at hi
        rw [leBytes_getElem]; exact hb i hi⟩
    have hhdr : WordAt m4 a (headerWord t 0) := by
      have := hw 0 (headerWord t 0) (by omega) (headerWord_lt' ht (by decide)) fun i hi => by
        rw [llvmStore_byte_other hs4 (by omega) (by rw [hsb, ha64 16 (by omega)]; omega)
            (.inl (by rw [ha64 16 (by omega)]; omega)),
          llvmStore_byte_other hs3 (by omega) (by rw [hsb, ha64 8 (by omega)]; omega)
            (.inl (by rw [ha64 8 (by omega)]; omega))]
        exact llvmStore_int_bytes' (by simp) (headerWord_lt' ht (by decide)) (by omega) hs2 hi
      simpa using this
    have hlo : WordAt m4 (a + 8) w1 :=
      hw 8 _ (by omega) h1 fun i hi => by
        rw [llvmStore_byte_other hs4 (by omega) (by rw [hsb, ha64 16 (by omega)]; omega)
            (.inl (by rw [ha64 16 (by omega)]; omega))]
        exact llvmStore_int_bytes' (by simp) h1 (by omega) hs3 hi
    have hhi : WordAt m4 (a + 16) w2 :=
      hw 16 _ (by omega) h2 fun i hi =>
        llvmStore_int_bytes' (by simp) h2 (by omega) hs4 hi
    refine ⟨⟨he4, hinv4, fun i o hi => ?_, fun x ⟨o, ho, hl, h3, h4⟩ => ?_, ?_⟩, p, rfl, ?_⟩
    · rw [hobj4, hm1]
      have hlt' : i < m.objects.size := by
        rcases Nat.lt_or_ge i m.objects.size with h | h
        · exact h
        · rw [Array.getElem?_eq_none h] at hi; cases hi
      simp only
      rw [Array.getElem?_push_lt hlt', ← Array.getElem?_eq_getElem hlt']; exact hi
    · exact hb4 x (by have := hpast o ho; omega)
    · rw [ho4.2.2.2, ho3.2.2.2, ho2.2.2.2, hm1]
    · rw [hadef]
      exact ⟨⟨ht, by decide, hhdr, by omega⟩, hhold4, hlo, hhi, fun x hx => hfresh x hx, harena⟩

/-- `lean_array_push (own a, own v)` by copy: a new array object of capacity `n + 1` with the
    `n` element words of `a` and the word of `v` (a failure when the object would reach `2^63`
    bytes). -/
def pushW (args : Array RuntimeValue) (m : MemoryState) :
    Interp (MemoryState × Array RuntimeValue) :=
  match args.toList with
  | [.addr (.val a), .addr (.val v)] =>
    let n := readLE m (adr a + 8) 8
    let ws := (List.range n).map (fun k => readLE m (adr a + arrDataOff k) 8) ++ [adr v]
    if arrDataOff (n + 1) < 2 ^ 63 then do
      let (m1, rs) ← mkObjS m (arrDataOff (n + 1)) arrTag (n + 1) (n + 1)
      match rs.toList with
      | [.addr (.val p)] => do
        let m2 ← storeWords m1 (adr p + 24) ws
        return (m2, #[.addr (.val p)])
      | _ => .fail none
    else .fail none
  | _ => .fail none

theorem pushW_spec (R : RtCtx) (E : REnc) (I : IntRep) : ArrPushX R E I pushW := by
  intro v T m a ps hinv hobj _
  obtain ⟨hev, h7, h6, hsz, cap, hcap, hc, hhh, hel⟩ := hobj
  have hn : readLE m (adr a + 8) 8 = ps.length := readLE_word hsz
  have hwsE : (List.range ps.length).map (fun k => readLE m (adr a + arrDataOff k) 8) = ps := by
    apply List.ext_getElem (by simp)
    intro k h1 h2
    simp only [List.getElem_map, List.getElem_range]
    exact readLE_word (hel k h2)
  simp only [pushW, ptrV, Array.toList_append, List.cons_append, List.nil_append]
  rw [hn, hwsE]
  split
  · rename_i hS
    have hspec := mkObjS_spec (S := arrDataOff (ps.length + 1)) (t := arrTag) (w1 := ps.length + 1)
      (w2 := ps.length + 1) hinv (by unfold arrDataOff; omega) (by omega) (by decide)
      (by unfold arrDataOff at hS; omega) (by unfold arrDataOff at hS; omega)
    rcases hspec with ⟨e, he⟩ | ⟨⟨m1, rs⟩, hr, hra, p, hp, hhd, hho, hsz1, hcap1, hfr, harena⟩
    · exact .inl ⟨e, by rw [he]; rfl⟩
    · simp only at hp
      subst hp
      simp only at hra hhd hho hsz1 hcap1
      have hpa : adr p = p.address.toNat := rfl
      have hvl : adr v < 2 ^ 64 := UInt64.toNat_lt _
      have hps : ∀ w ∈ ps ++ [adr v], w < 2 ^ 64 := by
        intro w hw
        rcases List.mem_append.mp hw with hw | hw
        · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
          exact (PtrAt.lt (hel k hk)).1
        · simp at hw; subst hw; exact hvl
      have hhs : HeapHolds m1 (adr p + 24) (8 * (ps ++ [adr v]).length) :=
        hho.sub (by omega) (by simp; unfold arrDataOff; omega)
      obtain ⟨m2, hst, hinv2, he2, ho2, hws2, hby2⟩ := storeWords_spec (m₀ := m) (ps ++ [adr v])
        m1 (adr p + 24) hra.heap hra.ext hhs (by omega) (fun x hx => by have := hfr x hx; omega) hps
      refine .inr ⟨(m2, #[.addr (.val p)]), by rw [hr]; simp [hst], he2.toX R E I T, hinv2, p,
        rfl, ?_⟩
      have hkeep : ∀ y k w, y + k ≤ adr p + 24 → ScalarAt m1 y k w → ScalarAt m2 y k w :=
        fun y k w hy h => ScalarAt.of_bytes ho2 h fun j hj => hby2 (y + j)
          (by have := h.2.1.lt; simp at this; omega) (.inl (by omega))
      have hhd2 : HeaderAt m2 (adr p) arrTag 0 :=
        ⟨hhd.1, hhd.2.1, hkeep _ _ _ (by omega) hhd.2.2.1, hhd.2.2.2⟩
      refine ⟨hhd.2.2.2, tagByte hhd2, otherByte hhd2, ?_, ps.length + 1, by simp, ?_,
        by unfold HeapHolds; rw [ho2]; exact hho, fun k hk => ?_⟩
      · rw [List.length_append, List.length_singleton]
        exact hkeep _ _ _ (by omega) hsz1
      · exact hkeep _ _ _ (by omega) hcap1
      · have := hws2 k hk
        unfold arrDataOff
        rw [show adr p + (24 + 8 * k) = adr p + 24 + 8 * k by omega]
        exact this
  · exact .inl ⟨none, rfl⟩

/-! ## The other updates and `lean_mk_array`, by copy -/

/-- A new array object whose element words are `ws` (capacity `ws.length`). -/
def newArrW (m : MemoryState) (ws : List Nat) : Interp (MemoryState × Array RuntimeValue) :=
  if arrDataOff ws.length < 2 ^ 63 then do
    let (m1, rs) ← mkObjS m (arrDataOff ws.length) arrTag ws.length ws.length
    match rs.toList with
    | [.addr (.val p)] => do
      let m2 ← storeWords m1 (adr p + 24) ws
      return (m2, #[.addr (.val p)])
    | _ => .fail none
  else .fail none

theorem newArrW_spec {m : MemoryState} (hinv : HeapInv m) {ws : List Nat}
    (hws : ∀ w ∈ ws, w < 2 ^ 64) :
    OkOrFail (newArrW m ws) fun r => Extends m r.1 ∧ HeapInv r.1 ∧
      ∃ p : Pointer, r.2 = #[ptrV p] ∧ ArrObjAt r.1 (adr p) ws := by
  unfold newArrW
  split
  · rename_i hS
    have hspec := mkObjS_spec (S := arrDataOff ws.length) (t := arrTag) (w1 := ws.length)
      (w2 := ws.length) hinv (by unfold arrDataOff; omega) (by omega) (by decide)
      (by unfold arrDataOff at hS; omega) (by unfold arrDataOff at hS; omega)
    rcases hspec with ⟨e, he⟩ | ⟨⟨m1, rs⟩, hr, hra, p, hp, hhd, hho, hsz1, hcap1, hfr, harena⟩
    · exact .inl ⟨e, by rw [he]; rfl⟩
    · simp only at hp
      subst hp
      simp only at hra hhd hho hsz1 hcap1
      have hpa : adr p = p.address.toNat := rfl
      have hhs : HeapHolds m1 (adr p + 24) (8 * ws.length) :=
        hho.sub (by omega) (by unfold arrDataOff; omega)
      obtain ⟨m2, hst, hinv2, he2, ho2, hws2, hby2⟩ := storeWords_spec (m₀ := m) ws
        m1 (adr p + 24) hra.heap hra.ext hhs (by omega) (fun x hx => by have := hfr x hx; omega) hws
      refine .inr ⟨(m2, #[.addr (.val p)]), by rw [hr]; simp [hst], he2, hinv2, p, rfl, ?_⟩
      have hkeep : ∀ y k w, y + k ≤ adr p + 24 → ScalarAt m1 y k w → ScalarAt m2 y k w :=
        fun y k w hy h => ScalarAt.of_bytes ho2 h fun j hj => hby2 (y + j)
          (by have := h.2.1.lt; simp at this; omega) (.inl (by omega))
      have hhd2 : HeaderAt m2 (adr p) arrTag 0 :=
        ⟨hhd.1, hhd.2.1, hkeep _ _ _ (by omega) hhd.2.2.1, hhd.2.2.2⟩
      refine ⟨hhd.2.2.2, tagByte hhd2, otherByte hhd2, hkeep _ _ _ (by omega) hsz1, ws.length,
        Nat.le_refl _, hkeep _ _ _ (by omega) hcap1,
        by unfold HeapHolds; rw [ho2]; exact hho, fun k hk => ?_⟩
      have := hws2 k hk
      unfold arrDataOff
      rw [show adr p + (24 + 8 * k) = adr p + 24 + 8 * k by omega]
      exact this
  · exact .inl ⟨none, rfl⟩

/-- The element words of the array object at `a` (its size word, then the words). -/
def readWords (m : MemoryState) (a : Nat) : List Nat :=
  (List.range (readLE m (a + 8) 8)).map fun k => readLE m (a + arrDataOff k) 8

theorem readWords_eq {m : MemoryState} {a : Nat} {ps : List Nat} (h : ArrObjAt m a ps) :
    readWords m a = ps ∧ (∀ w ∈ ps, w < 2 ^ 64) ∧ ps.length < 2 ^ 61 := by
  obtain ⟨_, _, _, hsz, cap, hcap, _, hhh, hel⟩ := h
  have hlt := hhh.lt
  unfold arrDataOff at hlt
  refine ⟨?_, fun w hw => ?_, by omega⟩
  · unfold readWords
    rw [readLE_word hsz]
    apply List.ext_getElem (by simp)
    intro k h1 h2
    simp only [List.getElem_map, List.getElem_range]
    exact readLE_word (hel k h2)
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
    exact (PtrAt.lt (hel k hk)).1

/-- The index of a number word: its box, or `2^63` for a number object (every such index is past
    the end of an array). -/
def decIdx (w : Nat) : Nat := if w % 2 = 1 then w / 2 else 2 ^ 63

theorem decIdx_cases {N : NatRep} {m : MemoryState} {w k : Nat} (h : NatObj N m w k) :
    decIdx w = k ∨ (2 ^ 63 ≤ decIdx w ∧ 2 ^ 63 ≤ k) := by
  unfold decIdx
  rcases h with ⟨_, rfl⟩ | ⟨hk, hN⟩
  · left; unfold boxWord; split <;> omega
  · right; have := (N.tag hN).2.1; rw [if_neg (by omega)]; exact ⟨Nat.le_refl _, hk⟩

/-- An update by copy: the new array object of the words `F (readWords m a)`. -/
def updW (F : List Nat → List Nat) (a : Nat) (m : MemoryState) :
    Interp (MemoryState × Array RuntimeValue) :=
  newArrW m (F (readWords m a))

theorem updW_spec (R : RtCtx) (E : REnc) (I : IntRep) {F G : List Nat → List Nat}
    (hFG : ∀ ps : List Nat, ps.length < 2 ^ 61 → F ps = G ps)
    (hF : ∀ ps : List Nat, (∀ w ∈ ps, w < 2 ^ 64) → ∀ w ∈ F ps, w < 2 ^ 64)
    {T : List Nat} {m : MemoryState} {a : Pointer} {ps : List Nat} (hinv : HeapInv m)
    (hobj : ArrObjAt m (adr a) ps) :
    OkOrFail (updW F (adr a) m) fun r => ExtendsX R E I T m r.1 ∧ HeapInv r.1 ∧
      ∃ p : Pointer, r.2 = #[ptrV p] ∧ ArrObjAt r.1 (adr p) (G ps) := by
  obtain ⟨hrw, hps, hlen⟩ := readWords_eq hobj
  unfold updW
  rw [hrw, ← hFG ps hlen]
  exact OkOrFail.mono (newArrW_spec hinv (hF ps hps)) fun r ⟨he, hi, p, hp, ho⟩ =>
    ⟨he.toX R E I T, hi, p, hp, ho⟩

/-- `lean_array_set`, `lean_array_fset` by copy (the index of `decIdx`). -/
def setW (args : Array RuntimeValue) (m : MemoryState) : Interp (MemoryState × Array RuntimeValue) :=
  match args.toList with
  | [.addr (.val a), .addr (.val i), .addr (.val v)] =>
    updW (fun ps => ps.set (decIdx (adr i)) (adr v)) (adr a) m
  | _ => .fail none

def fsetW (args : Array RuntimeValue) (m : MemoryState) : Interp (MemoryState × Array RuntimeValue) :=
  match args.toList with
  | [.addr (.val a), .addr (.val i), .addr (.val v)] =>
    updW (fun ps => if decIdx (adr i) < ps.length then ps.set (decIdx (adr i)) (adr v) else ps)
      (adr a) m
  | _ => .fail none

/-- `lean_array_fswap`, `lean_array_swap` by copy. -/
def swapWW (args : Array RuntimeValue) (m : MemoryState) :
    Interp (MemoryState × Array RuntimeValue) :=
  match args.toList with
  | [.addr (.val a), .addr (.val i), .addr (.val j)] =>
    updW (swapW (decIdx (adr i)) (decIdx (adr j))) (adr a) m
  | _ => .fail none

/-- `lean_array_pop` by copy. -/
def popW (args : Array RuntimeValue) (m : MemoryState) : Interp (MemoryState × Array RuntimeValue) :=
  match args.toList with
  | [.addr (.val a)] => updW List.dropLast (adr a) m
  | _ => .fail none

/-- `lean_mk_array (n, v)`: `n` copies of the word of `v` (a failure on a number object). -/
def replW (args : Array RuntimeValue) (m : MemoryState) : Interp (MemoryState × Array RuntimeValue) :=
  match args.toList with
  | [.addr (.val c), .addr (.val v)] =>
    if adr c % 2 = 1 then newArrW m (List.replicate (adr c / 2) (adr v)) else .fail none
  | _ => .fail none

theorem mem_set_lt {ps : List Nat} {k x w : Nat} (hps : ∀ w ∈ ps, w < 2 ^ 64) (hx : x < 2 ^ 64)
    (hw : w ∈ ps.set k x) : w < 2 ^ 64 := by
  rcases List.mem_or_eq_of_mem_set hw with h | h
  · exact hps w h
  · rw [h]; exact hx

theorem setW_spec (R : RtCtx) (E : REnc) (I : IntRep) : ArrSetX R E I setW := by
  intro i v k m₀ hk T m a ps hinv hobj _
  simp only [setW, ptrV, Array.toList_append, List.cons_append, List.nil_append]
  refine updW_spec R E I (F := fun qs => qs.set (decIdx (adr i)) (adr v))
    (G := fun qs => qs.set k (adr v)) (fun qs hl => ?_)
    (fun qs hps w hw => mem_set_lt hps (UInt64.toNat_lt _) hw) hinv hobj
  rcases decIdx_cases hk with h | ⟨h1, h2⟩
  · simp only [h]
  · rw [List.set_eq_of_length_le (by omega), List.set_eq_of_length_le (by omega)]

theorem fsetW_spec (R : RtCtx) (E : REnc) (I : IntRep) : ArrFSetX R E I fsetW := by
  intro i v k m₀ hk T m a ps hinv hobj _
  simp only [fsetW, ptrV, Array.toList_append, List.cons_append, List.nil_append]
  refine updW_spec R E I
    (F := fun qs => if decIdx (adr i) < qs.length then qs.set (decIdx (adr i)) (adr v) else qs)
    (G := fun qs => if k < qs.length then qs.set k (adr v) else qs) (fun qs hl => ?_)
    (fun qs hps w hw => ?_) hinv hobj
  · rcases decIdx_cases hk with h | ⟨h1, h2⟩
    · simp only [h]
    · rw [if_neg (by omega), if_neg (by omega)]
  · split at hw
    · exact mem_set_lt hps (UInt64.toNat_lt _) hw
    · exact hps w hw

theorem swapW_none {ps : List Nat} {k l : Nat} (h : ps.length ≤ k ∨ ps.length ≤ l) :
    swapW k l ps = ps := by
  unfold swapW
  rcases h with h | h
  · rw [List.getElem?_eq_none h]
  · cases ps[k]? <;> simp [List.getElem?_eq_none h]

theorem swapWW_spec (R : RtCtx) (E : REnc) (I : IntRep) (f : RtFn) (hf : f = swapWW) :
    ArrSwapX R E I f := by
  subst hf
  intro i j k l m₀ hk hl T m a ps hinv hobj _
  simp only [swapWW, ptrV, Array.toList_append, List.cons_append, List.nil_append]
  refine updW_spec R E I (F := swapW (decIdx (adr i)) (decIdx (adr j))) (G := swapW k l)
    (fun ps hlen => ?_) (fun ps hps w hw => ?_) hinv hobj
  · rcases decIdx_cases hk with h | ⟨h1, h2⟩
    · rcases decIdx_cases hl with h' | ⟨h1', h2'⟩
      · rw [h, h']
      · rw [swapW_none (.inr (by omega)), swapW_none (.inr (by omega))]
    · rw [swapW_none (.inl (by omega)), swapW_none (.inl (by omega))]
  · unfold swapW at hw
    split at hw
    · rename_i x y hx hy
      have hx' : x < 2 ^ 64 := hps x (List.mem_of_getElem? hx)
      have hy' : y < 2 ^ 64 := hps y (List.mem_of_getElem? hy)
      exact mem_set_lt (fun w hw => mem_set_lt hps hy' hw) hx' hw
    · exact hps w hw

theorem popW_spec (R : RtCtx) (E : REnc) (I : IntRep) : ArrPopX R E I popW := by
  intro T m a ps hinv hobj _
  simp only [popW, ptrV, Array.toList_append]
  exact updW_spec R E I (F := List.dropLast) (G := List.dropLast) (fun _ _ => rfl)
    (fun ps hps w hw => hps w ((List.dropLast_sublist ps).subset hw)) hinv hobj

theorem replW_spec (R : RtCtx) (E : REnc) (I : IntRep) : ArrReplX R E I replW := by
  intro T m c v n hinv hn
  simp only [replW, ptrV]
  split
  · rename_i hodd
    rcases hn with ⟨_, hc⟩ | ⟨_, hN⟩
    · have : adr c / 2 = n := by rw [hc]; unfold boxWord; omega
      rw [this]
      exact OkOrFail.mono (newArrW_spec hinv fun w hw => by
          rw [List.eq_of_mem_replicate hw]; exact UInt64.toNat_lt _)
        fun r ⟨he, hi, p, hp, ho⟩ => ⟨he.toX R E I T, hi, p, hp, ho⟩
    · have := (R.nat.tag hN).2.1; omega
  · exact .inl ⟨none, rfl⟩

/-! ## The oracle -/

/-- A failing entry point. -/
def failW (_ : Array RuntimeValue) (_ : MemoryState) : Interp (MemoryState × Array RuntimeValue) :=
  .fail none

/-- The table of the oracle: the entry points that return, by symbol. -/
def rtTable : List (ByteArray × (Array RuntimeValue → MemoryState →
    Interp (MemoryState × Array RuntimeValue))) :=
  [(sym "lean_array_get_size", sizeW), (sym "lean_array_fget", fgetW),
   (sym "lean_array_push", pushW), (sym "lean_array_set", setW), (sym "lean_array_fset", fsetW),
   (sym "lean_array_fswap", swapWW), (sym "lean_array_swap", swapWW), (sym "lean_array_pop", popW),
   (sym "lean_mk_array", replW),
   (sym "lean_array_get", getW), (sym "lean_mk_empty_array_with_capacity", mkEmptyW),
   (sym "lean_nat_to_int", ofNatW Int.ofNat), (sym "lean_int_neg_succ_of_nat", ofNatW Int.negSucc),
   (sym "lean_int_add", int2W (· + ·)), (sym "lean_int_sub", int2W (· - ·)),
   (sym "lean_int_mul", int2W (· * ·)), (sym "lean_int_neg", int1W (- ·)),
   (sym "lean_int_ediv", int2W (· / ·)), (sym "lean_int_emod", int2W (· % ·)),
   (sym "lean_int_div", int2W Int.tdiv), (sym "lean_int_mod", int2W Int.tmod),
   (sym "lean_int_div_exact", int2W (· / ·)),
   (sym "lean_int_dec_eq", cmp2W fun y z => decide (y = z)),
   (sym "lean_int_dec_lt", cmp2W fun y z => decide (y < z)),
   (sym "lean_int_dec_le", cmp2W fun y z => decide (y ≤ z)),
   (sym "lean_int_dec_nonneg", cmp1W fun z => decide (0 ≤ z)),
   (sym "lean_nat_abs", natAbsW)]

/-- **The witness oracle**: the entry points of `rtTable`; every other symbol fails. -/
def rtX : CallOracle := fun s => ((rtTable.lookup s).getD failW)

theorem failW_ok {Q : MemoryState × Array RuntimeValue → Prop} (a : Array RuntimeValue)
    (m : MemoryState) : OkOrFail (failW a m) Q := .inl ⟨none, rfl⟩

/-- **The witness meets the models** of the `Array` and `Int` entry points, for every value
    context and encodings, at the small-integer representation. -/
theorem rtX_models (R : RtCtx) (E : REnc) : RtModelsX R E intSmall rtX where
  arrSize := sizeW_spec R E intSmall
  arrFGet := fgetW_spec R E intSmall
  arrGet := getW_spec R E intSmall
  arrPush := pushW_spec R E intSmall
  arrSet := setW_spec R E intSmall
  arrFSet := fsetW_spec R E intSmall
  arrFSwap := swapWW_spec R E intSmall _ rfl
  arrSwap := swapWW_spec R E intSmall _ rfl
  arrPop := popW_spec R E intSmall
  arrEmpty := mkEmptyW_spec R E intSmall
  arrRepl := replW_spec R E intSmall
  intOfNat := ofNatW_spec R Int.ofNat
  intNegSucc := ofNatW_spec R Int.negSucc
  intAdd := int2W_spec _
  intSub := int2W_spec _
  intMul := int2W_spec _
  intNeg := int1W_spec _
  intEDiv := int2W_spec _
  intEMod := int2W_spec _
  intTDiv := int2W_spec _
  intTMod := int2W_spec _
  intDivExact := int2W_spec _
  intDecEq := cmp2W_spec fun y z => decide (y = z)
  intDecLt := cmp2W_spec fun y z => decide (y < z)
  intDecLe := cmp2W_spec fun y z => decide (y ≤ z)
  intDecNonneg := cmp1W_spec fun z => decide (0 ≤ z)
  intNatAbs := natAbsW_spec R

/-! ## It returns -/

/-- `lean_int_add` on the boxes of `2` and `-5` returns the box of `-3`. -/
theorem rtX_add (m : MemoryState) :
    rtX (sym "lean_int_add") #[ptrV (ptrAt (intBoxWord 2)), ptrV (ptrAt (intBoxWord (-5)))] m =
      .ok (m, #[ptrV (ptrAt (intBoxWord (-3)))]) := by
  have h : rtX (sym "lean_int_add") = int2W (· + ·) := by
    simp [rtX, rtTable, sym_beq_sym, List.lookup]
  have h2 : intOfWord (intBoxWord 2) = 2 := intOfWord_box (by unfold SmallInt; decide)
  have h5 : intOfWord (intBoxWord (-5)) = -5 := intOfWord_box (by unfold SmallInt; decide)
  rw [h]
  simp only [int2W, retInt, ptrV, List.toList_toArray, adr_ptrAt_box, h2, h5]
  rw [if_pos (by unfold SmallInt; decide)]
  rfl

end PureVeirTest.EmitRealWitness
