import PureVeirTest.BigNatNonVacuity

/-!
# `RuntimeSpec` is satisfiable by a runtime that returns

A representation of runtime numbers (`NW`: a 24-byte heap object with the header of tag 250 and
the value in two 64-bit words, for values in `[2^63, 2^128)`) and a runtime (`extW`) whose
`lean_big_usize_to_nat` allocates such an object (`mkNat`: `pg_alloc`'s allocation and three
`i64` stores) and whose other entry points fail. `rtW_spec`: the module of `big70` with these
externals meets `RuntimeSpec NW (interpretSym M) ps`; the hypothesis of `bigSR_correct` is
satisfiable by a runtime whose overflow constructor returns.
-/

open Lean PureVeir.Impure PureVeir.Compiler PureVeir.Proof Veir Veir.Data

namespace PureVeirTest.RtWitness

/-- The witness's runtime number object at `a` of value `n`. -/
def At2 (m : MemoryState) (a n : Nat) : Prop :=
  2 ^ 63 ≤ n ∧ n < 2 ^ 128 ∧ HeaderAt m a 250 0 ∧ HeapHolds m a 24 ∧
    WordAt m (a + 8) (n % 2 ^ 64) ∧ WordAt m (a + 16) (n / 2 ^ 64)

def NW : NatRep where
  At := At2
  mono he h := ⟨h.1, h.2.1, h.2.2.1.mono he, h.2.2.2.1.mono he, ScalarAt.mono he h.2.2.2.2.1,
    ScalarAt.mono he h.2.2.2.2.2⟩
  up hm h := ⟨h.1, h.2.1, h.2.2.1.up hm, h.2.2.2.1.up hm, ScalarAt.up hm h.2.2.2.2.1,
    ScalarAt.up hm h.2.2.2.2.2⟩
  tag h := ⟨h.2.2.2.1.sub (by omega) (by omega), h.2.2.1.2.2.2, tagByte h.2.2.1⟩

/-- Allocation of the witness object of `n` and its three words. -/
def mkNat (m : MemoryState) (n : Nat) : Interp (MemoryState × Array RuntimeValue) := do
  let (m1, p) ← m.alloc (UInt64.ofNat 24) none
  let m2 ← m1.llvmStore (ptrAt p.address.toNat) (.int 64 (.val (BitVec.ofNat 64 (headerWord 250 0))))
  let m3 ← m2.llvmStore (ptrAt (p.address.toNat + 8)) (.int 64 (.val (BitVec.ofNat 64 (n % 2 ^ 64))))
  let m4 ← m3.llvmStore (ptrAt (p.address.toNat + 16)) (.int 64 (.val (BitVec.ofNat 64 (n / 2 ^ 64))))
  return (m4, #[.addr (.val p)])

theorem alloc_not_ub (m : MemoryState) (n : UInt64) (f : Option Nat) (e : Option OperationPtr) :
    m.alloc n f ≠ .ub e := by
  unfold MemoryState.alloc
  dsimp only
  split <;> simp

/-- `mkNat` fails only where the allocation fails; otherwise it returns a witness object. -/
theorem mkNat_spec' {m : MemoryState} {n : Nat} (hinv : HeapInv m) (h1 : 2 ^ 63 ≤ n)
    (h2 : n < 2 ^ 128) :
    (∃ e, m.alloc (UInt64.ofNat 24) none = .fail e ∧ mkNat m n = .fail e) ∨
      ∃ r, mkNat m n = .ok r ∧ RtAlloc m r.1 ∧ ∃ p' : Pointer, r.2 = #[.addr (.val p')] ∧
        NatObj NW r.1 p'.address.toNat n := by
  unfold mkNat
  cases ha : m.alloc (UInt64.ofNat 24) none with
  | ub e => exact absurd ha (alloc_not_ub _ _ _ _)
  | fail e => exact .inl ⟨e, rfl, by simp⟩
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
      (BitVec.ofNat 64 (headerWord 250 0))
    have ho2 := MemoryState.llvmStore_objects hs2
    have hlive2 : ∀ j, j + 8 ≤ 24 → LiveHolds m2 (a + j) 8 := fun j hj => by
      unfold LiveHolds; rw [ho2.1]; exact hlive1 j hj
    obtain ⟨m3, hs3⟩ := llvmStore_i64_ok (hlive2 8 (by omega)) (by omega)
      (BitVec.ofNat 64 (n % 2 ^ 64))
    have ho3 := MemoryState.llvmStore_objects hs3
    have hlive3 : ∀ j, j + 8 ≤ 24 → LiveHolds m3 (a + j) 8 := fun j hj => by
      unfold LiveHolds; rw [ho3.1]; exact hlive2 j hj
    obtain ⟨m4, hs4⟩ := llvmStore_i64_ok (hlive3 16 (by omega)) (by omega)
      (BitVec.ofNat 64 (n / 2 ^ 64))
    have ho4 := MemoryState.llvmStore_objects hs4
    refine .inr ⟨(m4, #[.addr (.val p)]), ?_, ?_⟩
    · simp only [Interp.bind_ok]
      rw [hadef, show a = a + 0 from rfl, hs2]
      simp only [Interp.bind_ok, hs3, hs4]; rfl
    have ha64 : ∀ j, j ≤ 24 → (ptrAt (a + j)).address.toNat = a + j := fun j hj =>
      ptrAt_address (by omega)
    have hsb : ∀ v : BitVec 64, storeBytes (.int 64 (.val v)) = 8 := fun v => rfl
    -- the bytes below `a` are unchanged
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
    -- the three words
    have hw : ∀ (j v : Nat), j + 8 ≤ 24 → v < 2 ^ 64 →
        (∀ i, i < 8 → m4.byte (UInt64.ofNat (a + j + i)) = ⟨UInt8.ofNat (v / 2 ^ (8 * i)), 0⟩) →
        WordAt m4 (a + j) v := fun j v hj hv hb =>
      ⟨hv, hhold4.sub (by omega) (by simp; omega), fun i hi => by
        simp only [leBytes_length] at hi
        rw [leBytes_getElem]; exact hb i hi⟩
    have hhdr : WordAt m4 a (headerWord 250 0) := by
      have := hw 0 (headerWord 250 0) (by omega) (headerWord_lt' (by decide) (by decide)) fun i hi => by
        rw [llvmStore_byte_other hs4 (by omega) (by rw [hsb, ha64 16 (by omega)]; omega)
            (.inl (by rw [ha64 16 (by omega)]; omega)),
          llvmStore_byte_other hs3 (by omega) (by rw [hsb, ha64 8 (by omega)]; omega)
            (.inl (by rw [ha64 8 (by omega)]; omega))]
        exact llvmStore_int_bytes' (by simp) (headerWord_lt' (by decide) (by decide)) (by omega) hs2 hi
      simpa using this
    have hlo : WordAt m4 (a + 8) (n % 2 ^ 64) :=
      hw 8 _ (by omega) (Nat.mod_lt _ (by decide)) fun i hi => by
        rw [llvmStore_byte_other hs4 (by omega) (by rw [hsb, ha64 16 (by omega)]; omega)
            (.inl (by rw [ha64 16 (by omega)]; omega))]
        exact llvmStore_int_bytes' (by simp) (Nat.mod_lt _ (by decide)) (by omega) hs3 hi
    have hhi : WordAt m4 (a + 16) (n / 2 ^ 64) :=
      hw 16 _ (by omega) (by omega) fun i hi =>
        llvmStore_int_bytes' (by simp) (by omega) (by omega) hs4 hi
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
      exact .inr ⟨h1, h1, h2, ⟨by decide, by decide, hhdr, by omega⟩, hhold4, hlo, hhi⟩

theorem mkNat_spec {m : MemoryState} {n : Nat} (hinv : HeapInv m) (h1 : 2 ^ 63 ≤ n)
    (h2 : n < 2 ^ 128) :
    OkOrFail (mkNat m n) fun r => RtAlloc m r.1 ∧ ∃ p' : Pointer, r.2 = #[.addr (.val p')] ∧
      NatObj NW r.1 p'.address.toNat n :=
  (mkNat_spec' hinv h1 h2).imp (fun ⟨e, _, he⟩ => ⟨e, he⟩) id

/-- The allocation succeeds when there is room below the heap limit. -/
theorem alloc_room {m : MemoryState} {n : UInt64} (h1 : m.nextBase + n.toNat + 1 ≤ 2 ^ 64)
    (h2 : m.nextBase + n.toNat + 1 ≤ m.heapLimit) (e : Option OperationPtr) :
    m.alloc n none ≠ .fail e := by
  unfold MemoryState.alloc
  dsimp only
  rw [if_neg (by omega)]
  simp

/-! ## Reading a witness object -/

/-- The little-endian value of the `k` bytes from `a`. -/
def readLE (m : MemoryState) : Nat → Nat → Nat
  | _, 0 => 0
  | a, k + 1 => (m.byte (UInt64.ofNat a)).value.toNat + 256 * readLE m (a + 1) k

theorem readLE_eq {m : MemoryState} : ∀ (k a w : Nat),
    (∀ i, i < k → m.byte (UInt64.ofNat (a + i)) = ⟨UInt8.ofNat (w / 2 ^ (8 * i)), 0⟩) →
    readLE m a k = w % 2 ^ (8 * k)
  | 0, a, w, _ => by simp [readLE, Nat.mod_one]
  | k + 1, a, w, h => by
    have h0 := h 0 (by omega)
    simp only [Nat.add_zero, Nat.mul_zero, Nat.pow_zero, Nat.div_one] at h0
    have ih := readLE_eq k (a + 1) (w / 256) fun i hi => by
      have := h (i + 1) (by omega)
      rw [show a + (i + 1) = a + 1 + i by omega, show 8 * (i + 1) = 8 + 8 * i by omega,
        Nat.pow_add, ← Nat.div_div_eq_div_mul] at this
      exact this
    simp only [readLE, h0, ih, UInt8.toNat_ofNat]
    rw [show 8 * (k + 1) = 8 + 8 * k by omega, Nat.pow_add, Nat.mod_mul]
    rfl

theorem readLE_word {m : MemoryState} {a w : Nat} (h : WordAt m a w) : readLE m a 8 = w := by
  obtain ⟨hw, -, hb⟩ := h
  rw [readLE_eq 8 a w fun i hi => by
    have := hb i (by simp; exact hi)
    rw [leBytes_getElem] at this; exact this]
  exact Nat.mod_eq_of_lt hw

/-- The number a pointer represents (`NatObj NW`): a box, or the two words of a witness object. -/
def decodeW (m : MemoryState) (p : Pointer) : Nat :=
  if p.address.toNat % 2 = 1 then p.address.toNat / 2
  else readLE m (p.address.toNat + 8) 8 + 2 ^ 64 * readLE m (p.address.toNat + 16) 8

theorem decodeW_eq {m : MemoryState} {p : Pointer} {n : Nat} (h : NatObj NW m p.address.toNat n) :
    decodeW m p = n := by
  unfold decodeW
  rcases h with ⟨hn, hp⟩ | ⟨-, h1, h2, hh, -, hlo, hhi⟩
  · rw [hp]; simp [boxWord]; omega
  · have hev := hh.2.2.2
    rw [if_neg (by omega), readLE_word hlo, readLE_word hhi]
    omega

/-! ## The witness runtime -/

/-- `lean_big_usize_to_nat`: the witness object of a word of `2^63` or more. -/
def wordW (args : Array RuntimeValue) (m : MemoryState) : Interp (MemoryState × Array RuntimeValue) :=
  match args.toList with
  | [.int 64 (.val x)] => if 2 ^ 63 ≤ x.toNat then mkNat m x.toNat else .fail none
  | _ => .fail none

/-- `lean_nat_big_add`: the witness object of the sum, for sums below `2^128`. -/
def addW (args : Array RuntimeValue) (m : MemoryState) : Interp (MemoryState × Array RuntimeValue) :=
  match args.toList with
  | [.addr (.val p), .addr (.val q)] =>
    let c := decodeW m p + decodeW m q
    if 2 ^ 63 ≤ c ∧ c < 2 ^ 128 then mkNat m c else .fail none
  | _ => .fail none

/-- The witness runtime: `pg_alloc`, `lean_big_usize_to_nat`, `lean_nat_big_add`; the other
    entry points fail. -/
def extW (s : ByteArray) : Option (Array RuntimeValue → MemoryState → Interp (MemoryState × Array RuntimeValue)) :=
  if s = sym "pg_alloc" then some pgAlloc
  else if s = sym "lean_big_usize_to_nat" then some wordW
  else if s = sym "lean_nat_big_add" then some addW
  else some fun _ _ => .fail none

open PureVeirTest.VeirCheck PureVeirTest.BigNatNonVacuity in
/-- `RuntimeSpec` holds for the module of `big70` with the witness runtime, whose
    `lean_big_usize_to_nat` and `lean_nat_big_add` return (the latter for sums below `2^128`).
    The hypothesis: the runtime entry points are not functions of the parsed module (they are
    declarations), checked below. -/
theorem rtW_spec {ctx : WfIRContext OpCode} {mop : OperationPtr}
    (hfn : ∀ s ∈ rtNames, (moduleEnv ctx mop).functions[sym s]? = none) :
    RuntimeSpec NW (interpretSym (modRt ctx mop extW)) bigPs := by
  have hI : ∀ s ∈ rtNames, ∀ a m, interpretSym (modRt ctx mop extW) (sym s) a m = (extW (sym s)).get! a m := by
    intro s hs a m
    have hne : sym s ≠ sym "pg_alloc" := fun h => by
      have := sym_inj h; subst this; simp [rtNames, rtExterns] at hs
    rw [interpretSym_eq_external (modRt ctx mop extW) (hfn s hs) (g := (extW (sym s)).get!)]
    simp only [modRt, extW, hne, ite_false]
    split <;> (try split) <;> rfl
  have hfail : ∀ s ∈ rtNames, s ≠ "lean_big_usize_to_nat" → s ≠ "lean_nat_big_add" →
      ∀ a m, interpretSym (modRt ctx mop extW) (sym s) a m = .fail none := by
    intro s hs h1 h2 a m
    have hne : sym s ≠ sym "pg_alloc" := fun h => by
      have := sym_inj h; subst this; simp [rtNames, rtExterns] at hs
    rw [hI s hs]
    have h1' : sym s ≠ sym "lean_big_usize_to_nat" := fun h => h1 (sym_inj h)
    have h2' : sym s ≠ sym "lean_nat_big_add" := fun h => h2 (sym_inj h)
    simp only [extW, hne, h1', h2', ite_false]
    rfl
  have hF : ∀ s, s ∈ rtNames → s ≠ "lean_big_usize_to_nat" → s ≠ "lean_nat_big_add" →
      ∀ a m (Q : MemoryState × Array RuntimeValue → Prop),
        OkOrFail (interpretSym (modRt ctx mop extW) (sym s) a m) Q :=
    fun s hs h1 h2 a m Q => .inl ⟨none, hfail s hs h1 h2 a m⟩
  refine ⟨?plat, ?_⟩
  case plat =>
    rintro ⟨g, hg, hu⟩
    simp only [bigPs, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;> simp [usizePrims] at hu
  refine ⟨?add, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?usize, ?_, ?_, ?_, ?_, ?_, ?_, ?calls⟩
  case calls =>
    intro e he m xs _ _ _
    obtain ⟨h1, h2, h3⟩ := (show ∀ e ∈ PureVeir.natCalls, e.sym ∈ rtNames ∧ e.sym ≠ "lean_big_usize_to_nat" ∧
      e.sym ≠ "lean_nat_big_add" by decide +kernel) e he
    exact hF _ h1 h2 h3 _ _ _
  case add =>
    intro m p q a b hinv hp hq hbig
    rw [hI _ (by simp [rtNames, rtExterns])]
    simp only [extW, show sym "lean_nat_big_add" ≠ sym "pg_alloc" from sym_ne (by decide),
      show sym "lean_nat_big_add" ≠ sym "lean_big_usize_to_nat" from sym_ne (by decide), ite_false,
      ite_true, Option.get!_some, addW]
    simp only [Array.toList, decodeW_eq hp, decodeW_eq hq]
    split
    · rename_i hc; exact mkNat_spec hinv hc.1 hc.2
    · exact .inl ⟨none, rfl⟩
  case usize =>
    intro m x hinv hx
    rw [hI _ (by simp [rtNames, rtExterns])]
    simp only [extW, show sym "lean_big_usize_to_nat" ≠ sym "pg_alloc" from sym_ne (by decide),
      ite_false, ite_true, Option.get!_some, wordW]
    simp only [Array.toList, if_pos hx]
    exact mkNat_spec hinv hx (by have := x.isLt; omega)
  all_goals
    simp only [NatFn2, NatCmp2, NatOfWord, NatOvfMul, UOfBigNat]
    intros
    exact hF _ (by simp [rtNames, rtExterns]) (by decide) (by decide) _ _ _

open PureVeirTest.VeirCheck PureVeirTest.BigNatNonVacuity PureVeirTest.PrimNonVacuity in
/-- The runtime entry points are not functions of the parsed module of `big70` (evaluated). -/
def rtNotFns : Bool :=
  match parseModule (compiledP dsBig rootBig).module.print with
  | .ok (ctx, mop) => rtNames.all fun s => ((moduleEnv ctx mop).functions[sym s]?).isNone
  | .error _ => false

/-- info: true -/
#guard_msgs in
#eval rtNotFns

open PureVeirTest.VeirCheck PureVeirTest.BigNatNonVacuity PureVeirTest.PrimNonVacuity in
/-- Evidence for part (ii) (an evaluation, not a proof): VeIR's interpretation of the parsed
    module of `big70` with the witness runtime as its externals returns a witness object whose
    value (`decodeW`) is `2^70`. -/
def runW : String :=
  match parseModule (compiledP dsBig rootBig).module.print with
  | .ok (ctx, mop) =>
    let M := modRt ctx mop extW
    match interpretSym M (sym (mangle (nameStr rootBig))) #[] (MemoryState.ofModule M (2 ^ 20)) with
    | .ok (m', rs) => match rs.toList with
      | [.addr (.val p)] => s!"ok, value {decodeW m' p}, 2^70 = {2 ^ 70}, objects {m'.objects.size}"
      | _ => "ok, unexpected result"
    | .fail _ => "fail"
    | .ub _ => "ub"
  | .error e => s!"parse: {e}"

#eval runW

set_option maxHeartbeats 0 in
open PureVeirTest.VeirCheck PureVeirTest.BigNatNonVacuity in
/-- **The hypothesis of `bigSR_correct` is satisfiable by a runtime that returns**: with the
    witness runtime `extW` and representation `NW`, `bigSR_correct`'s conclusion holds for the
    parsed module of `big70`, from the module checks alone. -/
theorem big70_witness {ctx : WfIRContext OpCode} {mop : OperationPtr} (l : Nat)
    (hb : (MemoryState.ofModule (moduleEnv ctx mop) l).nextBase < 2 ^ 64)
    (hsh : shapesB (moduleEnv ctx mop) PureVeirTest.SimNonVacuity.Tm (tyOfP fnsBig) fnsBig = true)
    (hpa : ((moduleEnv ctx mop).functions[sym "pg_alloc"]?).isNone = true)
    (hfn : (rtNames.all fun s => ((moduleEnv ctx mop).functions[sym s]?).isNone) = true) :
    (∀ k, OkOrFail (knotCallSE PureVeirTest.SimNonVacuity.Tm (interpretSym (modRt ctx mop extW)) fnsBig k
        (sym (mangle (nameStr rootBig))) #[] (MemoryState.ofModule (modRt ctx mop extW) l))
      fun r => Extends (MemoryState.ofModule (modRt ctx mop extW) l) r.1 ∧ HeapInv r.1 ∧
        ∃ rv, r.2 = #[rv] ∧
          Rv (rtOfP dsBig (PrimNonVacuity.compiledP dsBig rootBig).widths NW) r.1 .obj (.num (2 ^ 70)) rv) ∧
    (∀ k r, knotCallSE PureVeirTest.SimNonVacuity.Tm (interpretSym (modRt ctx mop extW)) fnsBig k
        (sym (mangle (nameStr rootBig))) #[] (MemoryState.ofModule (modRt ctx mop extW) l) = .ok r →
      interpretSym (modRt ctx mop extW) (sym (mangle (nameStr rootBig))) #[]
        (MemoryState.ofModule (modRt ctx mop extW) l) = .ok r ∧
      Extends (MemoryState.ofModule (modRt ctx mop extW) l) r.1 ∧ HeapInv r.1 ∧
      ∃ rv, r.2 = #[rv] ∧
        Rv (rtOfP dsBig (PrimNonVacuity.compiledP dsBig rootBig).widths NW) r.1 .obj (.num (2 ^ 70)) rv) :=
  bigSR_correct l extW (by unfold extW; rfl) hb hsh hpa NW (rtW_spec fun s hs => by
    simp only [List.all_eq_true] at hfn
    exact Option.isNone_iff_eq_none.mp (hfn s hs))

end PureVeirTest.RtWitness
