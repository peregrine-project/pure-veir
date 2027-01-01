import PureVeir.Proof.EmitReal.Kinds
import PureVeirTest.EmitRealInPlace

/-!
# Arrays as a further kind of objects: the lemmas apply

* `encA`: the encoding of arrays of pass B, `Array.mk □ l` with `l` a list spine. It decodes
  constructor values only (`encA_onCtor`) and keeps the condition on scalar fields (`encA_xval`).
* `mem1`: a memory with one array object of one element (the boxed number 1), count one.
  `cheap1`: it is a counted heap whose held references are the array and the box of 2.
  `write1`: `arrStore_one` applies to it: the store in place gives the array of the number 2.
* `write1_rt`: the runtime contract's `lean_array_fset` applies to the same array, for the witness
  of the contract that writes in place (`rtXIP`); `UpdOk` comes from the count.
* `alloc1`, `read1`: allocation and read, for the same witness.
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof Veir Veir.Data
open PureVeirTest.EmitRealWitness PureVeirTest.EmitRealInPlace

namespace PureVeirTest.ArrKinds

/-! ## The encoding -/

/-- The elements of a list spine. -/
def spine : IVal → Option (List IVal)
  | .ctor _ [] [] => some []
  | .ctor _ [x, xs] [] => (spine xs).map (x :: ·)
  | _ => none

/-- Arrays as `Array.mk □ l`; no integers. -/
def encA : REnc where
  arr
    | .ctor i [_, l] [] => if i.name = ``Array.mk then spine l else none
    | _ => none
  int _ := none

theorem encA_onCtor : encA.OnCtor := by
  intro v hv
  refine ⟨?_, rfl, rfl⟩
  cases v with
  | ctor i os sc => exact absurd rfl (hv i os sc)
  | _ => rfl

theorem spine_xval {R : RtCtx} (v : IVal) : ∀ xs, spine v = some xs → XVal R v → XVals R xs := by
  fun_induction spine v with
  | case1 => intro xs h _; cases h; trivial
  | case2 i x l ih =>
    intro xs h hx
    obtain ⟨ys, hy, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨hx.2.1, ih ys hy hx.2.2.1⟩
  | case3 => intro xs h; cases h

theorem encA_xval {R : RtCtx} (v : IVal) (xs : List IVal) (h : encA.arr v = some xs)
    (hx : XVal R v) : XVals R xs := by
  simp only [encA] at h
  split at h
  · split at h
    · exact spine_xval _ _ h hx.2.2.1
    · cases h
  · cases h

/-! ## A memory with an array of count one -/

def ciNil : CtorInfo := ⟨``List.nil, 0, 0, 0, 0⟩
def ciCons : CtorInfo := ⟨``List.cons, 1, 2, 0, 0⟩
def ciArr : CtorInfo := ⟨``Array.mk, 0, 2, 0, 0⟩

/-- The value of `#[n]`. -/
def arr1 (n : Nat) : IVal := .ctor ciArr [.erased, .ctor ciCons [.num n, .ctor ciNil [] []] []] []

theorem arr1_enc (n : Nat) : encA.arr (arr1 n) = some [.num n] := by
  simp [encA, arr1, ciArr, spine]

/-- The bytes of the object: count 1, `m_other` 0, tag 246, size 1, capacity 1, the box of 1. -/
def bs1 : List UInt8 :=
  [1, 0, 0, 0, 0, 0, 0, 246, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0]

def mem1 : MemoryState :=
  { bytes := Std.ExtHashMap.ofList (bs1.zipIdx.map fun (b, i) => (UInt64.ofNat (65536 + i), ⟨b, 0⟩))
    objects := #[{ base := 0, size := 0 }, { base := 65536, size := 32 }] }

theorem mem1_inv : HeapInv mem1 := by
  refine ⟨fun s i h => by simp [mem1] at h, fun o ho => ?_⟩
  simp only [mem1, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl <;> decide

theorem mem1_holds {a n : Nat} (h1 : 65536 ≤ a) (h2 : a + n ≤ 65568) : HeapHolds mem1 a n :=
  ⟨{ base := 65536, size := 32 }, by simp [mem1], rfl, rfl, h1, h2, by decide⟩

/-- The `k` bytes of the word `w` are at `a`, as a check. -/
def wordB (a k w : Nat) : Bool :=
  decide (65536 ≤ a ∧ a + k ≤ 65568) &&
    (List.range k).all fun i => bs1.getD (a - 65536 + i) 0 == (leBytes k w).getD i 0

/-- The byte `i` of the object. -/
theorem mem1_byte {i : Nat} (hi : i < bs1.length) :
    mem1.byte (UInt64.ofNat (65536 + i)) = ⟨bs1[i], 0⟩ := by
  refine Std.ExtHashMap.getD_ofList_of_mem (beq_self_eq_true _) ?_
    (List.mem_map.mpr ⟨(bs1[i], i), ?_, rfl⟩)
  · have h : (bs1.zipIdx.map fun (b, i) => ((UInt64.ofNat (65536 + i), ⟨b, 0⟩) : UInt64 × MemoryByte))
        |>.Pairwise fun a b => (a.1 == b.1) = false := by decide +kernel
    exact h
  · exact List.mem_of_getElem? (i := i) (by simp [List.getElem?_zipIdx, hi])

theorem wordB_bytes {a k w : Nat} (h : wordB a k w = true) : ∀ i (hi : i < (leBytes k w).length),
    mem1.byte (UInt64.ofNat (a + i)) = ⟨(leBytes k w)[i], 0⟩ := by
  intro i hi
  have hk : i < k := by simpa using hi
  obtain ⟨h12, h3⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h1, h2⟩ := of_decide_eq_true h12
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h1
  have hl : j + i < bs1.length := by
    have : bs1.length = 32 := rfl
    omega
  have h4 := beq_iff_eq.mp (List.all_eq_true.mp h3 i (List.mem_range.mpr hk))
  rw [Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hl, Option.getD_some,
    Option.getD_some] at h4
  rw [Nat.add_assoc, mem1_byte hl, h4]

theorem mem1_scalar {a k w : Nat} (h1 : 65536 ≤ a) (h2 : a + k ≤ 65568) (hw : w < 2 ^ (8 * k))
    (hb : wordB a k w = true) : ScalarAt mem1 a k w :=
  ⟨hw, mem1_holds h1 (by simpa using h2), wordB_bytes hb⟩

theorem mem1_arr : ArrObjAt mem1 65536 [3] := by
  refine ⟨rfl, mem1_scalar (by decide) (by decide) (by decide) (by decide +kernel),
    mem1_scalar (by decide) (by decide) (by decide) (by decide +kernel),
    mem1_scalar (by decide) (by decide) (by decide) (by decide +kernel), 1, Nat.le_refl _,
    mem1_scalar (by decide) (by decide) (by decide) (by decide +kernel),
    mem1_holds (by decide) (by decide), fun k hk => ?_⟩
  obtain rfl : k = 0 := by simpa using hk
  show ScalarAt mem1 (65536 + arrDataOff 0) 8 3
  exact mem1_scalar (by decide) (by decide) (by decide) (by decide +kernel)

/-- The entry of the array object. -/
def g1 : CEnt := ⟨65536, [3], 1, 32⟩

theorem mem1_obj (j : Nat) (o : MemoryObject) (h : mem1.objects[j]? = some o) (hs : 0 < o.size) :
    j = 1 := by
  match j, h with
  | 0, h => simp [mem1] at h; subst h; simp at hs
  | 1, _ => rfl
  | j + 2, h => simp [mem1] at h

theorem carr1 : CArr mem1 g1 1 where
  ne0 := by decide
  obj := ⟨{ base := 65536, size := 32 }, rfl, rfl, rfl, rfl, rfl, by decide⟩
  uniq j o hj _ _ _ hs := mem1_obj j o hj hs
  count := ⟨by decide, wordB_bytes (by decide +kernel)⟩
  arr := mem1_arr
  inside cap hc := by
    obtain ⟨-, -, -, -, -⟩ := mem1_arr
    have : cap = 1 := PtrAt.unique hc
      (mem1_scalar (w := 1) (by decide) (by decide) (by decide) (by decide +kernel))
    subst this; decide
  excl j o hj hji hs := absurd (mem1_obj j o hj hs) hji

/-- The references held: the array, and the box of the number 2. -/
theorem refs1 : refs [g1] [65536, 5] 65536 = 1 := by decide

theorem cheap1 : CHeapX [g1] mem1 [g1] (g1.a :: [5]) where
  udisj := ⟨by simp, by simp [g1], by simp⟩
  sub := by simp
  nodup := by simp
  obj e he := by
    obtain rfl := List.mem_singleton.mp he
    exact .inr (.inr (refs1 ▸ carr1))
  valid p hp := by
    simp only [g1, List.cons_append, List.nil_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact .inr (.inl (by simp [g1]))
    · exact .inl rfl
    · exact .inl rfl
  uobj e he := by
    obtain rfl := List.mem_singleton.mp he
    exact ⟨{ base := 65536, size := 32 }, rfl, rfl, rfl⟩

theorem closed1 : CClosed [g1] (g1.a :: [5]) := by
  intro p hp
  simp only [g1, List.cons_append, List.nil_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact .inr (by simp [g1])
  · exact .inl rfl
  · exact .inl rfl

/-! ## The write in place -/

theorem intSmall_up : intSmall.Up := fun _ h => h

/-- A context with arrays. -/
abbrev RA1 (R : RtCtx) : RtCtx := R.withArr encA intSmall intSmall_up

theorem num_rel (R : RtCtx) (m : MemoryState) (n : Nat) (hn : n < 2 ^ 63) :
    RObj (RA1 R) m (.num n) (boxWord n) := by
  rw [RObj]; exact NatObj.box hn

theorem arr1_rel (R : RtCtx) : RObj (RA1 R) mem1 (arr1 1) 65536 :=
  (robj_withArr encA_onCtor _ _).mpr (.arr (arr1_enc 1) mem1_arr
    (.lcons ((robj_withArr encA_onCtor _ _).mp (num_rel R mem1 1 (by decide))) .lnil))

/-- **`arrStore_one` applies**: in `mem1` the store of the box of 2 at the element 0 succeeds, and
    the object at the same address is then the array of the number 2, with count one. -/
theorem write1 (R : RtCtx) :
    ∃ m' m₀', mem1.llvmStore (ptrAt (65536 + arrDataOff 0)) (wordV 5) = .ok m' ∧
      CountView [65536] m₀' m' ∧ RObj (RA1 R) m₀' (arr1 2) 65536 ∧ BytesVal m' 65536 4 1 := by
  obtain ⟨m', m₀', h1, h2, -, h4, -, h6⟩ := arrStore_one (R := R) (hI := intSmall_up) (g := g1)
    (vv := .num 2) encA_onCtor cheap1 (CountView.refl _ _) closed1 (fun _ _ _ h => h) mem1_inv
    encA_xval (by simp) carr1 refs1 (arr1_enc 1) (arr1_rel R) (k := 0) (w := 5) (by decide)
    (by simp) (by decide) (num_rel R mem1 2 (by decide)) ⟨trivial, trivial⟩ trivial
  exact ⟨m', m₀', h1, h2, h4 _ (arr1_enc 2), h6⟩

/-- **The contract's `lean_array_fset` applies** to the same array and value, for the witness that
    writes in place: the condition `UpdOk` comes from the count. -/
theorem write1_rt (R : RtCtx) :
    OkOrFail (rtXIP (sym "lean_array_fset") #[ptrV ⟨65536⟩, ptrV ⟨1⟩, ptrV ⟨5⟩] mem1) fun r =>
      ∃ p : Pointer, r.2 = #[ptrV p] ∧ RObj (RA1 R) r.1 (arr1 2) (adr p) := by
  refine OkOrFail.mono (arrFSet_robj (hI := intSmall_up) (T := []) (a := ⟨65536⟩) (i := ⟨1⟩)
    (v := ⟨5⟩) (vv := .num 2) (k := 0) encA_onCtor (rtXIP_models R encA).arrFSet mem1_inv
    (arr1_enc 1) (arr1_rel R) (NatObj.box (by decide)) (by decide) (num_rel R mem1 2 (by decide))
    ⟨trivial, trivial⟩ trivial fun ps hps => ?_) fun r ⟨_, _, p, hp, h⟩ => ⟨p, hp, h _ (arr1_enc 2)⟩
  refine updOk_of_count_one (g := g1) cheap1 (CountView.refl _ _) closed1 (fun _ _ _ h => h)
    mem1_inv encA_xval (by simp) refs1 fun b hb => ?_
  have hpsw := (coverX_of_cheapX (R := R) (I := intSmall) cheap1 (CountView.refl _ _) closed1
    (fun _ _ _ h => h)).arrWs g1 (by simp) ps hps
  rcases List.mem_cons.mp hb with rfl | hb
  · exact List.mem_append_left _ (List.mem_singleton.mpr rfl)
  · exact List.mem_append_right _ (hpsw b hb)

/-! ## Allocation and read -/

/-- The value of `#[]`. -/
def arr0 : IVal := .ctor ciArr [.erased, .ctor ciNil [] []] []

theorem arr0_enc : encA.arr arr0 = some [] := by simp [encA, arr0, ciArr, spine]

theorem alloc1 (R : RtCtx) (m : MemoryState) (hinv : HeapInv m) :
    OkOrFail (rtXIP (sym "lean_mk_empty_array_with_capacity") #[ptrV ⟨1⟩] m) fun r =>
      ∃ p : Pointer, r.2 = #[ptrV p] ∧ RObj (RA1 R) r.1 arr0 (adr p) :=
  OkOrFail.mono (arrEmpty_robj (hI := intSmall_up) (T := []) (c := ⟨1⟩) (n := 0) encA_onCtor
      (rtXIP_models R encA).arrEmpty hinv (NatObj.box (by decide)))
    fun _ ⟨_, _, p, hp, h⟩ => ⟨p, hp, h _ arr0_enc⟩

theorem read1 (R : RtCtx) :
    OkOrFail (rtXIP (sym "lean_array_fget") #[ptrV ⟨65536⟩, ptrV ⟨1⟩] mem1) fun r =>
      ∃ x : Pointer, r.2 = #[ptrV x] ∧ RObj (RA1 R) r.1 (.num 1) (adr x) :=
  OkOrFail.mono (arrFGet_robj (hI := intSmall_up) (T := []) (a := ⟨65536⟩) (i := ⟨1⟩) (k := 0)
      encA_onCtor (rtXIP_models R encA).arrFGet mem1_inv (arr1_enc 1) (arr1_rel R)
      (NatObj.box (by decide)) (by decide) ⟨trivial, trivial⟩)
    fun _ ⟨_, _, x, hx, h⟩ => ⟨x, hx, h⟩

end PureVeirTest.ArrKinds
