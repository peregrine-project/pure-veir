module

public import PureVeir.Proof.Mpn.Kernels
public import PureVeir.Proof.Mpn.Rep
public import PureVeir.Proof.Mpn.Div
import all Veir.Interpreter.Memory

/-!
# The glue as an interpreter oracle: `RtModels limbRep`

`retNat m ls` returns the number with the limbs `ls` (a normal form): a box below `2^63`, else a
new object. `decodeLimbs m a` reads the normal form of the number at `a`. With the algorithms of
`Glue.lean` and `Div.lean` between them, `glueOracle` runs the 24 entry points in Lean, and
`glueOracle_models : RtModels limbRep glueOracle` holds. The models allow failure, so this alone says
little; the entry points with a number as the result return in every memory with room for it
(`retNat_returns`, `natExt_returns`), and the comparisons and the conversions to words return on
every argument of the right shape (`cmpExt`, `toWordExt`).

This is the oracle form: the algorithms run on lists, not as VeIR functions, and no kernel is
called. It shows that `RtModels` is satisfiable for `limbRep` in all fields at once, and it is what
the VeIR functions of the addition development to the division development are to refine. The transfer lemmas (`natFn2_of_glue`, …) turn a
statement of `Glue.lean` into the field of `RtModels`.
-/

@[expose] public section

namespace PureVeir.Proof.Mpn

open Veir Veir.Data PureVeir.Compiler PureVeir.Proof

/-- The normal form of the number at the address `a`: of a box, or the limbs of an object. -/
def decodeLimbs (m : MemoryState) (a : Nat) : List Nat :=
  if a % 2 = 1 then toLimbs (a / 2)
  else readWords m (readLE m (a + digitsOff) 8) (readLE m (a + sizeOff) 8)

theorem decodeLimbs_eq {m : MemoryState} {a n : Nat} (h : NatObj limbRep m a n) :
    decodeLimbs m a = toLimbs n := by
  unfold decodeLimbs
  rcases h with ⟨-, rfl⟩ | ⟨-, h⟩
  · rw [ite_eq_left (by simp only [boxWord]; omega)]
    congr 1; simp only [boxWord]; omega
  · have hev := (limbRep.tag h).2.1
    obtain ⟨d, ho⟩ := LimbAt.toLimbs h
    rw [ite_eq_right (by omega), ScalarAt.readLE_eq ho.digits, ScalarAt.readLE_eq ho.size]
    exact ho.limbs.words.readWords_eq

/-- Returns the number with the limbs `ls`: a box below `2^63`, else a new object. -/
def retNat (m : MemoryState) (ls : List Nat) : Interp (MemoryState × Array RuntimeValue) :=
  if isBox ls then .ok (m, #[.addr (.val (ptrAt (boxWord (lval ls))))])
  else if 8 * ls.length < 2 ^ 64 then do
    let (m, p) ← mkObj m ls
    return (m, #[.addr (.val p)])
  else .fail none

/-- The postcondition of the entry points with a number as the result. -/
def RetNat (m : MemoryState) (n : Nat) (r : MemoryState × Array RuntimeValue) : Prop :=
  RtAlloc m r.1 ∧ ∃ p' : Pointer, r.2 = #[.addr (.val p')] ∧ NatObj limbRep r.1 p'.address.toNat n

/-- **`retNat` fails for lack of memory or returns the number.** -/
theorem retNat_spec {m : MemoryState} {ls : List Nat} (hinv : HeapInv m) (hN : Norm ls) :
    OkOrFail (retNat m ls) (RetNat m (lval ls)) := by
  unfold retNat
  by_cases hb : isBox ls = true
  · have hlt := (isBox_iff hN).mp hb
    rw [ite_eq_left hb]
    refine .inr ⟨_, rfl, RtAlloc.refl hinv, _, rfl, .inl ⟨hlt, ?_⟩⟩
    exact ptrAt_address (by simp only [boxWord]; omega)
  · have hge : 2 ^ 63 ≤ lval ls := by
      rcases Nat.lt_or_ge (lval ls) (2 ^ 63) with h | h
      · exact absurd ((isBox_iff hN).mpr h) hb
      · exact h
    rw [ite_eq_right hb]
    split
    · rename_i hsz
      rcases mkObj_spec hinv hN.1 hsz with ⟨⟨e, he⟩, -⟩ | ⟨m', p, d, he, hr, ho⟩
      · exact .inl ⟨e, by rw [he]; rfl⟩
      · exact .inr ⟨_, by rw [he]; rfl, hr, p, rfl, .inr ⟨hge, hge, d, ls, ho, hN, rfl⟩⟩
    · exact .inl ⟨none, rfl⟩

/-- The memory has room for the object of `n` (no condition for a number below `2^63`). -/
def RoomFor (m : MemoryState) (n : Nat) : Prop :=
  2 ^ 63 ≤ n → m.nextBase + 8 * (toLimbs n).length + 80 ≤ 2 ^ 64 ∧
    m.nextBase + 8 * (toLimbs n).length + 80 ≤ m.heapLimit

/-- **`retNat` returns the number in every memory with room**: it does not meet the models by
    failing (`RtModels.ofFail`). -/
theorem retNat_returns {m : MemoryState} {ls : List Nat} (hinv : HeapInv m) (hN : Norm ls)
    (hr : RoomFor m (lval ls)) : ∃ r, retNat m ls = .ok r ∧ RetNat m (lval ls) r := by
  rcases retNat_spec hinv hN with ⟨e, he⟩ | h
  · exfalso
    unfold retNat at he
    by_cases hb : isBox ls = true
    · rw [ite_eq_left hb] at he; cases he
    · have hge : 2 ^ 63 ≤ lval ls := by
        rcases Nat.lt_or_ge (lval ls) (2 ^ 63) with h | h
        · exact absurd ((isBox_iff hN).mpr h) hb
        · exact h
      have hroom := hr hge
      rw [toLimbs_lval hN] at hroom
      have hsz : 8 * ls.length < 2 ^ 64 := by omega
      rw [ite_eq_right hb, ite_eq_left hsz] at he
      rcases mkObj_spec hinv hN.1 hsz with ⟨-, h⟩ | ⟨m', p, d, h, -, -⟩
      · exact h hroom
      · rw [h] at he; cases he
  · exact h

/-! ## The entry points -/

/-- An entry point on two numbers, with a number as the result. -/
def natExt (g : List Nat → List Nat → List Nat) : Ext := fun args m =>
  match args.toList with
  | [.addr (.val p), .addr (.val q)] =>
    retNat m (g (decodeLimbs m p.address.toNat) (decodeLimbs m q.address.toNat))
  | _ => .fail none

/-- An entry point on one number, with a number as the result. -/
def natExt1 (g : List Nat → List Nat) : Ext := fun args m =>
  match args.toList with
  | [.addr (.val p)] => retNat m (g (decodeLimbs m p.address.toNat))
  | _ => .fail none

/-- An entry point on two numbers, with a truth value as the result. -/
def cmpExt (g : List Nat → List Nat → Bool) : Ext := fun args m =>
  match args.toList with
  | [.addr (.val p), .addr (.val q)] =>
    .ok (m, #[.int 8 (.val (BitVec.ofNat 8
      (if g (decodeLimbs m p.address.toNat) (decodeLimbs m q.address.toNat) then 1 else 0)))])
  | _ => .fail none

def ofWordExt (g : Nat → List Nat) : Ext := fun args m =>
  match args.toList with
  | [.int 64 (.val x)] => retNat m (g x.toNat)
  | _ => .fail none

def ovfMulExt (g : Nat → Nat → List Nat) : Ext := fun args m =>
  match args.toList with
  | [.int 64 (.val x), .int 64 (.val y)] => retNat m (g x.toNat y.toNat)
  | _ => .fail none

def toWordExt (w : Nat) (g : List Nat → Nat) : Ext := fun args m =>
  match args.toList with
  | [.addr (.val p)] => .ok (m, #[.int w (.val (BitVec.ofNat w (g (decodeLimbs m p.address.toNat))))])
  | _ => .fail none

/-- From the statement on limb lists to the model for every pair of numbers. -/
theorem natFnAll_of_glue {g : List Nat → List Nat → List Nat} {op : Nat → Nat → Nat}
    (h : GlueFn2 g op) : NatFnAll limbRep (natExt g) op := by
  intro m p q a b hinv hp hq
  obtain ⟨ha, va⟩ := toLimbs_spec a
  obtain ⟨hb, vb⟩ := toLimbs_spec b
  obtain ⟨h1, h2⟩ := h _ _ ha hb
  have := retNat_spec hinv h1
  rw [h2, va, vb] at this
  simp only [natExt, decodeLimbs_eq hp, decodeLimbs_eq hq]
  exact this

/-- As `natFnAll_of_glue`, for one number. -/
theorem natFnAll1_of_glue {g : List Nat → List Nat} {op : Nat → Nat}
    (h : ∀ a, Norm a → Norm (g a) ∧ lval (g a) = op (lval a)) :
    NatFnAll1 limbRep (natExt1 g) op := by
  intro m p a hinv hp
  obtain ⟨ha, va⟩ := toLimbs_spec a
  obtain ⟨h1, h2⟩ := h _ ha
  have := retNat_spec hinv h1
  rw [h2, va] at this
  simp only [natExt1, decodeLimbs_eq hp]
  exact this

/-- `Nat.gcd` on limb lists, by the numbers they represent (the VeIR function is `gcdFn`). -/
def gcdGlue (a b : List Nat) : List Nat := toLimbs (Nat.gcd (lval a) (lval b))

/-- `Nat.log2` on limb lists, by the number they represent (the VeIR function is `log2Fn`). -/
def log2Glue (a : List Nat) : List Nat := toLimbs (Nat.log2 (lval a))

theorem gcdGlue_correct : GlueFn2 gcdGlue Nat.gcd := fun _ _ _ _ => toLimbs_spec _

theorem log2Glue_correct (a : List Nat) (_ : Norm a) :
    Norm (log2Glue a) ∧ lval (log2Glue a) = Nat.log2 (lval a) := toLimbs_spec _

/-- An entry point on two numbers returns in every memory with room for its result. -/
theorem natExt_returns {g : List Nat → List Nat → List Nat} {op : Nat → Nat → Nat}
    (h : GlueFn2 g op) {m : MemoryState} {p q : Pointer} {a b : Nat} (hinv : HeapInv m)
    (hp : NatObj limbRep m p.address.toNat a) (hq : NatObj limbRep m q.address.toNat b)
    (hr : RoomFor m (op a b)) :
    ∃ r, natExt g #[.addr (.val p), .addr (.val q)] m = .ok r ∧ RetNat m (op a b) r := by
  obtain ⟨ha, va⟩ := toLimbs_spec a
  obtain ⟨hb, vb⟩ := toLimbs_spec b
  obtain ⟨h1, h2⟩ := h _ _ ha hb
  rw [va, vb] at h2
  have := retNat_returns hinv h1 (by rw [h2]; exact hr)
  rw [h2] at this
  simp only [natExt, decodeLimbs_eq hp, decodeLimbs_eq hq]
  exact this

theorem natFn2_of_glue {g : List Nat → List Nat → List Nat} {op : Nat → Nat → Nat}
    (h : GlueFn2 g op) : NatFn2 limbRep (natExt g) op :=
  fun m p q a b hinv hp hq _ => natFnAll_of_glue h m p q a b hinv hp hq

theorem natCmp2_of_glue {g : List Nat → List Nat → Bool} {rel : Nat → Nat → Bool}
    (h : GlueCmp2 g rel) : NatCmp2 limbRep (cmpExt g) rel := by
  intro m p q a b _ hp hq _
  obtain ⟨ha, va⟩ := toLimbs_spec a
  obtain ⟨hb, vb⟩ := toLimbs_spec b
  refine .inr ⟨_, rfl, rfl, ?_⟩
  simp only [decodeLimbs_eq hp, decodeLimbs_eq hq, h _ _ ha hb, va, vb]

theorem natOfWord_of_glue {g : Nat → List Nat} (h : GlueOfWord g) :
    NatOfWord limbRep (ofWordExt g) := by
  intro m x hinv _
  obtain ⟨h1, h2⟩ := h x.toNat x.isLt
  have := retNat_spec hinv h1
  rw [h2] at this
  exact this

theorem natOvfMul_of_glue {g : Nat → Nat → List Nat} (h : ∀ x y, x < 2 ^ 64 → y < 2 ^ 64 →
    Norm (g x y) ∧ lval (g x y) = x * y) : NatOvfMul limbRep (ovfMulExt g) := by
  intro m x y hinv
  obtain ⟨h1, h2⟩ := h x.toNat y.toNat x.isLt y.isLt
  have := retNat_spec hinv h1
  rw [h2] at this
  exact this

theorem uOfBigNat_of_glue {w : Nat} {g : List Nat → Nat} (h : GlueToWord w g) :
    UOfBigNat limbRep w (toWordExt w g) := by
  intro m p n _ hn hp
  obtain ⟨hN, hv⟩ := toLimbs_spec n
  refine .inr ⟨_, rfl, rfl, ?_⟩
  have hd := decodeLimbs_eq (.inr ⟨hn, hp⟩ : NatObj limbRep m p.address.toNat n)
  have e : BitVec.ofNat w (g (toLimbs n)) = BitVec.ofNat w n := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, h _ hN, hv, Nat.mod_mod]
  simp only [hd, e]

/-! ## Functions on lists of numbers -/

/-- The address of an argument. -/
def ptr? : RuntimeValue → Option Nat
  | .addr (.val p) => some p.address.toNat
  | _ => none

/-- An entry point on a list of numbers, with a number as the result, by its meaning. -/
def natExtN (op : List Nat → Nat) : Ext := fun args m =>
  match args.toList.mapM ptr? with
  | some ps => retNat m (toLimbs (op (ps.map fun a => lval (decodeLimbs m a))))
  | none => .fail none

theorem mapM_link : ∀ xs : List (Pointer × Nat), (linkArgs xs).mapM ptr? = some (xs.map (·.1.address.toNat))
  | [] => rfl
  | x :: xs => by
    have h := mapM_link xs
    simp only [linkArgs, List.map_cons, List.mapM_cons] at h ⊢
    rw [h]; rfl

theorem natFnN_of (op : List Nat → Nat) (ar : Nat) : NatFnN limbRep (natExtN op) ar op := by
  intro m xs hinv _ hx
  have e : (xs.map (·.1.address.toNat)).map (fun a => lval (decodeLimbs m a)) = xs.map (·.2) := by
    rw [List.map_map]
    refine List.map_congr_left fun x h => ?_
    show lval (decodeLimbs m x.1.address.toNat) = x.2
    rw [decodeLimbs_eq (hx x h)]; exact (toLimbs_spec x.2).2
  have h := retNat_spec hinv (toLimbs_spec (op (xs.map (·.2)))).1
  rw [(toLimbs_spec (op (xs.map (·.2)))).2] at h
  simp only [natExtN, mapM_link, e]
  exact h

/-! ## The oracle -/

/-- The 24 entry points of `RtModels` with their algorithms, and the primitives on arrays by their meaning. -/
def glueTable : List (String × Ext) := arrCalls.map (fun A => (A.sym, natExtN A.natF)) ++
  [("lean_nat_big_add", natExt addGlue),
   ("lean_nat_big_sub", natExt subGlue),
   ("lean_nat_big_mul", natExt mulGlue),
   ("lean_nat_big_div", natExt divGlue),
   ("lean_nat_big_mod", natExt modGlue),
   ("lean_nat_big_land", natExt landGlue),
   ("lean_nat_big_lor", natExt lorGlue),
   ("lean_nat_big_xor", natExt xorGlue),
   ("lean_nat_big_shiftr", natExt fun a b => shiftrGlue a (lval b)),
   ("lean_nat_big_eq", cmpExt eqGlue),
   ("lean_nat_big_lt", cmpExt ltGlue),
   ("lean_nat_big_le", cmpExt leGlue),
   ("lean_nat_overflow_mul", ovfMulExt overflowMulGlue),
   ("lean_big_usize_to_nat", ofWordExt ofWordGlue),
   ("lean_big_uint64_to_nat", ofWordExt ofWordGlue),
   ("lean_uint8_of_big_nat", toWordExt 8 (toWordGlue 8)),
   ("lean_uint16_of_big_nat", toWordExt 16 (toWordGlue 16)),
   ("lean_uint32_of_big_nat", toWordExt 32 (toWordGlue 32)),
   ("lean_uint64_of_big_nat", toWordExt 64 (toWordGlue 64)),
   ("lean_usize_of_big_nat", toWordExt 64 (toWordGlue 64)),
   ("lean_nat_pow", natExt fun a b => powGlue a (lval b)),
   ("lean_nat_shiftl", natExt fun a b => shiftlGlue a (lval b)),
   ("lean_nat_gcd", natExt gcdGlue),
   ("lean_nat_log2", natExt1 log2Glue)]

/-- The entry points run in Lean; every other symbol fails. -/
def glueOracle : CallOracle := fun s =>
  match glueTable.find? (fun e => sym e.1 == s) with
  | some e => e.2
  | none => fun _ _ => .fail none

theorem glueOracle_eq {s : String} {f : Ext}
    (h : glueTable.find? (fun e => e.1 == s) = some (s, f)) : glueOracle (sym s) = f := by
  have hc : glueTable.find? (fun e => sym e.1 == sym s) = glueTable.find? (fun e => e.1 == s) := by
    apply List.find?_congr'
    intro e _
    by_cases he : e.1 = s
    · rw [he]; simp
    · rw [beq_false_of_ne he, beq_false_of_ne (sym_ne he)]
  simp only [glueOracle, hc, h]

/-- `glueOracle` has no function for a kernel that is not a primitive on arrays. -/
theorem glueOracle_kernels : ∀ e ∈ natKernels, e.sym ∉ arrCalls.map (·.sym) →
    ∀ a m, ∃ op, glueOracle (sym e.sym) a m = .fail op := by
  have h : ∀ e ∈ natKernels, e.sym ∉ arrCalls.map (·.sym) → glueTable.find? (fun g => g.1 == e.sym) = none := by
    intro e he hne
    exact Option.isNone_iff_eq_none.mp
      ((show ∀ e ∈ natKernels, e.sym ∉ arrCalls.map (·.sym) →
        (glueTable.find? (fun g => g.1 == e.sym)).isNone = true by decide +kernel) e he hne)
  intro e he hne a m
  have hc : glueTable.find? (fun g => sym g.1 == sym e.sym) = none := by
    rw [List.find?_eq_none]
    intro g hg hs
    have := List.find?_eq_none.mp (h e he hne) g hg
    exact this (by simpa using sym_inj (by simpa using hs))
  exact ⟨none, by simp only [glueOracle, hc]⟩

/-- The primitives on arrays meet their contract in `glueOracle`, and the other kernels fail. -/
theorem glueOracle_natKernels : ∀ e ∈ natKernels, NatFnN limbRep (glueOracle (sym e.sym)) e.ar e.f := by
  intro e he
  by_cases hne : e.sym ∈ arrCalls.map (·.sym)
  · simp only [natKernels, natCalls, List.drop_succ_cons, List.drop_zero, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact absurd hne (by decide)
    · exact absurd hne (by decide)
    · rw [glueOracle_eq (f := natExtN shaCall.natF) rfl]; exact natFnN_of _ _
  · exact fun _ _ _ _ _ => .inl (glueOracle_kernels e he hne _ _)

/-- **`RtModels` holds for the limb representation**, in all fields at once; the kernels that are no primitives on arrays by failure. -/
theorem glueOracle_models : RtModels limbRep glueOracle where
  add := by rw [glueOracle_eq]; exact natFn2_of_glue add_correct; rfl
  sub := by rw [glueOracle_eq]; exact natFn2_of_glue sub_correct; rfl
  mul := by rw [glueOracle_eq]; exact natFn2_of_glue mul_correct; rfl
  div := by rw [glueOracle_eq]; exact natFn2_of_glue div_correct; rfl
  mod := by rw [glueOracle_eq]; exact natFn2_of_glue mod_correct; rfl
  land := by rw [glueOracle_eq]; exact natFn2_of_glue land_correct; rfl
  lor := by rw [glueOracle_eq]; exact natFn2_of_glue lor_correct; rfl
  xor := by rw [glueOracle_eq]; exact natFn2_of_glue xor_correct; rfl
  shiftr := by rw [glueOracle_eq]; exact natFn2_of_glue shiftr_correct; rfl
  eq := by rw [glueOracle_eq]; exact natCmp2_of_glue eq_correct; rfl
  lt := by rw [glueOracle_eq]; exact natCmp2_of_glue lt_correct; rfl
  le := by rw [glueOracle_eq]; exact natCmp2_of_glue le_correct; rfl
  overflowMul := by rw [glueOracle_eq]; exact natOvfMul_of_glue overflowMul_correct; rfl
  usizeToNat := by rw [glueOracle_eq]; exact natOfWord_of_glue usizeToNat_correct; rfl
  uint64ToNat := by rw [glueOracle_eq]; exact natOfWord_of_glue uint64ToNat_correct; rfl
  uint8OfNat := by rw [glueOracle_eq]; exact uOfBigNat_of_glue uint8OfNat_correct; rfl
  uint16OfNat := by rw [glueOracle_eq]; exact uOfBigNat_of_glue uint16OfNat_correct; rfl
  uint32OfNat := by rw [glueOracle_eq]; exact uOfBigNat_of_glue uint32OfNat_correct; rfl
  uint64OfNat := by rw [glueOracle_eq]; exact uOfBigNat_of_glue uint64OfNat_correct; rfl
  usizeOfNat := by rw [glueOracle_eq]; exact uOfBigNat_of_glue usizeOfNat_correct; rfl
  calls := natCalls_cases
    (natFnN_two.mpr (by rw [glueOracle_eq]; exact natFnAll_of_glue pow_correct; rfl))
    (natFnN_two.mpr (by rw [glueOracle_eq]; exact natFnAll_of_glue shiftl_correct; rfl))
    (natFnN_two.mpr (by rw [glueOracle_eq]; exact natFnAll_of_glue gcdGlue_correct; rfl))
    (natFnN_one.mpr (by rw [glueOracle_eq]; exact natFnAll1_of_glue log2Glue_correct; rfl))
    glueOracle_natKernels

/-- Every entry point of the module has a function in `glueTable`, but the symbols of the kernels that are no primitives on
    arrays, at which `glueOracle` fails (`glueOracle_kernels`). -/
theorem rtNames_uncovered :
    rtNames.filter (fun s => (glueTable.find? (fun e => e.1 == s)).isNone) =
      (natKernels.map (·.sym)).filter fun s => !(arrCalls.map (·.sym)).contains s := by
  decide +kernel

end PureVeir.Proof.Mpn
