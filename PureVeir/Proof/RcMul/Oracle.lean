module

public import PureVeir.Proof.RcMul.Model
public import PureVeir.Proof.RcFree.PrimRun
public import PureVeir.Proof.RcBig.PrimBig
import all Veir.Interpreter.Memory

/-!
# The runtime of the counted knot as an oracle

`ovfE`: `lean_nat_overflow_mul` by `ovfRt`, and every other entry point fails: what the knots of the main counting development
and the leak-freedom development answer at the runtime's entry points. It meets the contracts of the knots with number objects:
`rtCnt_ovfE` (the number-freeing development), `ovfE_models` and `ovfE_good` (the big-number development). So the old run theorems stay instances
of the new ones (`RcFree/Joint.lean`, `RcBig/Old.lean`).
-/

@[expose] public section

namespace PureVeir.Proof

open PureVeir.Proof.RcMain.Free (NumM RtCnt CntMem Quiet)
open PureVeir.Proof.RcBig (RtGood RtGoodO)
open Veir Veir.Data PureVeir.Compiler PureVeir.Impure

/-- `lean_nat_overflow_mul` by `ovfRt`; every other entry point fails. -/
noncomputable def ovfE [OvfRt] : CallOracle := fun s a m =>
  if s = sym "lean_nat_overflow_mul" then ovfRt a m else .fail none

theorem ovfE_ne [OvfRt] {s : String} (h : s ≠ "lean_nat_overflow_mul") (a : Array RuntimeValue)
    (m : MemoryState) : ovfE (sym s) a m = .fail none :=
  ite_eq_right fun h' => h (sym_inj h')

theorem ovfE_mul [OvfRt] (a : Array RuntimeValue) (m : MemoryState) :
    ovfE (sym "lean_nat_overflow_mul") a m = ovfRt a m := ite_eq_left rfl

theorem ptrAt_box_toNat {n : Nat} (h : n < 2 ^ 63) : (ptrAt (boxWord n)).address.toNat = boxWord n := by
  unfold ptrAt boxWord
  simp only [UInt64.toNat_ofNat']
  omega

/-- A result of `ovfRt` at two words. -/
theorem ovfRt_words [OvfRt] {x y : BitVec 64} {m : MemoryState} {r : MemoryState × Array RuntimeValue}
    (h : OvfRes #[.int 64 (.val x), .int 64 (.val y)] m r) :
    x.toNat * y.toNat < 2 ^ 63 ∧ r.2 = #[.addr (.val (ptrAt (boxWord (x.toNat * y.toNat))))] := by
  obtain ⟨x', y', hxy, hs, hr⟩ := h.res
  simp only [Array.mk.injEq, List.cons.injEq, RuntimeValue.int.injEq, heq_eq_eq, true_and,
    and_true, Data.LLVM.Int.val.injEq] at hxy
  obtain ⟨rfl, rfl⟩ := hxy
  exact ⟨hs, hr⟩

/-- The pointer of a good result is odd. -/
theorem ovfRes_odd {a : Array RuntimeValue} {m : MemoryState} {r : MemoryState × Array RuntimeValue}
    (h : OvfRes a m r) {p : Pointer} (hp : r.2 = #[.addr (.val p)]) : p.address.toNat % 2 = 1 := by
  obtain ⟨x, y, -, hs, hr⟩ := h.res
  rw [hr] at hp
  cases hp
  rw [ptrAt_box_toNat hs]; unfold boxWord; omega

/-- **The runtime `ovfE` meets the contract with counts** in every mode: a good result of
    `lean_nat_overflow_mul` is a box, and its new objects are dead. -/
theorem rtCnt_ovfE [NumM] [OvfRt] (N : NatRep) : RtCnt N ovfE where
  add _ _ _ _ _ _ _ _ _ _ _ _ := .inl ⟨_, ovfE_ne (by decide) _ _⟩
  sub _ _ _ _ _ _ _ _ _ _ _ _ := .inl ⟨_, ovfE_ne (by decide) _ _⟩
  mul _ _ _ _ _ _ _ _ _ _ _ _ := .inl ⟨_, ovfE_ne (by decide) _ _⟩
  div _ _ _ _ _ _ _ _ _ _ _ _ := .inl ⟨_, ovfE_ne (by decide) _ _⟩
  mod _ _ _ _ _ _ _ _ _ _ _ _ := .inl ⟨_, ovfE_ne (by decide) _ _⟩
  eq _ _ _ _ _ _ _ _ _ _ _ _ := .inl ⟨_, ovfE_ne (by decide) _ _⟩
  lt _ _ _ _ _ _ _ _ _ _ _ _ := .inl ⟨_, ovfE_ne (by decide) _ _⟩
  le _ _ _ _ _ _ _ _ _ _ _ _ := .inl ⟨_, ovfE_ne (by decide) _ _⟩
  word _ _ _ _ := .inl ⟨_, ovfE_ne (by decide) _ _⟩
  ovf m x y hinv := by
    rw [ovfE_mul]
    refine (ovfRt_okOrFail _ m).mono fun r h => ?_
    obtain ⟨hs, hr⟩ := ovfRt_words h
    exact ⟨⟨h.mem.heap hinv, .inl ⟨⟨h.mem.grow, fun _ => h.mem.dead⟩, fun p hp => ovfRes_odd h hp⟩⟩,
      _, hr, .inl ⟨hs, ptrAt_box_toNat hs⟩⟩
  pow _ _ _ _ _ _ _ _ _ _ _ _ := .inl ⟨_, ovfE_ne (by decide) _ _⟩
  shiftl _ _ _ _ _ _ _ _ _ _ _ _ := .inl ⟨_, ovfE_ne (by decide) _ _⟩
  shiftr _ _ _ _ _ _ _ _ _ _ _ _ := .inl ⟨_, ovfE_ne (by decide) _ _⟩
  bit o _ _ _ _ _ _ _ _ _ _ _ _ := .inl ⟨_, ovfE_ne (by cases o <;> decide) _ _⟩
  gcd _ _ _ _ _ _ _ _ _ _ _ _ := .inl ⟨_, ovfE_ne (by decide) _ _⟩
  log2 _ _ _ _ _ _ := .inl ⟨_, ovfE_ne (by decide) _ _⟩

/-- Its results are good in the sense of the big-number development: boxes, in a memory that only grew. -/
theorem ovfE_good [OvfRt] : RtGoodO ovfE := by
  intro s _ a m r h
  by_cases hs : s = "lean_nat_overflow_mul"
  · subst hs
    rw [ovfE_mul] at h
    have hg := (ovfRt_iff.mp h).2
    exact ⟨hg.mem.grow, fun p hp => .inl (ovfRes_odd hg hp)⟩
  · rw [ovfE_ne hs] at h; cases h

/-- A good result is an allocation in the sense of `RtModels`. -/
theorem rtAlloc_of_ovfRes {a : Array RuntimeValue} {m : MemoryState} {r : MemoryState × Array RuntimeValue}
    (hinv : HeapInv m) (h : OvfRes a m r) : RtAlloc m r.1 := by
  have hg := h.mem.grow
  have hb : ∀ b : Nat, (∃ o ∈ m.objects, o.base.toNat ≤ b ∧ b < o.base.toNat + o.size) →
      r.1.byte (UInt64.ofNat b) = m.byte (UInt64.ofNat b) := fun b ⟨o, ho, h1, h2⟩ =>
    hg.bytes b (by have := (hinv.2 o ho).1; omega) ⟨o, ho, h1, h2⟩
  refine ⟨⟨fun i o hi _ => hg.objs i o hi, fun b hh => ?_, fun p s hp => ?_, hg.globals⟩, h.mem.heap hinv,
    hg.objs, fun b ⟨o, ho, _, h1, h2⟩ => hb b ⟨o, ho, h1, h2⟩, h.depth⟩
  · obtain ⟨o, ho, -, -, h1, h2, -⟩ := hh
    exact hb b ⟨o, ho, h1, by omega⟩
  · rw [globalAt?_congr hinv.1 hg.globals (fun i hi => ?_) p]
    · exact hp
    · rw [hg.objs i _ (Array.getElem?_eq_getElem hi), Array.getElem?_eq_getElem hi]

/-- **The runtime `ovfE` meets the models of the big-number development**, for every representation of the big numbers. -/
theorem ovfE_models [OvfRt] (N : NatRep) : RtModels N ovfE := by
  have hf : ∀ s, s ≠ "lean_nat_overflow_mul" → ∀ a m (Q : MemoryState × Array RuntimeValue → Prop),
      OkOrFail (ovfE (sym s) a m) Q := fun s hs a m _ => .inl ⟨none, ovfE_ne hs a m⟩
  constructor
  case overflowMul =>
    intro m x y hinv
    rw [ovfE_mul]
    refine (ovfRt_okOrFail _ m).mono fun r h => ?_
    obtain ⟨hs, hr⟩ := ovfRt_words h
    exact ⟨rtAlloc_of_ovfRes hinv h, _, hr, .inl ⟨hs, ptrAt_box_toNat hs⟩⟩
  all_goals
    simp only [NatFn2, NatCmp2, NatOfWord, UOfBigNat, NatFnAll, NatFnAll1]
    intros
    exact hf _ (by decide) _ _ _

end PureVeir.Proof
