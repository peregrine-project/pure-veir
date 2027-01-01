module

public import PureVeir.Proof.Word.Comp

/-!
# The conversions with `Nat` where every number is a box

`Word/Comp.lean` treats the 63 operations on words that make no call. `ofNat` and `UInt64.toNat` call the run-time system for a number of
`2^63` or more (`convNames`). Where every number is a box these calls fail, so **`primFnC_word`** has all 68 operations of `wordPrims`. The
contract of the counted numbers (`Free.RtCnt`) says nothing of these entry points, so the conversions are not in `natPrimsC`.
-/

@[expose] public section

namespace PureVeir.Proof.Word

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF
open PureVeir.Proof.RcMain (PrimFnC RtBox ImmRv deadOnly_frame immRv_box)

/-- A related number, as a word or as a box, is related in every memory. -/
theorem rv_num_mem {R : RtCtx} (hnat : R.nat = NatRep.none) {m m' : MemoryState} {t : RTy} {n : Nat} {rv : RuntimeValue}
    (h : Rv R m t (.num n) rv) : Rv R m' t (.num n) rv := by
  cases t with
  | u w => exact rv_u_any h
  | obj =>
    obtain ⟨p, rfl, hp⟩ := rv_obj_num h
    simp only [Rv, RObj]
    rw [hnat] at hp ⊢
    rcases hp with hp | ⟨-, hp⟩
    · exact .inl hp
    · exact hp.elim

theorem rvListT_num_mem {R : RtCtx} (hnat : R.nat = NatRep.none) {m m' : MemoryState} {ps : List RTy} {vs : List IVal}
    {args : List RuntimeValue} (hv : ∀ v ∈ vs, ∃ n, v = .num n) (h : RvListT R m ps vs args) : RvListT R m' ps vs args := by
  refine ⟨h.1, h.2.1, fun j h1 h2 h3 => ?_⟩
  obtain ⟨n, hn⟩ := hv vs[j] (List.getElem_mem h1)
  have := h.2.2 j h1 h2 h3
  rw [hn] at this ⊢
  exact rv_num_mem hnat this

theorem immRv_num {R : RtCtx} (hnat : R.nat = NatRep.none) {m m₀ : MemoryState} {t : RTy} {n : Nat} {rv : RuntimeValue}
    (h : Rv R m t (.num n) rv) : ImmRv R m₀ t (.num n) rv := by
  cases t with
  | u w => exact ⟨⟨n, rfl⟩, rv_num_mem hnat h⟩
  | obj =>
    obtain ⟨p, rfl, hp⟩ := rv_obj_num h
    rw [hnat] at hp
    rcases hp with ⟨-, hp⟩ | ⟨-, hp⟩
    · exact immRv_box hp
    · exact hp.elim

/-- **`PrimFnC` from `PrimFnSpec`**, for a function that computes and calls entry points that fail where every number is a box. -/
theorem primFnC_of_spec {F : List String} {R : RtCtx} (hnat : R.nat = NatRep.none) {T : MTy → TypeAttr} {f : Name} {ps : List RTy} {rt : RTy}
    {fn : MFunc} (hF : ∀ s ∈ F, s ∈ rtNames ∧ s ≠ "lean_nat_overflow_mul") (hfn : computesFn F fn = true) (hn : OnNums f)
    (hs : ∀ T, PrimFnSpec R T f ps rt fn) : PrimFnC R T f ps rt fn := by
  intro call hrt k m m₀ vs args w hrl hres
  obtain ⟨hvs, n, rfl⟩ := hn vs w hres
  obtain ⟨intT, intT_int⟩ := exists_intT
  have h := hs intT intT_int failC (fun _ _ => ⟨_, rfl⟩) (RtModels.ofFail _ fun _ _ _ => ⟨_, rfl⟩) k MemoryState.empty vs args _ Mpn.heapInv_empty
    (rvListT_num_mem hnat hvs hrl) hres
  rcases run_computes (T := T) (T' := intT) hfn (fun s hs => hrt.1 s (hF s hs).1 (hF s hs).2) (call' := failC) (fun _ _ _ _ => ⟨_, rfl⟩) k args.toArray m
    MemoryState.empty with ⟨h1, -⟩ | ⟨-, e, h2⟩ | ⟨rv, h1, h2⟩
  · exact .inl h1
  · rw [h2] at h
    rcases h with ⟨_, h⟩ | ⟨_, h, -⟩ <;> cases h
  · rw [h2] at h
    rcases h with ⟨_, h⟩ | ⟨r, h, -, -, rv', hr, hq⟩
    · cases h
    · cases h
      cases hr
      exact .inr ⟨_, h1, deadOnly_frame rfl, _, rfl, immRv_num hnat hq⟩

/-- The entry points that the conversions with `Nat` call, for a number of `2^63` or more. -/
def convNames : List String :=
  ["lean_uint8_of_big_nat", "lean_uint16_of_big_nat", "lean_uint32_of_big_nat", "lean_uint64_of_big_nat", "lean_big_uint64_to_nat"]

/-- What the table of emitted functions has for an operation on words. -/
theorem word_lit : ∀ f ∈ wordPrims, ∃ fn, primLit f = some fn ∧ computesFn convNames fn = true ∧ f ≠ `getObjTagNat ∧ f ∉ usizePrims := by
  simp only [wordPrims, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.append_nil, List.cons_append, List.nil_append,
    List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  and_intros <;> exact ⟨_, rfl, by rfl, by simp, by simp [usizePrims]⟩

theorem convNames_rt : ∀ s ∈ convNames, s ∈ rtNames ∧ s ≠ "lean_nat_overflow_mul" := by
  simp [convNames, rtNames, rtExterns]

/-- **Every operation on words meets `PrimFnC`** at its signature, conversions with `Nat` too. -/
theorem primFnC_word {R : RtCtx} (hnat : R.nat = NatRep.none) (T : MTy → TypeAttr) {f : Name} (hf : f ∈ wordPrims) {ps : List RTy} {rt : RTy}
    (hs : builtinSig f = some (ps, rt)) : ∃ fn, primLit f = some fn ∧ PrimFnC R T f ps rt fn := by
  obtain ⟨fn, h1, h2, h3, h4⟩ := word_lit f hf
  obtain ⟨ps', rt', h5, -, -, h6⟩ := primSpecsN (ps := [f]) (platformSpec (by simpa using h4)) f fn (by simp) h1 h3
  rw [hs] at h5
  cases h5
  exact ⟨fn, h1, primFnC_of_spec hnat convNames_rt h2 (word_meaning f hf).onNums (h6 R)⟩

end PureVeir.Proof.Word
