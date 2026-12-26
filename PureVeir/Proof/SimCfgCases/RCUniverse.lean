module

public import PureVeir.Proof.SimCfgCases.AllocClause
public import PureVeir.Proof.RCCount

/-!
# The owned-only counted heap and the allocation clause

The owned-only counted heap `CHeap U m G T` (`RCCount.lean`) has a universe `U` of counted objects, live
(`G`) and freed. Two facts about it and the allocation clause `AllocSpecN`:

* the freed entries can be removed from the universe: `CHeap.restrict` (to any sublist of `U`
  that contains `G`) and `CHeap.restrict_live` (to the live entries `U.filter (· ∈ G)`);
* removing them does not give an allocator that reuses freed memory a counted heap, because a
  counted object (`CObj`, `CClo`) excludes every other object of positive size of the memory, live
  or freed (`CObj.excl`): `reuseAlloc_not_counted` shows that after `reuseAlloc` reuses the dead
  object of `reuseEx`, no counted object sits at the returned address. The owned-only rules use the
  exclusion of freed objects (`CAny.inObj`, `RCJoinRules.lean`) and allocate above every object
  (`FreshAbove`, `RCApplyLit.lean`).
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure

theorem UDisj.sublist {U U' : List CEnt} (h : UDisj U) (hs : U'.Sublist U) : UDisj U' :=
  ⟨(hs.map CEnt.a).nodup h.nodup, fun e he => h.size e (hs.subset he),
    fun e he e' he' hne => h.disj e (hs.subset he) e' (hs.subset he') hne⟩

theorem URef.sublist {U U' G : List CEnt} {m : MemoryState} {p : Nat} (h : URef U G m p)
    (hs : U'.Sublist U) : URef U' G m p := by
  rcases h with h | h | ⟨h1, h2, h3, j, b, s, ho, hb, hbs, hU⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨h1, h2, h3, j, b, s, ho, hb, hbs, fun e he => hU e (hs.subset he)⟩)

/-- **The counted heap on a smaller universe**: entries of `U` outside `G` (freed objects) can be
removed. -/
theorem CHeap.restrict {U U' G : List CEnt} {m : MemoryState} {T : List Nat} (h : CHeap U m G T)
    (hs : U'.Sublist U) (hG : ∀ e ∈ G, e ∈ U') : CHeap U' m G T :=
  ⟨h.udisj.sublist hs, hG, h.nodup, h.obj, fun p hp => (h.valid p hp).sublist hs,
    fun e he => h.uobj e (hs.subset he)⟩

/-- **The counted heap on the universe of its live objects.** -/
theorem CHeap.restrict_live {U G : List CEnt} {m : MemoryState} {T : List Nat}
    (h : CHeap U m G T) : CHeap (U.filter (fun e => decide (e ∈ G))) m G T :=
  h.restrict List.filter_sublist fun e he => List.mem_filter.mpr ⟨h.sub e he, by simpa using he⟩

/-- **After `reuseAlloc` reuses the dead object of `reuseEx`, no counted object sits at the
returned address**: the dead object (index `1`, base `65536`, 32 bytes) overlaps it, and a counted
object excludes every other object of positive size (`CObj.excl`, `CClo.excl`). -/
theorem reuseAlloc_not_counted {m' : MemoryState} {rs : Array RuntimeValue}
    (h : reuseAlloc #[.int 64 (.val 16)] reuseEx = .ok (m', rs)) :
    ∀ (e : CEnt) (n : Nat), e.a = 65536 → ¬ CAny m' e n := by
  have hm : m' = { reuseEx with
      objects := reuseEx.objects.push (MemoryObject.mk ⟨65536⟩ 16 true none) } := by
    have h' : reuseAlloc #[.int 64 (.val 16)] reuseEx = .ok ({ reuseEx with
        objects := reuseEx.objects.push (MemoryObject.mk ⟨65536⟩ 16 true none) },
        #[.addr (.val ⟨65536⟩)]) := rfl
    rw [h'] at h
    cases h
    rfl
  subst hm
  intro e n ha hc
  have h1 : ({ reuseEx with
      objects := reuseEx.objects.push (MemoryObject.mk ⟨65536⟩ 16 true none) } :
        MemoryState).objects[1]? = some { base := 65536, size := 32, live := false } := rfl
  have hsz := hc.size
  by_cases hi : e.i = 1
  · obtain ⟨o, ho, hl, -⟩ := hc.obj
    rw [hi, h1] at ho
    cases ho
    simp at hl
  · have := hc.excl 1 _ h1 (Ne.symm hi) (by decide)
    simp only [ha] at this
    have hb : (({ base := 65536, size := 32, live := false } : MemoryObject).base.toNat) = 65536 :=
      rfl
    rw [hb] at this
    omega

end PureVeir.Proof
