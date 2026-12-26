module

public import PureVeir.Proof.RcLive.Heap

/-!
# What replaces `ord` under reset/reuse

`reset` on an object of count 1 releases its fields and keeps the cell: the object leaves the counted
heap and stays live, which is the state of an exception in `CLiveX` (as after `CHeapX.detach`,
without the `pg_free`). `reuse` writes new fields and the object enters the counted heap again, at
its old index. Its new fields may be younger, so `ord` (references go to a smaller index) is false
(`ord_false_of_reuse`). The other clauses do not mention the order.

`Acyc G`: some rank of the objects decreases along references. It follows from `ord`
(`Acyc.of_ord`), it is kept when any object that nothing refers to enters with any fields, new or
reused (`Acyc.enter`), and when objects leave (`Acyc.sub`); it gives the same conclusion
(`reach_of_acyc`, `none_of_box_acyc`).
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Live

open Veir Veir.Data

/-- Some rank decreases along the references between the objects of `G`. -/
def Acyc (G : List CEnt) : Prop :=
  ∃ rk : CEnt → Nat, ∀ e ∈ G, ∀ e' ∈ G, e'.a ∈ e.ws → rk e' < rk e

/-- **`ord` is false after a reuse**: the cell of index `3`, with a younger object as its field. -/
theorem ord_false_of_reuse : ∃ (G : List CEnt) (e : CEnt),
    (∀ g ∈ G, ∀ g' ∈ G, g'.a ∈ g.ws → g'.i < g.i) ∧ e.a ∉ G.map CEnt.a ∧
    (∀ g ∈ G, e.a ∉ g.ws) ∧ e.a ∉ e.ws ∧
    ¬ ∀ g ∈ e :: G, ∀ g' ∈ e :: G, g'.a ∈ g.ws → g'.i < g.i := by
  refine ⟨[{ a := 32, ws := [], i := 5, s := 8 }], { a := 16, ws := [32], i := 3, s := 16 }, ?_⟩
  simp

theorem Acyc.of_ord {G : List CEnt} (h : ∀ e ∈ G, ∀ e' ∈ G, e'.a ∈ e.ws → e'.i < e.i) : Acyc G :=
  ⟨CEnt.i, h⟩

theorem Acyc.sub {G G' : List CEnt} (h : Acyc G) (hs : ∀ e ∈ G', e ∈ G) : Acyc G' := by
  obtain ⟨rk, hr⟩ := h
  exact ⟨rk, fun e he e' he' hm => hr e (hs e he) e' (hs e' he') hm⟩

theorem exists_bound (rk : CEnt → Nat) : ∀ G : List CEnt, ∃ M, ∀ e ∈ G, rk e ≤ M
  | [] => ⟨0, fun _ h => nomatch h⟩
  | g :: G => by
    obtain ⟨M, hM⟩ := exists_bound rk G
    refine ⟨rk g + M, fun e he => ?_⟩
    rcases List.mem_cons.mp he with rfl | he
    · omega
    · have := hM e he; omega

/-- **An object that nothing refers to enters**, with any fields but itself: an allocation or a
    reuse, whatever its index. -/
theorem Acyc.enter {G : List CEnt} {e : CEnt} (h : Acyc G) (hG : ∀ g ∈ G, e.a ∉ g.ws)
    (he : e.a ∉ e.ws) : Acyc (e :: G) := by
  classical
  obtain ⟨rk, hr⟩ := h
  obtain ⟨M, hM⟩ := exists_bound rk G
  refine ⟨fun g => if g.a = e.a then M + 1 else rk g, fun g hg g' hg' hm => ?_⟩
  -- nothing refers to `e`
  have hne : g'.a ≠ e.a := fun h => by
    rw [h] at hm
    rcases List.mem_cons.mp hg with rfl | hg
    · exact he hm
    · exact hG g hg hm
  have hg'G : g' ∈ G := by
    rcases List.mem_cons.mp hg' with rfl | hg'
    · exact absurd rfl hne
    · exact hg'
  simp only [hne, ite_false]
  by_cases hge : g.a = e.a
  · simp only [hge, ite_true]; have := hM g' hg'G; omega
  · simp only [hge, ite_false]
    rcases List.mem_cons.mp hg with rfl | hg
    · exact absurd rfl hge
    · exact hr g hg g' hg'G hm

/-- **`Acyc` through a reuse in place**, under the premises that the reuse rules have: the cell `g` is
    outside the counted heap (a token), the heap is closed, and the new fields `ys` are references
    held outside the heap. The index of `g` plays no part. -/
theorem Acyc.reuse {G : List CEnt} {g : CEnt} {ys T : List Nat} (h : Acyc G)
    (hcl : CClosed G (ys ++ T)) (heven : g.a % 2 = 0) (hg : g.a ∉ G.map CEnt.a) :
    Acyc ({ g with ws := ys } :: G) := by
  have hno : g.a ∉ (ys ++ T) ++ G.flatMap CEnt.ws := fun hm => by
    rcases hcl g.a hm with h1 | h1
    · omega
    · exact hg h1
  exact h.enter
    (fun e he hm => hno (List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, he, hm⟩)))
    (fun hm => hno (List.mem_append_left _ (List.mem_append_left _ hm)))

/-- **Every counted object is reachable**, from `pos` and the rank (`CLive.reach` without `ord`). -/
theorem reach_of_acyc {G : List CEnt} {T : List Nat} (hpos : ∀ e ∈ G, 0 < refs G T e.a) (h : Acyc G) :
    ∀ e ∈ G, Reach G T e := by
  obtain ⟨rk, hr⟩ := h
  obtain ⟨M, hM⟩ := exists_bound rk G
  have key : ∀ n, ∀ e ∈ G, M - rk e ≤ n → Reach G T e := by
    intro n
    induction n with
    | zero =>
      intro e he hn
      rcases ref_cases (hpos e he) with hT | ⟨e', he', hw⟩
      · exact .root e he hT
      · have h1 := hr e' he' e he hw
        have h2 := hM e' he'
        omega
    | succ n ih =>
      intro e he hn
      rcases ref_cases (hpos e he) with hT | ⟨e', he', hw⟩
      · exact .root e he hT
      · have h1 := hr e' he' e he hw
        have h2 := hM e' he'
        exact .step e' e (ih e' he' (by omega)) he hw
  exact fun e he => key _ e he (Nat.le_refl _)

/-- **The memory statement from the rank**: `CLive.none_of_box` with `Acyc` in place of `ord` and
    without `bound`. -/
theorem none_of_box_acyc {b : Nat} {U : List CEnt} {m : MemoryState} {G : List CEnt} {p : Nat}
    (hall : ∀ (i : Nat) (o : MemoryObject), m.objects[i]? = some o → b ≤ i → o.frame = none →
      o.live = true → ∃ e ∈ G, e.i = i)
    (hpos : ∀ e ∈ G, 0 < refs G [p] e.a) (hac : Acyc G) (hc : PureVeir.Proof.CHeap U m G [p])
    (hp : p % 2 = 1) {i : Nat} {o : MemoryObject} (hi : m.objects[i]? = some o) (hb : b ≤ i)
    (hf : o.frame = none) : o.live = false := by
  cases hl : o.live with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨e, he, -⟩ := hall i o hi hb hf hl
    have hr := reach_of_acyc hpos hac e he
    clear he
    induction hr with
    | root e he hT =>
      have := (hc.obj e he).even
      simp only [List.mem_singleton] at hT
      omega
    | step e e' _ _ _ ih => exact ih

end PureVeir.Proof.RcMain.Live
