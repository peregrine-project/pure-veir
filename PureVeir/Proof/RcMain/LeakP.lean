module

public import PureVeir.Proof.RCCode
public import PureVeir.Proof.Contract.RC

/-!
# The memory statement

* `cheap_blind`: the counted heap of `CallSpecC` holds with no live object of **every** memory, so
  no statement on freed memory follows from it: an object may be live and in no list.
* `CLive b m G T`: what a memory statement needs besides `CHeap`: (1) every live heap object from
  index `b` on is in `G`; (2) every object of `G` has a reference; (3) references go to older
  objects (values are immutable and strict, so there is no cycle).
* `CLive.reach`: under `CLive` every live heap object allocated by the run is reachable from the
  references `T` held outside the heap; `CLive.none_of_box`: if the only reference is a box (the
  result is a number below `2^63`), the run has freed every heap object it allocated.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain

open Veir Veir.Data

/-- **`CHeap` does not see a leaked object.** -/
theorem cheap_blind (m : MemoryState) : CHeap [] m [] [] ∧ CClosed [] [] :=
  ⟨cHeap_init m, cClosed_init⟩

/-- The object `e` of `G` is reachable from the references `T`. -/
inductive Reach (G : List CEnt) (T : List Nat) : CEnt → Prop
  | root (e : CEnt) : e ∈ G → e.a ∈ T → Reach G T e
  | step (e e' : CEnt) : Reach G T e → e' ∈ G → e'.a ∈ e.ws → Reach G T e'

/-- The live heap objects of `m` from index `b` on are the counted objects `G`; each has a
    reference; references go to older objects. -/
structure CLive (b : Nat) (m : MemoryState) (G : List CEnt) (T : List Nat) : Prop where
  all : ∀ (i : Nat) (o : MemoryObject), m.objects[i]? = some o → b ≤ i → o.frame = none →
    o.live = true → ∃ e ∈ G, e.i = i
  pos : ∀ e ∈ G, 0 < refs G T e.a
  ord : ∀ e ∈ G, ∀ e' ∈ G, e'.a ∈ e.ws → e'.i < e.i
  bound : ∀ e ∈ G, e.i < m.objects.size

theorem exists_ref {a : Nat} : ∀ (G : List CEnt), 0 < (G.map fun e => e.ws.count a).sum →
    ∃ e ∈ G, a ∈ e.ws
  | [], h => by simp at h
  | e :: G, h => by
    by_cases he : a ∈ e.ws
    · exact ⟨e, List.mem_cons_self, he⟩
    · rw [List.map_cons, List.sum_cons, List.count_eq_zero.2 he, Nat.zero_add] at h
      obtain ⟨e', h', hw⟩ := exists_ref G h
      exact ⟨e', List.mem_cons_of_mem _ h', hw⟩

theorem ref_cases {G : List CEnt} {T : List Nat} {a : Nat} (h : 0 < refs G T a) :
    a ∈ T ∨ ∃ e ∈ G, a ∈ e.ws := by
  by_cases hT : a ∈ T
  · exact .inl hT
  · refine .inr ?_
    have h0 : T.count a = 0 := List.count_eq_zero.2 hT
    unfold refs at h
    rw [h0, Nat.zero_add] at h
    exact exists_ref G h

/-- **Every counted object is reachable from the references outside the heap.** -/
theorem CLive.reach {b : Nat} {m : MemoryState} {G : List CEnt} {T : List Nat}
    (h : CLive b m G T) : ∀ e ∈ G, Reach G T e := by
  have key : ∀ n, ∀ e ∈ G, m.objects.size - e.i ≤ n → Reach G T e := by
    intro n
    induction n with
    | zero => intro e he hn; have := h.bound e he; omega
    | succ n ih =>
      intro e he hn
      rcases ref_cases (h.pos e he) with hT | ⟨e', he', hw⟩
      · exact .root e he hT
      · have h1 := h.ord e' he' e he hw
        have h2 := h.bound e' he'
        exact .step e' e (ih e' he' (by omega)) he hw
  exact fun e he => key _ e he (Nat.le_refl _)

/-- **Every live heap object the run allocated is reachable from the result.** -/
theorem CLive.live_reach {b : Nat} {m : MemoryState} {G : List CEnt} {T : List Nat}
    (h : CLive b m G T) {i : Nat} {o : MemoryObject} (hi : m.objects[i]? = some o) (hb : b ≤ i)
    (hf : o.frame = none) (hl : o.live = true) : ∃ e, e.i = i ∧ Reach G T e := by
  obtain ⟨e, he, hei⟩ := h.all i o hi hb hf hl
  exact ⟨e, hei, h.reach e he⟩

/-- **If the result is a number below `2^63`, every heap object the run allocated is freed.** -/
theorem CLive.none_of_box {b : Nat} {U : List CEnt} {m : MemoryState} {G : List CEnt} {p : Nat}
    (h : CLive b m G [p]) (hc : CHeap U m G [p]) (hp : p % 2 = 1) {i : Nat} {o : MemoryObject}
    (hi : m.objects[i]? = some o) (hb : b ≤ i) (hf : o.frame = none) : o.live = false := by
  cases hl : o.live with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨e, -, hr⟩ := h.live_reach hi hb hf hl
    clear hi
    induction hr with
    | root e he hT =>
      have := (hc.obj e he).even
      simp only [List.mem_singleton] at hT
      omega
    | step e e' _ _ _ ih => exact ih

end PureVeir.Proof.RcMain
