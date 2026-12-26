module

public import PureVeir.Proof.RCCount
public import PureVeir.Proof.RcBig.Mode
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory
import all Veir.Data.LLVM.Int.Basic
import all Lean.Compiler.LCNF.Basic

/-!
# The counted heap and the emitted `pg_dec`

The invariant of a heap with reference counts, at the level of the memory, and the
specification of the emitted `pg_dec` (`decFnLit`, VeIR's semantics) against it.

* A counted object is an entry `e : CEnt` (address `e.a`, object fields `e.ws`, index `e.i` of its
  heap object and its size `e.s`). `CObj m e n`: in `m` the heap object `e.i` is live with base
  `e.a` (the only live heap object of positive size there), its count word holds `n`, its tag is
  below 245 (a constructor), `m_other` is the number of object fields and the fields hold `e.ws`.
  `CClo m e n`: the same for a closure (tag `245`, the number of captured arguments `e.ws` in
  `m_num_fixed`, the captured arguments from `cloObjOff 0`); `CAny m e n` is `CObj m e n ∨ CClo m e n`.
* `CHeap U m G T`: `G` are the live counted objects of `m` (a sub-list of the universe `U` of
  counted objects, which are pairwise disjoint), `T` is the multiset of references held outside
  the heap (by variables, by callers, or pending in a running `pg_dec`), and the count of every
  object of `G` is the number of its references, `refs G T c = T.count c + Σ_{e ∈ G} e.ws.count c`.
  The objects of `G` are constructor objects or closures (`CAny`). Every reference is a box, an
  object of `G`, or a number object (`NumOut`: in `U`, not in `G`).
* `decCall_spec`: `pg_dec` on a reference `a` of `T` returns `a`; afterwards `CHeap U m' G' T`
  with `G'` a sub-list of `G` (the objects whose count reached `0` were freed by `pg_free`), and
  `m'` differs from `m` only in the count words of `G` and of number objects, and in the liveness
  of objects of `G` (`NFrame`). This is the statement "`dec` frees at zero": exactly the objects whose count drops to
  zero are freed, recursively over their fields (for a closure, over its captured arguments:
  the loop `kl` of `pg_dec`, `decKlLoop`), and the counting invariant is kept.
-/

@[expose] public section

namespace PureVeir.Proof.RcBig
open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable [NumMode]

variable {T : MTy → TypeAttr} {call : CallOracle}

/-! ## Counted objects and the counted heap -/

/-- A valid reference: a box, a live counted object, or a number object. -/
def URef (U G : List CEnt) (m : MemoryState) (p : Nat) : Prop :=
  p % 2 = 1 ∨ p ∈ G.map CEnt.a ∨ NumOut U G m p

/-- **The counted heap**: the live counted objects `G` of `m` (in the universe `U`; constructor
    objects or closures) and the references `T` held outside the heap; the count of each object
    of `G` is its number of references, and every reference is valid. -/
structure CHeap (U : List CEnt) (m : MemoryState) (G : List CEnt) (T : List Nat) : Prop where
  udisj : UDisj U
  sub : ∀ e ∈ G, e ∈ U
  nodup : (G.map CEnt.a).Nodup
  obj : ∀ e ∈ G, CAny m e (refs G T e.a)
  valid : ∀ p ∈ T ++ G.flatMap CEnt.ws, URef U G m p
  /-- Every counted object, live or freed, is the object `e.i` of the memory with its base and
      size (a new allocation is disjoint from all of them). -/
  uobj : ∀ e ∈ U, ∃ o : MemoryObject, m.objects[e.i]? = some o ∧ o.base.toNat = e.a ∧ o.size = e.s
  ulim : ∀ e ∈ U, e.a + e.s < 2 ^ 64

theorem CHeap.toN {U G F : List CEnt} {m m' : MemoryState} {T : List Nat} (h : CHeap U m G T)
    (hf : DFrame F m m') (hFU : ∀ f ∈ F, f ∈ U) : NFrame U F m m' := hf.toN h.udisj hFU h.ulim

/-! ## The counted heap under changes -/

/-- **The counted heap across a frame** that touches only counted objects other than those of
    `G` (e.g. freeing them), number objects, or nothing (a change of depth, `popFrame`). -/
theorem CHeap.nframe {U G F : List CEnt} {m m' : MemoryState} {T : List Nat} (h : CHeap U m G T)
    (hf : NFrame U F m m') (hFU : ∀ f ∈ F, f ∈ U) (hFG : ∀ e ∈ G, ∀ f ∈ F, e.a ≠ f.a)
    (hFn : ∀ f ∈ F, ¬ NumTag m f := by simp) : CHeap U m' G T := by
  refine ⟨h.udisj, h.sub, h.nodup, fun e he => ?_, fun p hp => ?_, fun e he => ?_, h.ulim⟩
  rotate_left 2
  · obtain ⟨o, ho, hb, hs⟩ := h.uobj e he
    obtain ⟨o', ho', hb', hs', -, -⟩ := hf.kill e.i o ho
    exact ⟨o', ho', by rw [hb']; exact hb, by rw [hs']; exact hs⟩
  · exact hf.cAny h.udisj hFU (h.sub e he) (hFG e he) (h.obj e he)
  · rcases h.valid p hp with h1 | h1 | h1
    · exact .inl h1
    · exact .inr (.inl h1)
    · exact .inr (.inr (h1.frame hf h.udisj hFU h.ulim fun f hfF => h1.ne_of_tag (hFn f hfF)))

/-- `CHeap.nframe` for a frame that changes no number object. -/
theorem CHeap.frame {U G F : List CEnt} {m m' : MemoryState} {T : List Nat} (h : CHeap U m G T)
    (hf : DFrame F m m') (hFU : ∀ f ∈ F, f ∈ U) (hFG : ∀ e ∈ G, ∀ f ∈ F, e.a ≠ f.a)
    (hFn : ∀ f ∈ F, ¬ NumTag m f := by simp) : CHeap U m' G T :=
  h.nframe (h.toN hf hFU) hFU hFG hFn

/-- **The decrement**: the head reference `a` of an object `g` of `G` with count `k + 2` is
    released by a store of `k + 1` into its count word. -/
theorem CHeap.decr {U G : List CEnt} {m m' : MemoryState} {T : List Nat} {g : CEnt}
    (h : CHeap U m G (g.a :: T)) (hg : g ∈ G) (hs : SameOutside m m' g.a 4) {k : Nat}
    (hk : refs G (g.a :: T) g.a = k + 2) (hn : BytesVal m' g.a 4 (k + 1)) : CHeap U m' G T := by
  have hf := DFrame.ofSameOutside hs
  have hgU : ∀ f ∈ [g], f ∈ U := fun f hf => by rw [List.mem_singleton.mp hf]; exact h.sub g hg
  have hfn := h.toN hf hgU
  refine ⟨h.udisj, h.sub, h.nodup, fun e he => ?_, fun p hp => ?_,
    fun e he => by rw [hs.objects]; exact h.uobj e he, h.ulim⟩
  · by_cases hea : e.a = g.a
    · have heg : e = g := h.udisj.eq_of_a (h.sub e he) (h.sub g hg) hea
      subst heg
      rw [refs_cons_self] at hk
      exact (h.obj e he).setCount hs (by rw [show refs G T e.a = k + 1 by omega]; exact hn)
    · rw [← refs_cons_ne (a := g.a) hea]
      exact hf.cAny (h.obj e he) (fun f hfF => by
          rw [List.mem_singleton.mp hfF]
          exact h.udisj.disj e (h.sub e he) g (h.sub g hg) hea)
        fun f hfF => by rw [List.mem_singleton.mp hfF]; have := h.udisj.size g (h.sub g hg); omega
  · have hp' : p ∈ (g.a :: T) ++ G.flatMap CEnt.ws := by
      rcases List.mem_append.mp hp with hp | hp
      · exact List.mem_append_left _ (List.mem_cons_of_mem _ hp)
      · exact List.mem_append_right _ hp
    rcases h.valid p hp' with h1 | h1 | h1
    · exact .inl h1
    · exact .inr (.inl h1)
    · exact .inr (.inr (h1.frame hfn h.udisj hgU h.ulim fun f hfF hpf =>
        h1.not_mem (List.mem_map.mpr ⟨g, hg, by rw [hpf, List.mem_singleton.mp hfF]⟩)))

/-- **Detaching an object of count 1**: when the head reference `a = g.a` is the only reference to
    `g`, `g` leaves the heap and its fields become references held outside. -/
theorem CHeap.detach {U s t : List CEnt} {m : MemoryState} {T : List Nat} {g : CEnt}
    (h : CHeap U m (s ++ g :: t) (g.a :: T)) (h1 : refs (s ++ g :: t) (g.a :: T) g.a = 1) :
    CHeap U m (s ++ t) (g.ws ++ T) ∧ T.count g.a = 0 ∧ (∀ e ∈ s ++ g :: t, g.a ∉ e.ws) ∧
      ∀ e ∈ s ++ t, e.a ≠ g.a := by
  have hcnt : T.count g.a = 0 ∧ ∀ e ∈ s ++ g :: t, g.a ∉ e.ws := by
    simp only [refs, List.count_cons, beq_self_eq_true, ite_true] at h1
    have hsum : ((s ++ g :: t).map fun e => e.ws.count g.a).sum = 0 := by omega
    refine ⟨by omega, fun e he ha => ?_⟩
    have hle : e.ws.count g.a ≤ ((s ++ g :: t).map fun e => e.ws.count g.a).sum :=
      nat_le_sum_of_mem (List.mem_map.mpr ⟨e, he, rfl⟩)
    have := List.count_pos_iff.mpr ha
    omega
  obtain ⟨hT0, hws⟩ := hcnt
  have hsub : (s ++ t).Sublist (s ++ g :: t) := List.Sublist.append_left (List.sublist_cons_self g t) s
  have hmem : ∀ e ∈ s ++ t, e ∈ s ++ g :: t := fun e he => hsub.subset he
  have hne : ∀ e ∈ s ++ t, e.a ≠ g.a := by
    intro e he hea
    have hn := h.nodup
    rw [List.map_append, List.map_cons, List.nodup_append] at hn
    obtain ⟨-, hn2, hn3⟩ := hn
    rw [List.nodup_cons] at hn2
    rcases List.mem_append.mp he with he | he
    · exact hn3 e.a (List.mem_map.mpr ⟨e, he, rfl⟩) g.a (List.mem_cons_self) hea
    · exact hn2.1 (hea ▸ List.mem_map.mpr ⟨e, he, rfl⟩)
  refine ⟨⟨h.udisj, fun e he => h.sub e (hmem e he), (h.nodup).sublist (hsub.map _),
    fun e he => ?_, fun p hp => ?_, h.uobj, h.ulim⟩, hT0, hws, hne⟩
  · rw [refs_detach, ← refs_cons_ne (a := g.a) (hne e he)]
    exact h.obj e (hmem e he)
  · have hp' : p ∈ (g.a :: T) ++ (s ++ g :: t).flatMap CEnt.ws ∧ p ≠ g.a := by
      simp only [List.mem_append, List.mem_flatMap] at hp
      rcases hp with (hp | hp) | ⟨e, he, hp⟩
      · exact ⟨List.mem_append_right _ (List.mem_flatMap.mpr ⟨g, by simp, hp⟩),
          fun he => hws g (by simp) (he ▸ hp)⟩
      · exact ⟨List.mem_append_left _ (List.mem_cons_of_mem _ hp),
          fun he => by rw [he] at hp; exact absurd (List.count_pos_iff.mpr hp) (by omega)⟩
      · exact ⟨List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, hmem e (List.mem_append.mpr he), hp⟩),
          fun he' => hws e (hmem e (List.mem_append.mpr he)) (he' ▸ hp)⟩
    rcases h.valid p hp'.1 with h1 | h1 | h1
    · exact .inl h1
    · refine .inr (.inl ?_)
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp h1
      rcases List.mem_append.mp he with he | he
      · exact List.mem_map.mpr ⟨e, List.mem_append_left _ he, rfl⟩
      · rcases List.mem_cons.mp he with rfl | he
        · exact absurd rfl hp'.2
        · exact List.mem_map.mpr ⟨e, List.mem_append_right _ he, rfl⟩
    · exact .inr (.inr (h1.mono hmem))

/-- Dropping a reference to a box or to a number object (not an object of `G`). -/
theorem CHeap.drop {U G : List CEnt} {m : MemoryState} {T : List Nat} {a : Nat}
    (h : CHeap U m G (a :: T)) (ha : a ∉ G.map CEnt.a) : CHeap U m G T := by
  refine ⟨h.udisj, h.sub, h.nodup, fun e he => ?_, fun p hp => h.valid p ?_, h.uobj, h.ulim⟩
  · rw [← refs_cons_ne (a := a) (fun he' => ha (he' ▸ List.mem_map.mpr ⟨e, he, rfl⟩))]
    exact h.obj e he
  · rcases List.mem_append.mp hp with hp | hp
    · exact List.mem_append_left _ (List.mem_cons_of_mem _ hp)
    · exact List.mem_append_right _ hp

theorem CHeap.not_mem_of_odd {U G : List CEnt} {m : MemoryState} {T : List Nat} {a : Nat}
    (h : CHeap U m G T) (ha : a % 2 = 1) : a ∉ G.map CEnt.a := by
  intro hm
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
  have := (h.obj e he).even; omega

/-! ## The specification of `pg_dec` -/

/-- After `pg_dec` released one reference: the counted heap with a sub-list `G'` of `G` (the objects
    whose count reached zero are gone), the memory changed only in count words and liveness of
    objects of `G` and in count words of number objects. -/
def DecPost (U G : List CEnt) (Tk : List Nat) (m m' : MemoryState) : Prop :=
  ∃ G', G'.Sublist G ∧ CHeap U m' G' Tk ∧ NFrame U G m m'

/-- The loop head of `pg_dec` on a reference `a`, for heaps of at most `n` live counted objects. -/
def DecLoopP (T : MTy → TypeAttr) (call : CallOracle) (U : List CEnt) (n : Nat) : Prop :=
  ∀ (G : List CEnt) (Tk : List Nat) (m : MemoryState) (a : Nat) (regs : Regs) (F : Nat)
    (x0v : RuntimeValue), G.length ≤ n → CHeap U m G (a :: Tk) → a < 2 ^ 64 →
    regs "o1" = some (.addr (.val ⟨UInt64.ofNat a⟩)) → regs "x0" = some x0v →
    OkOrFail (runFrom T call decFnLit.blocks F decTop.ops.toList decTop.term regs m)
      (fun r => r.1 = x0v ∧ DecPost U G Tk m r.2)

/-- A call of `pg_dec` on a reference `a`, for heaps of at most `n` live counted objects. -/
def DecCallQ (call : CallOracle) (U : List CEnt) (n : Nat) : Prop :=
  ∀ (G : List CEnt) (Tk : List Nat) (m : MemoryState) (a : Nat), G.length ≤ n →
    CHeap U m G (a :: Tk) → a < 2 ^ 64 →
    OkOrFail (call (sym "pg_dec") #[.addr (.val ⟨UInt64.ofNat a⟩)] m)
      (fun r => r.2 = #[.addr (.val ⟨UInt64.ofNat a⟩)] ∧ DecPost U G Tk m r.1)

theorem decCallQ_of_loopP {U : List CEnt} {n : Nat} (fi : Nat)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    (hP : DecLoopP T call U n) : DecCallQ call U n := by
  intro G Tk m a hn h ha
  rw [hdec, show fi + 6 = (fi + 5) + 1 from rfl, decFnLit_entry]
  have h' : CHeap U ({ m with depth := m.depth + 1 } : MemoryState) G (a :: Tk) :=
    h.frame (DFrame.depth [] m _) (by simp) (by simp)
  refine OkOrFail.bind (hP G Tk _ a _ (fi + 5) (.addr (.val ⟨UInt64.ofNat a⟩)) hn h' ha
    (by simp [Regs.set]) (by simp [Regs.set])) ?_
  rintro ⟨rv, m'⟩ ⟨hrv, G', hsub, hch, hfr⟩
  simp only at hrv
  subst hrv
  refine OkOrFail.ok ⟨rfl, G', hsub, hch.frame (DFrame.popFrame [] m' _) (by simp) (by simp), ?_⟩
  exact ((h.toN (DFrame.depth G m (m.depth + 1)) h.sub).trans hfr (fun e he => he) h.udisj h.sub
    h.ulim).trans (hch.toN (DFrame.popFrame [] m' _) (by simp)) (by simp) h.udisj h.sub h.ulim

set_option maxHeartbeats 1000000 in
/-- The loop `cl` of the free path of `g` (count 1, `L + 1` object fields): `pg_dec` through the
    oracle on the fields `k … L − 1`, then `pg_free(g)` and the loop head on the last field. -/
theorem decClLoop {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m) {U : List CEnt} {n : Nat}
    (ih : ∀ n' < n, DecLoopP T call U n') (g : CEnt) (hgU : g ∈ U) (L : Nat)
    (hlen : g.ws.length = L + 1) (Tk : List Nat) (x0v : RuntimeValue) :
    ∀ (j k : Nat) (regs : Regs) (Gk : List CEnt) (Mk : MemoryState) (f : Nat), k + j = L →
      Gk.length < n → (∀ e ∈ Gk, e.a ≠ g.a) → CHeap U Mk Gk (g.ws.drop k ++ Tk) → CObj Mk g 1 →
      regs "k27" = some (.int 64 (.val (BitVec.ofNat 64 k))) →
      regs "v24" = some (.int 64 (.val (BitVec.ofNat 64 L))) →
      regs "a25" = some (.addr (.val (ptrAt (g.a + 8)))) →
      regs "o1" = some (.addr (.val ⟨UInt64.ofNat g.a⟩)) → regs "x0" = some x0v →
      OkOrFail (runFrom T call decFnLit.blocks (f + 2 * j + 2) decCl.ops.toList decCl.term regs Mk)
        (fun r => r.1 = x0v ∧ ∃ G', G'.Sublist Gk ∧ CHeap U r.2 G' Tk ∧ NFrame U (g :: Gk) Mk r.2)
  | 0, k, regs, Gk, Mk, f, hkj, hn, hne, h, hg, hk, hv24, ha25, ho1, hx => by
    obtain rfl : k = L := by omega
    have hgs := hg.size
    have hglt := hg.lt
    have hL : k < 256 := by have := hg.len; omega
    have hkl : k < g.ws.length := by omega
    have hw := hg.obj.scalarAt (b := g.a + 8 + 8 * k) (k := 8) (by omega) (by omega) (hg.fields k hkl)
    have hfr : call (sym "pg_free") #[.addr (.val ⟨UInt64.ofNat g.a⟩)] Mk =
        .ok ({ Mk with objects := Mk.objects.modify g.i fun o => { o with live := false } },
          #[.addr (.val ⟨UInt64.ofNat g.a⟩)]) := by
      rw [hfree]; exact pgFree_at hg.obj (by omega) hg.uniq
    obtain ⟨regs', hx', ho', hrun⟩ := decCl_exit' (call := call) hTp g.a k (by omega) hL Mk f regs hw
      hfr hk hv24 ha25 ho1
    rw [Nat.mul_zero, Nat.add_zero, hrun]
    have hdrop : g.ws.drop k = [g.ws[k]] := by
      rw [List.drop_eq_getElem_cons hkl, List.drop_eq_nil_of_le (by omega)]
    rw [hdrop] at h
    have h' := h.frame (DFrame.kill_at g) (by simpa using hgU) (by simpa using hne)
      (by simpa using not_numTag (.inl hg))
    have hgG : ∀ e ∈ g :: Gk, e ∈ U := List.forall_mem_cons.mpr ⟨hgU, h.sub⟩
    have hwlt : g.ws[k] < 2 ^ 64 := by have := (hg.fields k hkl).1; simpa using this
    refine (ih Gk.length hn Gk Tk _ g.ws[k] regs' f x0v (Nat.le_refl _) h' hwlt ho'
      (by rw [hx', hx])).mono ?_
    rintro r ⟨hr1, G', hsub, hch, hfr'⟩
    exact ⟨hr1, G', hsub, hch, (h.toN ((DFrame.kill_at g).mono (by simp)) hgG).trans hfr'
      (fun e he => List.mem_cons_of_mem _ he) h.udisj hgG h.ulim⟩
  | j + 1, k, regs, Gk, Mk, f, hkj, hn, hne, h, hg, hk, hv24, ha25, ho1, hx => by
    have hgs := hg.size
    have hglt := hg.lt
    have hkL : k < L := by omega
    have hL : L < 256 := by have := hg.len; omega
    have hkl : k < g.ws.length := by omega
    have hw := hg.obj.scalarAt (b := g.a + 8 + 8 * k) (k := 8) (by omega) (by omega) (hg.fields k hkl)
    have hwlt : g.ws[k] < 2 ^ 64 := by have := (hg.fields k hkl).1; simpa using this
    have hdrop : g.ws.drop k ++ Tk = g.ws[k] :: (g.ws.drop (k + 1) ++ Tk) := by
      rw [List.drop_eq_getElem_cons hkl]; rfl
    rw [hdrop] at h
    have hq := decCallQ_of_loopP fi hdec (ih Gk.length hn) Gk _ Mk g.ws[k] (Nat.le_refl _) h hwlt
    rw [show f + 2 * (j + 1) + 2 = (f + 2 * j + 2) + 2 by omega]
    rcases hq with ⟨op, hop⟩ | ⟨⟨m', rs⟩, hok, hrs, G', hsub, hch, hfr⟩
    · rw [decCl_step_fail hTp g.a k L (by omega) hkL hL Mk _ regs hw hop hk hv24 ha25]
      exact .inl ⟨op, rfl⟩
    · simp only at hrs
      subst hrs
      obtain ⟨regs₁, hsame, hk₁, hstep⟩ := decCl_step' (call := call) hTp g.a k L (by omega) hkL hL
        Mk m' (f + 2 * j + 2) regs hw hok hk hv24 ha25
      rw [hstep]
      have hg' : CObj m' g 1 := hfr.cObj h.udisj h.sub hgU (fun e he hh => hne e he hh.symm) hg
      have hgG : ∀ e ∈ g :: Gk, e ∈ U := List.forall_mem_cons.mpr ⟨hgU, h.sub⟩
      refine (decClLoop hTp fi hdec hfree ih g hgU L hlen Tk x0v j (k + 1) regs₁ G' m' f (by omega)
        (Nat.lt_of_le_of_lt hsub.length_le hn) (fun e he => hne e (hsub.subset he)) hch hg' hk₁
        (by rw [hsame] <;> simp [hv24]) (by rw [hsame] <;> simp [ha25])
        (by rw [hsame] <;> simp [ho1]) (by rw [hsame] <;> simp [hx])).mono ?_
      rintro r ⟨hr1, G'', hsub', hch', hfr'⟩
      refine ⟨hr1, G'', hsub'.trans hsub, hch', (hfr.mono fun e he => List.mem_cons_of_mem _ he).trans
        hfr' (fun e he => ?_) h.udisj hgG h.ulim⟩
      rcases List.mem_cons.mp he with rfl | he
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hsub.subset he)

/-! ## The free path of a counted closure under the counted heap -/

set_option maxHeartbeats 1000000 in
/-- **The closure loop of the free path under the counted heap** (the closure analogue of
    `decClLoop`): for a counted closure `g` with count `1`, detached from the counted heap (its
    captured arguments `k …` held as references), `pg_dec` through the oracle on the arguments
    `k … L − 1`, then `pg_free(g)`, then return; the counted heap of the remaining objects holds
    after it, the memory changed only in count words and liveness of `g` and `Gk`. -/
theorem decKlLoop {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m) {U : List CEnt} {n : Nat}
    (ih : ∀ n' < n, DecLoopP T call U n') (g : CEnt) (hgU : g ∈ U) (Tk : List Nat)
    (x0v : RuntimeValue) :
    ∀ (j k : Nat) (regs : Regs) (Gk : List CEnt) (Mk : MemoryState) (f : Nat), k + j = g.ws.length →
      Gk.length < n → (∀ e ∈ Gk, e.a ≠ g.a) → CHeap U Mk Gk (g.ws.drop k ++ Tk) → CClo Mk g 1 →
      regs "k47" = some (.int 64 (.val (BitVec.ofNat 64 k))) →
      regs "v44" = some (.int 64 (.val (BitVec.ofNat 64 g.ws.length))) →
      regs "a45" = some (.addr (.val (ptrAt (g.a + 24)))) →
      regs "o1" = some (.addr (.val ⟨UInt64.ofNat g.a⟩)) → regs "x0" = some x0v →
      OkOrFail (runFrom T call decFnLit.blocks (f + 2 * j + 3) decKl.ops.toList decKl.term regs Mk)
        (fun r => r.1 = x0v ∧ ∃ G', G'.Sublist Gk ∧ CHeap U r.2 G' Tk ∧ NFrame U (g :: Gk) Mk r.2)
  | 0, k, regs, Gk, Mk, f, hkj, hn, hne, h, hg, hk, hv44, ha45, ho1, hx => by
    obtain rfl : k = g.ws.length := by omega
    have hgs := hg.size
    have hfr : call (sym "pg_free") #[.addr (.val ⟨UInt64.ofNat g.a⟩)] Mk =
        .ok ({ Mk with objects := Mk.objects.modify g.i fun o => { o with live := false } },
          #[.addr (.val ⟨UInt64.ofNat g.a⟩)]) := by
      rw [hfree]; exact pgFree_at hg.obj (by omega) hg.uniq
    rw [Nat.mul_zero, Nat.add_zero, decKl_exit (call := call) g.ws.length hg.len Mk f regs hfr hk hv44
      ho1 hx]
    rw [List.drop_eq_nil_of_le (Nat.le_refl _), List.nil_append] at h
    have h' := h.frame (DFrame.kill_at g) (by simpa using hgU) (by simpa using hne)
      (by simpa using not_numTag (.inr hg))
    exact OkOrFail.ok ⟨rfl, Gk, List.Sublist.refl _, h',
      (h.toN (DFrame.kill_at g) (by simpa using hgU)).mono (by simp)⟩
  | j + 1, k, regs, Gk, Mk, f, hkj, hn, hne, h, hg, hk, hv44, ha45, ho1, hx => by
    have hgs := hg.size
    have hglt := hg.lt
    have hkL : k < g.ws.length := by omega
    have hL := hg.len
    obtain ⟨-, -, -, hws⟩ := hg.decFacts
    have hw := hws k hkL
    have hwlt : g.ws[k] < 2 ^ 64 := by have := (hg.fields k hkL).1; simpa using this
    have hdrop : g.ws.drop k ++ Tk = g.ws[k] :: (g.ws.drop (k + 1) ++ Tk) := by
      rw [List.drop_eq_getElem_cons hkL]; rfl
    rw [hdrop] at h
    have hq := decCallQ_of_loopP fi hdec (ih Gk.length hn) Gk _ Mk g.ws[k] (Nat.le_refl _) h hwlt
    rw [show f + 2 * (j + 1) + 3 = (f + 2 * j + 3) + 2 by omega]
    rcases hq with ⟨op, hop⟩ | ⟨⟨m', rs⟩, hok, hrs, G', hsub, hch, hfr⟩
    · rw [decKl_step_fail hTp (g.a + 24) (by omega) k g.ws.length hkL hL (by omega) Mk _ regs hw hop hk
        hv44 ha45]
      exact .inl ⟨op, rfl⟩
    · simp only at hrs
      subst hrs
      obtain ⟨regs₁, hsame, hk₁, hstep⟩ := decKl_step_le (call := call) hTp (g.a + 24) (by omega) k
        g.ws.length hkL hL (by omega) Mk m' (f + 2 * j + 3) regs hw hok hk hv44 ha45
      rw [hstep]
      have hg' : CClo m' g 1 := hfr.cClo h.udisj h.sub hgU (fun e he hh => hne e he hh.symm) hg
      have hgG : ∀ e ∈ g :: Gk, e ∈ U := List.forall_mem_cons.mpr ⟨hgU, h.sub⟩
      refine (decKlLoop hTp fi hdec hfree ih g hgU Tk x0v j (k + 1) regs₁ G' m' f (by omega)
        (Nat.lt_of_le_of_lt hsub.length_le hn) (fun e he => hne e (hsub.subset he)) hch hg' hk₁
        (by rw [hsame] <;> simp [hv44]) (by rw [hsame] <;> simp [ha45])
        (by rw [hsame] <;> simp [ho1]) (by rw [hsame] <;> simp [hx])).mono ?_
      rintro r ⟨hr1, G'', hsub', hch', hfr'⟩
      refine ⟨hr1, G'', hsub'.trans hsub, hch', (hfr.mono fun e he => List.mem_cons_of_mem _ he).trans
        hfr' (fun e he => ?_) h.udisj hgG h.ulim⟩
      rcases List.mem_cons.mp he with rfl | he
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hsub.subset he)

set_option maxHeartbeats 1000000 in
/-- One step of the induction: the loop head of `pg_dec`, for heaps of at most `n` objects, from
    the statement for fewer objects (the calls on the fields and the loop on the last field; for a
    closure, the calls on its captured arguments). -/
theorem decLoopP_step {sg8 sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
    (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) {sg16 : IntegerType.Signedness}
    (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩) {pa : LLVM.PointerType}
    (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m) {U : List CEnt} (n : Nat)
    (ih : ∀ n' < n, DecLoopP T call U n') : DecLoopP T call U n := by
  intro G Tk m a regs F x0v hn h ha hr hx
  have hP : (⟨UInt64.ofNat a⟩ : Pointer).address.toNat = a :=
    UInt64.toNat_ofNat_of_lt (show a < 2 ^ 64 from ha)
  rcases h.valid a (List.mem_append_left _ List.mem_cons_self) with hodd | hmem | hnum
  · -- a box
    refine okOrFail_runFrom 2 (fun f => ?_) F
    rw [decTop_box ⟨UInt64.ofNat a⟩ m f regs hr (by rw [hP]; exact hodd) hx]
    exact OkOrFail.ok ⟨rfl, G, List.Sublist.refl G, h.drop (h.not_mem_of_odd hodd), NFrame.refl U G m⟩
  · -- a counted object `g` of `G`
    obtain ⟨g, hg, hga⟩ := List.mem_map.mp hmem
    subst hga
    have hc := h.obj g hg
    have hgs := hc.size
    have hgo := hc.obj
    have hN := refs_cons_self G Tk g.a
    by_cases h1 : refs G (g.a :: Tk) g.a = 1
    · -- count 1: the free path
      obtain ⟨s, u, rfl⟩ := List.append_of_mem hg
      obtain ⟨hch, hT0, hws, hne⟩ := h.detach h1
      have hfr : call (sym "pg_free") #[.addr (.val ⟨UInt64.ofNat g.a⟩)] m =
          .ok ({ m with objects := m.objects.modify g.i fun o => { o with live := false } },
            #[.addr (.val ⟨UInt64.ofNat g.a⟩)]) := by
        rw [hfree]; exact pgFree_at hgo (by omega) hc.uniq
      have hsub : (s ++ u).Sublist (s ++ g :: u) :=
        List.Sublist.append_left (List.sublist_cons_self g u) s
      have hgU : g ∈ U := h.sub g hg
      rcases hc with hc | hc
      · -- a constructor object
        have hgs := hc.size
        have hglt := hc.lt
        obtain ⟨t, htl, htv⟩ := hc.tag
        have hc1 : CObj m g 1 := h1 ▸ hc
        have hcnt : ScalarAt m g.a 4 1 := hgo.scalarAt (by omega) (by omega) hc1.count
        have htag : ScalarAt m (g.a + 7) 1 t := hgo.scalarAt (by omega) (by omega) htv
        have hoth : ScalarAt m (g.a + 6) 1 g.ws.length := hgo.scalarAt (by omega) (by omega) hc.other
        by_cases hl0 : g.ws.length = 0
        · -- no object field: `pg_free`, return
          refine okOrFail_runFrom 8 (fun f => ?_) F
          rw [decTop_free0 hT8 hT ⟨UInt64.ofNat g.a⟩ m f regs hr hx (by rw [hP]; exact hc.even)
            (by rw [hP]; exact hc.ne0) (by rw [hP]; exact hcnt) (by rw [hP]; exact htag) htl
            (by rw [hP, ← hl0]; exact hoth) hfr]
          rw [List.eq_nil_of_length_eq_zero hl0, List.nil_append] at hch
          refine OkOrFail.ok ⟨rfl, s ++ u, hsub, hch.frame (DFrame.kill_at g) (by simpa using hgU)
            (by simpa using hne) (by simpa using not_numTag (.inl hc1)),
            (h.toN (DFrame.kill_at g) (by simpa using hgU)).mono (by simpa using hg)⟩
        · -- `L + 1` object fields
          obtain ⟨L, hL⟩ : ∃ L, g.ws.length = L + 1 := ⟨g.ws.length - 1, by omega⟩
          refine okOrFail_runFrom (2 * L + 8) (fun f => ?_) F
          rw [show f + (2 * L + 8) = (f + 2 * L + 2) + 6 by omega]
          obtain ⟨regs₁, hx₁, ho₁, hk₁, hv₁, ha₁, hpre⟩ := decTop_toCl' (call := call) hT8 hT g.a
            (by omega) m (f + 2 * L + 2) regs hr hc.even hc.ne0 hcnt htag htl hoth (by omega)
          rw [hpre]
          have hlen : (s ++ g :: u).length = (s ++ u).length + 1 := by simp; omega
          refine (decClLoop hTp fi hdec hfree ih g hgU L hL Tk x0v L 0 regs₁ (s ++ u) m f (by omega)
            (by omega) hne (by simpa using hch) hc1 hk₁ (by rw [hv₁, hL]; rfl) ha₁ (by rw [ho₁]; exact hr)
            (by rw [hx₁]; exact hx)).mono ?_
          rintro r ⟨hr1, G', hsub', hch', hfr'⟩
          refine ⟨hr1, G', hsub'.trans hsub, hch', hfr'.mono fun e he => ?_⟩
          rcases List.mem_cons.mp he with rfl | he
          · exact hg
          · exact hsub.subset he
      · -- a closure: the loop over its captured arguments, then `pg_free`
        have hc1 : CClo m g 1 := h1 ▸ hc
        obtain ⟨hcnt, htag, hnf, -⟩ := hc1.decFacts
        refine okOrFail_runFrom (2 * g.ws.length + 9) (fun f => ?_) F
        rw [show f + (2 * g.ws.length + 9) = (f + 2 * g.ws.length + 3) + 6 by omega]
        obtain ⟨regs₁, hx₁, ho₁, hk₁, hv₁, ha₁, hpre⟩ := decTop_toKl_le (call := call) hT8 hT16 hT g.a
          (by have := hc.lt; omega) m (f + 2 * g.ws.length + 3) regs hr hc.even hc.ne0 hcnt htag hnf
        rw [hpre]
        have hlen : (s ++ g :: u).length = (s ++ u).length + 1 := by simp; omega
        refine (decKlLoop hTp fi hdec hfree ih g hgU Tk x0v g.ws.length 0 regs₁ (s ++ u) m f
          (by omega) (by omega) hne (by simpa using hch) hc1 hk₁ hv₁ ha₁ (by rw [ho₁]; exact hr)
          (by rw [hx₁]; exact hx)).mono ?_
        rintro r ⟨hr1, G', hsub', hch', hfr'⟩
        refine ⟨hr1, G', hsub'.trans hsub, hch', hfr'.mono fun e he => ?_⟩
        rcases List.mem_cons.mp he with rfl | he
        · exact hg
        · exact hsub.subset he
    · -- count `k + 2`: the decrement
      obtain ⟨k, hk⟩ : ∃ k, refs G (g.a :: Tk) g.a = k + 2 := ⟨refs G (g.a :: Tk) g.a - 2, by omega⟩
      have hcnt : ScalarAt m g.a 4 (k + 2) := hgo.scalarAt (by omega) (by omega) (hk ▸ hc.count)
      refine okOrFail_runFrom 5 (fun f => ?_) F
      obtain ⟨m', hrun, hsc, hso⟩ := decTop_decr (call := call) hT ⟨UInt64.ofNat g.a⟩ m f regs hr
        (by rw [hP]; exact hc.even) (by rw [hP]; exact hc.ne0) (by rw [hP]; exact hcnt) hx
      rw [hP] at hsc hso
      rw [hrun]
      exact OkOrFail.ok ⟨rfl, G, List.Sublist.refl G, h.decr hg hso hk (BytesVal.of_scalarAt hsc),
        (h.toN (DFrame.ofSameOutside hso) (by simpa using h.sub g hg)).mono (by simpa using hg)⟩
  · -- a number object: at most its count word changes
    have hrun := (hnum.mono (G' := []) (by simp)).decRun (call := call) hT8 hT h.udisj h.ulim hr hx F
    refine hrun.mono ?_
    rintro r ⟨h1, h2⟩
    exact ⟨h1, G, List.Sublist.refl G, (h.drop hnum.not_mem).nframe h2 (by simp) (by simp),
      h2.mono (by simp)⟩

/-- The loop head of `pg_dec` for every heap, by strong induction on the number of objects. -/
theorem decLoopP_all {sg8 sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
    (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) {sg16 : IntegerType.Signedness}
    (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩) {pa : LLVM.PointerType}
    (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m) (U : List CEnt) (n : Nat) :
    DecLoopP T call U n :=
  Nat.strongRecOn n fun n ih => decLoopP_step hT8 hT hT16 hTp fi hdec hfree n ih

/-- **`pg_dec` releases one reference and frees at zero** (VeIR's semantics of the emitted
    `pg_dec`, with the oracle running it at `pg_dec` and the interpreter's `pg_free`). On a counted
    heap `CHeap U m G (a :: Tk)` whose references outside the heap are `a` and `Tk`, the call
    `pg_dec(a)` returns `a`; afterwards the heap is `CHeap U m' G' Tk` for a sub-list `G'` of `G`:
    the count of every remaining object is again its number of references, the objects whose count
    reached zero were freed (recursively over their fields; a list or a unary number by the loop,
    without stack), and the memory changed only in the count words and the liveness of objects of
    `G` and the count words of number objects (`NFrame U G m m'`). A number object is not freed. -/
theorem decCall_spec {sg8 sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
    (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) {sg16 : IntegerType.Signedness}
    (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩) {pa : LLVM.PointerType}
    (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    {U G : List CEnt} {Tk : List Nat} {m : MemoryState} {a : Nat}
    (h : CHeap U m G (a :: Tk)) (ha : a < 2 ^ 64) :
    OkOrFail (call (sym "pg_dec") #[.addr (.val ⟨UInt64.ofNat a⟩)] m)
      (fun r => r.2 = #[.addr (.val ⟨UInt64.ofNat a⟩)] ∧
        ∃ G', G'.Sublist G ∧ CHeap U r.1 G' Tk ∧ NFrame U G m r.1) :=
  decCallQ_of_loopP fi hdec (decLoopP_all hT8 hT hT16 hTp fi hdec hfree U G.length) G Tk m a
    (Nat.le_refl _) h ha

end PureVeir.Proof.RcBig
