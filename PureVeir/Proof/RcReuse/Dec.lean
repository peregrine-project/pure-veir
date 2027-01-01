module

public import PureVeir.Proof.RcReuse.Heap
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory
import all Veir.Data.LLVM.Int.Basic
import all Lean.Compiler.LCNF.Basic

/-!
# `pg_inc` and `pg_dec` on the counted heap without leaks

Copies of the loops of `RCCount` and of `incCall_spec`, over `CHeapX`. The free path of an object `g`
adds `g.i` to the exceptions `X` and removes it at `pg_free`; the statement for `pg_dec` is for
every `X`, so that the calls on the fields run inside the free paths of their ancestors.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Live.Reu

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {T : MTy → TypeAttr} {call : CallOracle} [LiveB] {K : List CEnt}

/-- After `pg_dec` released one reference: the counted heap with a sub-list `G'` of `G` (the objects
    whose count reached zero are gone), the memory changed only in count words and liveness of
    objects of `G`. -/
def DecPost (K : List CEnt) (X : List Nat) (U G : List CEnt) (Tk : List Nat) (m m' : MemoryState) : Prop :=
  ∃ G', G'.Sublist G ∧ CHeapX K X U m' G' Tk ∧ DFrame G m m'

/-- The loop head of `pg_dec` on a reference `a`, for heaps of at most `n` live counted objects. -/
def DecLoopP (K : List CEnt) (T : MTy → TypeAttr) (call : CallOracle) (U : List CEnt) (n : Nat) : Prop :=
  ∀ (X : List Nat) (G : List CEnt) (Tk : List Nat) (m : MemoryState) (a : Nat) (regs : Regs) (F : Nat)
    (x0v : RuntimeValue), G.length ≤ n → CHeapX K X U m G (a :: Tk) → a < 2 ^ 64 →
    regs "o1" = some (.addr (.val ⟨UInt64.ofNat a⟩)) → regs "x0" = some x0v →
    OkOrFail (runFrom T call decFnLit.blocks F decTop.ops.toList decTop.term regs m)
      (fun r => r.1 = x0v ∧ DecPost K X U G Tk m r.2)

/-- A call of `pg_dec` on a reference `a`, for heaps of at most `n` live counted objects. -/
def DecCallQ (K : List CEnt) (call : CallOracle) (U : List CEnt) (n : Nat) : Prop :=
  ∀ (X : List Nat) (G : List CEnt) (Tk : List Nat) (m : MemoryState) (a : Nat), G.length ≤ n →
    CHeapX K X U m G (a :: Tk) → a < 2 ^ 64 →
    OkOrFail (call (sym "pg_dec") #[.addr (.val ⟨UInt64.ofNat a⟩)] m)
      (fun r => r.2 = #[.addr (.val ⟨UInt64.ofNat a⟩)] ∧ DecPost K X U G Tk m r.1)

theorem decCallQ_of_loopP {U : List CEnt} {n : Nat} (fi : Nat)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    (hP : DecLoopP K T call U n) : DecCallQ K call U n := by
  intro X G Tk m a hn h ha
  rw [hdec, show fi + 6 = (fi + 5) + 1 from rfl, decFnLit_entry]
  have h' : CHeapX K X U ({ m with depth := m.depth + 1 } : MemoryState) G (a :: Tk) :=
    h.frame (DFrame.depth [] m _) (by simp) (by simp)
  refine OkOrFail.bind (hP X G Tk _ a _ (fi + 5) (.addr (.val ⟨UInt64.ofNat a⟩)) hn h' ha
    (by simp [Regs.set]) (by simp [Regs.set])) ?_
  rintro ⟨rv, m'⟩ ⟨hrv, G', hsub, hch, hfr⟩
  simp only at hrv
  subst hrv
  refine OkOrFail.ok ⟨rfl, G', hsub, hch.frame (DFrame.popFrame [] m' _) (by simp) (by simp), ?_⟩
  exact ((DFrame.depth G m (m.depth + 1)).trans hfr (fun e he => he)).trans
    (DFrame.popFrame [] m' _) (by simp)

set_option maxHeartbeats 1000000 in
/-- The loop `cl` of the free path of `g` (count 1, `L + 1` object fields): `pg_dec` through the
    oracle on the fields `k … L − 1`, then `pg_free(g)` and the loop head on the last field. -/
theorem decClLoop {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m) {U : List CEnt} {n : Nat}
    (ih : ∀ n' < n, DecLoopP K T call U n') (g : CEnt) (hgU : g ∈ U) (L : Nat)
    (hlen : g.ws.length = L + 1) (Tk : List Nat) (x0v : RuntimeValue) {X : List Nat} :
    ∀ (j k : Nat) (regs : Regs) (Gk : List CEnt) (Mk : MemoryState) (f : Nat), k + j = L →
      Gk.length < n → (∀ e ∈ Gk, e.a ≠ g.a) → CHeapX K (g.i :: X) U Mk Gk (g.ws.drop k ++ Tk) → CObj Mk g 1 →
      regs "k27" = some (.int 64 (.val (BitVec.ofNat 64 k))) →
      regs "v24" = some (.int 64 (.val (BitVec.ofNat 64 L))) →
      regs "a25" = some (.addr (.val (ptrAt (g.a + 8)))) →
      regs "o1" = some (.addr (.val ⟨UInt64.ofNat g.a⟩)) → regs "x0" = some x0v →
      OkOrFail (runFrom T call decFnLit.blocks (f + 2 * j + 2) decCl.ops.toList decCl.term regs Mk)
        (fun r => r.1 = x0v ∧ ∃ G', G'.Sublist Gk ∧ CHeapX K X U r.2 G' Tk ∧ DFrame (g :: Gk) Mk r.2)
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
    have h' := h.kill hgU hne
    have hwlt : g.ws[k] < 2 ^ 64 := by have := (hg.fields k hkl).1; simpa using this
    refine (ih Gk.length hn X Gk Tk _ g.ws[k] regs' f x0v (Nat.le_refl _) h' hwlt ho'
      (by rw [hx', hx])).mono ?_
    rintro r ⟨hr1, G', hsub, hch, hfr'⟩
    exact ⟨hr1, G', hsub, hch, ((DFrame.kill_at g).mono (by simp)).trans hfr'
      (fun e he => List.mem_cons_of_mem _ he)⟩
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
    have hq := decCallQ_of_loopP fi hdec (ih Gk.length hn) (g.i :: X) Gk _ Mk g.ws[k] (Nat.le_refl _) h hwlt
    rw [show f + 2 * (j + 1) + 2 = (f + 2 * j + 2) + 2 by omega]
    rcases hq with ⟨op, hop⟩ | ⟨⟨m', rs⟩, hok, hrs, G', hsub, hch, hfr⟩
    · rw [decCl_step_fail hTp g.a k L (by omega) hkL hL Mk _ regs hw hop hk hv24 ha25]
      exact .inl ⟨op, rfl⟩
    · simp only at hrs
      subst hrs
      obtain ⟨regs₁, hsame, hk₁, hstep⟩ := decCl_step' (call := call) hTp g.a k L (by omega) hkL hL
        Mk m' (f + 2 * j + 2) regs hw hok hk hv24 ha25
      rw [hstep]
      have hg' : CObj m' g 1 := hfr.cObj hg
        (fun e he => h.udisj.disj g hgU e (h.sub e he) (fun hh => hne e he hh.symm))
        (fun e he => by have := h.udisj.size e (h.sub e he); omega)
      refine (decClLoop hTp fi hdec hfree ih g hgU L hlen Tk x0v j (k + 1) regs₁ G' m' f (by omega)
        (Nat.lt_of_le_of_lt hsub.length_le hn) (fun e he => hne e (hsub.subset he)) hch hg' hk₁
        (by rw [hsame] <;> simp [hv24]) (by rw [hsame] <;> simp [ha25])
        (by rw [hsame] <;> simp [ho1]) (by rw [hsame] <;> simp [hx])).mono ?_
      rintro r ⟨hr1, G'', hsub', hch', hfr'⟩
      refine ⟨hr1, G'', hsub'.trans hsub, hch', (hfr.mono fun e he => List.mem_cons_of_mem _ he).trans
        hfr' fun e he => ?_⟩
      rcases List.mem_cons.mp he with rfl | he
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hsub.subset he)

set_option maxHeartbeats 1000000 in
/-- **The closure loop of the free path under the counted heap** (the closure analogue of
    `decClLoop`): for a counted closure `g` with count `1`, detached from the counted heap (its
    captured arguments `k …` held as references), `pg_dec` through the oracle on the arguments
    `k … L − 1`, then `pg_free(g)`, then return; the counted heap of the remaining objects holds
    after it, the memory changed only in count words and liveness of `g` and `Gk`. -/
theorem decKlLoop {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m) {U : List CEnt} {n : Nat}
    (ih : ∀ n' < n, DecLoopP K T call U n') (g : CEnt) (hgU : g ∈ U) (Tk : List Nat)
    (x0v : RuntimeValue) {X : List Nat} :
    ∀ (j k : Nat) (regs : Regs) (Gk : List CEnt) (Mk : MemoryState) (f : Nat), k + j = g.ws.length →
      Gk.length < n → (∀ e ∈ Gk, e.a ≠ g.a) → CHeapX K (g.i :: X) U Mk Gk (g.ws.drop k ++ Tk) → CClo Mk g 1 →
      regs "k47" = some (.int 64 (.val (BitVec.ofNat 64 k))) →
      regs "v44" = some (.int 64 (.val (BitVec.ofNat 64 g.ws.length))) →
      regs "a45" = some (.addr (.val (ptrAt (g.a + 24)))) →
      regs "o1" = some (.addr (.val ⟨UInt64.ofNat g.a⟩)) → regs "x0" = some x0v →
      OkOrFail (runFrom T call decFnLit.blocks (f + 2 * j + 3) decKl.ops.toList decKl.term regs Mk)
        (fun r => r.1 = x0v ∧ ∃ G', G'.Sublist Gk ∧ CHeapX K X U r.2 G' Tk ∧ DFrame (g :: Gk) Mk r.2)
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
    have h' := h.kill hgU hne
    exact OkOrFail.ok ⟨rfl, Gk, List.Sublist.refl _, h', (DFrame.kill_at g).mono (by simp)⟩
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
    have hq := decCallQ_of_loopP fi hdec (ih Gk.length hn) (g.i :: X) Gk _ Mk g.ws[k] (Nat.le_refl _) h hwlt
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
      have hg' : CClo m' g 1 := hfr.cClo hg
        (fun e he => h.udisj.disj g hgU e (h.sub e he) (fun hh => hne e he hh.symm))
        (fun e he => by have := h.udisj.size e (h.sub e he); omega)
      refine (decKlLoop hTp fi hdec hfree ih g hgU Tk x0v j (k + 1) regs₁ G' m' f (by omega)
        (Nat.lt_of_le_of_lt hsub.length_le hn) (fun e he => hne e (hsub.subset he)) hch hg' hk₁
        (by rw [hsame] <;> simp [hv44]) (by rw [hsame] <;> simp [ha45])
        (by rw [hsame] <;> simp [ho1]) (by rw [hsame] <;> simp [hx])).mono ?_
      rintro r ⟨hr1, G'', hsub', hch', hfr'⟩
      refine ⟨hr1, G'', hsub'.trans hsub, hch', (hfr.mono fun e he => List.mem_cons_of_mem _ he).trans
        hfr' fun e he => ?_⟩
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
    (ih : ∀ n' < n, DecLoopP K T call U n') : DecLoopP K T call U n := by
  intro X G Tk m a regs F x0v hn h ha hr hx
  have hP : (⟨UInt64.ofNat a⟩ : Pointer).address.toNat = a :=
    UInt64.toNat_ofNat_of_lt (show a < 2 ^ 64 from ha)
  rcases h.valid a (List.mem_append_left _ List.mem_cons_self) with hodd | hmem | hpers
  · -- a box
    refine okOrFail_runFrom 2 (fun f => ?_) F
    rw [decTop_box ⟨UInt64.ofNat a⟩ m f regs hr (by rw [hP]; exact hodd) hx]
    exact OkOrFail.ok ⟨rfl, G, List.Sublist.refl G, h.drop (h.not_mem_of_odd hodd), DFrame.refl G m⟩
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
          refine OkOrFail.ok ⟨rfl, s ++ u, hsub, hch.kill hgU hne, (DFrame.kill_at g).mono (by simpa using hg)⟩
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
        (DFrame.ofSameOutside hso).mono (by simpa using hg)⟩
  · -- a persistent object
    have hpers' := hpers
    obtain ⟨h2, h0, hb, j, b, s, ho, h1, h3, -⟩ := hpers
    have hs0 : ScalarAt m a 4 0 := ho.scalarAt h1 h3 hb
    refine okOrFail_runFrom 3 (fun f => ?_) F
    rw [decTop_zero hT ⟨UInt64.ofNat a⟩ m f regs hr (by rw [hP]; exact h2) (by rw [hP]; exact h0)
      (by rw [hP]; exact hs0) hx]
    exact OkOrFail.ok ⟨rfl, G, List.Sublist.refl G, h.drop (h.not_mem_of_pers hpers'), DFrame.refl G m⟩

/-- The loop head of `pg_dec` for every heap, by strong induction on the number of objects. -/
theorem decLoopP_all {sg8 sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
    (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) {sg16 : IntegerType.Signedness}
    (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩) {pa : LLVM.PointerType}
    (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m) (U : List CEnt) (n : Nat) :
    DecLoopP K T call U n :=
  Nat.strongRecOn n fun n ih => decLoopP_step hT8 hT hT16 hTp fi hdec hfree n ih

/-- **`pg_dec` releases one reference and frees at zero** (VeIR's semantics of the emitted
    `pg_dec`, with the oracle running it at `pg_dec` and the interpreter's `pg_free`). On a counted
    heap `CHeapX K X U m G (a :: Tk)` whose references outside the heap are `a` and `Tk`, the call
    `pg_dec(a)` returns `a`; afterwards the heap is `CHeapX K X U m' G' Tk` for a sub-list `G'` of `G`:
    the count of every remaining object is again its number of references, the objects whose count
    reached zero were freed (recursively over their fields; a list or a unary number by the loop,
    without stack), and the memory changed only in the count words and the liveness of objects of
    `G` (`DFrame G m m'`). -/
theorem decCall_spec {sg8 sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
    (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) {sg16 : IntegerType.Signedness}
    (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩) {pa : LLVM.PointerType}
    (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    {X : List Nat} {U G : List CEnt} {Tk : List Nat} {m : MemoryState} {a : Nat}
    (h : CHeapX K X U m G (a :: Tk)) (ha : a < 2 ^ 64) :
    OkOrFail (call (sym "pg_dec") #[.addr (.val ⟨UInt64.ofNat a⟩)] m)
      (fun r => r.2 = #[.addr (.val ⟨UInt64.ofNat a⟩)] ∧
        ∃ G', G'.Sublist G ∧ CHeapX K X U r.1 G' Tk ∧ DFrame G m r.1) :=
  decCallQ_of_loopP fi hdec (decLoopP_all hT8 hT hT16 hTp fi hdec hfree U G.length) X G Tk m a
    (Nat.le_refl _) h ha

/-- **One emitted `pg_inc`** on a reference `p` (a box, or a counted object that is referenced):
    the call returns `p` and adds a reference to `p`; or it fails, when `p` has `2^32 - 1` references already. -/
theorem incCall_spec {sg : IntegerType.Signedness} (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    (hmx : MaxFails call)
    (fi : Nat) (hinc : ∀ args m, call (sym "pg_inc") args m = runFuncCFG T call (fi + 4) incFnLit args m)
    {X : List Nat} {U G : List CEnt} {m : MemoryState} {Tk : List Nat} {p : Nat} (h : CHeapX K X U m G Tk)
    (hcl : CClosed G Tk) (hp : p % 2 = 1 ∨ p ∈ Tk ++ G.flatMap CEnt.ws) (hlt : p < 2 ^ 64) :
    OkOrFail (call (sym "pg_inc") #[.addr (.val ⟨UInt64.ofNat p⟩)] m)
      (fun r => r.2 = #[.addr (.val ⟨UInt64.ofNat p⟩)] ∧ CHeapX K X U r.1 G (p :: Tk) ∧ DFrame G m r.1) := by
  have hP : (⟨UInt64.ofNat p⟩ : Pointer).address.toNat = p := UInt64.toNat_ofNat_of_lt (show p < 2 ^ 64 from hlt)
  have hfr0 : ∀ m' : MemoryState, DFrame G m ((({ m with depth := m.depth + 1 } : MemoryState)).popFrame m.depth) :=
    fun _ => (DFrame.depth G m _).trans (DFrame.popFrame [] _ _) (by simp)
  have hodd : p % 2 = 1 ∨ p ∈ G.map CEnt.a := by
    rcases hp with hp | hp
    · exact .inl hp
    · exact hcl p hp
  rcases hodd with hodd | hmem
  · refine .inr ⟨_, by rw [hinc]; exact incFnLit_box ⟨UInt64.ofNat p⟩ m (fi + 2) (by rw [hP]; exact hodd),
      rfl, ?_, hfr0 m⟩
    exact (h.frame ((DFrame.depth [] m _).trans (DFrame.popFrame [] _ _) (by simp)) (by simp)
      (by simp)).cons_odd hodd
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hmem
    have hc := h.obj g hg
    have hpos : 1 ≤ refs G Tk g.a := by
      rcases hp with hp | hp
      · have := hc.even; omega
      · unfold refs
        rcases List.mem_append.mp hp with hp | hp
        · have := List.count_pos_iff.mpr hp; omega
        · obtain ⟨e, he, hpe⟩ := List.mem_flatMap.mp hp
          have := nat_le_sum_of_mem (List.mem_map.mpr ⟨e, he, rfl⟩ : e.ws.count g.a ∈ G.map fun e => e.ws.count g.a)
          have := List.count_pos_iff.mpr hpe; omega
    obtain ⟨k, hk⟩ : ∃ k, refs G Tk g.a = k + 1 := ⟨refs G Tk g.a - 1, by omega⟩
    have hgs := hc.size
    have hcnt : ScalarAt m g.a 4 (k + 1) := hc.obj.scalarAt (by omega) (by omega) (hk ▸ hc.count)
    rw [hinc]
    refine (incFnLit_count_chk (T := T) hT hmx ⟨UInt64.ofNat g.a⟩ m fi
      (by rw [hP]; exact hc.even) (by rw [hP]; exact hc.ne0) (by rw [hP]; exact hcnt)).mono ?_
    rintro _ ⟨-, m', rfl, hsc, hso⟩
    rw [hP] at hsc hso
    refine ⟨rfl, ?_, ?_⟩
    · have h1 : CHeapX K X U ({ m with depth := m.depth + 1 } : MemoryState) G Tk :=
        h.frame (DFrame.depth [] m _) (by simp) (by simp)
      exact (h1.incr hg hso hk (BytesVal.of_scalarAt hsc)).frame (DFrame.popFrame [] _ _) (by simp)
        (by simp)
    · exact ((DFrame.depth G m (m.depth + 1)).trans ((DFrame.ofSameOutside hso).mono
        (by simpa using hg)) (fun e he => he)).trans (DFrame.popFrame [] _ _) (by simp)

end PureVeir.Proof.RcMain.Live.Reu
