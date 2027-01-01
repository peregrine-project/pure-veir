module

public import PureVeir.Proof.RcFree.Heap
public import PureVeir.Proof.RcFree.DecMode
public import PureVeir.Proof.RcFree.Rt
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory
import all Veir.Data.LLVM.Int.Basic
import all Lean.Compiler.LCNF.Basic

/-!
# `pg_inc` and `pg_dec` on the counted heap without leaks

Copies of the loops of `RCCount` and of `incCall_spec`, over `CHeapX`. The free path of an object `g`
adds `g.i` to the exceptions `X` and removes it at `pg_free`; the statement for `pg_dec` is for
every `X`, so that the calls on the fields run inside the free paths of their ancestors.

New here: the free path of a number object (`pgFreeBig_at`, and its case in `decLoopP_step`), which kills
the number object and its digits.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Free

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {T : MTy → TypeAttr} {call : CallOracle} {kl : MBlock} {rk rv ra : String} [NumM] [LiveB]

omit [LiveB] in
/-- **The specification of `pg_free_big` on counted numbers**: a call on a number object fails or returns the
    pointer; the number object and its digits are dead, and nothing else changed but the liveness of
    objects with a frame. -/
def FreeBigOK (f : Array RuntimeValue → MemoryState → Interp (MemoryState × Array RuntimeValue)) : Prop :=
  ∀ (m : MemoryState) (e : CEnt) (n : Nat), CNum m e n →
    OkOrFail (f #[.addr (.val ⟨UInt64.ofNat e.a⟩)] m) fun r =>
      r.2 = #[.addr (.val ⟨UInt64.ofNat e.a⟩)] ∧ DFrame [e] m r.1 ∧
        ∀ i ∈ idxs e, ∀ o : MemoryObject, r.1.objects[i]? = some o → o.live = false

omit [LiveB] in
/-- In a mode with `al`: the first argument is no address that is not a multiple of 16 (`Arena.al16`). -/
def FreeArg (args : Array RuntimeValue) : Prop :=
  NumM.al → ∀ p rest, args.toList = .addr (.val p) :: rest → p.address.toNat % 16 = 0

/-- `pg_free` is its model, in a mode with `al` at addresses that are multiples of 16, and `pg_free_big` meets
    its specification on counted numbers; the old `pg_dec` does not call `pg_free_big`. -/
def FreeOK (call : CallOracle) : Prop :=
  (∀ args m, FreeArg args → call (sym "pg_free") args m = pgFreeModel args m) ∧
    (NumM.old = false → FreeBigOK (call (sym "pg_free_big")))

omit [LiveB] in
/-- The equation of `pg_free` at a counted object that is no number. -/
theorem FreeOK.free (h : FreeOK call) {a : Nat} (ha : a < 2 ^ 64) (h16 : NumM.al → a % 16 = 0)
    (m : MemoryState) : call (sym "pg_free") #[.addr (.val ⟨UInt64.ofNat a⟩)] m =
      pgFreeModel #[.addr (.val ⟨UInt64.ofNat a⟩)] m :=
  h.1 _ _ fun hal p rest hp => by
    simp only [List.cons.injEq, RuntimeValue.addr.injEq, LLVM.Ptr.val.injEq] at hp
    rw [← hp.1]
    show (UInt64.ofNat a).toNat % 16 = 0
    rw [UInt64.toNat_ofNat_of_lt' (show a < UInt64.size from ha)]
    exact h16 hal

omit [NumM] [LiveB] in
theorem rd_of_bytesVal {m : MemoryState} {a k v : Nat} (h : BytesVal m a k v) : rd m a k = v := by
  unfold rd
  rw [Mpn.readLE_eq k a v fun i hi => by
    have := h.2 i (by simpa using hi)
    rw [this, leBytes_getElem], Nat.mod_eq_of_lt h.1]

omit [LiveB] in
/-- **The model of `pg_free_big` at a counted number object** kills the object and its digits. -/
theorem pgFreeBig_at {m : MemoryState} {e : CEnt} {n j : Nat} (hc : CNum m e n) (hw : e.ws = [numWord j]) :
    pgFreeBigModel #[.addr (.val ⟨UInt64.ofNat e.a⟩)] m =
      .ok ({ m with objects := (m.objects.modify e.i (fun o => { o with live := false })).modify j
                          (fun o => { o with live := false }) }, #[.addr (.val ⟨UInt64.ofNat e.a⟩)]) := by
  have hs := hc.size
  have hlt := objAt_lt hc.obj
  obtain ⟨j', b, s, d, l, hw', hji, ⟨oj, hoj, hjl, hjf, hjb, hjs, hjlt⟩, h16, h24, hdl, hx⟩ := hc.arr
  obtain rfl : j = j' := by
    rw [hw] at hw'; simp only [List.cons.injEq, and_true, numWord] at hw'; omega
  obtain ⟨o, hoi, hl, hf, hb, hsz, -⟩ := hc.obj
  have hilt : e.i < m.objects.size := (Array.getElem?_eq_some_iff.mp hoi).1
  have hoi' : m.objects[e.i] = o := (Array.getElem?_eq_some_iff.mp hoi).2
  have hP : (UInt64.ofNat e.a).toNat = e.a := UInt64.toNat_ofNat_of_lt (show e.a < 2 ^ 64 by omega)
  have hbase : o.base = UInt64.ofNat e.a := by apply UInt64.toNat_inj.mp; rw [hb, hP]
  have hfind : m.objects.findIdx? (fun o => o.base == (⟨UInt64.ofNat e.a⟩ : Pointer).address &&
      o.frame.isNone && o.live && decide (0 < o.size)) = some e.i := by
    rw [Array.findIdx?_eq_some_iff_getElem]
    refine ⟨hilt, ?_, fun k hk => ?_⟩
    · rw [hoi']; simp [hbase, hf, hl, hsz]; omega
    · intro hp
      have hklt : k < m.objects.size := by omega
      simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none, decide_eq_true_eq] at hp
      have := hc.uniq k m.objects[k] (Array.getElem?_eq_getElem hklt)
        (by rw [hp.1.1.1, hP]) hp.1.1.2 hp.1.2 hp.2
      omega
  have hrd : rd m ((⟨UInt64.ofNat e.a⟩ : Pointer).address.toNat + 24) 8 = d := by
    rw [show (⟨UInt64.ofNat e.a⟩ : Pointer).address.toNat = e.a from hP]; exact rd_of_bytesVal h24
  have hjlt' : j < m.objects.size := (Array.getElem?_eq_some_iff.mp hoj).1
  have hoj' : m.objects[j] = oj := (Array.getElem?_eq_some_iff.mp hoj).2
  have hfind2 : m.objects.findIdx? (fun o => holdsB o d && o.frame.isNone && o.live) = some j := by
    rw [Array.findIdx?_eq_some_iff_getElem]
    refine ⟨hjlt', ?_, fun k hk => ?_⟩
    · rw [hoj']; simp [holdsB, hjf, hjl]; omega
    · intro hp
      have hklt : k < m.objects.size := by omega
      simp only [holdsB, Bool.and_eq_true, decide_eq_true_eq] at hp
      have := hx k m.objects[k] (Array.getElem?_eq_getElem hklt) (by omega) (by omega)
      omega
  simp only [pgFreeBigModel]
  rw [hrd, hfind, hfind2]

omit [LiveB] in
/-- After the death of the objects `i` and `j` of a number, both are dead. -/
theorem dead_two {m : MemoryState} {i j k : Nat} {o : MemoryObject} (hk : k = i ∨ k = j)
    (h : ((m.objects.modify i fun o => { o with live := false }).modify j
      fun o => { o with live := false })[k]? = some o) : o.live = false := by
  simp only [Array.getElem?_modify] at h
  by_cases hj : j = k
  · rw [if_pos hj, Option.map_eq_some_iff] at h
    obtain ⟨o', -, rfl⟩ := h; rfl
  · rw [if_neg hj, if_pos (hk.resolve_right fun h => hj h.symm).symm, Option.map_eq_some_iff] at h
    obtain ⟨o', -, rfl⟩ := h; rfl

omit [LiveB] in
/-- **The model of `pg_free_big` meets the specification**, in every mode. -/
theorem freeBigOK_model : FreeBigOK pgFreeBigModel := by
  intro m e n hc
  obtain ⟨j, b, s, d, l, hw, -⟩ := id hc.arr
  have hj : j ∈ idxs e := by rw [idxs_num hw]; simp
  refine .inr ⟨_, pgFreeBig_at hc hw, rfl, (DFrame.kill_at e).trans (DFrame.kill_idx hj) fun _ h => h,
    fun i hi o ho => dead_two (m := m) (i := e.i) (j := j) (k := i) ?_ ho⟩
  rw [idxs_num hw] at hi; simpa using hi

variable [RankM]

/-- After `pg_dec` released one reference: the counted heap with a sub-list `G'` of `G` (the objects
    whose count reached zero are gone), the memory changed only in count words and liveness of
    objects of `G`. -/
def DecPost (X : List Nat) (U G : List CEnt) (Tk : List Nat) (m m' : MemoryState) : Prop :=
  ∃ G', G'.Sublist G ∧ CHeapX X U m' G' Tk ∧ DFrame G m m'

/-- The loop head of `pg_dec` on a reference `a`, for heaps of at most `n` live counted objects. -/
def DecLoopP (T : MTy → TypeAttr) (call : CallOracle) (U : List CEnt) (n : Nat) : Prop :=
  ∀ (X : List Nat) (G : List CEnt) (Tk : List Nat) (m : MemoryState) (a : Nat) (regs : Regs) (F : Nat)
    (x0v : RuntimeValue), G.length ≤ n → CHeapX X U m G (a :: Tk) → a < 2 ^ 64 →
    regs "o1" = some (.addr (.val ⟨UInt64.ofNat a⟩)) → regs "x0" = some x0v →
    OkOrFail (runFrom T call decM.blocks F dTop.ops.toList dTop.term regs m)
      (fun r => r.1 = x0v ∧ DecPost X U G Tk m r.2)

/-- A call of `pg_dec` on a reference `a`, for heaps of at most `n` live counted objects. -/
def DecCallQ (call : CallOracle) (U : List CEnt) (n : Nat) : Prop :=
  ∀ (X : List Nat) (G : List CEnt) (Tk : List Nat) (m : MemoryState) (a : Nat), G.length ≤ n →
    CHeapX X U m G (a :: Tk) → a < 2 ^ 64 →
    OkOrFail (call (sym "pg_dec") #[.addr (.val ⟨UInt64.ofNat a⟩)] m)
      (fun r => r.2 = #[.addr (.val ⟨UInt64.ofNat a⟩)] ∧ DecPost X U G Tk m r.1)

theorem decCallQ_of_loopP (S : DecSteps T call kl rk rv ra) {U : List CEnt} {n : Nat} (fi : Nat)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decM args m)
    (hP : DecLoopP T call U n) : DecCallQ call U n := by
  intro X G Tk m a hn h ha
  rw [hdec, show fi + 6 = (fi + 5) + 1 from rfl, S.entry]
  have h' : CHeapX X U ({ m with depth := m.depth + 1 } : MemoryState) G (a :: Tk) :=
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
theorem decClLoop (S : DecSteps T call kl rk rv ra) (fi : Nat)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decM args m)
    (hfree : FreeOK call) {U : List CEnt} {n : Nat}
    (ih : ∀ n' < n, DecLoopP T call U n') (g : CEnt) (hgU : g ∈ U) (L : Nat)
    (hlen : g.ws.length = L + 1) (Tk : List Nat) (x0v : RuntimeValue) {X : List Nat} :
    ∀ (j k : Nat) (regs : Regs) (Gk : List CEnt) (Mk : MemoryState) (f : Nat), k + j = L →
      Gk.length < n → (∀ e ∈ Gk, e.a ≠ g.a) → CHeapX (g.i :: X) U Mk Gk (g.ws.drop k ++ Tk) → CObj Mk g 1 →
      regs "k27" = some (.int 64 (.val (BitVec.ofNat 64 k))) →
      regs "v24" = some (.int 64 (.val (BitVec.ofNat 64 L))) →
      regs "a25" = some (.addr (.val (ptrAt (g.a + 8)))) →
      regs "o1" = some (.addr (.val ⟨UInt64.ofNat g.a⟩)) → regs "x0" = some x0v →
      OkOrFail (runFrom T call decM.blocks (f + 2 * j + 2) dCl.ops.toList dCl.term regs Mk)
        (fun r => r.1 = x0v ∧ ∃ G', G'.Sublist Gk ∧ CHeapX X U r.2 G' Tk ∧ DFrame (g :: Gk) Mk r.2)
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
      rw [hfree.free (by omega) fun ha => h.udisj.al ha g hgU (cObj_arrI hg)]
      exact pgFree_at hg.obj (by omega) hg.uniq
    obtain ⟨regs', hx', ho', hrun⟩ := S.clExit g.a k (by omega) hL Mk f regs hw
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
    have hq := decCallQ_of_loopP S fi hdec (ih Gk.length hn) (g.i :: X) Gk _ Mk g.ws[k] (Nat.le_refl _) h hwlt
    rw [show f + 2 * (j + 1) + 2 = (f + 2 * j + 2) + 2 by omega]
    rcases hq with ⟨op, hop⟩ | ⟨⟨m', rs⟩, hok, hrs, G', hsub, hch, hfr⟩
    · rw [S.clFail g.a k L (by omega) hkL hL Mk _ regs hw hop hk hv24 ha25]
      exact .inl ⟨op, rfl⟩
    · simp only at hrs
      subst hrs
      obtain ⟨regs₁, hsame, hk₁, hstep⟩ := S.clStep g.a k L (by omega) hkL hL
        Mk m' (f + 2 * j + 2) regs hw hok hk hv24 ha25
      rw [hstep]
      have hg' : CObj m' g 1 := hfr.cObj hg
        (fun e he => h.udisj.disj g hgU e (h.sub e he) (fun hh => hne e he hh.symm))
        (fun e he => by have := h.udisj.size e (h.sub e he); omega)
      refine (decClLoop S fi hdec hfree ih g hgU L hlen Tk x0v j (k + 1) regs₁ G' m' f (by omega)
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
theorem decKlLoop (S : DecSteps T call kl rk rv ra) (fi : Nat)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decM args m)
    (hfree : FreeOK call) {U : List CEnt} {n : Nat}
    (ih : ∀ n' < n, DecLoopP T call U n') (g : CEnt) (hgU : g ∈ U) (Tk : List Nat)
    (x0v : RuntimeValue) {X : List Nat} :
    ∀ (j k : Nat) (regs : Regs) (Gk : List CEnt) (Mk : MemoryState) (f : Nat), k + j = g.ws.length →
      Gk.length < n → (∀ e ∈ Gk, e.a ≠ g.a) → CHeapX (g.i :: X) U Mk Gk (g.ws.drop k ++ Tk) → CClo Mk g 1 →
      regs rk = some (.int 64 (.val (BitVec.ofNat 64 k))) →
      regs rv = some (.int 64 (.val (BitVec.ofNat 64 g.ws.length))) →
      regs ra = some (.addr (.val (ptrAt (g.a + 24)))) →
      regs "o1" = some (.addr (.val ⟨UInt64.ofNat g.a⟩)) → regs "x0" = some x0v →
      OkOrFail (runFrom T call decM.blocks (f + 2 * j + 3) kl.ops.toList kl.term regs Mk)
        (fun r => r.1 = x0v ∧ ∃ G', G'.Sublist Gk ∧ CHeapX X U r.2 G' Tk ∧ DFrame (g :: Gk) Mk r.2)
  | 0, k, regs, Gk, Mk, f, hkj, hn, hne, h, hg, hk, hv47, ha48, ho1, hx => by
    obtain rfl : k = g.ws.length := by omega
    have hgs := hg.size
    have hfr : call (sym "pg_free") #[.addr (.val ⟨UInt64.ofNat g.a⟩)] Mk =
        .ok ({ Mk with objects := Mk.objects.modify g.i fun o => { o with live := false } },
          #[.addr (.val ⟨UInt64.ofNat g.a⟩)]) := by
      have hglt := hg.lt
      rw [hfree.free (by omega) fun ha => h.udisj.al ha g hgU (cClo_arrI hg)]
      exact pgFree_at hg.obj (by omega) hg.uniq
    rw [Nat.mul_zero, Nat.add_zero, S.klExit g.ws.length hg.len Mk f regs hfr hk hv47
      ho1 hx]
    rw [List.drop_eq_nil_of_le (Nat.le_refl _), List.nil_append] at h
    have h' := h.kill hgU hne
    exact OkOrFail.ok ⟨rfl, Gk, List.Sublist.refl _, h', (DFrame.kill_at g).mono (by simp)⟩
  | j + 1, k, regs, Gk, Mk, f, hkj, hn, hne, h, hg, hk, hv47, ha48, ho1, hx => by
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
    have hq := decCallQ_of_loopP S fi hdec (ih Gk.length hn) (g.i :: X) Gk _ Mk g.ws[k] (Nat.le_refl _) h hwlt
    rw [show f + 2 * (j + 1) + 3 = (f + 2 * j + 3) + 2 by omega]
    rcases hq with ⟨op, hop⟩ | ⟨⟨m', rs⟩, hok, hrs, G', hsub, hch, hfr⟩
    · rw [S.klFail (g.a + 24) (by omega) k g.ws.length hkL hL (by omega) Mk _ regs hw hop hk
        hv47 ha48]
      exact .inl ⟨op, rfl⟩
    · simp only at hrs
      subst hrs
      obtain ⟨regs₁, hsame, hk₁, hstep⟩ := S.klStep (g.a + 24) (by omega) k
        g.ws.length hkL hL (by omega) Mk m' (f + 2 * j + 3) regs hw hok hk hv47 ha48
      rw [hstep]
      have hg' : CClo m' g 1 := hfr.cClo hg
        (fun e he => h.udisj.disj g hgU e (h.sub e he) (fun hh => hne e he hh.symm))
        (fun e he => by have := h.udisj.size e (h.sub e he); omega)
      refine (decKlLoop S fi hdec hfree ih g hgU Tk x0v j (k + 1) regs₁ G' m' f (by omega)
        (Nat.lt_of_le_of_lt hsub.length_le hn) (fun e he => hne e (hsub.subset he)) hch hg' hk₁
        (by rw [hsame] <;> simp [hv47]) (by rw [hsame] <;> simp [ha48])
        (by rw [hsame] <;> simp [ho1]) (by rw [hsame] <;> simp [hx])).mono ?_
      rintro r ⟨hr1, G'', hsub', hch', hfr'⟩
      refine ⟨hr1, G'', hsub'.trans hsub, hch', (hfr.mono fun e he => List.mem_cons_of_mem _ he).trans
        hfr' fun e he => ?_⟩
      rcases List.mem_cons.mp he with rfl | he
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hsub.subset he)

/-- **The loop over the slots of an array** of count 1, which is detached: it is an exception, and its slots `k …` are
    held references. `pg_dec` runs on them, then `pg_free` on the array, then the function returns. The slots can hold
    numbers of any size, closures and arrays. -/
theorem decAlLoop (S : DecSteps T call kl rk rv ra) {al : MBlock} {ak av aa : String}
    (A : AlSteps T call decM.blocks al ak av aa) (fi : Nat)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decM args m)
    (hfree : FreeOK call) {U : List CEnt} {n : Nat}
    (ih : ∀ n' < n, DecLoopP T call U n') (g : CEnt) (hgU : g ∈ U) (Tk : List Nat)
    (x0v : RuntimeValue) {X : List Nat} :
    ∀ (j k : Nat) (regs : Regs) (Gk : List CEnt) (Mk : MemoryState) (f : Nat), k + j = g.ws.length →
      Gk.length < n → (∀ e ∈ Gk, e.a ≠ g.a) → CHeapX (g.i :: X) U Mk Gk (g.ws.drop k ++ Tk) → CArr Mk g 1 →
      regs ak = some (.int 64 (.val (BitVec.ofNat 64 k))) →
      regs av = some (.int 64 (.val (BitVec.ofNat 64 g.ws.length))) →
      regs aa = some (.addr (.val (ptrAt (g.a + 24)))) →
      regs "o1" = some (.addr (.val ⟨UInt64.ofNat g.a⟩)) → regs "x0" = some x0v →
      OkOrFail (runFrom T call decM.blocks (f + 2 * j + 3) al.ops.toList al.term regs Mk)
        (fun r => r.1 = x0v ∧ ∃ G', G'.Sublist Gk ∧ CHeapX X U r.2 G' Tk ∧ DFrame (g :: Gk) Mk r.2)
  | 0, k, regs, Gk, Mk, f, hkj, hn, hne, h, hg, hk, hv, ha, ho1, hx => by
    obtain rfl : k = g.ws.length := by omega
    have hgs := hg.size
    have hglt := hg.lt
    have hfr : call (sym "pg_free") #[.addr (.val ⟨UInt64.ofNat g.a⟩)] Mk =
        .ok ({ Mk with objects := Mk.objects.modify g.i fun o => { o with live := false } },
          #[.addr (.val ⟨UInt64.ofNat g.a⟩)]) := by
      rw [hfree.free (by omega) fun hal => h.udisj.al hal g hgU (cArr_arrI hg)]
      exact pgFree_at hg.obj (by omega) hg.uniq
    rw [Nat.mul_zero, Nat.add_zero, A.exit g.ws.length (by omega) Mk f regs hfr hk hv ho1 hx]
    rw [List.drop_eq_nil_of_le (Nat.le_refl _), List.nil_append] at h
    exact OkOrFail.ok ⟨rfl, Gk, List.Sublist.refl _, h.kill hgU hne, (DFrame.kill_at g).mono (by simp)⟩
  | j + 1, k, regs, Gk, Mk, f, hkj, hn, hne, h, hg, hk, hv, ha, ho1, hx => by
    have hgs := hg.size
    have hglt := hg.lt
    have hkL : k < g.ws.length := by omega
    have hw := hg.fields k hkL
    have hwlt : g.ws[k] < 2 ^ 64 := hg.ws_lt _ (List.getElem_mem hkL)
    have hdrop : g.ws.drop k ++ Tk = g.ws[k] :: (g.ws.drop (k + 1) ++ Tk) := by
      rw [List.drop_eq_getElem_cons hkL]; rfl
    rw [hdrop] at h
    have hq := decCallQ_of_loopP S fi hdec (ih Gk.length hn) (g.i :: X) Gk _ Mk g.ws[k] (Nat.le_refl _) h hwlt
    rw [show f + 2 * (j + 1) + 3 = (f + 2 * j + 3) + 2 by omega]
    rcases hq with ⟨op, hop⟩ | ⟨⟨m', rs⟩, hok, hrs, G', hsub, hch, hfr⟩
    · rw [A.fail (g.a + 24) (by omega) k g.ws.length hkL (by omega) Mk _ regs hw hop hk hv ha]
      exact .inl ⟨op, rfl⟩
    · simp only at hrs
      subst hrs
      obtain ⟨regs₁, hsame, hk₁, hstep⟩ := A.step (g.a + 24) (by omega) k
        g.ws.length hkL (by omega) Mk m' (f + 2 * j + 3) regs hw hok hk hv ha
      rw [hstep]
      have hg' : CArr m' g 1 := hfr.cArr hg
        (fun e he => h.udisj.disj g hgU e (h.sub e he) (fun hh => hne e he hh.symm))
        (fun e he => by have := h.udisj.size e (h.sub e he); omega)
      refine (decAlLoop S A fi hdec hfree ih g hgU Tk x0v j (k + 1) regs₁ G' m' f (by omega)
        (Nat.lt_of_le_of_lt hsub.length_le hn) (fun e he => hne e (hsub.subset he)) hch hg' hk₁
        (by rw [hsame _ (by simp), hv]) (by rw [hsame _ (by simp), ha])
        (by rw [hsame _ (by simp), ho1]) (by rw [hsame _ (by simp), hx])).mono ?_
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
theorem decLoopP_step (S : DecSteps T call kl rk rv ra) (fi : Nat)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decM args m)
    (hfree : FreeOK call) {U : List CEnt} (n : Nat)
    (ih : ∀ n' < n, DecLoopP T call U n') : DecLoopP T call U n := by
  intro X G Tk m a regs F x0v hn h ha hr hx
  have hP : (⟨UInt64.ofNat a⟩ : Pointer).address.toNat = a :=
    UInt64.toNat_ofNat_of_lt (show a < 2 ^ 64 from ha)
  rcases h.valid a (List.mem_append_left _ List.mem_cons_self) with hodd | hmem | hpers
  · -- a box
    refine okOrFail_runFrom 2 (fun f => ?_) F
    rw [S.box ⟨UInt64.ofNat a⟩ m f regs hr (by rw [hP]; exact hodd) hx]
    exact OkOrFail.ok ⟨rfl, G, List.Sublist.refl G, h.drop (h.not_mem_of_odd hodd), DFrame.refl G m⟩
  · -- a counted object `g` of `G`
    obtain ⟨g, hg, hga⟩ := List.mem_map.mp hmem
    subst hga
    have hc := h.obj g hg
    have hgs := hc.size
    have hgo := hc.obj
    have hN := refs_cons_self G Tk g.a
    by_cases htg : Tight g
    rotate_left
    · -- a number object of count 0: nothing changes
      obtain ⟨c, hcn, hk⟩ := hc.num_of_loose htg
      obtain ⟨rfl, -⟩ := hk.eq_zero fun h => htg (.inl h)
      have hcs := hcn.size
      have h' : CHeapX X U m G Tk := h.reT hg htg (fun c hc => (refs_cons_ne hc).symm)
        fun p hp => .inr (List.mem_cons_of_mem _ hp)
      refine okOrFail_runFrom 3 (fun f => ?_) F
      rw [S.zero ⟨UInt64.ofNat g.a⟩ m f regs hr (by rw [hP]; exact hc.even) (by rw [hP]; exact hc.ne0)
        (by rw [hP]; exact hgo.scalarAt (by omega) (by omega) hcn.count) hx]
      exact OkOrFail.ok ⟨rfl, G, List.Sublist.refl G, h', DFrame.refl G m⟩
    by_cases h1 : refs G (g.a :: Tk) g.a = 1
    · -- count 1: the free path
      obtain ⟨s, u, rfl⟩ := List.append_of_mem hg
      have hfr : arrI g = none → call (sym "pg_free") #[.addr (.val ⟨UInt64.ofNat g.a⟩)] m =
          .ok ({ m with objects := m.objects.modify g.i fun o => { o with live := false } },
            #[.addr (.val ⟨UInt64.ofNat g.a⟩)]) := fun hn => by
        rw [hfree.free (by have := objAt_lt hgo; omega) fun ha => h.udisj.al ha g (h.sub g hg) hn]
        exact pgFree_at hgo (by omega) hc.uniq
      have hsub : (s ++ u).Sublist (s ++ g :: u) :=
        List.Sublist.append_left (List.sublist_cons_self g u) s
      have hgU : g ∈ U := h.sub g hg
      have hcount := hc.count htg
      rcases hc with hc | hc | ⟨c, hc, hk⟩ | ⟨har, hc | hc⟩
      rotate_left 2
      · -- a number object: `pg_free_big` kills it and its digits
        obtain ⟨hch, -, -, hne⟩ := h.detachN h1
        obtain ⟨j, b, sz, d, l, hw, -⟩ := id hc.arr
        have hcn : NumM.cnt = .counted := htg.resolve_right fun h => by simp [arrI_num hw] at h
        have hold : NumM.old = false := by
          cases ho : NumM.old with
          | false => rfl
          | true => exact absurd hcn (NumM.ok ho)
        have hcnt : ScalarAt m g.a 4 1 := hgo.scalarAt (by omega) (by omega) (h1 ▸ hcount)
        have htag : ScalarAt m (g.a + 7) 1 250 := hgo.scalarAt (by omega) (by omega) hc.tag
        have h8 : g.a + 8 < 2 ^ 64 := by have := objAt_lt hgo; omega
        refine okOrFail_runFrom 8 (fun f => ?_) F
        rcases hfree.2 hold m g c hc with ⟨op, hop⟩ | ⟨⟨m', rs⟩, hok, hrs, hdf, hdead⟩
        · rw [S.bigFail hold g.a h8 m f regs hr hx hc.even hc.ne0 hcnt htag hop]
          exact .inl ⟨op, rfl⟩
        · simp only at hrs hdf hdead
          subst hrs
          rw [S.big hold g.a h8 m f regs hr hx hc.even hc.ne0 hcnt htag hok]
          rw [hw] at hch
          have hch1 : CHeapX (idxs g ++ X) U m (s ++ u) Tk :=
            CHeapX.drop (a := numWord j) hch (hch.not_mem_of_odd (numWord_odd j))
          exact OkOrFail.ok ⟨rfl, s ++ u, hsub, hch1.killed hgU hne hdf hdead, hdf.mono (by simp)⟩
      · -- an array: the loop over its slots, then `pg_free`
        obtain ⟨al, ak, av, aa, A, hto⟩ := S.arr har
        obtain ⟨hch, -, -, hne⟩ := h.detach h1 (cArr_arrI hc)
        have hc1 : CArr m g 1 := h1 ▸ hc
        have hcs := hc.size
        have hclt := hc.lt
        have hcnt : ScalarAt m g.a 4 1 := hgo.scalarAt (by omega) (by omega) hc1.count
        refine okOrFail_runFrom (2 * g.ws.length + 11) (fun f => ?_) F
        rw [show f + (2 * g.ws.length + 11) = (f + 2 * g.ws.length + 3) + 8 by omega]
        obtain ⟨regs₁, hx₁, ho₁, hk₁, hv₁, ha₁, hpre⟩ := hto g.a (by omega) m (f + 2 * g.ws.length + 3) regs hr
          hc.even hc.ne0 hcnt hc.arr.2.1 hc.arr.2.2.2.1
        rw [hpre]
        have hlen : (s ++ g :: u).length = (s ++ u).length + 1 := by simp; omega
        refine (decAlLoop S A fi hdec hfree ih g hgU Tk x0v g.ws.length 0 regs₁ (s ++ u) m f
          (by omega) (by omega) hne (by simpa using hch) hc1 hk₁ hv₁ ha₁ (by rw [ho₁]; exact hr)
          (by rw [hx₁]; exact hx)).mono ?_
        rintro r ⟨hr1, G', hsub', hch', hfr'⟩
        refine ⟨hr1, G', hsub'.trans hsub, hch', hfr'.mono fun e he => ?_⟩
        rcases List.mem_cons.mp he with rfl | he
        · exact hg
        · exact hsub.subset he
      · -- a byte array: `pg_free`, return
        have hni := cSeq_arrI (.byt hc)
        obtain ⟨hch, -, -, hne⟩ := h.detach h1 hni
        have hcs := hc.size
        have hclt := hc.lt
        have hcnt : ScalarAt m g.a 4 1 := hgo.scalarAt (by omega) (by omega) (h1 ▸ hcount)
        have htag : ScalarAt m (g.a + 7) 1 248 := hgo.scalarAt (by omega) (by omega) hc.tag
        refine okOrFail_runFrom 10 (fun f => ?_) F
        rw [S.byt har g.a (by omega) m f regs hr hx hc.even hc.ne0 hcnt htag (hfr hni)]
        rw [hc.ws, List.nil_append] at hch
        exact OkOrFail.ok ⟨rfl, s ++ u, hsub, hch.kill hgU hne, (DFrame.kill_at g).mono (by simpa using hg)⟩
      · -- a constructor object
        obtain ⟨hch, hT0, hws, hne⟩ := h.detach h1 (cObj_arrI hc)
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
          rw [S.free0 ⟨UInt64.ofNat g.a⟩ m f regs hr hx (by rw [hP]; exact hc.even)
            (by rw [hP]; exact hc.ne0) (by rw [hP]; exact hcnt) (by rw [hP]; exact htag) htl
            (by rw [hP, ← hl0]; exact hoth) (hfr (cObj_arrI hc))]
          rw [List.eq_nil_of_length_eq_zero hl0, List.nil_append] at hch
          refine OkOrFail.ok ⟨rfl, s ++ u, hsub, hch.kill hgU hne, (DFrame.kill_at g).mono (by simpa using hg)⟩
        · -- `L + 1` object fields
          obtain ⟨L, hL⟩ : ∃ L, g.ws.length = L + 1 := ⟨g.ws.length - 1, by omega⟩
          refine okOrFail_runFrom (2 * L + 8) (fun f => ?_) F
          rw [show f + (2 * L + 8) = (f + 2 * L + 2) + 6 by omega]
          obtain ⟨regs₁, hx₁, ho₁, hk₁, hv₁, ha₁, hpre⟩ := S.toCl g.a
            (by omega) m (f + 2 * L + 2) regs hr hc.even hc.ne0 hcnt htag htl hoth (by omega)
          rw [hpre]
          have hlen : (s ++ g :: u).length = (s ++ u).length + 1 := by simp; omega
          refine (decClLoop S fi hdec hfree ih g hgU L hL Tk x0v L 0 regs₁ (s ++ u) m f (by omega)
            (by omega) hne (by simpa using hch) hc1 hk₁ (by rw [hv₁, hL]; rfl) ha₁ (by rw [ho₁]; exact hr)
            (by rw [hx₁]; exact hx)).mono ?_
          rintro r ⟨hr1, G', hsub', hch', hfr'⟩
          refine ⟨hr1, G', hsub'.trans hsub, hch', hfr'.mono fun e he => ?_⟩
          rcases List.mem_cons.mp he with rfl | he
          · exact hg
          · exact hsub.subset he
      · -- a closure: the loop over its captured arguments, then `pg_free`
        obtain ⟨hch, hT0, hws, hne⟩ := h.detach h1 (cClo_arrI hc)
        have hc1 : CClo m g 1 := h1 ▸ hc
        obtain ⟨hcnt, htag, hnf, -⟩ := hc1.decFacts
        refine okOrFail_runFrom (2 * g.ws.length + 9) (fun f => ?_) F
        rw [show f + (2 * g.ws.length + 9) = (f + 2 * g.ws.length + 3) + 6 by omega]
        obtain ⟨regs₁, hx₁, ho₁, hk₁, hv₁, ha₁, hpre⟩ := S.toKl g.a
          (by have := hc.lt; omega) m (f + 2 * g.ws.length + 3) regs hr hc.even hc.ne0 hcnt htag hnf
        rw [hpre]
        have hlen : (s ++ g :: u).length = (s ++ u).length + 1 := by simp; omega
        refine (decKlLoop S fi hdec hfree ih g hgU Tk x0v g.ws.length 0 regs₁ (s ++ u) m f
          (by omega) (by omega) hne (by simpa using hch) hc1 hk₁ hv₁ ha₁ (by rw [ho₁]; exact hr)
          (by rw [hx₁]; exact hx)).mono ?_
        rintro r ⟨hr1, G', hsub', hch', hfr'⟩
        refine ⟨hr1, G', hsub'.trans hsub, hch', hfr'.mono fun e he => ?_⟩
        rcases List.mem_cons.mp he with rfl | he
        · exact hg
        · exact hsub.subset he
    · -- count `k + 2`: the decrement
      obtain ⟨k, hk⟩ : ∃ k, refs G (g.a :: Tk) g.a = k + 2 := ⟨refs G (g.a :: Tk) g.a - 2, by omega⟩
      have hcnt : ScalarAt m g.a 4 (k + 2) := hgo.scalarAt (by omega) (by omega) (hk ▸ hc.count htg)
      refine okOrFail_runFrom 5 (fun f => ?_) F
      obtain ⟨m', hrun, hsc, hso⟩ := S.decr ⟨UInt64.ofNat g.a⟩ m f regs hr
        (by rw [hP]; exact hc.even) (by rw [hP]; exact hc.ne0) (by rw [hP]; exact hcnt) hx
      rw [hP] at hsc hso
      rw [hrun]
      exact OkOrFail.ok ⟨rfl, G, List.Sublist.refl G, h.decr hg htg hso hk (BytesVal.of_scalarAt hsc),
        (DFrame.ofSameOutside hso).mono (by simpa using hg)⟩
  · -- a persistent object
    have hpers' := hpers
    obtain ⟨h2, h0, hb, j, b, s, ho, h1, h3, -⟩ := hpers
    have hs0 : ScalarAt m a 4 0 := ho.scalarAt h1 h3 hb
    refine okOrFail_runFrom 3 (fun f => ?_) F
    rw [S.zero ⟨UInt64.ofNat a⟩ m f regs hr (by rw [hP]; exact h2) (by rw [hP]; exact h0)
      (by rw [hP]; exact hs0) hx]
    exact OkOrFail.ok ⟨rfl, G, List.Sublist.refl G, h.drop (h.not_mem_of_pers hpers'), DFrame.refl G m⟩

/-- The loop head of `pg_dec` for every heap, by strong induction on the number of objects. -/
theorem decLoopP_all (S : DecSteps T call kl rk rv ra) (fi : Nat)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decM args m)
    (hfree : FreeOK call) (U : List CEnt) (n : Nat) :
    DecLoopP T call U n :=
  Nat.strongRecOn n fun n ih => decLoopP_step S fi hdec hfree n ih

/-- **`pg_dec` releases one reference and frees at zero** (VeIR's semantics of the emitted
    `pg_dec`, with the oracle running it at `pg_dec` and the interpreter's `pg_free`). On a counted
    heap `CHeapX X U m G (a :: Tk)` whose references outside the heap are `a` and `Tk`, the call
    `pg_dec(a)` returns `a`; afterwards the heap is `CHeapX X U m' G' Tk` for a sub-list `G'` of `G`:
    the count of every remaining object is again its number of references, the objects whose count
    reached zero were freed (recursively over their fields; a list or a unary number by the loop,
    without stack), and the memory changed only in the count words and the liveness of objects of
    `G` (`DFrame G m m'`). -/
theorem decCall_spec {sg8 sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
    (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) {sg16 : IntegerType.Signedness}
    (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩) {pa : LLVM.PointerType}
    (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decM args m)
    (hfree : FreeOK call)
    {X : List Nat} {U G : List CEnt} {Tk : List Nat} {m : MemoryState} {a : Nat}
    (h : CHeapX X U m G (a :: Tk)) (ha : a < 2 ^ 64) :
    OkOrFail (call (sym "pg_dec") #[.addr (.val ⟨UInt64.ofNat a⟩)] m)
      (fun r => r.2 = #[.addr (.val ⟨UInt64.ofNat a⟩)] ∧
        ∃ G', G'.Sublist G ∧ CHeapX X U r.1 G' Tk ∧ DFrame G m r.1) := by
  obtain ⟨kl, rk, rv, ra, S⟩ := decM_steps hT8 hT hT16 hTp call
  exact decCallQ_of_loopP S fi hdec (decLoopP_all S fi hdec hfree U G.length) X G Tk m a
    (Nat.le_refl _) h ha

/-- **One emitted `pg_inc`** on a reference `p` (a box, or a counted object that is referenced):
    the call returns `p` and adds a reference to `p`. -/
theorem incCall_spec {sg : IntegerType.Signedness} (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    (fi : Nat) (hinc : ∀ args m, call (sym "pg_inc") args m = runFuncCFG T call (fi + 4) incFnLit args m)
    {X : List Nat} {U G : List CEnt} {m : MemoryState} {Tk : List Nat} {p : Nat} (h : CHeapX X U m G Tk)
    (hcl : CClosed G Tk) (hp : p % 2 = 1 ∨ p ∈ Tk ++ G.flatMap CEnt.ws) (hb : total G Tk + 1 < 2 ^ 32)
    (hlt : p < 2 ^ 64) :
    ∃ m', call (sym "pg_inc") #[.addr (.val ⟨UInt64.ofNat p⟩)] m =
        .ok (m', #[.addr (.val ⟨UInt64.ofNat p⟩)]) ∧ CHeapX X U m' G (p :: Tk) ∧ DFrame G m m' := by
  have hP : (⟨UInt64.ofNat p⟩ : Pointer).address.toNat = p := UInt64.toNat_ofNat_of_lt (show p < 2 ^ 64 from hlt)
  have hfr0 : ∀ m' : MemoryState, DFrame G m ((({ m with depth := m.depth + 1 } : MemoryState)).popFrame m.depth) :=
    fun _ => (DFrame.depth G m _).trans (DFrame.popFrame [] _ _) (by simp)
  have hodd : p % 2 = 1 ∨ p ∈ G.map CEnt.a := by
    rcases hp with hp | hp
    · exact .inl hp
    · exact hcl p hp
  rcases hodd with hodd | hmem
  · refine ⟨callMem m, by rw [hinc]; exact incFnLit_box ⟨UInt64.ofNat p⟩ m (fi + 2) (by rw [hP]; exact hodd),
      ?_, hfr0 m⟩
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
    by_cases htg : Tight g
    rotate_left
    · -- a number object of count 0: nothing changes
      obtain ⟨c, hcn, hk⟩ := hc.num_of_loose htg
      obtain ⟨rfl, -⟩ := hk.eq_zero fun h => htg (.inl h)
      have hcs := hcn.size
      refine ⟨callMem m, by
        rw [hinc]
        exact incFnLit_zero hT ⟨UInt64.ofNat g.a⟩ m fi (by rw [hP]; exact hc.even)
          (by rw [hP]; exact hc.ne0) (by rw [hP]; exact hc.obj.scalarAt (by omega) (by omega) hcn.count), ?_,
        hfr0 m⟩
      exact (h.frame ((DFrame.depth [] m _).trans (DFrame.popFrame [] _ _) (by simp)) (by simp)
        (by simp)).reT hg htg (fun c hc => refs_cons_ne hc) fun p hp => List.mem_cons.mp hp
    obtain ⟨k, hk⟩ : ∃ k, refs G Tk g.a = k + 1 := ⟨refs G Tk g.a - 1, by omega⟩
    have hgs := hc.size
    have hcnt : ScalarAt m g.a 4 (k + 1) := hc.obj.scalarAt (by omega) (by omega) (hk ▸ hc.count htg)
    have htot := refs_le_total h Tk hc.even
    obtain ⟨m', hrun, hsc, hso⟩ := incFnLit_count (call := call) hT ⟨UInt64.ofNat g.a⟩ m fi
      (by rw [hP]; exact hc.even) (by rw [hP]; exact hc.ne0) (by rw [hP]; exact hcnt) (by omega)
    rw [hP] at hsc hso
    refine ⟨m'.popFrame m.depth, by rw [hinc]; exact hrun, ?_, ?_⟩
    · have h1 : CHeapX X U ({ m with depth := m.depth + 1 } : MemoryState) G Tk :=
        h.frame (DFrame.depth [] m _) (by simp) (by simp)
      exact (h1.incr hg htg hso hk (BytesVal.of_scalarAt hsc)).frame (DFrame.popFrame [] _ _) (by simp)
        (by simp)
    · exact ((DFrame.depth G m (m.depth + 1)).trans ((DFrame.ofSameOutside hso).mono
        (by simpa using hg)) (fun e he => he)).trans (DFrame.popFrame [] _ _) (by simp)

/-- **One emitted `pg_inc`, with no bound on the references**: it returns `p` and adds a reference to `p`; or it
    fails, when `p` has `2^32 - 1` references already. -/
theorem incCall_chk {sg : IntegerType.Signedness} (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    (hmx : MaxFails call)
    (fi : Nat) (hinc : ∀ args m, call (sym "pg_inc") args m = runFuncCFG T call (fi + 4) incFnLit args m)
    {X : List Nat} {U G : List CEnt} {m : MemoryState} {Tk : List Nat} {p : Nat} (h : CHeapX X U m G Tk)
    (hcl : CClosed G Tk) (hp : p % 2 = 1 ∨ p ∈ Tk ++ G.flatMap CEnt.ws) (hlt : p < 2 ^ 64) :
    OkOrFail (call (sym "pg_inc") #[.addr (.val ⟨UInt64.ofNat p⟩)] m)
      (fun r => r.2 = #[.addr (.val ⟨UInt64.ofNat p⟩)] ∧ CHeapX X U r.1 G (p :: Tk) ∧ DFrame G m r.1) := by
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
    by_cases htg : Tight g
    rotate_left
    · -- a number object of count 0: nothing changes
      obtain ⟨c, hcn, hk⟩ := hc.num_of_loose htg
      obtain ⟨rfl, -⟩ := hk.eq_zero fun h => htg (.inl h)
      have hcs := hcn.size
      refine .inr ⟨_, by
        rw [hinc]
        exact incFnLit_zero hT ⟨UInt64.ofNat g.a⟩ m fi (by rw [hP]; exact hc.even)
          (by rw [hP]; exact hc.ne0) (by rw [hP]; exact hc.obj.scalarAt (by omega) (by omega) hcn.count), rfl, ?_,
        hfr0 m⟩
      exact (h.frame ((DFrame.depth [] m _).trans (DFrame.popFrame [] _ _) (by simp)) (by simp)
        (by simp)).reT hg htg (fun c hc => refs_cons_ne hc) fun p hp => List.mem_cons.mp hp
    obtain ⟨k, hk⟩ : ∃ k, refs G Tk g.a = k + 1 := ⟨refs G Tk g.a - 1, by omega⟩
    have hgs := hc.size
    have hcnt : ScalarAt m g.a 4 (k + 1) := hc.obj.scalarAt (by omega) (by omega) (hk ▸ hc.count htg)
    rw [hinc]
    refine (incFnLit_count_chk (T := T) hT hmx ⟨UInt64.ofNat g.a⟩ m fi
      (by rw [hP]; exact hc.even) (by rw [hP]; exact hc.ne0) (by rw [hP]; exact hcnt)).mono ?_
    rintro _ ⟨-, m', rfl, hsc, hso⟩
    rw [hP] at hsc hso
    refine ⟨rfl, ?_, ?_⟩
    · have h1 : CHeapX X U ({ m with depth := m.depth + 1 } : MemoryState) G Tk :=
        h.frame (DFrame.depth [] m _) (by simp) (by simp)
      exact (h1.incr hg htg hso hk (BytesVal.of_scalarAt hsc)).frame (DFrame.popFrame [] _ _) (by simp)
        (by simp)
    · exact ((DFrame.depth G m (m.depth + 1)).trans ((DFrame.ofSameOutside hso).mono
        (by simpa using hg)) (fun e he => he)).trans (DFrame.popFrame [] _ _) (by simp)

end PureVeir.Proof.RcMain.Free
