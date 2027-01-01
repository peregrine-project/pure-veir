module

public import PureVeir.Proof.RcRet.Cfg
public import PureVeir.Proof.RcRet.Rules
public import PureVeir.Proof.RcFree.Obj
public import PureVeir.Proof.RcFree.DecLit
public import PureVeir.Proof.RcFree.DecMode
public import PureVeir.Proof.RcFree.Heap
public import PureVeir.Proof.RcFree.Dec
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory
import all Veir.Data.LLVM.Int.Basic
import all Lean.Compiler.LCNF.Basic

/-!
# `pg_inc` and `pg_dec` return

The text of `RcFree/Dec.lean` for runs that return. Differences:

* `DFrame` also states that the heap limit is unchanged, so that credits survive (`DFrame.room`).
* The loop of `pg_dec` is run with fuel (`PureVeir.Proof.runFrom`), because the registers in `DecSteps` depend on it; the
  fuel `140000 * (n + 1)` suffices for a heap of `n` live counted objects (one round takes at most `2 * 65535 + 9` steps).
* The oracle at `pg_dec` need not be equal to the run of `decM`: `RunsAt` says that it returns what the run returns.
-/

@[expose] public section

namespace PureVeir.Proof.RcRet

export PureVeir.Proof.RcMain.Free (CHeap CAny UDisj total URef PersOut refs_le_total sum_length_sublist)

open PureVeir.Proof.RcMain.Free
open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {T : MTy → TypeAttr} {call : CallOracle} {kl : MBlock} {rk rv ra : String} [NumM] [LiveB]

/-! ## Frames that keep the heap limit -/

/-- The frame of `RcFree`, and the heap limit is unchanged. -/
structure DFrame (F : List CEnt) (m m' : MemoryState) : Prop where
  base : PureVeir.Proof.RcMain.Free.DFrame F m m'
  heap : m'.heapLimit = m.heapLimit

section
variable {F F' : List CEnt} {m m₁ m₂ m' : MemoryState}

theorem DFrame.refl (F : List CEnt) (m : MemoryState) : DFrame F m m := ⟨RcMain.Free.DFrame.refl F m, rfl⟩

theorem DFrame.trans (h₁ : DFrame F m m₁) (h₂ : DFrame F' m₁ m₂) (hs : ∀ e ∈ F', e ∈ F) : DFrame F m m₂ :=
  ⟨RcMain.Free.DFrame.trans h₁.base h₂.base hs, h₂.heap.trans h₁.heap⟩

theorem DFrame.mono (h : DFrame F m m') (hs : ∀ e ∈ F, e ∈ F') : DFrame F' m m' :=
  ⟨RcMain.Free.DFrame.mono h.base hs, h.heap⟩

theorem DFrame.depth (F : List CEnt) (m : MemoryState) (d : Nat) :
    DFrame F m ({ m with depth := d } : MemoryState) := ⟨RcMain.Free.DFrame.depth F m d, rfl⟩

theorem DFrame.popFrame (F : List CEnt) (m : MemoryState) (d : Nat) : DFrame F m (m.popFrame d) :=
  ⟨RcMain.Free.DFrame.popFrame F m d, rfl⟩

theorem DFrame.ofSameOutside {g : CEnt} (hs : SameOutside m m' g.a 4) (hl : m'.heapLimit = m.heapLimit) :
    DFrame [g] m m' := ⟨RcMain.Free.DFrame.ofSameOutside hs, hl⟩

theorem DFrame.kill_idx {g : CEnt} {i : Nat} (hi : i ∈ idxs g) :
    DFrame [g] m { m with objects := m.objects.modify i fun o => { o with live := false } } :=
  ⟨RcMain.Free.DFrame.kill_idx hi, rfl⟩

theorem DFrame.kill_at (g : CEnt) :
    DFrame [g] m { m with objects := m.objects.modify g.i fun o => { o with live := false } } :=
  ⟨RcMain.Free.DFrame.kill_at g, rfl⟩

/-- **Credits survive a frame.** -/
theorem DFrame.room {lim c : Nat} (h : DFrame F m m') (hr : Room lim c m) : Room lim c m' :=
  hr.shape h.heap (PureVeir.Proof.DFrame.size h.base) fun i o o' h1 h2 => by
    obtain ⟨o₂, h3, h4, h5, -⟩ := PureVeir.Proof.DFrame.kill h.base i o h1
    rw [h2] at h3; cases h3; exact ⟨h4, h5⟩
end

/-! ## What the oracle does -/

/-- The oracle at the function `f` returns what the code `fn` returns, on pointers and with a pointer as result. -/
def RunsAt (T : MTy → TypeAttr) (call : CallOracle) (f : String) (fn : MFunc) : Prop :=
  ∀ (ps : List Pointer) (m : MemoryState) (r : MemoryState × Array RuntimeValue) (q : Pointer),
    ps.length = fn.params.length →
    runFuncCFG T call 0 fn (ps.map fun p => RuntimeValue.addr (.val p)).toArray m = .ok r → r.2 = #[.addr (.val q)] →
    call (sym f) (ps.map fun p => RuntimeValue.addr (.val p)).toArray m = .ok r

/-- The steps of `decM`; the decrement keeps the heap limit. The mode has no arrays: the fuel of `DecLoopP` is a bound for
    each object, and an array can have any number of slots. -/
structure DecStepsH (T : MTy → TypeAttr) (call : CallOracle) (kl : MBlock) (rk rv ra : String) : Prop extends
    DecSteps T call kl rk rv ra where
  noArr : NumM.arr = false
  decrH : ∀ (a : Pointer) (m : MemoryState) (f : Nat) (regs : Regs),
    regs "o1" = some (.addr (.val a)) → a.address.toNat % 2 = 0 → a.address.toNat ≠ 0 →
    ∀ {k : Nat}, ScalarAt m a.address.toNat 4 (k + 2) → ∀ {x0v : RuntimeValue}, regs "x0" = some x0v →
    ∃ m', PureVeir.Proof.runFrom T call decM.blocks (f + 5) dTop.ops.toList dTop.term regs m = .ok (x0v, m') ∧
      ScalarAt m' a.address.toNat 4 (k + 1) ∧ SameOutside m m' a.address.toNat 4 ∧ m'.heapLimit = m.heapLimit

omit [LiveB] in
theorem decM_stepsH [hA : NoArr] (ho : NumM.old = false) {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (call : CallOracle) :
    ∃ kl rk rv ra, DecStepsH T call kl rk rv ra := by
  obtain ⟨kl, rk, rv, ra, S⟩ := decM_steps hT8 hT hT16 hTp call
  refine ⟨kl, rk, rv, ra, S, hA.no, ?_⟩
  intro a m f regs hr h h0 k hs x0v hx
  have hd : decM = decFnNLit := decM_new ho
  simp only [dTop, hd]
  have hk : k + 2 < 2 ^ 32 := by have := hs.1; simpa using this
  obtain ⟨m', hst, hsc, hso⟩ := store_count (m := m) hs h0 (c := k + 1) (by omega)
  have hl := (MemoryState.llvmStore_objects hst).2.2.1
  rw [ptrAt_toNat] at hst
  refine ⟨m', ?_, hsc, hso, hl⟩
  have h' : a.address.toBitVec.toNat % 2 = 0 := by simpa using h
  have l32 := llvmLoad_i32_of_scalarAt hs h0 hT
  rw [ptrAt_toNat] at l32
  simp (maxSteps := 2000000) [decFnNLit, PureVeir.Proof.runFrom, execOps, execOp, regs_set_apply, castSem,
    binopSem, Regs.int, LLVM.IntPred.fromNat, blockOf, bindInto, LLVM.Int.and, LLVM.Int.icmp,
    LLVM.IntPred.eval, lowbit_and, h, Id.run, l32, ofNat32_succ_ne_zero (k := k + 1) (by omega),
    ofNat32_succ_succ_ne_one hk, LLVM.Int.sub, ofNat32_sub_one, hst, hr, hx]

omit [LiveB] in
/-- `pg_free_big` returns on counted numbers. -/
def FreeBigOK (f : Array RuntimeValue → MemoryState → Interp (MemoryState × Array RuntimeValue)) : Prop :=
  ∀ (m : MemoryState) (e : CEnt) (n : Nat), CNum m e n →
    OkOrFail (f #[.addr (.val ⟨UInt64.ofNat e.a⟩)] m) fun r =>
      r.2 = #[.addr (.val ⟨UInt64.ofNat e.a⟩)] ∧ DFrame [e] m r.1 ∧
        ∀ i ∈ idxs e, ∀ o : MemoryObject, r.1.objects[i]? = some o → o.live = false

def FreeOK (call : CallOracle) : Prop :=
  (∀ args m, call (sym "pg_free") args m = pgFreeModel args m) ∧
    (NumM.old = false → FreeBigOK (call (sym "pg_free_big")))

theorem fuel_split {k F : Nat} (h : k ≤ F) : ∃ f, F = f + k := ⟨F - k, by omega⟩

/-! ## The loop -/

variable [RankM]

/-- After `pg_dec` released one reference: the counted heap with a sub-list `G'` of `G` (the objects
    whose count reached zero are gone), the memory changed only in count words and liveness of
    objects of `G`. -/
def DecPost (X : List Nat) (U G : List CEnt) (Tk : List Nat) (m m' : MemoryState) : Prop :=
  ∃ G', G'.Sublist G ∧ CHeapX X U m' G' Tk ∧ DFrame G m m'

/-- The loop head of `pg_dec` on a reference `a`, for heaps of at most `n` live counted objects. -/
def DecLoopP (T : MTy → TypeAttr) (call : CallOracle) (U : List CEnt) (n : Nat) : Prop :=
  ∀ (X : List Nat) (G : List CEnt) (Tk : List Nat) (m : MemoryState) (a : Nat) (regs : Regs) (F : Nat)
    (x0v : RuntimeValue), G.length ≤ n → 140000 * (n + 1) ≤ F → CHeapX X U m G (a :: Tk) → a < 2 ^ 64 →
    regs "o1" = some (.addr (.val ⟨UInt64.ofNat a⟩)) → regs "x0" = some x0v →
    OkOrFail (PureVeir.Proof.runFrom T call decM.blocks F dTop.ops.toList dTop.term regs m)
      (fun r => r.1 = x0v ∧ DecPost X U G Tk m r.2)

/-- A call of `pg_dec` on a reference `a`, for heaps of at most `n` live counted objects. -/
def DecCallQ (call : CallOracle) (U : List CEnt) (n : Nat) : Prop :=
  ∀ (X : List Nat) (G : List CEnt) (Tk : List Nat) (m : MemoryState) (a : Nat), G.length ≤ n →
    CHeapX X U m G (a :: Tk) → a < 2 ^ 64 →
    OkOrFail (call (sym "pg_dec") #[.addr (.val ⟨UInt64.ofNat a⟩)] m)
      (fun r => r.2 = #[.addr (.val ⟨UInt64.ofNat a⟩)] ∧ r.1.depth = m.depth ∧ DecPost X U G Tk m r.1)

theorem decCallQ_of_loopP (S : DecStepsH T call kl rk rv ra) {U : List CEnt} {n : Nat}
    (hdec : RunsAt T call "pg_dec" decM)
    (hP : DecLoopP T call U n) : DecCallQ call U n := by
  intro X G Tk m a hn h ha
  have hlen : [(⟨UInt64.ofNat a⟩ : Pointer)].length = decM.params.length := by
    rw [decM_noArr S.noArr]; split <;> rfl
  have h' : CHeapX X U ({ m with depth := m.depth + 1 } : MemoryState) G (a :: Tk) :=
    h.frame (DFrame.depth [] m _).base (by simp) (by simp)
  obtain ⟨⟨rv, m'⟩, hrun, hrv, G', hsub, hch, hfr⟩ := hP X G Tk _ a
    (Regs.set (Regs.set (fun _ => none) "x0" (.addr (.val ⟨UInt64.ofNat a⟩))) "o1" (.addr (.val ⟨UInt64.ofNat a⟩)))
    (140000 * (n + 1)) (.addr (.val ⟨UInt64.ofNat a⟩)) hn (Nat.le_refl _) h' ha
    (by simp [Regs.set]) (by simp [Regs.set])
  simp only at hrv
  subst hrv
  have h1 := S.entry (140000 * (n + 1)) (.addr (.val ⟨UInt64.ofNat a⟩)) m
  rw [hrun, Interp.bind_ok] at h1
  refine ⟨_, hdec [⟨UInt64.ofNat a⟩] m _ ⟨UInt64.ofNat a⟩ hlen (runFuncCFG_of 0 h1) rfl, rfl, rfl, G', hsub,
    hch.frame (DFrame.popFrame [] m' _).base (by simp) (by simp), ?_⟩
  exact ((DFrame.depth G m (m.depth + 1)).trans hfr (fun e he => he)).trans
    (DFrame.popFrame [] m' _) (by simp)

set_option maxHeartbeats 1000000 in
/-- The loop `cl` of the free path of `g` (count 1, `L + 1` object fields): `pg_dec` through the
    oracle on the fields `k … L − 1`, then `pg_free(g)` and the loop head on the last field. -/
theorem decClLoop (S : DecStepsH T call kl rk rv ra)
    (hdec : RunsAt T call "pg_dec" decM)
    (hfree : FreeOK call) {U : List CEnt} {n : Nat}
    (ih : ∀ n' < n, DecLoopP T call U n') (g : CEnt) (hgU : g ∈ U) (L : Nat)
    (hlen : g.ws.length = L + 1) (Tk : List Nat) (x0v : RuntimeValue) {X : List Nat} :
    ∀ (j k : Nat) (regs : Regs) (Gk : List CEnt) (Mk : MemoryState) (f : Nat), k + j = L →
      Gk.length < n → 140000 * n ≤ f → (∀ e ∈ Gk, e.a ≠ g.a) → CHeapX (g.i :: X) U Mk Gk (g.ws.drop k ++ Tk) → CObj Mk g 1 →
      regs "k27" = some (.int 64 (.val (BitVec.ofNat 64 k))) →
      regs "v24" = some (.int 64 (.val (BitVec.ofNat 64 L))) →
      regs "a25" = some (.addr (.val (ptrAt (g.a + 8)))) →
      regs "o1" = some (.addr (.val ⟨UInt64.ofNat g.a⟩)) → regs "x0" = some x0v →
      OkOrFail (PureVeir.Proof.runFrom T call decM.blocks (f + 2 * j + 2) dCl.ops.toList dCl.term regs Mk)
        (fun r => r.1 = x0v ∧ ∃ G', G'.Sublist Gk ∧ CHeapX X U r.2 G' Tk ∧ DFrame (g :: Gk) Mk r.2)
  | 0, k, regs, Gk, Mk, f, hkj, hn, hF, hne, h, hg, hk, hv24, ha25, ho1, hx => by
    obtain rfl : k = L := by omega
    have hgs := hg.size
    have hglt := hg.lt
    have hL : k < 256 := by have := hg.len; omega
    have hkl : k < g.ws.length := by omega
    have hw := hg.obj.scalarAt (b := g.a + 8 + 8 * k) (k := 8) (by omega) (by omega) (hg.fields k hkl)
    have hfr : call (sym "pg_free") #[.addr (.val ⟨UInt64.ofNat g.a⟩)] Mk =
        .ok ({ Mk with objects := Mk.objects.modify g.i fun o => { o with live := false } },
          #[.addr (.val ⟨UInt64.ofNat g.a⟩)]) := by
      rw [hfree.1]; exact pgFree_at hg.obj (by omega) hg.uniq
    obtain ⟨regs', hx', ho', hrun⟩ := S.clExit g.a k (by omega) hL Mk f regs hw
      hfr hk hv24 ha25 ho1
    rw [Nat.mul_zero, Nat.add_zero, hrun]
    have hdrop : g.ws.drop k = [g.ws[k]] := by
      rw [List.drop_eq_getElem_cons hkl, List.drop_eq_nil_of_le (by omega)]
    rw [hdrop] at h
    have h' := h.kill hgU hne
    have hwlt : g.ws[k] < 2 ^ 64 := by have := (hg.fields k hkl).1; simpa using this
    refine (ih Gk.length hn X Gk Tk _ g.ws[k] regs' f x0v (Nat.le_refl _) (by omega) h' hwlt ho'
      (by rw [hx', hx])).mono ?_
    rintro r ⟨hr1, G', hsub, hch, hfr'⟩
    exact ⟨hr1, G', hsub, hch, ((DFrame.kill_at g).mono (by simp)).trans hfr'
      (fun e he => List.mem_cons_of_mem _ he)⟩
  | j + 1, k, regs, Gk, Mk, f, hkj, hn, hF, hne, h, hg, hk, hv24, ha25, ho1, hx => by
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
    have hq := decCallQ_of_loopP S hdec (ih Gk.length hn) (g.i :: X) Gk _ Mk g.ws[k] (Nat.le_refl _) h hwlt
    rw [show f + 2 * (j + 1) + 2 = (f + 2 * j + 2) + 2 by omega]
    obtain ⟨⟨m', rs⟩, hok, hrs, -, G', hsub, hch, hfr⟩ := hq
    · simp only at hrs
      subst hrs
      obtain ⟨regs₁, hsame, hk₁, hstep⟩ := S.clStep g.a k L (by omega) hkL hL
        Mk m' (f + 2 * j + 2) regs hw hok hk hv24 ha25
      rw [hstep]
      have hg' : CObj m' g 1 := hfr.base.cObj hg
        (fun e he => h.udisj.disj g hgU e (h.sub e he) (fun hh => hne e he hh.symm))
        (fun e he => by have := h.udisj.size e (h.sub e he); omega)
      refine (decClLoop S hdec hfree ih g hgU L hlen Tk x0v j (k + 1) regs₁ G' m' f (by omega)
        (Nat.lt_of_le_of_lt hsub.length_le hn) hF (fun e he => hne e (hsub.subset he)) hch hg' hk₁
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
theorem decKlLoop (S : DecStepsH T call kl rk rv ra)
    (hdec : RunsAt T call "pg_dec" decM)
    (hfree : FreeOK call) {U : List CEnt} {n : Nat}
    (ih : ∀ n' < n, DecLoopP T call U n') (g : CEnt) (hgU : g ∈ U) (Tk : List Nat)
    (x0v : RuntimeValue) {X : List Nat} :
    ∀ (j k : Nat) (regs : Regs) (Gk : List CEnt) (Mk : MemoryState) (f : Nat), k + j = g.ws.length →
      Gk.length < n → 140000 * n ≤ f → (∀ e ∈ Gk, e.a ≠ g.a) → CHeapX (g.i :: X) U Mk Gk (g.ws.drop k ++ Tk) → CClo Mk g 1 →
      regs rk = some (.int 64 (.val (BitVec.ofNat 64 k))) →
      regs rv = some (.int 64 (.val (BitVec.ofNat 64 g.ws.length))) →
      regs ra = some (.addr (.val (ptrAt (g.a + 24)))) →
      regs "o1" = some (.addr (.val ⟨UInt64.ofNat g.a⟩)) → regs "x0" = some x0v →
      OkOrFail (PureVeir.Proof.runFrom T call decM.blocks (f + 2 * j + 3) kl.ops.toList kl.term regs Mk)
        (fun r => r.1 = x0v ∧ ∃ G', G'.Sublist Gk ∧ CHeapX X U r.2 G' Tk ∧ DFrame (g :: Gk) Mk r.2)
  | 0, k, regs, Gk, Mk, f, hkj, hn, hF, hne, h, hg, hk, hv47, ha48, ho1, hx => by
    obtain rfl : k = g.ws.length := by omega
    have hgs := hg.size
    have hfr : call (sym "pg_free") #[.addr (.val ⟨UInt64.ofNat g.a⟩)] Mk =
        .ok ({ Mk with objects := Mk.objects.modify g.i fun o => { o with live := false } },
          #[.addr (.val ⟨UInt64.ofNat g.a⟩)]) := by
      rw [hfree.1]; exact pgFree_at hg.obj (by omega) hg.uniq
    rw [Nat.mul_zero, Nat.add_zero, S.klExit g.ws.length hg.len Mk f regs hfr hk hv47
      ho1 hx]
    rw [List.drop_eq_nil_of_le (Nat.le_refl _), List.nil_append] at h
    have h' := h.kill hgU hne
    exact OkOrFail.ok ⟨rfl, Gk, List.Sublist.refl _, h', (DFrame.kill_at g).mono (by simp)⟩
  | j + 1, k, regs, Gk, Mk, f, hkj, hn, hF, hne, h, hg, hk, hv47, ha48, ho1, hx => by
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
    have hq := decCallQ_of_loopP S hdec (ih Gk.length hn) (g.i :: X) Gk _ Mk g.ws[k] (Nat.le_refl _) h hwlt
    rw [show f + 2 * (j + 1) + 3 = (f + 2 * j + 3) + 2 by omega]
    obtain ⟨⟨m', rs⟩, hok, hrs, -, G', hsub, hch, hfr⟩ := hq
    · simp only at hrs
      subst hrs
      obtain ⟨regs₁, hsame, hk₁, hstep⟩ := S.klStep (g.a + 24) (by omega) k
        g.ws.length hkL hL (by omega) Mk m' (f + 2 * j + 3) regs hw hok hk hv47 ha48
      rw [hstep]
      have hg' : CClo m' g 1 := hfr.base.cClo hg
        (fun e he => h.udisj.disj g hgU e (h.sub e he) (fun hh => hne e he hh.symm))
        (fun e he => by have := h.udisj.size e (h.sub e he); omega)
      refine (decKlLoop S hdec hfree ih g hgU Tk x0v j (k + 1) regs₁ G' m' f (by omega)
        (Nat.lt_of_le_of_lt hsub.length_le hn) hF (fun e he => hne e (hsub.subset he)) hch hg' hk₁
        (by rw [hsame] <;> simp [hv47]) (by rw [hsame] <;> simp [ha48])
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
theorem decLoopP_step (S : DecStepsH T call kl rk rv ra)
    (hdec : RunsAt T call "pg_dec" decM)
    (hfree : FreeOK call) {U : List CEnt} (n : Nat)
    (ih : ∀ n' < n, DecLoopP T call U n') : DecLoopP T call U n := by
  intro X G Tk m a regs F x0v hn hF h ha hr hx
  have hP : (⟨UInt64.ofNat a⟩ : Pointer).address.toNat = a :=
    UInt64.toNat_ofNat_of_lt (show a < 2 ^ 64 from ha)
  rcases h.valid a (List.mem_append_left _ List.mem_cons_self) with hodd | hmem | hpers
  · -- a box
    obtain ⟨f, rfl⟩ := fuel_split (k := 2) (F := F) (by omega)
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
      obtain ⟨f, rfl⟩ := fuel_split (k := 3) (F := F) (by omega)
      rw [S.zero ⟨UInt64.ofNat g.a⟩ m f regs hr (by rw [hP]; exact hc.even) (by rw [hP]; exact hc.ne0)
        (by rw [hP]; exact hgo.scalarAt (by omega) (by omega) hcn.count) hx]
      exact OkOrFail.ok ⟨rfl, G, List.Sublist.refl G, h', DFrame.refl G m⟩
    by_cases h1 : refs G (g.a :: Tk) g.a = 1
    · -- count 1: the free path
      obtain ⟨s, u, rfl⟩ := List.append_of_mem hg
      have hfr : call (sym "pg_free") #[.addr (.val ⟨UInt64.ofNat g.a⟩)] m =
          .ok ({ m with objects := m.objects.modify g.i fun o => { o with live := false } },
            #[.addr (.val ⟨UInt64.ofNat g.a⟩)]) := by
        rw [hfree.1]; exact pgFree_at hgo (by omega) hc.uniq
      have hsub : (s ++ u).Sublist (s ++ g :: u) :=
        List.Sublist.append_left (List.sublist_cons_self g u) s
      have hgU : g ∈ U := h.sub g hg
      have hcount := hc.count htg
      haveI : NoArr := ⟨S.noArr⟩
      rcases hc.three with hc | hc | ⟨c, hc, hk⟩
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
        obtain ⟨f, rfl⟩ := fuel_split (k := 8) (F := F) (by omega)
        obtain ⟨⟨m', rs⟩, hok, hrs, hdf, hdead⟩ := hfree.2 hold m g c hc
        · simp only at hrs hdf hdead
          subst hrs
          rw [S.big hold g.a h8 m f regs hr hx hc.even hc.ne0 hcnt htag hok]
          rw [hw] at hch
          have hch1 : CHeapX (idxs g ++ X) U m (s ++ u) Tk :=
            CHeapX.drop (a := numWord j) hch (hch.not_mem_of_odd (numWord_odd j))
          exact OkOrFail.ok ⟨rfl, s ++ u, hsub, hch1.killed hgU hne hdf.base hdead, hdf.mono (by simp)⟩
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
          obtain ⟨f, rfl⟩ := fuel_split (k := 8) (F := F) (by omega)
          rw [S.free0 ⟨UInt64.ofNat g.a⟩ m f regs hr hx (by rw [hP]; exact hc.even)
            (by rw [hP]; exact hc.ne0) (by rw [hP]; exact hcnt) (by rw [hP]; exact htag) htl
            (by rw [hP, ← hl0]; exact hoth) hfr]
          rw [List.eq_nil_of_length_eq_zero hl0, List.nil_append] at hch
          refine OkOrFail.ok ⟨rfl, s ++ u, hsub, hch.kill hgU hne, (DFrame.kill_at g).mono (by simpa using hg)⟩
        · -- `L + 1` object fields
          obtain ⟨L, hL⟩ : ∃ L, g.ws.length = L + 1 := ⟨g.ws.length - 1, by omega⟩
          obtain ⟨f, rfl⟩ := fuel_split (k := 2 * L + 8) (F := F) (by have := hc.len; omega)
          rw [show f + (2 * L + 8) = (f + 2 * L + 2) + 6 by omega]
          obtain ⟨regs₁, hx₁, ho₁, hk₁, hv₁, ha₁, hpre⟩ := S.toCl g.a
            (by omega) m (f + 2 * L + 2) regs hr hc.even hc.ne0 hcnt htag htl hoth (by omega)
          rw [hpre]
          have hlen : (s ++ g :: u).length = (s ++ u).length + 1 := by simp; omega
          refine (decClLoop S hdec hfree ih g hgU L hL Tk x0v L 0 regs₁ (s ++ u) m f (by omega)
            (by omega) (by have := hc.len; omega) hne (by simpa using hch) hc1 hk₁ (by rw [hv₁, hL]; rfl) ha₁ (by rw [ho₁]; exact hr)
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
        obtain ⟨f, rfl⟩ := fuel_split (k := 2 * g.ws.length + 9) (F := F) (by have := hc.len; omega)
        rw [show f + (2 * g.ws.length + 9) = (f + 2 * g.ws.length + 3) + 6 by omega]
        obtain ⟨regs₁, hx₁, ho₁, hk₁, hv₁, ha₁, hpre⟩ := S.toKl g.a
          (by have := hc.lt; omega) m (f + 2 * g.ws.length + 3) regs hr hc.even hc.ne0 hcnt htag hnf
        rw [hpre]
        have hlen : (s ++ g :: u).length = (s ++ u).length + 1 := by simp; omega
        refine (decKlLoop S hdec hfree ih g hgU Tk x0v g.ws.length 0 regs₁ (s ++ u) m f
          (by omega) (by omega) (by have := hc.len; omega) hne (by simpa using hch) hc1 hk₁ hv₁ ha₁ (by rw [ho₁]; exact hr)
          (by rw [hx₁]; exact hx)).mono ?_
        rintro r ⟨hr1, G', hsub', hch', hfr'⟩
        refine ⟨hr1, G', hsub'.trans hsub, hch', hfr'.mono fun e he => ?_⟩
        rcases List.mem_cons.mp he with rfl | he
        · exact hg
        · exact hsub.subset he
    · -- count `k + 2`: the decrement
      obtain ⟨k, hk⟩ : ∃ k, refs G (g.a :: Tk) g.a = k + 2 := ⟨refs G (g.a :: Tk) g.a - 2, by omega⟩
      have hcnt : ScalarAt m g.a 4 (k + 2) := hgo.scalarAt (by omega) (by omega) (hk ▸ hc.count htg)
      obtain ⟨f, rfl⟩ := fuel_split (k := 5) (F := F) (by omega)
      obtain ⟨m', hrun, hsc, hso, hlim⟩ := S.decrH ⟨UInt64.ofNat g.a⟩ m f regs hr
        (by rw [hP]; exact hc.even) (by rw [hP]; exact hc.ne0) (by rw [hP]; exact hcnt) hx
      rw [hP] at hsc hso
      rw [hrun]
      exact OkOrFail.ok ⟨rfl, G, List.Sublist.refl G, h.decr hg htg hso hk (BytesVal.of_scalarAt hsc),
        (DFrame.ofSameOutside hso hlim).mono (by simpa using hg)⟩
  · -- a persistent object
    have hpers' := hpers
    obtain ⟨h2, h0, hb, j, b, s, ho, h1, h3, -⟩ := hpers
    have hs0 : ScalarAt m a 4 0 := ho.scalarAt h1 h3 hb
    obtain ⟨f, rfl⟩ := fuel_split (k := 3) (F := F) (by omega)
    rw [S.zero ⟨UInt64.ofNat a⟩ m f regs hr (by rw [hP]; exact h2) (by rw [hP]; exact h0)
      (by rw [hP]; exact hs0) hx]
    exact OkOrFail.ok ⟨rfl, G, List.Sublist.refl G, h.drop (h.not_mem_of_pers hpers'), DFrame.refl G m⟩

/-- The loop head of `pg_dec` for every heap, by strong induction on the number of objects. -/
theorem decLoopP_all (S : DecStepsH T call kl rk rv ra)
    (hdec : RunsAt T call "pg_dec" decM)
    (hfree : FreeOK call) (U : List CEnt) (n : Nat) :
    DecLoopP T call U n :=
  Nat.strongRecOn n fun n ih => decLoopP_step S hdec hfree n ih

/-- **`pg_dec` releases one reference and frees at zero** (VeIR's semantics of the emitted
    `pg_dec`, with the oracle running it at `pg_dec` and the interpreter's `pg_free`). On a counted
    heap `CHeapX X U m G (a :: Tk)` whose references outside the heap are `a` and `Tk`, the call
    `pg_dec(a)` returns `a`; afterwards the heap is `CHeapX X U m' G' Tk` for a sub-list `G'` of `G`:
    the count of every remaining object is again its number of references, the objects whose count
    reached zero were freed (recursively over their fields; a list or a unary number by the loop,
    without stack), and the memory changed only in the count words and the liveness of objects of
    `G` (`DFrame G m m'`). -/
theorem decCall_spec [NoArr] (ho : NumM.old = false) {sg8 sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
    (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) {sg16 : IntegerType.Signedness}
    (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩) {pa : LLVM.PointerType}
    (hTp : (T .ptr).val = .llvmPointerType pa)
    (hdec : RunsAt T call "pg_dec" decM)
    (hfree : FreeOK call)
    {X : List Nat} {U G : List CEnt} {Tk : List Nat} {m : MemoryState} {a : Nat}
    (h : CHeapX X U m G (a :: Tk)) (ha : a < 2 ^ 64) :
    OkOrFail (call (sym "pg_dec") #[.addr (.val ⟨UInt64.ofNat a⟩)] m)
      (fun r => r.2 = #[.addr (.val ⟨UInt64.ofNat a⟩)] ∧
        r.1.depth = m.depth ∧ ∃ G', G'.Sublist G ∧ CHeapX X U r.1 G' Tk ∧ DFrame G m r.1) := by
  obtain ⟨kl, rk, rv, ra, S⟩ := decM_stepsH ho hT8 hT hT16 hTp call
  exact decCallQ_of_loopP S hdec (decLoopP_all S hdec hfree U G.length) X G Tk m a
    (Nat.le_refl _) h ha

/-- `incFnLit_count`, and the heap limit is unchanged. -/
theorem incFnLit_countH {sg : IntegerType.Signedness} (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    (a : Pointer) (m : MemoryState) (f : Nat) (h : a.address.toNat % 2 = 0)
    (h0 : a.address.toNat ≠ 0) {k : Nat} (hs : ScalarAt m a.address.toNat 4 (k + 1))
    (hk : k + 2 < 2 ^ 32) :
    ∃ m', PureVeir.Proof.runFuncCFG T call (f + 4) incFnLit #[.addr (.val a)] m =
        .ok (m'.popFrame m.depth, #[.addr (.val a)]) ∧
      ScalarAt m' a.address.toNat 4 (k + 2) ∧
      SameOutside ({ m with depth := m.depth + 1 } : MemoryState) m' a.address.toNat 4 ∧
      m'.heapLimit = m.heapLimit := by
  obtain ⟨m', hst, hsc, hso⟩ := store_count (m := ({ m with depth := m.depth + 1 } : MemoryState))
    hs h0 hk
  have hl := (MemoryState.llvmStore_objects hst).2.2.1
  rw [ptrAt_toNat] at hst
  refine ⟨m', ?_, hsc, hso, hl⟩
  have h' : a.address.toBitVec.toNat % 2 = 0 := by simpa using h
  simp [PureVeir.Proof.runFuncCFG, incFnLit, PureVeir.Proof.runFrom, execOps, execOp, regs_set_apply, castSem,
    binopSem, Regs.int, LLVM.IntPred.fromNat, blockOf, bindInto, bindArgs, LLVM.Int.and, LLVM.Int.icmp,
    LLVM.IntPred.eval, lowbit_and, h', h, Id.run, load_depth_i32' hT h0 hs, LLVM.Int.add, ofNat32_add_one,
    ofNat32_ult_two hk, hst]

/-- **One emitted `pg_inc`** on a reference `p` (a box, or a counted object that is referenced):
    the call returns `p` and adds a reference to `p`. -/
theorem incCall_spec {sg : IntegerType.Signedness} (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    (hinc : RunsAt T call "pg_inc" incFnLit)
    {X : List Nat} {U G : List CEnt} {m : MemoryState} {Tk : List Nat} {p : Nat} (h : CHeapX X U m G Tk)
    (hcl : CClosed G Tk) (hp : p % 2 = 1 ∨ p ∈ Tk ++ G.flatMap CEnt.ws) (hb : total G Tk + 1 < 2 ^ 32)
    (hlt : p < 2 ^ 64) :
    ∃ m', call (sym "pg_inc") #[.addr (.val ⟨UInt64.ofNat p⟩)] m =
        .ok (m', #[.addr (.val ⟨UInt64.ofNat p⟩)]) ∧ CHeapX X U m' G (p :: Tk) ∧ DFrame G m m' ∧
        m'.depth = m.depth := by
  have hP : (⟨UInt64.ofNat p⟩ : Pointer).address.toNat = p := UInt64.toNat_ofNat_of_lt (show p < 2 ^ 64 from hlt)
  have hfr0 : ∀ m' : MemoryState, DFrame G m ((({ m with depth := m.depth + 1 } : MemoryState)).popFrame m.depth) :=
    fun _ => (DFrame.depth G m _).trans (DFrame.popFrame [] _ _) (by simp)
  have hinc' : ∀ {F : Nat} {m' : MemoryState}, PureVeir.Proof.runFuncCFG T call F incFnLit
      #[.addr (.val ⟨UInt64.ofNat p⟩)] m = .ok (m', #[.addr (.val ⟨UInt64.ofNat p⟩)]) →
      call (sym "pg_inc") #[.addr (.val ⟨UInt64.ofNat p⟩)] m = .ok (m', #[.addr (.val ⟨UInt64.ofNat p⟩)]) :=
    fun h => hinc [⟨UInt64.ofNat p⟩] m _ ⟨UInt64.ofNat p⟩ rfl (runFuncCFG_of 0 h) rfl
  have hodd : p % 2 = 1 ∨ p ∈ G.map CEnt.a := by
    rcases hp with hp | hp
    · exact .inl hp
    · exact hcl p hp
  rcases hodd with hodd | hmem
  · refine ⟨callMem m, hinc' (incFnLit_box ⟨UInt64.ofNat p⟩ m 2 (by rw [hP]; exact hodd)),
      ?_, hfr0 m, rfl⟩
    exact (h.frame ((DFrame.depth [] m _).trans (DFrame.popFrame [] _ _) (by simp)).base (by simp)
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
      refine ⟨callMem m, hinc' (incFnLit_zero hT ⟨UInt64.ofNat g.a⟩ m 0 (by rw [hP]; exact hc.even)
          (by rw [hP]; exact hc.ne0) (by rw [hP]; exact hc.obj.scalarAt (by omega) (by omega) hcn.count)), ?_,
        hfr0 m, rfl⟩
      exact (h.frame ((DFrame.depth [] m _).trans (DFrame.popFrame [] _ _) (by simp)).base (by simp)
        (by simp)).reT hg htg (fun c hc => refs_cons_ne hc) fun p hp => List.mem_cons.mp hp
    obtain ⟨k, hk⟩ : ∃ k, refs G Tk g.a = k + 1 := ⟨refs G Tk g.a - 1, by omega⟩
    have hgs := hc.size
    have hcnt : ScalarAt m g.a 4 (k + 1) := hc.obj.scalarAt (by omega) (by omega) (hk ▸ hc.count htg)
    have htot := refs_le_total h Tk hc.even
    obtain ⟨m', hrun, hsc, hso, hlim⟩ := incFnLit_countH (call := call) hT ⟨UInt64.ofNat g.a⟩ m 0
      (by rw [hP]; exact hc.even) (by rw [hP]; exact hc.ne0) (by rw [hP]; exact hcnt) (by omega)
    rw [hP] at hsc hso
    refine ⟨m'.popFrame m.depth, hinc' hrun, ?_, ?_, rfl⟩
    · have h1 : CHeapX X U ({ m with depth := m.depth + 1 } : MemoryState) G Tk :=
        h.frame (DFrame.depth [] m _).base (by simp) (by simp)
      exact (h1.incr hg htg hso hk (BytesVal.of_scalarAt hsc)).frame (DFrame.popFrame [] _ _).base (by simp)
        (by simp)
    · exact ((DFrame.depth G m (m.depth + 1)).trans ((DFrame.ofSameOutside hso hlim).mono
        (by simpa using hg)) (fun e he => he)).trans (DFrame.popFrame [] _ _) (by simp)
end PureVeir.Proof.RcRet
