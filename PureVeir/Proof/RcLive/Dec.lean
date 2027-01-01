module

public import PureVeir.Proof.RcLive.Heap
public import PureVeir.Proof.RcFree.Dec
import all Veir.Interpreter.Memory

/-!
# `pg_inc` and `pg_dec` on the counted heap without leaks

`CHeapX` of `RcLive/Heap.lean` is the counted heap of `RcFree/Heap.lean` in the mode `liveM`: the `pg_dec` of
`compileProgRC` and no number objects. So the theorems on the code are those of `RcFree`.

The two heaps differ in one point. `RcFree` reads in the words of an entry whether it has a second heap object
(`arrI`), also for an entry of the universe `U` that is not counted; here nothing is known of such words.
`cl e` clears them. It changes no address, so the views are the same.

* `CHeapX.toFree`, `CHeapX.ofFree`, `CHeapX.ofFreeCl`: the heaps, in both directions.
* `decCall_spec`, `incCall_spec`: `pg_dec` and `pg_inc`, from `RcFree/Dec.lean`.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Live

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

/-! ## Entries without a second heap object -/

/-- The entry `e` without words, when they name a second heap object. -/
def cl (e : CEnt) : CEnt := if Free.arrI e = none then e else { e with ws := [] }

theorem cl_of {e : CEnt} (h : Free.arrI e = none) : cl e = e := by unfold cl; rw [ite_eq_left h]
theorem cl_a (e : CEnt) : (cl e).a = e.a := by unfold cl; split <;> rfl
theorem cl_i (e : CEnt) : (cl e).i = e.i := by unfold cl; split <;> rfl
theorem cl_s (e : CEnt) : (cl e).s = e.s := by unfold cl; split <;> rfl

theorem arrI_cl (e : CEnt) : Free.arrI (cl e) = none := by
  unfold cl; split
  · assumption
  · rfl

theorem idxs_cl (e : CEnt) : Free.idxs (cl e) = [e.i] := by rw [Free.idxs_of_none (arrI_cl e), cl_i]

theorem map_cl_a (U : List CEnt) : (U.map cl).map CEnt.a = U.map CEnt.a := by
  rw [List.map_map]; exact List.map_congr_left fun e _ => cl_a e

theorem ext_none {G : List CEnt} (h : ∀ e ∈ G, Free.arrI e = none) : Free.ext G = G := by
  induction G with
  | nil => rfl
  | cons e G ih =>
    have h1 : Free.ext (e :: G) = (Free.idxs e).map (fun i => { e with i := i }) ++ Free.ext G := by
      simp [Free.ext]
    rw [h1, Free.idxs_of_none (h e (by simp)), ih fun e he => h e (by simp [he])]
    rfl

theorem total_none {G : List CEnt} (h : ∀ e ∈ G, Free.arrI e = none) (Tk : List Nat) :
    Free.total G Tk = total G Tk := by
  unfold Free.total total
  rw [List.map_congr_left (g := fun e : CEnt => e.ws.length) fun e he => by simp [Free.wlen, h e he]]

/-! ## The mode -/

variable {T : MTy → TypeAttr} {call : CallOracle} [LiveB]

/-- **The mode of this heap**: the `pg_dec` of `compileProgRC`, no number objects; the clauses on live objects
    under the switch `LiveB.on`. -/
@[reducible] def liveM : Free.NumM :=
  ⟨true, .none, LiveB.on, False, False, (fun _ h => nomatch h), false, (fun h => nomatch h)⟩

@[reducible] def liveF : Free.LiveB := ⟨LiveB.b⟩

attribute [local instance] liveM liveF

variable {X : List Nat} {U G : List CEnt} {m m' : MemoryState} {Tk : List Nat}

theorem decM_live : Free.decM = decFnLit := rfl

theorem freeOK_live (h : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m) : Free.FreeOK call :=
  ⟨fun a m _ => h a m, fun h => nomatch h⟩

theorem cAny_live {e : CEnt} {n : Nat} (h : Free.CAny m e n) : CAny m e n := by
  rcases h with c | c | ⟨c, -, hc⟩ | ⟨h, -⟩
  · exact .inl c
  · exact .inr c
  · exact hc.elim
  · cases h

theorem arrI_cAny {e : CEnt} {n : Nat} (h : CAny m e n) : Free.arrI e = none := by
  rcases h with c | c
  · exact Free.cObj_arrI c
  · exact Free.cClo_arrI c

/-! ## The heaps -/

theorem CHeapX.arrI (h : CHeapX X U m G Tk) : ∀ e ∈ G, Free.arrI e = none := fun e he => arrI_cAny (h.obj e he)

theorem CHeapX.toFree (h : CHeapX X U m G Tk) : Free.CHeapX X (U.map cl) m G Tk := by
  have hG := h.arrI
  have hU : ∀ {P : CEnt → Prop}, (∀ e ∈ U, P (cl e)) → ∀ e ∈ U.map cl, P e := fun hP e he => by
    obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he; exact hP e0 he0
  refine ⟨⟨by rw [map_cl_a]; exact h.udisj.nodup, hU fun e he => by rw [cl_s]; exact h.udisj.size e he,
      hU fun e he => hU fun e' he' hne => ?_, fun h => h.elim⟩, fun e he => List.mem_map.mpr ⟨e, h.sub e he, cl_of (hG e he)⟩,
    h.nodup, fun e he => (h.obj e he).elim .inl fun c => .inr (.inl c), fun p hp => (h.valid p hp).imp id (.imp id ?_),
    hU fun e he => by rw [cl_a, cl_i, cl_s]; exact h.uobj e he, hU fun e he i hi => ?_, fun hon => ?_⟩
  · rw [cl_a, cl_a] at hne
    unfold Free.Sep
    rw [idxs_cl, idxs_cl, cl_a, cl_a, cl_s, cl_s]
    have := h.udisj.disj e he e' he' hne
    exact ⟨fun i hi hi' => this.1 ((List.mem_singleton.mp hi).symm.trans (List.mem_singleton.mp hi')), this.2⟩
  · rintro ⟨h1, h2, h3, j, b, s, h4, h5, h6, h7⟩
    refine ⟨h1, h2, h3, j, b, s, h4, h5, h6, hU fun e he => ?_⟩
    rw [idxs_cl, cl_a, cl_s]
    exact ⟨fun hj => (h7 e he).1 (List.mem_singleton.mp hj), (h7 e he).2⟩
  · rw [idxs_cl, List.mem_singleton] at hi
    obtain ⟨o, ho, -⟩ := h.uobj e he
    rw [hi]; exact (Array.getElem?_eq_some_iff.mp ho).1
  · have hl := h.live hon
    exact ⟨fun i o h1 h2 h3 h4 h5 => by
      obtain ⟨e, he, hi⟩ := hl.all i o h1 h2 h3 h4 h5
      exact ⟨e, he, hi ▸ Free.self_mem_idxs e⟩, fun e he _ => hl.pos e he, ⟨CEnt.i, .inr rfl, hl.ord⟩⟩

theorem CHeapX.ofFree (h : Free.CHeapX X U m G Tk) : CHeapX X U m G Tk := by
  have hG : ∀ e ∈ G, Free.arrI e = none := fun e he => arrI_cAny (cAny_live (h.obj e he))
  refine ⟨⟨h.udisj.toOld, h.sub, h.nodup, fun e he => cAny_live (h.obj e he),
    fun p hp => (h.valid p hp).imp id (.imp id ?_), h.uobj⟩, fun hon => ?_⟩
  · rintro ⟨h1, h2, h3, j, b, s, h4, h5, h6, h7⟩
    exact ⟨h1, h2, h3, j, b, s, h4, h5, h6, fun e he =>
      ⟨fun hj => (h7 e he).1 (hj ▸ Free.self_mem_idxs e), (h7 e he).2⟩⟩
  · have hl := h.live hon
    exact ⟨fun i o h1 h2 h3 h4 h5 => by
      obtain ⟨e, he, hi⟩ := hl.all i o h1 h2 h3 h4 h5
      rw [Free.idxs_of_none (hG e he), List.mem_singleton] at hi
      exact ⟨e, he, hi.symm⟩, fun e he => hl.pos e he (.inr (hG e he)), by
        obtain ⟨rk, h0, hr⟩ := hl.ord
        obtain rfl : rk = CEnt.i := h0.resolve_left fun h => h
        exact hr,
      fun e he => h.uidx e (h.sub e he) e.i (Free.self_mem_idxs e)⟩

/-- Back to the universe `U` with its words. -/
theorem CHeapX.ofFreeCl (h : Free.CHeapX X (U.map cl) m G Tk) (hU : PureVeir.Proof.UDisj U)
    (hG : ∀ e ∈ G, e ∈ U) : CHeapX X U m G Tk := by
  have h' := CHeapX.ofFree h
  have hm : ∀ e ∈ U, cl e ∈ U.map cl := fun e he => List.mem_map.mpr ⟨e, he, rfl⟩
  refine ⟨⟨hU, hG, h'.nodup, h'.obj, fun p hp => (h'.valid p hp).imp id (.imp id ?_), fun e he => ?_⟩, h'.live⟩
  · rintro ⟨h1, h2, h3, j, b, s, h4, h5, h6, h7⟩
    refine ⟨h1, h2, h3, j, b, s, h4, h5, h6, fun e he => ?_⟩
    have := h7 _ (hm e he)
    rwa [cl_i, cl_a, cl_s] at this
  · have := h'.uobj _ (hm e he)
    rwa [cl_i, cl_a, cl_s] at this

/-! ## `pg_dec` and `pg_inc` -/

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
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    {X : List Nat} {U G : List CEnt} {Tk : List Nat} {m : MemoryState} {a : Nat}
    (h : CHeapX X U m G (a :: Tk)) (ha : a < 2 ^ 64) :
    OkOrFail (call (sym "pg_dec") #[.addr (.val ⟨UInt64.ofNat a⟩)] m)
      (fun r => r.2 = #[.addr (.val ⟨UInt64.ofNat a⟩)] ∧
        ∃ G', G'.Sublist G ∧ CHeapX X U r.1 G' Tk ∧ DFrame G m r.1) := by
  refine (Free.decCall_spec hT8 hT hT16 hTp fi hdec (freeOK_live hfree) h.toFree ha).mono ?_
  rintro r ⟨hr, G', hs, hch, hf⟩
  exact ⟨hr, G', hs, .ofFreeCl hch h.udisj fun e he => h.sub e (hs.subset he), by
    rw [← ext_none h.arrI]; exact hf⟩

/-- **One emitted `pg_inc`** on a reference `p` (a box, or a counted object that is referenced):
    the call returns `p` and adds a reference to `p`. -/
theorem incCall_spec {sg : IntegerType.Signedness} (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    (fi : Nat) (hinc : ∀ args m, call (sym "pg_inc") args m = runFuncCFG T call (fi + 4) incFnLit args m)
    {X : List Nat} {U G : List CEnt} {m : MemoryState} {Tk : List Nat} {p : Nat} (h : CHeapX X U m G Tk)
    (hcl : CClosed G Tk) (hp : p % 2 = 1 ∨ p ∈ Tk ++ G.flatMap CEnt.ws) (hb : total G Tk + 1 < 2 ^ 32)
    (hlt : p < 2 ^ 64) :
    ∃ m', call (sym "pg_inc") #[.addr (.val ⟨UInt64.ofNat p⟩)] m =
        .ok (m', #[.addr (.val ⟨UInt64.ofNat p⟩)]) ∧ CHeapX X U m' G (p :: Tk) ∧ DFrame G m m' := by
  obtain ⟨m', hr, hch, hf⟩ := Free.incCall_spec hT fi hinc h.toFree hcl hp
    (by rw [total_none h.arrI]; exact hb) hlt
  exact ⟨m', hr, .ofFreeCl hch h.udisj h.sub, by rw [← ext_none h.arrI]; exact hf⟩

end PureVeir.Proof.RcMain.Live
