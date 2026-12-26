module

public import PureVeir.Proof.RCCount
public import PureVeir.Proof.PapMemOK
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory
import all Veir.Data.LLVM.Int.Basic
import all Lean.Compiler.LCNF.Basic

/-!
# Code under the counted heap

The ownership simulation with the counting invariant of `RCCount`: the addresses of the variables
are those their registers hold (no address map fixed in advance), and the counts are the numbers
of references (`CHeap`). The memory part of the invariant (`CMem`) is a view `m₀` of the memory
(`CountViewD` with the counted headers `U`) on which the persistent relation holds, the counted
heap with the references `T` held outside the heap, closedness (every reference is a box or a
live counted object), and a budget `B` of increments before a count could overflow.

* `incCall_spec`: one emitted `pg_inc` on a referenced address adds a reference.
* `CountViewD.ofDFrame`: a change of count words and liveness of counted objects keeps the view.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {T : MTy → TypeAttr} {call : CallOracle}

/-! ## Closedness, the total number of references -/

/-- Every reference (held outside the heap or in a field of a live counted object) is a box or a
    live counted object: no persistent objects. -/
def CClosed (G : List CEnt) (Tk : List Nat) : Prop :=
  ∀ p ∈ Tk ++ G.flatMap CEnt.ws, p % 2 = 1 ∨ p ∈ G.map CEnt.a

/-- The total number of references. -/
def total (G : List CEnt) (Tk : List Nat) : Nat := Tk.length + (G.map fun e => e.ws.length).sum

theorem sum_count_le (G : List CEnt) (c : Nat) :
    (G.map fun e => e.ws.count c).sum ≤ (G.map fun e => e.ws.length).sum := by
  induction G with
  | nil => simp
  | cons e G ih => simp only [List.map_cons, List.sum_cons]; have := List.count_le_length (a := c) (l := e.ws); omega

theorem refs_le_total (G : List CEnt) (Tk : List Nat) (c : Nat) : refs G Tk c ≤ total G Tk := by
  unfold refs total; have := List.count_le_length (a := c) (l := Tk); have := sum_count_le G c; omega

theorem sum_length_sublist {G G' : List CEnt} (h : G'.Sublist G) :
    (G'.map fun e => e.ws.length).sum ≤ (G.map fun e => e.ws.length).sum := by
  induction h with
  | slnil => simp
  | cons a _ ih => simp only [List.map_cons, List.sum_cons]; omega
  | cons_cons a _ ih => simp only [List.map_cons, List.sum_cons]; omega

/-- A reference to a box. -/
theorem CHeap.cons_odd {U G : List CEnt} {m : MemoryState} {Tk : List Nat} {p : Nat}
    (h : CHeap U m G Tk) (hp : p % 2 = 1) : CHeap U m G (p :: Tk) := by
  refine ⟨h.udisj, h.sub, h.nodup, fun e he => ?_, fun q hq => ?_, h.uobj⟩
  · rw [refs_cons_ne (fun he' => by have := (h.obj e he).even; omega)]; exact h.obj e he
  · rcases List.mem_append.mp hq with hq | hq
    · rcases List.mem_cons.mp hq with rfl | hq
      · exact .inl hp
      · exact h.valid q (List.mem_append_left _ hq)
    · exact h.valid q (List.mem_append_right _ hq)

/-- **The increment**: a reference to `g` (count `k + 1`) is added by a store of `k + 2`. -/
theorem CHeap.incr {U G : List CEnt} {m m' : MemoryState} {Tk : List Nat} {g : CEnt}
    (h : CHeap U m G Tk) (hg : g ∈ G) (hs : SameOutside m m' g.a 4) {k : Nat}
    (hk : refs G Tk g.a = k + 1) (hn : BytesVal m' g.a 4 (k + 2)) : CHeap U m' G (g.a :: Tk) := by
  have hf := DFrame.ofSameOutside hs
  refine ⟨h.udisj, h.sub, h.nodup, fun e he => ?_, fun p hp => ?_,
    fun e he => by rw [hs.objects]; exact h.uobj e he⟩
  · by_cases hea : e.a = g.a
    · have heg : e = g := h.udisj.eq_of_a (h.sub e he) (h.sub g hg) hea
      subst heg
      exact (h.obj e he).setCount hs (by rw [refs_cons_self, hk]; exact hn)
    · rw [refs_cons_ne hea]
      exact hf.cAny (h.obj e he) (fun f hfF => by
          rw [List.mem_singleton.mp hfF]
          exact h.udisj.disj e (h.sub e he) g (h.sub g hg) hea)
        fun f hfF => by rw [List.mem_singleton.mp hfF]; have := h.udisj.size g (h.sub g hg); omega
  · have hval : ∀ q ∈ Tk ++ G.flatMap CEnt.ws, URef U G m' q := fun q hq => by
      rcases h.valid q hq with h1 | h1 | h1
      · exact .inl h1
      · exact .inr (.inl h1)
      · exact .inr (.inr (hf.persOut (fun f hfF => by rw [List.mem_singleton.mp hfF]; exact h.sub g hg)
          h.udisj.size h1))
    rcases List.mem_append.mp hp with hp | hp
    · rcases List.mem_cons.mp hp with rfl | hp
      · exact .inr (.inl (List.mem_map.mpr ⟨g, hg, rfl⟩))
      · exact hval p (List.mem_append_left _ hp)
    · exact hval p (List.mem_append_right _ hp)

/-- **One emitted `pg_inc`** on a reference `p` (a box, or a counted object that is referenced):
    the call returns `p` and adds a reference to `p`. -/
theorem incCall_spec {sg : IntegerType.Signedness} (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    (fi : Nat) (hinc : ∀ args m, call (sym "pg_inc") args m = runFuncCFG T call (fi + 4) incFnLit args m)
    {U G : List CEnt} {m : MemoryState} {Tk : List Nat} {p : Nat} (h : CHeap U m G Tk)
    (hcl : CClosed G Tk) (hp : p % 2 = 1 ∨ p ∈ Tk ++ G.flatMap CEnt.ws) (hb : total G Tk + 1 < 2 ^ 32)
    (hlt : p < 2 ^ 64) :
    ∃ m', call (sym "pg_inc") #[.addr (.val ⟨UInt64.ofNat p⟩)] m =
        .ok (m', #[.addr (.val ⟨UInt64.ofNat p⟩)]) ∧ CHeap U m' G (p :: Tk) ∧ DFrame G m m' := by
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
    obtain ⟨k, hk⟩ : ∃ k, refs G Tk g.a = k + 1 := ⟨refs G Tk g.a - 1, by omega⟩
    have hgs := hc.size
    have hcnt : ScalarAt m g.a 4 (k + 1) := hc.obj.scalarAt (by omega) (by omega) (hk ▸ hc.count)
    have htot := refs_le_total G Tk g.a
    obtain ⟨m', hrun, hsc, hso⟩ := incFnLit_count (call := call) hT ⟨UInt64.ofNat g.a⟩ m fi
      (by rw [hP]; exact hc.even) (by rw [hP]; exact hc.ne0) (by rw [hP]; exact hcnt) (by omega)
    rw [hP] at hsc hso
    refine ⟨m'.popFrame m.depth, by rw [hinc]; exact hrun, ?_, ?_⟩
    · have h1 : CHeap U ({ m with depth := m.depth + 1 } : MemoryState) G Tk :=
        h.frame (DFrame.depth [] m _) (by simp) (by simp)
      exact (h1.incr hg hso hk (BytesVal.of_scalarAt hsc)).frame (DFrame.popFrame [] _ _) (by simp)
        (by simp)
    · exact ((DFrame.depth G m (m.depth + 1)).trans ((DFrame.ofSameOutside hso).mono
        (by simpa using hg)) (fun e he => he)).trans (DFrame.popFrame [] _ _) (by simp)

/-! ## The view across a frame -/

/-- A change of count words of counted objects (whose addresses are in `C`) and of liveness keeps
    the view, with the killed objects added to the freed ones. -/
theorem CountViewD.ofDFrame {C D : List Nat} {G : List CEnt} {m₀ m m' : MemoryState}
    (hv : CountViewD C D m₀ m) (hf : DFrame G m m') (hG : ∀ e ∈ G, e.a ∈ C) :
    ∃ D', CountViewD C D' m₀ m' := by
  refine ⟨(List.range m₀.objects.size).filter fun i => m'.objects[i]?.map MemoryObject.live = some false,
    by rw [hf.size, hv.size], fun i hi => ?_, hv.globals.trans hf.globals.symm, fun b hb hC => ?_⟩
  · have hoi := hv.objects i hi
    obtain ⟨o', ho', hb', hs', hfr', hl'⟩ := hf.kill i _ hoi
    rw [ho']
    have hmem : i ∈ (List.range m₀.objects.size).filter
        (fun i => m'.objects[i]?.map MemoryObject.live = some false) ↔ o'.live = false := by
      simp [List.mem_filter, hi, ho']
    unfold killIf at hb' hs' hfr' hl' ⊢
    generalize m₀.objects[i] = o₀ at hb' hs' hfr' hl' ⊢
    obtain ⟨b₀, s₀, l₀, f₀⟩ := o₀
    obtain ⟨b', s', l', f'⟩ := o'
    by_cases hl : l' = false
    · rw [if_pos (hmem.mpr hl)]
      by_cases hD : i ∈ D <;> simp_all
    · rw [if_neg (fun h => hl (hmem.mp h))]
      have hl'' : l' = true := by simpa using hl
      by_cases hD : i ∈ D <;> simp_all
  · rw [hv.bytes b hb hC, hf.bytes b hb fun e he => by have := hC e.a (hG e he); omega]

/-! ## The memory invariant -/

/-- **The memory part of the invariant**: a view `m₀` of `m` with the counted headers of `U` and
    freed objects `D`, on which `P` (the persistent relation of the variables) holds; the counted
    heap with the references `Tk` held outside the heap; closedness; a budget `B` of increments;
    and the addresses `Bw` (of borrowed variables) are referenced. -/
def CMem (U : List CEnt) (P : MemoryState → Prop) (Tk Bw : List Nat) (B : Nat) (m : MemoryState) :
    Prop :=
  ∃ m₀ D G, CountViewD (U.map CEnt.a) D m₀ m ∧ HeapInv m₀ ∧ P m₀ ∧ CHeap U m G Tk ∧ CClosed G Tk ∧
    total G Tk + B < 2 ^ 32 ∧ ∀ p ∈ Bw, p % 2 = 1 ∨ p ∈ Tk ++ G.flatMap CEnt.ws

theorem CMem.imp {U : List CEnt} {P P' : MemoryState → Prop} {Tk Bw : List Nat} {B : Nat}
    {m : MemoryState} (h : CMem U P Tk Bw B m) (hP : ∀ m₀, P m₀ → P' m₀) : CMem U P' Tk Bw B m := by
  obtain ⟨m₀, D, G, h1, h2, h3, h4⟩ := h
  exact ⟨m₀, D, G, h1, h2, hP m₀ h3, h4⟩

theorem CMem.setBw {U : List CEnt} {P : MemoryState → Prop} {Tk Bw : List Nat} {B : Nat}
    {m : MemoryState} (h : CMem U P Tk Bw B m) (Bw' : List Nat) (hBw : ∀ p ∈ Bw', p ∈ Tk ∨ p ∈ Bw) :
    CMem U P Tk Bw' B m := by
  obtain ⟨m₀, D, G, h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨m₀, D, G, h1, h2, h3, h4, h5, h6, fun p hp => ?_⟩
  rcases hBw p hp with hp | hp
  · exact .inr (List.mem_append_left _ hp)
  · exact h7 p hp

/-- Closedness after `pg_dec`: the remaining references are boxes or remaining objects. -/
theorem CClosed.after {U G G' : List CEnt} {m' : MemoryState} {Tk : List Nat} {p : Nat}
    (hcl : CClosed G (p :: Tk)) (hsub : G'.Sublist G) (h' : CHeap U m' G' Tk)
    (hGU : ∀ e ∈ G, e ∈ U) : CClosed G' Tk := by
  intro q hq
  have hq' : q ∈ (p :: Tk) ++ G.flatMap CEnt.ws := by
    rcases List.mem_append.mp hq with hq | hq
    · exact List.mem_append_left _ (List.mem_cons_of_mem _ hq)
    · obtain ⟨e, he, hqe⟩ := List.mem_flatMap.mp hq
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, hsub.subset he, hqe⟩)
  rcases hcl q hq' with h1 | h1
  · exact .inl h1
  · rcases h'.valid q hq with h2 | h2 | h2
    · exact .inl h2
    · exact .inr h2
    · exfalso
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp h1
      obtain ⟨-, -, -, j, b, s, -, -, -, hU⟩ := h2
      have := (hU e (hGU e he)).2
      have := h'.udisj.size e (hGU e he)
      omega

/-- **One `pg_inc` under the memory invariant** on a referenced address. -/
theorem CMem.inc {sg : IntegerType.Signedness} (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    (fi : Nat) (hinc : ∀ args m, call (sym "pg_inc") args m = runFuncCFG T call (fi + 4) incFnLit args m)
    {U : List CEnt} {P : MemoryState → Prop} {Tk Bw : List Nat} {B : Nat} {m : MemoryState} {p : Nat}
    (h : CMem U P Tk Bw (B + 1) m) (hp : p ∈ Tk ∨ p ∈ Bw) (hlt : p < 2 ^ 64) :
    ∃ m', call (sym "pg_inc") #[.addr (.val ⟨UInt64.ofNat p⟩)] m =
      .ok (m', #[.addr (.val ⟨UInt64.ofNat p⟩)]) ∧ CMem U P (p :: Tk) Bw B m' := by
  obtain ⟨m₀, D, G, hv, hinv, hP, hch, hcl, hb, hBw⟩ := h
  have hpr : p % 2 = 1 ∨ p ∈ Tk ++ G.flatMap CEnt.ws := by
    rcases hp with hp | hp
    · exact .inr (List.mem_append_left _ hp)
    · exact hBw p hp
  obtain ⟨m', hrun, hch', hfr⟩ := incCall_spec hT fi hinc hch hcl hpr (by omega) hlt
  obtain ⟨D', hv'⟩ := hv.ofDFrame hfr fun e he => List.mem_map.mpr ⟨e, hch.sub e he, rfl⟩
  refine ⟨m', hrun, m₀, D', G, hv', hinv, hP, hch', fun q hq => ?_, ?_, fun q hq => ?_⟩
  · rcases List.mem_append.mp hq with hq | hq
    · rcases List.mem_cons.mp hq with rfl | hq
      · rcases hpr with h1 | h1
        · exact .inl h1
        · exact hcl q h1
      · exact hcl q (List.mem_append_left _ hq)
    · exact hcl q (List.mem_append_right _ hq)
  · simp only [total, List.length_cons] at hb ⊢; omega
  · rcases hBw q hq with h1 | h1
    · exact .inl h1
    · rcases List.mem_append.mp h1 with h1 | h1
      · exact .inr (List.mem_append_left _ (List.mem_cons_of_mem _ h1))
      · exact .inr (List.mem_append_right _ h1)

/-- **One `pg_dec` under the memory invariant**: the head reference is released (freeing at
    zero); the borrowed addresses are dropped. -/
theorem CMem.dec {sg8 sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
    (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) {sg16 : IntegerType.Signedness}
    (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩) {pa : LLVM.PointerType}
    (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    {U : List CEnt} {P : MemoryState → Prop} {Tk Bw : List Nat} {B : Nat} {m : MemoryState} {p : Nat}
    (h : CMem U P (p :: Tk) Bw B m) (hlt : p < 2 ^ 64) :
    OkOrFail (call (sym "pg_dec") #[.addr (.val ⟨UInt64.ofNat p⟩)] m)
      (fun r => r.2 = #[.addr (.val ⟨UInt64.ofNat p⟩)] ∧ CMem U P Tk [] (B + 1) r.1) := by
  obtain ⟨m₀, D, G, hv, hinv, hP, hch, hcl, hb, -⟩ := h
  refine (decCall_spec hT8 hT hT16 hTp fi hdec hfree hch hlt).mono ?_
  rintro r ⟨hr, G', hsub, hch', hfr⟩
  obtain ⟨D', hv'⟩ := hv.ofDFrame hfr fun e he => List.mem_map.mpr ⟨e, hch.sub e he, rfl⟩
  refine ⟨hr, m₀, D', G', hv', hinv, hP, hch', hcl.after hsub hch' hch.sub, ?_, fun q hq => by cases hq⟩
  have := sum_length_sublist hsub
  simp only [total, List.length_cons] at hb ⊢; omega

/-! ## A loop of calls -/

/-- The emitted loop of `K` calls `f(p)` (`inc x K`, `dec x K`) under an invariant `I j` of the
    memory after `j` calls: the registers change only at names made after `n₀`. -/
theorem Triple.callLoopI {ctx : FnCtx} (f p : String) (n₀ : Nat) (regs₀ : Regs)
    (I : Nat → MemoryState → Prop) (hold : ∀ j m, I j m → OldName n₀ p) (K : Nat)
    (hstep : ∀ j m rv, regs₀ p = some rv → j < K → I j m →
      OkOrFail (call (sym f) #[rv] m) (fun r => (∃ v, r.2 = #[v]) ∧ I (j + 1) r.1)) :
    ∀ (l : List Nat) (j : Nat), j + l.length ≤ K →
      Triple ctx T call (forIn l PUnit.unit (callBody f p))
        (fun n regs m => n₀ ≤ n ∧ AgreeBelow n₀ regs₀ regs ∧ I j m)
        (fun _ n regs m => n₀ ≤ n ∧ AgreeBelow n₀ regs₀ regs ∧ I (j + l.length) m)
  | [], j, _ => by
    simp only [List.forIn_nil, List.length_nil, Nat.add_zero]
    exact Triple.conseq (Triple.pure _ _) (fun _ _ _ h => h) (fun _ _ _ _ h => h)
  | a :: l, j, hlen => by
    simp only [List.forIn_cons]
    refine Triple.bind (Q := fun r n regs m => r = .yield PUnit.unit ∧
      n₀ ≤ n ∧ AgreeBelow n₀ regs₀ regs ∧ I (j + 1) m) ?_ ?_
    · unfold callBody
      refine Triple.bind (Q := fun r n regs m => ∃ i, r = "v" ++ toString i ∧ n₀ ≤ i ∧ n = i + 1 ∧
          AgreeBelow n₀ regs₀ regs ∧ I j m)
        (Triple.conseq (Triple.fresh _)
          (fun n r m h => ⟨n, rfl, h.1, rfl, h.2.1, h.2.2⟩) (fun _ _ _ _ h => h))
        fun r => ?_
      refine Triple.bind (Q := fun _ n regs m => n₀ ≤ n ∧ AgreeBelow n₀ regs₀ regs ∧ I (j + 1) m)
        ?_ fun _ => Triple.conseq (Triple.pure _ _) (fun n r m h => ⟨rfl, h⟩) (fun _ _ _ _ h => h)
      refine Triple.conseq (Triple.emit _ _) ?_ (fun _ _ _ _ h => h)
      rintro n regs m ⟨i, rfl, hi, rfl, ha, hI⟩
      have hold' := hold j m hI
      cases hrq : regs₀ p with
      | none =>
        have : regs p = none := by rw [ha p hold']; exact hrq
        simp [execOp, this]
        exact OkOrFail.fail0
      | some rv =>
        rw [execOp_call1 (by rw [ha p hold']; exact hrq)]
        refine (hstep j m rv hrq (by simp at hlen; omega) hI).bind fun r hr => ?_
        obtain ⟨m', rs⟩ := r
        obtain ⟨⟨v, hv⟩, hI'⟩ := hr
        simp only at hv
        subst hv
        exact OkOrFail.ok ⟨by omega, ha.trans (AgreeBelow.set digitFree_v hi _), hI'⟩
    · rintro (b | b)
      · exact Triple.conseq (Triple.pure _ _) (fun n r m h => absurd h.1 (by simp))
          (fun _ _ _ _ h => h)
      · refine Triple.conseq (Triple.callLoopI f p n₀ regs₀ I hold K hstep l (j + 1)
          (by simp at hlen; omega)) (fun n r m h => h.2) (fun _ _ _ _ h => ?_)
        simp only [List.length_cons]
        rw [show j + (l.length + 1) = j + 1 + l.length by omega]
        exact h

/-! ## The invariant of code -/

/-- Two lists related element by element. -/
inductive ListRel {α β : Type} (r : α → β → Prop) : List α → List β → Prop
  | nil : ListRel r [] []
  | cons {a : α} {b : β} {as : List α} {bs : List β} : r a b → ListRel r as bs →
      ListRel r (a :: as) (b :: bs)

/-- The register of the object variable `y` holds the address `p`. -/
def VarAddr (env : Compiler.Env) (regs : Regs) (y : FVarId) (p : Nat) : Prop :=
  ∃ q, env.vars[y]? = some (q, .obj) ∧ regs q = some (.addr (.val ⟨UInt64.ofNat p⟩)) ∧ p < 2 ^ 64

theorem VarAddr.mono {env : Compiler.Env} {regs regs' : Regs} {n : Nat} {y : FVarId} {p : Nat}
    (h : VarAddr env regs y p) (hn : NamesBelow env n) (ha : AgreeBelow n regs regs') :
    VarAddr env regs' y p := by
  obtain ⟨q, h1, h2, h3⟩ := h
  exact ⟨q, h1, by rw [ha q (hn y q .obj h1)]; exact h2, h3⟩

theorem VarAddr.unique {env : Compiler.Env} {regs : Regs} {y : FVarId} {p p' : Nat}
    (h : VarAddr env regs y p) (h' : VarAddr env regs y p') : p = p' := by
  obtain ⟨q, h1, h2, h3⟩ := h
  obtain ⟨q', h1', h2', h3'⟩ := h'
  rw [h1] at h1'; cases h1'
  rw [h2] at h2'
  simp only [Option.some.injEq, RuntimeValue.addr.injEq, LLVM.Ptr.val.injEq, Pointer.mk.injEq] at h2'
  have e1 : (UInt64.ofNat p).toNat = p := UInt64.toNat_ofNat_of_lt (show p < 2 ^ 64 from h3)
  have e2 : (UInt64.ofNat p').toNat = p' := UInt64.toNat_ofNat_of_lt (show p' < 2 ^ 64 from h3')
  rw [← e1, ← e2, h2']

theorem forall₂_mem {α β : Type} {Rl : α → β → Prop} {O : List α} {L : List β}
    (h : ListRel Rl O L) {x : α} (hx : x ∈ O) : ∃ p ∈ L, Rl x p := by
  induction h with
  | nil => cases hx
  | cons hr _ ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_, List.mem_cons_self, hr⟩
    · obtain ⟨p, hp, hr'⟩ := ih hx; exact ⟨p, List.mem_cons_of_mem _ hp, hr'⟩

theorem forall₂_imp {α β : Type} {Rl Rl' : α → β → Prop} {O : List α} {L : List β}
    (h : ListRel Rl O L) (hi : ∀ x p, Rl x p → Rl' x p) : ListRel Rl' O L := by
  induction h with
  | nil => exact .nil
  | cons hr _ ih => exact .cons (hi _ _ hr) ih

theorem forall₂_replicate_append {env : Compiler.Env} {regs : Regs} {x : FVarId} {p : Nat}
    (hp : VarAddr env regs x p) :
    ∀ (N : Nat) {O : List FVarId} {L : List Nat}, ListRel (VarAddr env regs) O L →
      ListRel (VarAddr env regs) (List.replicate N x ++ O) (List.replicate N p ++ L)
  | 0, _, _, h => h
  | N + 1, _, _, h => .cons hp (forall₂_replicate_append hp N h)

theorem forall₂_replicate_split {env : Compiler.Env} {regs : Regs} {x : FVarId} {p : Nat}
    (hp : VarAddr env regs x p) :
    ∀ (N : Nat) {O : List FVarId} {L : List Nat},
      ListRel (VarAddr env regs) (List.replicate N x ++ O) L →
      ∃ L', L = List.replicate N p ++ L' ∧ ListRel (VarAddr env regs) O L'
  | 0, _, L, h => ⟨L, rfl, h⟩
  | N + 1, O, L, h => by
    cases h with
    | cons hr h' =>
      rename_i p' L₁
      obtain ⟨L', rfl, h''⟩ := forall₂_replicate_split hp N h'
      rw [← hr.unique hp]
      exact ⟨L', rfl, h''⟩

/-- Variables of `V'` that are owned (in `O`) have addresses among those of `O`. -/
theorem forall₂_sub {env : Compiler.Env} {regs : Regs} {O : List FVarId} {L : List Nat}
    (h : ListRel (VarAddr env regs) O L) :
    ∀ (V : List FVarId), (∀ y ∈ V, y ∈ O) →
      ∃ Bw, ListRel (VarAddr env regs) V Bw ∧ ∀ p ∈ Bw, p ∈ L
  | [], _ => ⟨[], .nil, fun _ h => by cases h⟩
  | y :: V, hV => by
    obtain ⟨p, hp, hr⟩ := forall₂_mem h (hV y List.mem_cons_self)
    obtain ⟨Bw, h1, h2⟩ := forall₂_sub h V fun z hz => hV z (List.mem_cons_of_mem _ hz)
    refine ⟨p :: Bw, .cons hr h1, fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hp
    · exact h2 q hq

/-- The global objects stay in place in every extension (`Extends` keeps the globals and the
    permanent objects). -/
theorem GlobalsOK.ext {m m' : MemoryState} (h : GlobalsOK m) (he : Extends m m') : GlobalsOK m' := by
  have hg : m'.globals = m.globals := he.globals
  have h1 : ∀ (s : ByteArray) (i : Nat), m'.globals[s]? = some i →
      ∃ o : MemoryObject, m.objects[i]? = some o ∧ o.frame = none ∧ m'.objects[i]? = some o := by
    intro s i hi
    rw [hg] at hi
    obtain ⟨o, ho, hf⟩ := h.1 s i hi
    exact ⟨o, ho, hf, he.objects i o ho hf⟩
  refine ⟨fun s i hi => ?_, fun s i o s' i' o' hi ho hi' ho' hb => ?_⟩
  · obtain ⟨o, -, hf, ho'⟩ := h1 s i hi
    exact ⟨o, ho', hf⟩
  · obtain ⟨o₁, ho₁, -, ho₁'⟩ := h1 s i hi
    obtain ⟨o₂, ho₂, -, ho₂'⟩ := h1 s' i' hi'
    have e1 : o = o₁ := by rw [ho₁'] at ho; exact (Option.some.inj ho).symm
    have e2 : o' = o₂ := by rw [ho₂'] at ho'; exact (Option.some.inj ho').symm
    rw [hg] at hi hi'
    exact h.2 s i o₁ s' i' o₂ hi ho₁ hi' ho₂ (by rw [← e1, ← e2]; exact hb)

/-- The relation of the variables on a view `m₀` that extends the start view `M` (so that a
    caller's variables stay related across a call), whose global objects are in place
    (`GlobalsOK M`: the companion symbol of a partial application resolves, `PapMem`). -/
def VS (R : RtCtx) (M : MemoryState) (env : Compiler.Env) (ρ : IEnv) (regs : Regs)
    (m₀ : MemoryState) : Prop :=
  VarState R m₀ env ρ regs ∧ Extends M m₀ ∧ GlobalsOK M

theorem VS.mono {R : RtCtx} {M m m' : MemoryState} {env : Compiler.Env} {ρ : IEnv}
    {regs regs' : Regs} {n : Nat} (h : VS R M env ρ regs m) (hn : NamesBelow env n)
    (he : Extends m m') (ha : AgreeBelow n regs regs') : VS R M env ρ regs' m' :=
  ⟨h.1.mono hn he ha, h.2.1.trans he, h.2.2⟩

/-- The companion symbols resolve on the view of the invariant. -/
theorem VS.papMem {R : RtCtx} {M m₀ : MemoryState} {env : Compiler.Env} {ρ : IEnv} {regs : Regs}
    (h : VS R M env ρ regs m₀) (Pg : IProg) : PapMem R Pg m₀ :=
  papMem_of_globalsOK (h.2.2.ext h.2.1)

/-- **The invariant of code under the counted heap**: the owned variables `O` (one reference per
    occurrence) hold the addresses `L`, the accessible borrowed variables `V` the addresses `Bw`;
    the memory invariant with the references `L ++ Tx` (`Tx`: held by the callers) and budget
    `B`, the persistent relation of the variables on the view. -/
def CntInv (R : RtCtx) (M : MemoryState) (U : List CEnt) (env : Compiler.Env) (ρ : IEnv)
    (O V : List FVarId) (Tx : List Nat) (B : Nat) (regs : Regs) (m : MemoryState) : Prop :=
  ∃ L Bw, ListRel (VarAddr env regs) O L ∧ ListRel (VarAddr env regs) V Bw ∧
    CMem U (VS R M env ρ regs) (L ++ Tx) Bw B m

/-- The pre-condition of code: the names of the environment are old, and the invariant. -/
def CntPre (R : RtCtx) (M : MemoryState) (U : List CEnt) (env : Compiler.Env) (ρ : IEnv)
    (O V : List FVarId) (Tx : List Nat) (B : Nat) : List MBlock → Nat → Regs → MemoryState → Prop :=
  fun _ n regs m => NamesBelow env n ∧ CntInv R M U env ρ O V Tx B regs m

/-- The post-condition of code with λpure result `w`: the returned address `p` is related to `w`
    on a view extending the start view `M` and holds one reference; the other references are the
    callers' `Tx`; the budget `Bk` is left. -/
def CntPost (R : RtCtx) (M : MemoryState) (U : List CEnt) (Tx : List Nat) (Bk : Nat) (w : IVal) :
    RuntimeValue → MemoryState → Prop :=
  fun rv m => ∃ p, rv = .addr (.val ⟨UInt64.ofNat p⟩) ∧ p < 2 ^ 64 ∧
    CMem U (fun m₀ => Rv R m₀ .obj w rv ∧ Extends M m₀) (p :: Tx) [] Bk m

theorem CMem.budget {U : List CEnt} {P : MemoryState → Prop} {Tk Bw : List Nat} {B B' : Nat}
    {m : MemoryState} (h : CMem U P Tk Bw B m) (hB : B' ≤ B) : CMem U P Tk Bw B' m := by
  obtain ⟨m₀, D, G, h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨m₀, D, G, h1, h2, h3, h4, h5, by omega, h7⟩

theorem CntPost.budget {R : RtCtx} {M : MemoryState} {U : List CEnt} {Tx : List Nat} {B B' : Nat}
    {w : IVal} {rv : RuntimeValue} {m : MemoryState} (h : CntPost R M U Tx B w rv m) (hB : B' ≤ B) :
    CntPost R M U Tx B' w rv m := by
  obtain ⟨p, h1, h2, h3⟩ := h
  exact ⟨p, h1, h2, h3.budget hB⟩

theorem CntInv.mono {R : RtCtx} {M : MemoryState} {U : List CEnt} {env : Compiler.Env} {ρ : IEnv} {O V : List FVarId}
    {Tx : List Nat} {B : Nat} {regs regs' : Regs} {m : MemoryState} {n : Nat}
    (h : CntInv R M U env ρ O V Tx B regs m) (hn : NamesBelow env n) (ha : AgreeBelow n regs regs') :
    CntInv R M U env ρ O V Tx B regs' m := by
  obtain ⟨L, Bw, h1, h2, h3⟩ := h
  exact ⟨L, Bw, forall₂_imp h1 fun _ _ h => h.mono hn ha, forall₂_imp h2 fun _ _ h => h.mono hn ha,
    h3.imp fun m₀ hv => hv.mono hn (Extends.refl _) ha⟩

variable {ctx : FnCtx}

/-- **The `inc` rule under the counted heap**: `inc x N` on an owned or accessible variable adds
    `N` references to its address (`N` calls of the emitted `pg_inc`). -/
theorem sim_inc_cnt {sg : IntegerType.Signedness} (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    (fi : Nat) (hinc : ∀ args m, call (sym "pg_inc") args m = runFuncCFG T call (fi + 4) incFnLit args m)
    {R : RtCtx} [NoKinds R] {M : MemoryState} {U : List CEnt} {env : Compiler.Env} {ρ : IEnv} {O V : List FVarId} {Tx : List Nat}
    {B : Nat} {x : FVarId} {N : Nat} {cc pp : Bool} {k : Code .impure} {h : Purity.impure = .impure}
    {q : String} (hq : env.vars[x]? = some (q, .obj)) (hacc : x ∈ O ∨ x ∈ V) (hN : N ≤ B)
    (hm : (!cc && pp) = false) {Q : RuntimeValue → MemoryState → Prop}
    (ihk : CTriple ctx T call (genCode env k)
      (CntPre R M U env ρ (List.replicate N x ++ O) V Tx (B - N)) Q) :
    CTriple ctx T call (genCode env (.inc x N cc pp k h)) (CntPre R M U env ρ O V Tx B) Q := by
  rw [genCode]
  refine CTriple.bind_var fun st hst => ?_
  obtain ⟨q', t⟩ := st
  rw [hq] at hst
  obtain ⟨rfl, rfl⟩ : q = q' ∧ RTy.obj = t := by simpa using hst
  simp only [hm, Bool.false_eq_true, ite_false]
  refine CTriple.of_forall (ι := Nat × Regs × MemoryState)
    (Pi := fun i bs n r m => n = i.1 ∧ r = i.2.1 ∧ m = i.2.2 ∧ CntPre R M U env ρ O V Tx B bs n r m)
    (Q := fun _ => Q) (fun _ => ?_)
    (fun bs n r m h => ⟨(n, r, m), ⟨rfl, rfl, rfl, h⟩, fun _ _ h => h⟩)
  rename_i i
  obtain ⟨n₀, regs₀, m₁⟩ := i
  -- the loop: `I j m`, the memory invariant after `j` calls, with the facts of the start state
  let I : Nat → MemoryState → Prop := fun j m => ∃ L Bw p, (NamesBelow env n₀ ∧
      ListRel (VarAddr env regs₀) O L ∧
      ListRel (VarAddr env regs₀) V Bw ∧ VarAddr env regs₀ x p ∧ (p ∈ L ∨ p ∈ Bw)) ∧
    CMem U (VS R M env ρ regs₀) (List.replicate j p ++ L ++ Tx) Bw (B - j) m
  have hstep : ∀ j m rv, regs₀ q = some rv → j < N → I j m →
      OkOrFail (call (sym "pg_inc") #[rv] m) (fun r => (∃ v, r.2 = #[v]) ∧ I (j + 1) r.1) := by
    rintro j m rv hrv hj ⟨L, Bw, p, ⟨hnb, h1, h2, ⟨q', hq', hr', hlt⟩, h4⟩, hmem⟩
    rw [hq] at hq'; cases hq'
    rw [hrv] at hr'; cases hr'
    rw [show B - j = (B - (j + 1)) + 1 by omega] at hmem
    obtain ⟨m', hrun, hmem'⟩ := hmem.inc hT fi hinc (p := p) (by
      rcases h4 with h4 | h4
      · exact .inl (List.mem_append_left _ (List.mem_append_right _ h4))
      · exact .inr h4) hlt
    rw [hrun]
    exact OkOrFail.ok ⟨⟨_, rfl⟩, L, Bw, p, ⟨hnb, h1, h2, ⟨q, hq, hrv, hlt⟩, h4⟩, by
      rw [List.replicate_succ]; exact hmem'⟩
  refine CTriple.bind (Q' := fun bs _ n regs m => n₀ ≤ n ∧ AgreeBelow n₀ regs₀ regs ∧ I N m)
    (fun bs => ?_) fun _ => ?_
  · rw [Std.Legacy.Range.forIn_eq_forIn_range']
    have hlen : (List.range' [:N].start [:N].size [:N].step).length = N := by
      simp [Std.Legacy.Range.size]
    have hloop := Triple.callLoopI (ctx := ctx) (T := T) (call := call) "pg_inc" q n₀ regs₀
      I (fun _ _ hI => by obtain ⟨_, _, _, ⟨hnb, -⟩, -⟩ := hI; exact hnb x q .obj hq)
      N hstep _ 0 (by rw [hlen]; omega)
    rw [hlen, Nat.zero_add] at hloop
    refine Triple.conseq hloop ?_ (fun _ _ _ _ h => h)
    rintro n regs m ⟨rfl, rfl, rfl, hnb, L, Bw, hO, hV, hmem⟩
    rcases hacc with hx | hx
    · obtain ⟨p, hp, hr⟩ := forall₂_mem hO hx
      exact ⟨Nat.le_refl _, AgreeBelow.refl _ _, L, Bw, p, ⟨hnb, hO, hV, hr, .inl hp⟩, by simpa using hmem⟩
    · obtain ⟨p, hp, hr⟩ := forall₂_mem hV hx
      exact ⟨Nat.le_refl _, AgreeBelow.refl _ _, L, Bw, p, ⟨hnb, hO, hV, hr, .inr hp⟩, by simpa using hmem⟩
  · refine CTriple.conseq ihk ?_ (fun _ _ h => h)
    rintro bs n regs m ⟨hle, hag, L, Bw, p, ⟨hnb, h1, h2, h3, -⟩, hmem⟩
    refine ⟨hnb.mono hle, List.replicate N p ++ L, Bw,
      forall₂_imp (forall₂_replicate_append h3 N h1) (fun _ _ h => h.mono hnb hag),
      forall₂_imp h2 (fun _ _ h => h.mono hnb hag), ?_⟩
    exact hmem.imp fun m₀ hv => hv.mono hnb (Extends.refl _) hag

theorem listRel_replicate_split {env : Compiler.Env} {regs : Regs} {x : FVarId} :
    ∀ (N : Nat) {O : List FVarId} {L : List Nat},
      ListRel (VarAddr env regs) (List.replicate N x ++ O) L →
      ∃ p L', L = List.replicate N p ++ L' ∧ ListRel (VarAddr env regs) O L' ∧
        (0 < N → VarAddr env regs x p)
  | 0, _, L, h => ⟨0, L, rfl, h, fun h => absurd h (by omega)⟩
  | N + 1, O, L, h => by
    cases h with
    | cons hr h' =>
      rename_i p₀ L₁
      obtain ⟨p₁, L', rfl, h'', hp₁⟩ := listRel_replicate_split N h'
      refine ⟨p₀, L', ?_, h'', fun _ => hr⟩
      by_cases hN : N = 0
      · subst hN; rfl
      · rw [(hp₁ (by omega)).unique hr]; rfl

/-- **The `dec` rule under the counted heap**: `dec x N` on a variable owning `N` references
    releases them (`N` calls of the emitted `pg_dec`; an object whose count reaches zero is freed,
    recursively over its fields). Afterwards the accessible variables `V'` are owned ones. -/
theorem sim_dec_cnt {sg8 sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
    (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) {sg16 : IntegerType.Signedness}
    (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩) {pa : LLVM.PointerType}
    (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    {R : RtCtx} {M : MemoryState} {U : List CEnt} {env : Compiler.Env} {ρ : IEnv} {O' V V' : List FVarId}
    {Tx : List Nat} {B : Nat} {x : FVarId} {N : Nat} {cc pp : Bool} {o : Option Nat}
    {k : Code .impure} {h : Purity.impure = .impure} {q : String}
    (hq : env.vars[x]? = some (q, .obj)) (hV' : ∀ y ∈ V', y ∈ O')
    {Q : RuntimeValue → MemoryState → Prop}
    (ihk : CTriple ctx T call (genCode env k) (CntPre R M U env ρ O' V' Tx (B + N)) Q) :
    CTriple ctx T call (genCode env (.dec x N cc pp o k h))
      (CntPre R M U env ρ (List.replicate N x ++ O') V Tx B) Q := by
  rw [genCode]
  refine CTriple.bind_var fun st hst => ?_
  obtain ⟨q', t⟩ := st
  rw [hq] at hst
  obtain ⟨rfl, rfl⟩ : q = q' ∧ RTy.obj = t := by simpa using hst
  refine CTriple.of_forall (ι := Nat × Regs × MemoryState)
    (Pi := fun i bs n r m => n = i.1 ∧ r = i.2.1 ∧ m = i.2.2 ∧
      CntPre R M U env ρ (List.replicate N x ++ O') V Tx B bs n r m)
    (Q := fun _ => Q) (fun _ => ?_)
    (fun bs n r m h => ⟨(n, r, m), ⟨rfl, rfl, rfl, h⟩, fun _ _ h => h⟩)
  rename_i i
  obtain ⟨n₀, regs₀, m₁⟩ := i
  let I : Nat → MemoryState → Prop := fun j m => ∃ L' p, (NamesBelow env n₀ ∧
      ListRel (VarAddr env regs₀) O' L' ∧ (0 < N → VarAddr env regs₀ x p)) ∧
    CMem U (VS R M env ρ regs₀) (List.replicate (N - j) p ++ L' ++ Tx) [] (B + j) m
  have hstep : ∀ j m rv, regs₀ q = some rv → j < N → I j m →
      OkOrFail (call (sym "pg_dec") #[rv] m) (fun r => (∃ v, r.2 = #[v]) ∧ I (j + 1) r.1) := by
    rintro j m rv hrv hj ⟨L', p, ⟨hnb, h1, hpx⟩, hmem⟩
    obtain ⟨q', hq', hr', hlt⟩ := hpx (by omega)
    rw [hq] at hq'; cases hq'
    rw [hrv] at hr'; cases hr'
    rw [show N - j = (N - (j + 1)) + 1 by omega, List.replicate_succ] at hmem
    exact (hmem.dec hT8 hT hT16 hTp fi hdec hfree hlt).mono fun r hr =>
      ⟨⟨_, hr.1⟩, L', p, ⟨hnb, h1, hpx⟩, hr.2⟩
  refine CTriple.bind (Q' := fun bs _ n regs m => n₀ ≤ n ∧ AgreeBelow n₀ regs₀ regs ∧ I N m)
    (fun bs => ?_) fun _ => ?_
  · rw [Std.Legacy.Range.forIn_eq_forIn_range']
    have hlen : (List.range' [:N].start [:N].size [:N].step).length = N := by
      simp [Std.Legacy.Range.size]
    have hloop := Triple.callLoopI (ctx := ctx) (T := T) (call := call) "pg_dec" q n₀ regs₀
      I (fun _ _ hI => by obtain ⟨_, _, ⟨hnb, -⟩, -⟩ := hI; exact hnb x q .obj hq)
      N hstep _ 0 (by rw [hlen]; omega)
    rw [hlen, Nat.zero_add] at hloop
    refine Triple.conseq hloop ?_ (fun _ _ _ _ h => h)
    rintro n regs m ⟨rfl, rfl, rfl, hnb, L, Bw, hO, hV, hmem⟩
    obtain ⟨p, L', rfl, hO', hpx⟩ := listRel_replicate_split N hO
    exact ⟨Nat.le_refl _, AgreeBelow.refl _ _, L', p, ⟨hnb, hO', hpx⟩, by
      simpa using hmem.setBw [] (fun _ h => by cases h)⟩
  · refine CTriple.conseq ihk ?_ (fun _ _ h => h)
    rintro bs n regs m ⟨hle, hag, L', p, ⟨hnb, h1, -⟩, hmem⟩
    obtain ⟨Bw', hV'r, hBw'⟩ := forall₂_sub h1 V' hV'
    rw [Nat.sub_self, List.replicate_zero, List.nil_append] at hmem
    refine ⟨hnb.mono hle, L', Bw', forall₂_imp h1 (fun _ _ h => h.mono hnb hag),
      forall₂_imp hV'r (fun _ _ h => h.mono hnb hag), ?_⟩
    exact (hmem.setBw Bw' fun q hq => .inl (List.mem_append_left _ (hBw' q hq))).imp
      fun m₀ hv => hv.mono hnb (Extends.refl _) hag

/-- **The `return` rule under the counted heap**: the only owned variable `x` is returned with its
    reference. -/
theorem sim_ret_cnt {R : RtCtx} {M : MemoryState} {U : List CEnt} {env : Compiler.Env} {ρ : IEnv} {V : List FVarId}
    {Tx : List Nat} {B : Nat} {x : FVarId} {q : String} {w : IVal} (hret : ctx.selfRet = .obj)
    (hq : env.vars[x]? = some (q, .obj)) (hx : ρ.find? x = some w) (hfc : IVal.FirstClass w) :
    CTriple ctx T call (genCode env (.return x)) (CntPre R M U env ρ [x] V Tx B)
      (CntPost R M U Tx B w) := by
  rw [genCode]
  refine CTriple.bind_var fun st hst => ?_
  obtain ⟨v, t⟩ := st
  rw [hq] at hst
  obtain ⟨rfl, rfl⟩ : q = v ∧ RTy.obj = t := by simpa using hst
  refine CTriple.bind_read ?_
  have hco : ∀ t' : RTy, coerce q t' t' = (pure q : GenM String) := by
    intro t'; cases t' <;> simp [coerce]
  rw [hret]
  simp only [hco, pure_bind]
  refine CTriple.conseq (CTriple.ret q _ (CntPost R M U Tx B w)) ?_ (fun _ _ h => h)
  rintro bs n regs m ⟨-, L, Bw, hO, -, hmem⟩
  cases hO with
  | cons hr hnil =>
    cases hnil
    rename_i p
    obtain ⟨q', hq', hrq, hlt⟩ := hr
    rw [hq] at hq'; cases hq'
    refine ⟨_, hrq, p, rfl, hlt, ?_⟩
    obtain ⟨m₀, D, G, hv, hinv, hvs, hch, hcl, hb, -⟩ := hmem
    obtain ⟨s, t, rv, hs, hr, hrel⟩ := hvs.1 x w hx hfc
    rw [hq] at hs; cases hs
    rw [hrq] at hr; cases hr
    simp only [List.singleton_append] at hb
    exact ⟨m₀, D, G, hv, hinv, ⟨hrel, hvs.2.1⟩, hch, hcl, by omega, fun _ h => by cases h⟩

/-! ## Reads of counted objects -/

/-- Bytes of a counted object past its six RC bytes avoid the RC bytes of every counted object. -/
theorem UDisj.rcAvoid {U : List CEnt} (h : UDisj U) {g : CEnt} (hg : g ∈ U) {b k : Nat}
    (h1 : g.a + 6 ≤ b) (h2 : b + k ≤ g.a + g.s) : ∀ c ∈ U.map CEnt.a, b + k ≤ c ∨ c + 6 ≤ b := by
  intro c hc
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
  by_cases hea : e.a = g.a
  · right; omega
  · have := (h.disj g hg e he (Ne.symm hea)).2
    have := h.size e he
    omega

/-- The byte `m_other` of a header. -/
theorem HeaderAt.other_byte {m : MemoryState} {p t o : Nat} (h : HeaderAt m p t o) :
    m.byte (UInt64.ofNat (p + 6)) = ⟨UInt8.ofNat o, 0⟩ := by
  obtain ⟨ht, ho, hw, -⟩ := h
  have := hw.2.2 6 (by simp)
  rw [this]
  simp only [leBytes_getElem]
  congr 1
  apply UInt8.toNat_inj.mp
  have e1 : ∀ n, (UInt8.ofNat n).toNat = n % 256 := fun n => UInt8.toNat_ofNat
  rw [e1, e1]
  simp only [headerWord]
  omega

/-- The number of object fields of a counted object, from the header of the view. -/
theorem CObj.len_eq {U : List CEnt} {D : List Nat} {m₀ m : MemoryState} (hv : CountViewD (U.map CEnt.a) D m₀ m)
    (hU : UDisj U) {g : CEnt} (hg : g ∈ U) {n : Nat} (hc : CObj m g n) {t o : Nat}
    (hh : HeaderAt m₀ g.a t o) : g.ws.length = o := by
  have hs := hc.size
  have hlt := hc.lt
  have h1 := hh.other_byte
  have h2 := hc.other.2 0 (by simp)
  rw [Nat.add_zero] at h2
  rw [hv.bytes (g.a + 6) (by omega) (fun c hc => by
    have := hU.rcAvoid hg (b := g.a + 6) (k := 1) (by omega) (by omega) c hc; omega), h2] at h1
  simp only [leBytes_getElem, Nat.mul_zero, Nat.pow_zero, Nat.div_one] at h1
  have h3 : (UInt8.ofNat g.ws.length).toNat = (UInt8.ofNat o).toNat := by
    have := congrArg MemoryByte.value h1; simp only at this; rw [this]
  have := hc.len
  have := hh.2.1
  have e1 : ∀ n, (UInt8.ofNat n).toNat = n % 256 := fun n => UInt8.toNat_ofNat
  rw [e1, e1] at h3
  omega

/-- The byte `m_tag` of a header. -/
theorem HeaderAt.tag_byte {m : MemoryState} {p t o : Nat} (h : HeaderAt m p t o) :
    m.byte (UInt64.ofNat (p + 7)) = ⟨UInt8.ofNat t, 0⟩ := by
  obtain ⟨ht, ho, hw, -⟩ := h
  have := hw.2.2 7 (by simp)
  rw [this]
  simp only [leBytes_getElem]
  congr 1
  apply UInt8.toNat_inj.mp
  have e1 : ∀ n, (UInt8.ofNat n).toNat = n % 256 := fun n => UInt8.toNat_ofNat
  rw [e1, e1]
  simp only [headerWord]
  omega

/-- The tag byte of a counted object (of either kind), from the header of the view. -/
theorem CAny.tag_of_header {U : List CEnt} {D : List Nat} {m₀ m : MemoryState}
    (hv : CountViewD (U.map CEnt.a) D m₀ m) (hU : UDisj U) {g : CEnt} (hg : g ∈ U) {n : Nat}
    (hc : CAny m g n) {t o : Nat} (hh : HeaderAt m₀ g.a t o) : BytesVal m (g.a + 7) 1 t := by
  have hs := hc.size
  have hlt := hc.lt
  have h1 := hh.tag_byte
  rw [hv.bytes (g.a + 7) (by omega) (fun c hc => by
    have := hU.rcAvoid hg (b := g.a + 7) (k := 1) (by omega) (by omega) c hc; omega)] at h1
  refine ⟨by have := hh.1; simpa using this, fun j hj => ?_⟩
  simp only [leBytes_length] at hj
  obtain rfl : j = 0 := by omega
  rw [Nat.add_zero, h1]
  simp [leBytes_getElem]

/-- **A counted object read as a constructor is a constructor object**: the header of the view
    has the constructor's tag, below `245`, so the counted object is not a closure. -/
theorem CAny.cObj_of_header {U : List CEnt} {D : List Nat} {m₀ m : MemoryState}
    (hv : CountViewD (U.map CEnt.a) D m₀ m) (hU : UDisj U) {g : CEnt} (hg : g ∈ U) {n : Nat}
    (hc : CAny m g n) {t o : Nat} (hh : HeaderAt m₀ g.a t o) (ht : t < 245) : CObj m g n :=
  hc.cObj_of_tag (hc.tag_of_header hv hU hg hh) (by omega)


theorem listRel_imp_mem {α β : Type} {r r' : α → β → Prop} {O : List α} {L : List β}
    (h : ListRel r O L) (hi : ∀ x ∈ O, ∀ p, r x p → r' x p) : ListRel r' O L := by
  induction h with
  | nil => exact .nil
  | cons hr _ ih =>
    exact .cons (hi _ List.mem_cons_self _ hr) (ih fun x hx p h => hi x (List.mem_cons_of_mem _ hx) p h)

theorem VarAddr.let {env : Compiler.Env} {regs regs' : Regs} {n : Nat} {z y : FVarId} {p : Nat}
    {r : String} {bt : RTy} (h : VarAddr env regs z p) (hzy : z ≠ y) (hn : NamesBelow env n)
    (ha : AgreeBelow n regs regs') :
    VarAddr { env with vars := env.vars.insert y (r, bt) } regs' z p := by
  obtain ⟨q, h1, h2, h3⟩ := h.mono hn ha
  refine ⟨q, ?_, h2, h3⟩
  simp only [Std.HashMap.getElem?_insert]
  have : (y == z) = false := by simpa using Ne.symm hzy
  rw [this]; exact h1

/-- **The projection rule under the counted heap**: `let y := oproj i x` on an accessible `x`
    bound to a constructor value: the field is read from the live counted object of `x`, and `y`
    is accessible (borrowed) with the address of the field, a reference held by that object. -/
theorem sim_oproj_cnt {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa)
    {R : RtCtx} [NoKinds R] {M : MemoryState} {U : List CEnt} {env : Compiler.Env} {ρ : IEnv} {O V : List FVarId} {Tx : List Nat}
    {B : Nat} {d : LetDecl .impure} {k : Code .impure} {i : Nat} {x : FVarId} {q : String}
    {ci : CtorInfo} {objs : List IVal} {sc : List (Nat × Nat)} {w : IVal}
    (hval : d.value = .oproj i x) (hty : rtyOf d.type = .ok .obj)
    (hq : env.vars[x]? = some (q, .obj)) (hx : ρ.find? x = some (.ctor ci objs sc))
    (htag : ci.cidx < 245)
    (hw : objs[i]? = some w) (hfc : IVal.FirstClass w) (hacc : x ∈ O ∨ x ∈ V)
    (hyO : d.fvarId ∉ O) (hyV : d.fvarId ∉ V)
    {Q : RuntimeValue → MemoryState → Prop}
    (ihk : ∀ r, CTriple ctx T call
      (genCode { env with vars := env.vars.insert d.fvarId (r, .obj) } k)
      (CntPre R M U { env with vars := env.vars.insert d.fvarId (r, .obj) } ((d.fvarId, w) :: ρ) O
        (d.fvarId :: V) Tx B) Q) :
    CTriple ctx T call (genCode env (.let d k)) (CntPre R M U env ρ O V Tx B) Q := by
  rw [genCode]
  refine CTriple.bind_read ?_
  dsimp only
  split
  · rename_i f args hfa x' loop heq
    simp only [Prod.mk.injEq] at heq
    rw [hval] at heq; exact absurd heq.1 (by simp)
  · simp only [rty, hty, pure_bind]
    refine CTriple.of_forall (ι := Nat × Regs × MemoryState)
      (Pi := fun i bs n r m => n = i.1 ∧ r = i.2.1 ∧ m = i.2.2 ∧ CntPre R M U env ρ O V Tx B bs n r m)
      (Q := fun _ => Q) (fun i => ?_)
      (fun bs n r m h => ⟨(n, r, m), ⟨rfl, rfl, rfl, h⟩, fun _ _ h => h⟩)
    obtain ⟨n₀, regs₀, m₁⟩ := i
    -- the facts of the start state: `x` at a live counted object `g`, its field `i` is `g.ws[i]`
    let Fx : Prop := ∃ (g : CEnt) (hi : i < g.ws.length), VarAddr env regs₀ x g.a ∧
      PtrAt m₁ (g.a + ctorObjOff i) g.ws[i] ∧ CntPre R M U env ρ O V Tx B [] n₀ regs₀ m₁ ∧
      ∃ m₀ D G L Bw, g ∈ G ∧ ListRel (VarAddr env regs₀) O L ∧ ListRel (VarAddr env regs₀) V Bw ∧
        CountViewD (U.map CEnt.a) D m₀ m₁ ∧ HeapInv m₀ ∧ VS R M env ρ regs₀ m₀ ∧
        CHeap U m₁ G (L ++ Tx) ∧ CClosed G (L ++ Tx) ∧ total G (L ++ Tx) + B < 2 ^ 32 ∧
        (∀ p ∈ Bw, p % 2 = 1 ∨ p ∈ (L ++ Tx) ++ G.flatMap CEnt.ws) ∧ RObj R m₀ w g.ws[i]
    let Qin : String → Nat → Regs → MemoryState → Prop := fun r n regs m => n₀ ≤ n ∧ OldName n r ∧
      AgreeBelow n₀ regs₀ regs ∧ m = m₁ ∧ ∃ (g : CEnt) (hi : i < g.ws.length),
        regs r = some (.addr (.val ⟨UInt64.ofNat g.ws[i]⟩)) ∧ g.ws[i] < 2 ^ 64 ∧
        ∃ m₀ D G L Bw, g ∈ G ∧ ListRel (VarAddr env regs₀) O L ∧ ListRel (VarAddr env regs₀) V Bw ∧
          CountViewD (U.map CEnt.a) D m₀ m₁ ∧ HeapInv m₀ ∧ VS R M env ρ regs₀ m₀ ∧
          CHeap U m₁ G (L ++ Tx) ∧ CClosed G (L ++ Tx) ∧ total G (L ++ Tx) + B < 2 ^ 32 ∧
          (∀ p ∈ Bw, p % 2 = 1 ∨ p ∈ (L ++ Tx) ++ G.flatMap CEnt.ws) ∧ RObj R m₀ w g.ws[i] ∧
          NamesBelow env n₀
    refine CTriple.bind (Q' := fun bs r n regs m => Qin r n regs m) (fun bs => ?_) fun r => ?_
    · rw [hval]
      simp only [genLet, coerce]
      refine Triple.conseq (Triple.bind (Triple.var env x _) fun st =>
        Triple.bind (loadAt_spec (by unfold ctorObjOff; omega) _) fun r => Triple.pure r Qin) ?_
        (fun _ _ _ _ h => h)
      rintro n regs m ⟨rfl, rfl, rfl, hnb, L, Bw, hO, hV, m₀, D, G, hv, hinv, hvs, hch, hcl, hb, hBw⟩
      -- the address of `x`
      obtain ⟨p, hpref, hpx⟩ : ∃ p, (p ∈ L ++ Tx ∨ p ∈ Bw) ∧ VarAddr env regs x p := by
        rcases hacc with hxa | hxa
        · obtain ⟨p, hp, hr⟩ := forall₂_mem hO hxa; exact ⟨p, .inl (List.mem_append_left _ hp), hr⟩
        · obtain ⟨p, hp, hr⟩ := forall₂_mem hV hxa; exact ⟨p, .inr hp, hr⟩
      intro st hst
      rw [hq] at hst; cases hst
      obtain ⟨q', hq', hrq, hplt⟩ := hpx
      rw [hq] at hq'; cases hq'
      obtain ⟨s', t', rv₀, hs', hr₀, hrel₀⟩ := hvs.1 x _ hx trivial
      rw [hq] at hs'; cases hs'
      rw [hrq] at hr₀; cases hr₀
      have hP : (⟨UInt64.ofNat p⟩ : Pointer).address.toNat = p :=
        UInt64.toNat_ofNat_of_lt (show p < 2 ^ 64 from hplt)
      have hrel' : RObj R m₀ (.ctor ci objs sc) p := by
        have h0 : RObj R m₀ (.ctor ci objs sc) (⟨UInt64.ofNat p⟩ : Pointer).address.toNat := hrel₀
        rwa [hP] at h0
      have hiobjs : i < objs.length := (List.getElem?_eq_some_iff.mp hw).1
      obtain ⟨hhdr, -, hlen, -, -⟩ : HeaderAt m₀ p ci.cidx ci.size ∧
          HeapHolds m₀ p (ctorBytes ci.size ci.usize ci.ssize) ∧ objs.length = ci.size ∧
          RFields R m₀ objs (p + ctorObjOff 0) ∧ ScalarsAt R m₀ p ci sc := by
        rw [RObj_ctorN] at hrel'
        rcases hrel' with ⟨-, -, -, hos, -⟩ | ⟨h1, h2, h3, h4, h5, -⟩
        · rw [hos] at hiobjs; simp at hiobjs
        · exact ⟨h1, h2, h3, h4, h5⟩
      have heven : p % 2 = 0 := hhdr.2.2.2
      have hpG : p ∈ G.map CEnt.a := by
        have h1 : p % 2 = 1 ∨ p ∈ (L ++ Tx) ++ G.flatMap CEnt.ws := by
          rcases hpref with h | h
          · exact .inr (List.mem_append_left _ h)
          · exact hBw p h
        rcases h1 with h | h
        · omega
        · rcases hcl p h with h' | h'
          · omega
          · exact h'
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hpG
      have hgU := hch.sub g hg
      have hc := (hch.obj g hg).cObj_of_header hv hch.udisj hgU hhdr htag
      have hgl := hc.len_eq hv hch.udisj hgU hhdr
      have hi : i < g.ws.length := by rw [hgl, ← hlen]; exact hiobjs
      have hgs := hc.size
      have hglt := hc.lt
      have hlen256 := hc.len
      have hfld : PtrAt m (g.a + ctorObjOff i) g.ws[i] := by
        have h8 := hc.obj.scalarAt (b := g.a + 8 + 8 * i) (k := 8) (by omega) (by omega) (hc.fields i hi)
        unfold ctorObjOff
        rwa [show g.a + (8 + 8 * i) = g.a + 8 + 8 * i by omega]
      obtain ⟨P', hP', q'', hq'', hrw⟩ := field_of_rv hrel₀ hw
      cases hP'
      rw [hP] at hq''
      have hq''m := hv.ptrAt hq'' (hch.udisj.rcAvoid hgU (by unfold ctorObjOff; omega)
        (by unfold ctorObjOff; omega)) (by simpa using hfld.2.1)
      have heq := hq''m.unique hfld
      subst heq
      refine ⟨⟨UInt64.ofNat g.a⟩, hrq, ?_⟩
      rw [gepPtr_eq (by rw [hP]; unfold ctorObjOff; omega), hP,
        llvmLoad_ptr_of_wordAt hfld (by unfold ctorObjOff; omega) hTp]
      refine OkOrFail.ok ⟨by omega, oldName_new digitFree_v, ?_, rfl, g, hi, ?_, ?_, m₀, D, G, L, Bw,
        hg, hO, hV, hv, hinv, hvs, hch, hcl, hb, hBw, hrw, hnb⟩
      · exact (AgreeBelow.set digitFree_a (Nat.le_refl _) _).trans (AgreeBelow.set digitFree_v (by omega) _)
      · rw [Regs.set_same]
      · have := (hc.fields i hi).1; simpa using this
    · rw [hval]
      refine CTriple.conseq (ihk r) ?_ (fun _ _ h => h)
      rintro bs n regs m ⟨hle, hold, hag, rfl, g, hi, hr, hwlt, m₀, D, G, L, Bw, hg, hO, hV, hv, hinv,
        hvs, hch, hcl, hb, hBw, hrw, hnb⟩
      have hyO' : ∀ z ∈ O, z ≠ d.fvarId := fun z hz h => hyO (h ▸ hz)
      have hyV' : ∀ z ∈ V, z ≠ d.fvarId := fun z hz h => hyV (h ▸ hz)
      have hrel : Rv R m₀ .obj w (.addr (.val ⟨UInt64.ofNat g.ws[i]⟩)) := by
        change RObj R m₀ w (UInt64.ofNat g.ws[i]).toNat
        have e : (UInt64.ofNat g.ws[i]).toNat = g.ws[i] := UInt64.toNat_ofNat_of_lt (show g.ws[i] < 2 ^ 64 from hwlt)
        rw [e]; exact hrw
      refine ⟨namesBelow_let hnb hle hold, L, g.ws[i] :: Bw,
        listRel_imp_mem hO fun z hz p h => h.let (hyO' z hz) hnb hag,
        .cons ⟨r, by simp [Std.HashMap.getElem?_insert], hr, hwlt⟩
          (listRel_imp_mem hV fun z hz p h => h.let (hyV' z hz) hnb hag),
        m₀, D, G, hv, hinv, ⟨varState_let hvs.1 hnb (Extends.refl _) hag hr hrel, hvs.2⟩, hch, hcl, hb,
        ?_⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact .inr (List.mem_append_right _ (List.mem_flatMap.mpr ⟨g, hg, List.getElem_mem hi⟩))
      · exact hBw p hp

/-- **The `cases` rule under the counted heap** (a discriminant bound to a constructor value): the
    tag is read from the live counted object (or the box), and the selected alternative continues
    under the invariant. -/
theorem sim_cases_cnt {sg8 : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
    {R : RtCtx} [NoKinds R] {M : MemoryState} {U : List CEnt} {env : Compiler.Env} {ρ : IEnv} {O V : List FVarId} {Tx : List Nat}
    {B : Nat} {cs : Cases .impure} {q : String} {ci : CtorInfo} {os : List IVal}
    {sc : List (Nat × Nat)} {code₀ : Code .impure}
    (hq : env.vars[cs.discr]? = some (q, .obj)) (hx : ρ.find? cs.discr = some (.ctor ci os sc))
    (hw : ∀ (j k : Nat), (cs.alts[j]?.bind ctorTag?) = some k → k < 2 ^ 64)
    (halt : altForTag cs.alts.toList ci.cidx = some code₀) (hacc : cs.discr ∈ O ∨ cs.discr ∈ V)
    {Q : RuntimeValue → MemoryState → Prop}
    (halts : ∀ (j : Nat) (h : j < cs.alts.size),
      CTriple ctx T call (genCode env cs.alts[j].getCode)
        (fun bs n regs m => CntPre R M U env ρ O V Tx B bs n regs m ∧ cs.alts[j].getCode = code₀) Q) :
    CTriple ctx T call (genCode env (.cases cs)) (CntPre R M U env ρ O V Tx B) Q := by
  rw [genCode_cases]
  refine CTriple.bind_var fun st hst => ?_
  obtain ⟨p, t⟩ := st
  rw [hq] at hst
  obtain ⟨rfl, rfl⟩ : q = p ∧ RTy.obj = t := by simpa using hst
  refine CTriple.conseq (objCases_spec (fun c => genCode env c) cs q hw
    (fun code bs n regs m => CntPre R M U env ρ O V Tx B bs n regs m ∧ code = code₀) Q
    halts hT8) ?_ (fun _ _ h => h)
  rintro bs n regs m hpre
  obtain ⟨hnb, hinvC⟩ := id hpre
  obtain ⟨L, Bw, hO, hV, m₀, D, G, hv, hinv, hvs, hch, hcl, hb, hBw⟩ := id hinvC
  obtain ⟨a, hpref, hpx⟩ : ∃ a, (a ∈ L ++ Tx ∨ a ∈ Bw) ∧ VarAddr env regs cs.discr a := by
    rcases hacc with hxa | hxa
    · obtain ⟨p, hp, hr⟩ := forall₂_mem hO hxa; exact ⟨p, .inl (List.mem_append_left _ hp), hr⟩
    · obtain ⟨p, hp, hr⟩ := forall₂_mem hV hxa; exact ⟨p, .inr hp, hr⟩
  obtain ⟨q', hq', hrq, halt'⟩ := hpx
  rw [hq] at hq'; cases hq'
  obtain ⟨s, t', rv, hs, hr, hrel⟩ := hvs.1 cs.discr _ hx trivial
  rw [hq] at hs; cases hs
  rw [hrq] at hr; cases hr
  have hP : (⟨UInt64.ofNat a⟩ : Pointer).address.toNat = a :=
    UInt64.toNat_ofNat_of_lt (show a < 2 ^ 64 from halt')
  have htag₀ := tagAt_of_rv hinv hrel
  rw [hP] at htag₀
  have htag : TagAt m a ci.cidx := by
    rcases htag₀ with h | ⟨h2, h0, hs⟩
    · exact .inl h
    · have haG : a ∈ G.map CEnt.a := by
        have h1 : a % 2 = 1 ∨ a ∈ (L ++ Tx) ++ G.flatMap CEnt.ws := by
          rcases hpref with h | h
          · exact .inr (List.mem_append_left _ h)
          · exact hBw a h
        rcases h1 with h | h
        · omega
        · rcases hcl a h with h' | h'
          · omega
          · exact h'
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp haG
      have hc := hch.obj g hg
      have hgs := hc.size
      obtain ⟨o, hoi, hl, hf, hob, hos, holt⟩ := hc.obj
      refine .inr ⟨h2, h0, hv.scalarAt hs (hch.udisj.rcAvoid (hch.sub g hg) (by omega) (by omega))
        ⟨o, Array.mem_of_getElem? hoi, hl, hf, by omega, by omega, by omega⟩⟩
  refine ⟨⟨UInt64.ofNat a⟩, hrq, hnb _ _ _ hq, ci.cidx, by rw [hP]; exact htag, code₀, halt,
    fun n' regs' hn' hag => ⟨⟨hnb.mono hn', hinvC.mono hnb hag⟩, rfl⟩⟩

/-! ## Permutations of the owned variables -/

theorem listRel_perm {α β : Type} {r : α → β → Prop} {O O' : List α} {L : List β}
    (h : ListRel r O L) (hp : O.Perm O') : ∃ L', ListRel r O' L' ∧ L.Perm L' := by
  induction hp generalizing L with
  | nil => cases h; exact ⟨[], .nil, .nil⟩
  | cons x _ ih =>
    cases h with
    | cons hr h' => obtain ⟨L', h1, h2⟩ := ih h'; exact ⟨_, .cons hr h1, h2.cons _⟩
  | swap x y l =>
    cases h with
    | cons hr h' => cases h' with
      | cons hr' h'' => exact ⟨_, .cons hr' (.cons hr h''), .swap _ _ _⟩
  | trans _ _ ih1 ih2 =>
    obtain ⟨L₁, h1, p1⟩ := ih1 h
    obtain ⟨L₂, h2, p2⟩ := ih2 h1
    exact ⟨L₂, h2, p1.trans p2⟩

theorem CHeap.perm {U G : List CEnt} {m : MemoryState} {Tk Tk' : List Nat} (h : CHeap U m G Tk)
    (hp : Tk.Perm Tk') : CHeap U m G Tk' := by
  have hr : ∀ c, refs G Tk' c = refs G Tk c := fun c => by simp [refs, hp.count_eq]
  refine ⟨h.udisj, h.sub, h.nodup, fun e he => by rw [hr]; exact h.obj e he, fun p hq => ?_, h.uobj⟩
  refine h.valid p ?_
  rcases List.mem_append.mp hq with hq | hq
  · exact List.mem_append_left _ (hp.mem_iff.mpr hq)
  · exact List.mem_append_right _ hq

theorem CMem.perm {U : List CEnt} {P : MemoryState → Prop} {Tk Tk' Bw : List Nat} {B : Nat}
    {m : MemoryState} (h : CMem U P Tk Bw B m) (hp : Tk.Perm Tk') : CMem U P Tk' Bw B m := by
  obtain ⟨m₀, D, G, hv, hinv, hP, hch, hcl, hb, hBw⟩ := h
  have hmem : ∀ p, p ∈ Tk' ++ G.flatMap CEnt.ws → p ∈ Tk ++ G.flatMap CEnt.ws := fun p hq => by
    rcases List.mem_append.mp hq with hq | hq
    · exact List.mem_append_left _ (hp.mem_iff.mpr hq)
    · exact List.mem_append_right _ hq
  refine ⟨m₀, D, G, hv, hinv, hP, hch.perm hp, fun p hq => hcl p (hmem p hq), ?_, fun p hq => ?_⟩
  · simp only [total] at hb ⊢; rw [← hp.length_eq]; exact hb
  · rcases hBw p hq with h1 | h1
    · exact .inl h1
    · rcases List.mem_append.mp h1 with h1 | h1
      · exact .inr (List.mem_append_left _ (hp.mem_iff.mp h1))
      · exact .inr (List.mem_append_right _ h1)

theorem CntInv.perm {R : RtCtx} {M : MemoryState} {U : List CEnt} {env : Compiler.Env} {ρ : IEnv} {O O' V : List FVarId}
    {Tx : List Nat} {B : Nat} {regs : Regs} {m : MemoryState} (h : CntInv R M U env ρ O V Tx B regs m)
    (hp : O.Perm O') : CntInv R M U env ρ O' V Tx B regs m := by
  obtain ⟨L, Bw, hO, hV, hmem⟩ := h
  obtain ⟨L', hO', hL⟩ := listRel_perm hO hp
  exact ⟨L', Bw, hO', hV, hmem.perm (hL.append_right Tx)⟩

/-! ## The ownership simulation for a fragment -/

/-- The pre-condition with the universe of counted objects existential (an allocation adds to
    it). -/
def CntPreE (R : RtCtx) (M : MemoryState) (env : Compiler.Env) (ρ : IEnv) (O V : List FVarId)
    (Tx : List Nat) (B : Nat) : List MBlock → Nat → Regs → MemoryState → Prop :=
  fun bs n regs m => ∃ U, CntPre R M U env ρ O V Tx B bs n regs m

/-- The post-condition with the universe of counted objects existential. -/
def CntPostE (R : RtCtx) (M : MemoryState) (Tx : List Nat) (Bk : Nat) (w : IVal) :
    RuntimeValue → MemoryState → Prop :=
  fun rv m => ∃ U, CntPost R M U Tx Bk w rv m

theorem CTriple.liftU {g : GenM Unit} {R : RtCtx} {M : MemoryState} {env : Compiler.Env} {ρ : IEnv}
    {O V : List FVarId} {Tx : List Nat} {B : Nat} {Q : RuntimeValue → MemoryState → Prop}
    (h : ∀ U, CTriple ctx T call g (CntPre R M U env ρ O V Tx B) Q) :
    CTriple ctx T call g (CntPreE R M env ρ O V Tx B) Q :=
  CTriple.of_forall (ι := List CEnt) (Pi := fun U => CntPre R M U env ρ O V Tx B) (Q := fun _ => Q) h
    (fun _ _ _ _ ⟨U, hU⟩ => ⟨U, hU, fun _ _ h => h⟩)

/-- **The fragment of the ownership simulation under the counted heap**, with static premises
    only: `return` of the only owned variable, `inc` and `dec` (freeing at zero), projections
    (borrowed until `inc`), `cases` on constructor values, and permutations of the owned list `O`.
    `V`: the accessible borrowed variables; `B`: the budget of increments. -/
inductive RCFragC (R : RtCtx) (Tx : List Nat) :
    Compiler.Env → IEnv → List FVarId → List FVarId → Nat → Code .impure → Prop
  | ret (env : Compiler.Env) (ρ : IEnv) (V : List FVarId) (B : Nat) (x : FVarId) (q : String)
      (w : IVal) : env.vars[x]? = some (q, .obj) → ρ.find? x = some w → IVal.FirstClass w →
      RCFragC R Tx env ρ [x] V B (.return x)
  | inc (env : Compiler.Env) (ρ : IEnv) (O V : List FVarId) (B : Nat) (x : FVarId) (N : Nat)
      (cc pp : Bool) (k : Code .impure) (h : Purity.impure = .impure) (q : String) :
      env.vars[x]? = some (q, .obj) → (x ∈ O ∨ x ∈ V) → N ≤ B → (!cc && pp) = false →
      RCFragC R Tx env ρ (List.replicate N x ++ O) V (B - N) k →
      RCFragC R Tx env ρ O V B (.inc x N cc pp k h)
  | dec (env : Compiler.Env) (ρ : IEnv) (O' V V' : List FVarId) (B : Nat) (x : FVarId) (N : Nat)
      (cc pp : Bool) (o : Option Nat) (k : Code .impure) (h : Purity.impure = .impure) (q : String) :
      env.vars[x]? = some (q, .obj) → (∀ y ∈ V', y ∈ O') → RCFragC R Tx env ρ O' V' (B + N) k →
      RCFragC R Tx env ρ (List.replicate N x ++ O') V B (.dec x N cc pp o k h)
  | oproj (env : Compiler.Env) (ρ : IEnv) (O V : List FVarId) (B : Nat) (d : LetDecl .impure)
      (k : Code .impure) (i : Nat) (x : FVarId) (q : String) (ci : CtorInfo) (objs : List IVal)
      (sc : List (Nat × Nat)) (w : IVal) :
      d.value = .oproj i x → rtyOf d.type = .ok .obj → env.vars[x]? = some (q, .obj) →
      ρ.find? x = some (.ctor ci objs sc) → ci.cidx < 245 → objs[i]? = some w → IVal.FirstClass w →
      (x ∈ O ∨ x ∈ V) → d.fvarId ∉ O → d.fvarId ∉ V →
      (∀ r, RCFragC R Tx { env with vars := env.vars.insert d.fvarId (r, .obj) }
        ((d.fvarId, w) :: ρ) O (d.fvarId :: V) B k) →
      RCFragC R Tx env ρ O V B (.let d k)
  | cases (env : Compiler.Env) (ρ : IEnv) (O V : List FVarId) (B : Nat) (cs : Cases .impure)
      (q : String) (ci : CtorInfo) (os : List IVal) (sc : List (Nat × Nat)) (code₀ : Code .impure) :
      env.vars[cs.discr]? = some (q, .obj) → ρ.find? cs.discr = some (.ctor ci os sc) →
      (∀ (j k : Nat), (cs.alts[j]?.bind ctorTag?) = some k → k < 2 ^ 64) →
      altForTag cs.alts.toList ci.cidx = some code₀ → (cs.discr ∈ O ∨ cs.discr ∈ V) →
      (∀ (j : Nat) (h : j < cs.alts.size), RCFragC R Tx env ρ O V B cs.alts[j].getCode) →
      RCFragC R Tx env ρ O V B (.cases cs)
  | perm (env : Compiler.Env) (ρ : IEnv) (O O' V : List FVarId) (B : Nat) (c : Code .impure) :
      O.Perm O' → RCFragC R Tx env ρ O' V B c → RCFragC R Tx env ρ O V B c

/-- **The ownership simulation under the counted heap for the fragment `RCFragC`**: from a state
    with the invariant (`CntPre`), the compiled code returns an address related on the view to the
    λpure result of the code, holding one reference, with the callers' references `Tx` and the
    counting invariant (counts equal references; the objects whose count reached zero freed). -/
theorem sim_frag_cnt {sg8 sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
    (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) {sg16 : IntegerType.Signedness}
    (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩) {pa : LLVM.PointerType}
    (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hinc : ∀ args m, call (sym "pg_inc") args m = runFuncCFG T call (fi + 4) incFnLit args m)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    (hret : ctx.selfRet = .obj) {R : RtCtx} [NoKinds R] {Pg : IProg} {Tx : List Nat} {M : MemoryState} :
    ∀ {env : Compiler.Env} {ρ : IEnv} {O V : List FVarId} {B : Nat} {c : Code .impure},
      RCFragC R Tx env ρ O V B c → ∀ Bk,
      CTriple ctx T call (genCode env c) (CntPreE R M env ρ O V Tx (B + Bk))
        (fun rv m => ∃ w, (∃ kf, evalCode Pg kf ρ c = .ok w) ∧ CntPostE R M Tx Bk w rv m) := by
  intro env ρ O V B c hc
  induction hc with
  | ret env ρ V B x q w hq hx hfc =>
    intro Bk
    exact CTriple.liftU fun U => CTriple.conseq (sim_ret_cnt (U := U) (V := V) (B := B + Bk) hret hq hx hfc)
      (fun _ _ _ _ h => h) (fun rv m h => ⟨w, ⟨1, by simp [evalCode, hx, Res.ofOption]⟩, U,
        h.budget (by omega)⟩)
  | inc env ρ O V B x N cc pp k h q hq hacc hN hm _ ih =>
    intro Bk
    have e : B + Bk - N = B - N + Bk := by omega
    refine CTriple.liftU fun U => sim_inc_cnt hT fi hinc hq hacc (by omega : N ≤ B + Bk) hm ?_
    rw [e]
    refine CTriple.conseq (ih Bk) (fun _ _ _ _ h => ⟨U, h⟩) ?_
    rintro rv m ⟨w, ⟨kf, hkf⟩, hpost⟩
    exact ⟨w, ⟨kf + 1, by simp only [evalCode]; exact hkf⟩, hpost⟩
  | dec env ρ O' V V' B x N cc pp o k h q hq hV' _ ih =>
    intro Bk
    have e : B + Bk + N = B + N + Bk := by omega
    refine CTriple.liftU fun U => sim_dec_cnt hT8 hT hT16 hTp fi hdec hfree (V := V) hq hV' ?_
    rw [e]
    refine CTriple.conseq (ih Bk) (fun _ _ _ _ h => ⟨U, h⟩) ?_
    rintro rv m ⟨w, ⟨kf, hkf⟩, hpost⟩
    exact ⟨w, ⟨kf + 1, by simp only [evalCode]; exact hkf⟩, hpost⟩
  | oproj env ρ O V B d k i x q ci objs sc w' hval hty hq hx htag hw hfc hacc hyO hyV _ ih =>
    intro Bk
    refine CTriple.liftU fun U => sim_oproj_cnt hTp hval hty hq hx htag hw hfc hacc hyO hyV fun r =>
      CTriple.conseq (ih r Bk) (fun _ _ _ _ h => ⟨U, h⟩) ?_
    rintro rv m ⟨w, ⟨kf, hkf⟩, hpost⟩
    refine ⟨w, ⟨kf + 2, ?_⟩, hpost⟩
    have hl : evalLet Pg (kf + 1) ρ d.value = .ok w' := by
      rw [hval]; simp [evalLet, hx, hw, Res.ofOption]
    have hk' := evalCode_mono Pg hkf (by simp) (Nat.le_succ kf)
    simp only [evalCode, hl]
    exact hk'
  | cases env ρ O V B cs q ci os sc code₀ hq hx hw halt hacc _ ih =>
    intro Bk
    refine CTriple.liftU fun U => sim_cases_cnt hT8 hq hx hw halt hacc fun j hj =>
      CTriple.conseq (CTriple.frameStatic (cs.alts[j].getCode = code₀) (ih j hj Bk))
        (fun _ _ _ _ h => ⟨⟨U, h.1⟩, h.2⟩) ?_
    rintro rv m ⟨⟨w, ⟨kf, hkf⟩, hpost⟩, he⟩
    rw [he] at hkf
    exact ⟨w, ⟨kf + 1, by simp [evalCode, hx, tagOf, halt, hkf]⟩, hpost⟩
  | perm env ρ O O' V B c hp _ ih =>
    intro Bk
    exact CTriple.conseq (ih Bk) (fun _ _ _ _ ⟨U, hnb, hinv⟩ => ⟨U, hnb, hinv.perm hp⟩) (fun _ _ h => h)

/-- **`RCFragC` is inhabited by the code of the pass for a field read** of an owned object
    (`let y := x.0; inc y; dec x; return y`, `RC.mkInc`, `RC.mkDec`): the projection borrows `y`,
    the increment makes `y` owned, the permutation puts `x` first, the decrement of `x` releases
    its reference (and frees its object when that was the last one), and `y` is returned. -/
theorem rcFragC_proj {R : RtCtx} {Tx : List Nat} {env : Compiler.Env} {ρ : IEnv}
    {x : FVarId} {q : String} {d : LetDecl .impure} {ci : CtorInfo} {objs : List IVal}
    {sc : List (Nat × Nat)} {w : IVal} (hval : d.value = .oproj 0 x) (hty : rtyOf d.type = .ok .obj)
    (hq : env.vars[x]? = some (q, .obj)) (hx : ρ.find? x = some (.ctor ci objs sc)) (htag : ci.cidx < 245)
    (hw : objs[0]? = some w) (hfc : IVal.FirstClass w) (hyx : d.fvarId ≠ x) {B : Nat} (hB : 1 ≤ B) :
    RCFragC R Tx env ρ [x] [] B
      (.let d (RC.mkInc d.fvarId 1 (RC.mkDec x (.return d.fvarId)))) := by
  refine .oproj env ρ [x] [] B d _ 0 x q ci objs sc w hval hty hq hx htag hw hfc (.inl List.mem_cons_self)
    (by simpa using hyx) (by simp) fun r => ?_
  have hy : ({ env with vars := env.vars.insert d.fvarId (r, .obj) } : Compiler.Env).vars[d.fvarId]? =
      some (r, .obj) := by simp
  have hx' : ({ env with vars := env.vars.insert d.fvarId (r, .obj) } : Compiler.Env).vars[x]? =
      some (q, .obj) := by
    simp only [Std.HashMap.getElem?_insert]
    have : (d.fvarId == x) = false := by simpa using hyx
    rw [this]; exact hq
  refine .inc _ _ [x] [d.fvarId] B d.fvarId 1 true false _ rfl r hy (.inr List.mem_cons_self) hB rfl ?_
  refine .perm _ _ _ [x, d.fvarId] _ _ _ (.swap _ _ _) ?_
  refine .dec _ _ [d.fvarId] _ [d.fvarId] _ x 1 true false none _ rfl q hx' (fun y hy => hy) ?_
  refine .ret _ _ _ _ d.fvarId r w hy ?_ hfc
  simp [IEnv.find?_cons]

/-- **The pass's output for a field read** of an owned object: `rcCode` turns
    `let y := x.i; return y` (with `x` owned) into `let y := x.i; inc y; dec x; return y`, the code
    of `rcFragC_proj`. -/
theorem rcCode_proj (C : RC.Ctx) (hjps : C.jps = []) {x : FVarId} {d : LetDecl .impure} {i : Nat}
    (hval : d.value = .oproj i x) (hyx : d.fvarId ≠ x) (hy : C.isObj d.fvarId = true) :
    RC.rcCode C [x] (.let d (.return d.fvarId)) =
      .let d (RC.mkInc d.fvarId 1 (RC.mkDec x (.return d.fvarId))) := by
  have hxy : (x == d.fvarId) = false := by simpa using Ne.symm hyx
  have hyx' : (d.fvarId == x) = false := by simpa using hyx
  simp [RC.rcCode, RC.live, RC.fv, RC.consumed, RC.settle, RC.decs, RC.incs, RC.count, hval, hy,
    hxy, RC.mkInc, RC.mkDec, List.filter, List.countP, List.countP.go, RC.initAfter, RC.initHdr]

/-- **The ownership simulation applies to the pass's output** for a field read of an owned object:
    the compiled code of `rcCode C [x] (let y := x.0; return y)` returns, from the counted-heap
    invariant with `x` owned, an address related to the λpure result holding one reference, with
    the counting invariant (`x`'s object freed when `x` held its last reference). -/
theorem sim_rcCode_proj {sg8 sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
    (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) {sg16 : IntegerType.Signedness}
    (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩) {pa : LLVM.PointerType}
    (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hinc : ∀ args m, call (sym "pg_inc") args m = runFuncCFG T call (fi + 4) incFnLit args m)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    (hret : ctx.selfRet = .obj) {R : RtCtx} [NoKinds R] {Pg : IProg} {Tx : List Nat} {M : MemoryState}
    (C : RC.Ctx) (hjps : C.jps = []) {env : Compiler.Env} {ρ : IEnv} {x : FVarId} {q : String}
    {d : LetDecl .impure} {ci : CtorInfo} {objs : List IVal} {sc : List (Nat × Nat)} {w : IVal}
    (hval : d.value = .oproj 0 x) (hty : rtyOf d.type = .ok .obj) (hy : C.isObj d.fvarId = true)
    (hq : env.vars[x]? = some (q, .obj)) (hx : ρ.find? x = some (.ctor ci objs sc)) (htag : ci.cidx < 245)
    (hw : objs[0]? = some w) (hfc : IVal.FirstClass w) (hyx : d.fvarId ≠ x) {B : Nat} (hB : 1 ≤ B) :
    CTriple ctx T call (genCode env (RC.rcCode C [x] (.let d (.return d.fvarId))))
      (CntPreE R M env ρ [x] [] Tx B)
      (fun rv m => ∃ w', (∃ kf, evalCode Pg kf ρ (RC.rcCode C [x] (.let d (.return d.fvarId))) =
        .ok w') ∧ CntPostE R M Tx 0 w' rv m) := by
  rw [rcCode_proj C hjps hval hyx hy]
  exact sim_frag_cnt hT8 hT hT16 hTp fi hinc hdec hfree hret
    (rcFragC_proj hval hty hq hx htag hw hfc hyx hB) 0

end PureVeir.Proof
