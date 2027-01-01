module

public import PureVeir.Proof.RCCode
public import PureVeir.Proof.RcBig.Mode
public import PureVeir.Proof.RcBig.RCCount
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

namespace PureVeir.Proof.RcBig
open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable [NumMode]

variable {T : MTy → TypeAttr} {call : CallOracle}

/-! ## Closedness, the total number of references -/

/-- Every reference (held outside the heap or in a field of a live counted object) is a box, a
    live counted object or a number object. This is part of `CHeap` (`CHeap.closed`); the statements
    of the owned-only development name it, and so do these. -/
def CClosed (U : List CEnt) (m : MemoryState) (G : List CEnt) (Tk : List Nat) : Prop :=
  ∀ p ∈ Tk ++ G.flatMap CEnt.ws, URef U G m p

theorem CHeap.closed {U G : List CEnt} {m : MemoryState} {Tk : List Nat} (h : CHeap U m G Tk) :
    CClosed U m G Tk := h.valid

/-- A reference to a box. -/
theorem CHeap.cons_odd {U G : List CEnt} {m : MemoryState} {Tk : List Nat} {p : Nat}
    (h : CHeap U m G Tk) (hp : p % 2 = 1) : CHeap U m G (p :: Tk) := by
  refine ⟨h.udisj, h.sub, h.nodup, fun e he => ?_, fun q hq => ?_, h.uobj, h.ulim⟩
  · rw [refs_cons_ne (fun he' => by have := (h.obj e he).even; omega)]; exact h.obj e he
  · rcases List.mem_append.mp hq with hq | hq
    · rcases List.mem_cons.mp hq with rfl | hq
      · exact .inl hp
      · exact h.valid q (List.mem_append_left _ hq)
    · exact h.valid q (List.mem_append_right _ hq)

/-- A reference to a number object. -/
theorem CHeap.cons_num {U G : List CEnt} {m : MemoryState} {Tk : List Nat} {p : Nat}
    (h : CHeap U m G Tk) (hp : NumOut U G m p) : CHeap U m G (p :: Tk) := by
  refine ⟨h.udisj, h.sub, h.nodup, fun e he => ?_, fun q hq => ?_, h.uobj, h.ulim⟩
  · rw [refs_cons_ne (fun he' => hp.not_mem (List.mem_map.mpr ⟨e, he, he'⟩))]; exact h.obj e he
  · rcases List.mem_append.mp hq with hq | hq
    · rcases List.mem_cons.mp hq with rfl | hq
      · exact .inr (.inr hp)
      · exact h.valid q (List.mem_append_left _ hq)
    · exact h.valid q (List.mem_append_right _ hq)

/-- **The increment**: a reference to `g` (count `k + 1`) is added by a store of `k + 2`. -/
theorem CHeap.incr {U G : List CEnt} {m m' : MemoryState} {Tk : List Nat} {g : CEnt}
    (h : CHeap U m G Tk) (hg : g ∈ G) (hs : SameOutside m m' g.a 4) {k : Nat}
    (hk : refs G Tk g.a = k + 1) (hn : BytesVal m' g.a 4 (k + 2)) : CHeap U m' G (g.a :: Tk) := by
  have hf := DFrame.ofSameOutside hs
  have hgU : ∀ f ∈ [g], f ∈ U := fun f hf => by rw [List.mem_singleton.mp hf]; exact h.sub g hg
  have hfn := h.toN hf hgU
  refine ⟨h.udisj, h.sub, h.nodup, fun e he => ?_, fun p hp => ?_,
    fun e he => by rw [hs.objects]; exact h.uobj e he, h.ulim⟩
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
      · exact .inr (.inr (h1.frame hfn h.udisj hgU h.ulim fun f hfF hpf =>
          h1.not_mem (List.mem_map.mpr ⟨g, hg, by rw [hpf, List.mem_singleton.mp hfF]⟩)))
    rcases List.mem_append.mp hp with hp | hp
    · rcases List.mem_cons.mp hp with rfl | hp
      · exact .inr (.inl (List.mem_map.mpr ⟨g, hg, rfl⟩))
      · exact hval p (List.mem_append_left _ hp)
    · exact hval p (List.mem_append_right _ hp)

/-- **One emitted `pg_inc`** on a reference `p` (a box, or a counted object that is referenced):
    the call returns `p` and adds a reference to `p`; or it fails, on a number object with the largest count. -/
theorem incCall_spec {sg : IntegerType.Signedness} (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    (hmx : MaxFails call)
    (fi : Nat) (hinc : ∀ args m, call (sym "pg_inc") args m = runFuncCFG T call (fi + 4) incFnLit args m)
    {U G : List CEnt} {m : MemoryState} {Tk : List Nat} {p : Nat} (h : CHeap U m G Tk)
    (hcl : CClosed U m G Tk) (hp : p % 2 = 1 ∨ p ∈ Tk ++ G.flatMap CEnt.ws)
    (hb : total G Tk + 1 < 2 ^ 32) (hlt : p < 2 ^ 64) :
    OkOrFail (call (sym "pg_inc") #[.addr (.val ⟨UInt64.ofNat p⟩)] m)
      (fun r => r.2 = #[.addr (.val ⟨UInt64.ofNat p⟩)] ∧ CHeap U r.1 G (p :: Tk) ∧ NFrame U G m r.1) := by
  have hP : (⟨UInt64.ofNat p⟩ : Pointer).address.toNat = p := UInt64.toNat_ofNat_of_lt (show p < 2 ^ 64 from hlt)
  have hfr0 : ∀ m' : MemoryState, DFrame G m ((({ m with depth := m.depth + 1 } : MemoryState)).popFrame m.depth) :=
    fun _ => (DFrame.depth G m _).trans (DFrame.popFrame [] _ _) (by simp)
  have hodd : URef U G m p := by
    rcases hp with hp | hp
    · exact .inl hp
    · exact hcl p hp
  rcases hodd with hodd | hmem | hnum
  rotate_left 2
  · rw [hinc]
    refine ((hnum.mono (G' := []) (by simp)).incRun (call := call) hT hmx fi h.udisj
      (by simp) h.ulim).mono fun r hr => ?_
    exact ⟨hr.1, (h.cons_num hnum).nframe hr.2 (by simp) (by simp), hr.2.mono (by simp)⟩
  · refine .inr ⟨_, by rw [hinc]; exact incFnLit_box ⟨UInt64.ofNat p⟩ m (fi + 2) (by rw [hP]; exact hodd),
      rfl, ?_, h.toN (hfr0 m) h.sub⟩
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
    refine .inr ⟨_, by rw [hinc]; exact hrun, rfl, ?_, ?_⟩
    · have h1 : CHeap U ({ m with depth := m.depth + 1 } : MemoryState) G Tk :=
        h.frame (DFrame.depth [] m _) (by simp) (by simp)
      exact (h1.incr hg hso hk (BytesVal.of_scalarAt hsc)).frame (DFrame.popFrame [] _ _) (by simp)
        (by simp)
    · exact h.toN (((DFrame.depth G m (m.depth + 1)).trans ((DFrame.ofSameOutside hso).mono
        (by simpa using hg)) (fun e he => he)).trans (DFrame.popFrame [] _ _) (by simp)) h.sub

/-! ## The view across a frame -/

/-! ## The memory invariant -/

/-- **The memory part of the invariant**: a view `m₀` of `m` with the counted headers of `U` and
    freed objects `D`, on which `P` (the persistent relation of the variables) holds; the counted
    heap with the references `Tk` held outside the heap; closedness; a budget `B` of increments;
    and the addresses `Bw` (of borrowed variables) are referenced. -/
def CMem (U : List CEnt) (P : MemoryState → Prop) (Tk Bw : List Nat) (B : Nat) (m : MemoryState) :
    Prop :=
  ∃ m₀ D G, CountViewD (U.map CEnt.a) D m₀ m ∧ HeapInv m₀ ∧ P m₀ ∧ CHeap U m G Tk ∧ CClosed U m G Tk ∧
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

/-- **One `pg_inc` under the memory invariant** on a referenced address: the reference is added, or the run fails. -/
theorem CMem.inc {sg : IntegerType.Signedness} (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    (hmx : MaxFails call)
    (fi : Nat) (hinc : ∀ args m, call (sym "pg_inc") args m = runFuncCFG T call (fi + 4) incFnLit args m)
    {U : List CEnt} {P : MemoryState → Prop} {Tk Bw : List Nat} {B : Nat} {m : MemoryState} {p : Nat}
    (h : CMem U P Tk Bw (B + 1) m) (hp : p ∈ Tk ∨ p ∈ Bw) (hlt : p < 2 ^ 64) :
    OkOrFail (call (sym "pg_inc") #[.addr (.val ⟨UInt64.ofNat p⟩)] m)
      (fun r => r.2 = #[.addr (.val ⟨UInt64.ofNat p⟩)] ∧ CMem U P (p :: Tk) Bw B r.1) := by
  obtain ⟨m₀, D, G, hv, hinv, hP, hch, hcl, hb, hBw⟩ := h
  have hpr : p % 2 = 1 ∨ p ∈ Tk ++ G.flatMap CEnt.ws := by
    rcases hp with hp | hp
    · exact .inr (List.mem_append_left _ hp)
    · exact hBw p hp
  refine (incCall_spec hT hmx fi hinc hch hcl hpr (by omega) hlt).mono fun r ⟨hr, hch', hfr⟩ => ?_
  obtain ⟨D', hv'⟩ := hv.ofNFrame hfr hch.sub
  refine ⟨hr, m₀, D', G, hv', hinv, hP, hch', hch'.closed, ?_, fun q hq => ?_⟩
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
  obtain ⟨D', hv'⟩ := hv.ofNFrame hfr hch.sub
  refine ⟨hr, m₀, D', G', hv', hinv, hP, hch', hch'.closed, ?_, fun q hq => by cases hq⟩
  have := sum_length_sublist hsub
  simp only [total, List.length_cons] at hb ⊢; omega

/-! ## A loop of calls -/

/-! ## The invariant of code -/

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

/-! ## Permutations of the owned variables -/

theorem CHeap.perm {U G : List CEnt} {m : MemoryState} {Tk Tk' : List Nat} (h : CHeap U m G Tk)
    (hp : Tk.Perm Tk') : CHeap U m G Tk' := by
  have hr : ∀ c, refs G Tk' c = refs G Tk c := fun c => by simp [refs, hp.count_eq]
  refine ⟨h.udisj, h.sub, h.nodup, fun e he => by rw [hr]; exact h.obj e he, fun p hq => ?_, h.uobj,
    h.ulim⟩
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

end PureVeir.Proof.RcBig
