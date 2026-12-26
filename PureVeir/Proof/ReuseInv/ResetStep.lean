module

public import PureVeir.Proof.ReuseInv.ReuseStep
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory
import all Veir.Data.LLVM.Int.Basic
import Std.Data.String.ToNat

/-!
# The unique reset as a step of the invariant

The masked reset `_rcb_resetm.n.M` with every field projected (`M = 2^n - 1`, the projections'
increments erased before it) does, on an object of count `1`, one write: `m_other := 0`
(`resetMLitG_full_unique`). The object stays in the counted heap as the token: a constructor
object with no fields and the one reference of the running code; its old fields are held
outside (by the projections).

* `resetMLitG_full_unique`: the run of the emitted function on a unique object;
* `extendsV_update'`: `extendsV_update` with the protected references among the references held
  outside and the fields of the counted heap;
* `reset_step`: **the unique reset in the invariant**: the counted heap with the token
  `{g with ws := []}`, the view after the same write (its `m_other` byte, inside `g`), and
  `ExtendsV R (g.ws ++ L ++ T) M` of the new view: the values at the projections' references,
  the other references of the running code and the callers' stay related.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {T : MTy → TypeAttr} {call : CallOracle}

/-! ## The emitted reset with every field projected -/

theorem rmOps_none (f : String) (M : Nat) :
    ∀ (ks : List Nat) (c : Nat), (∀ k ∈ ks, M.testBit k = true) → rmOps f false M ks c = []
  | [], _, _ => rfl
  | k :: ks, c, h => by
    simp only [rmOps, h k List.mem_cons_self, Bool.true_eq_false, ite_false]
    exact rmOps_none f M ks c fun k' hk => h k' (List.mem_cons_of_mem _ hk)

theorem rmNext_none (M : Nat) :
    ∀ (ks : List Nat) (c : Nat), (∀ k ∈ ks, M.testBit k = true) → rmNext false M ks c = c
  | [], _, _ => rfl
  | k :: ks, c, h => by
    simp only [rmNext, h k List.mem_cons_self, Bool.true_eq_false, ite_false]
    exact rmNext_none M ks c fun k' hk => h k' (List.mem_cons_of_mem _ hk)

theorem testBit_full (n : Nat) : ∀ k ∈ List.range n, (2 ^ n - 1).testBit k = true := by
  intro k hk
  rw [Nat.testBit_two_pow_sub_one]
  simpa using List.mem_range.mp hk

/-- **The emitted masked reset with every field projected, on an object of count `1`**: the store
    of `m_other := 0`, and the object returned. -/
theorem resetMLitG_full_unique {sg : IntegerType.Signedness}
    (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) (name : String) (n : Nat) {a : Nat}
    (ha : a + 6 < 2 ^ 64) (h0 : a ≠ 0) (m : MemoryState) (f : Nat) (hs : ScalarAt m a 4 1) :
    runFuncCFG T call (f + 2) (resetMLitG name n (2 ^ n - 1)) #[.addr (.val ⟨UInt64.ofNat a⟩)] m =
      ((({ m with depth := m.depth + 1 } : MemoryState).llvmStore (ptrAt (a + 6))
          (.int 8 (.val 0#8))).map fun m' =>
        (m'.popFrame m.depth, #[.addr (.val ⟨UInt64.ofNat a⟩)])) := by
  have hP : (⟨UInt64.ofNat a⟩ : Pointer).address.toNat = a :=
    UInt64.toNat_ofNat_of_lt (show a < 2 ^ 64 by omega)
  have hL := load_depth_i32' hT (a := ⟨UInt64.ofNat a⟩) (m := m) (w := 1)
    (by rw [hP]; exact h0) (by rw [hP]; exact hs)
  have hg := ptr_add6 ha
  have hr0 := rmOps_none "pg_dec" (2 ^ n - 1) (List.range n) 4 (testBit_full n)
  have hn0 := rmNext_none (2 ^ n - 1) (List.range n) 4 (testBit_full n)
  have e4 : "x0" ≠ toString "c" ++ Nat.repr 4 := (c_ne_x0 4).symm
  have e5 : "x0" ≠ toString "a" ++ Nat.repr 5 := (a_ne_x0 5).symm
  have e6 : toString "a" ++ Nat.repr 5 ≠ toString "c" ++ Nat.repr 4 :=
    pfx_ne (by decide) (by decide) (by decide) _ _
  cases hst : ({ m with depth := m.depth + 1 } : MemoryState).llvmStore (ptrAt (a + 6))
      (.int 8 (.val 0#8)) with
  | ok m' =>
    simp [runFuncCFG, resetMLitG, hr0, hn0, e4, e5, e6.symm, runFrom, execOps, execOp, regs_set_apply, Regs.int,
      LLVM.IntPred.fromNat, blockOf, bindInto, bindArgs, LLVM.Int.icmp, LLVM.IntPred.eval, Id.run, hL,
      hg, hst, Interp.map]
  | ub o =>
    simp [runFuncCFG, resetMLitG, hr0, hn0, e4, e6.symm, runFrom, execOps, execOp, regs_set_apply, Regs.int,
      LLVM.IntPred.fromNat, blockOf, bindInto, bindArgs, LLVM.Int.icmp, LLVM.IntPred.eval, Id.run, hL,
      hg, hst, Interp.map]
  | fail o =>
    simp [runFuncCFG, resetMLitG, hr0, hn0, e4, e6.symm, runFrom, execOps, execOp, regs_set_apply, Regs.int,
      LLVM.IntPred.fromNat, blockOf, bindInto, bindArgs, LLVM.Int.icmp, LLVM.IntPred.eval, Id.run, hL,
      hg, hst, Interp.map]

/-! ## Protected references among the fields -/

/-- `extendsV_update` with the protected references `T'` among the references held outside `T`
    and the fields of the counted heap (an object with one reference, held in `L`, is reachable
    from none of them). -/
theorem extendsV_update' {R : RtCtx} [NoKinds R] {U G : List CEnt} {m M m₀ m₀' : MemoryState}
    {L T T' D : List Nat} (hv : CountViewD (U.map CEnt.a) D m₀ m) (hh : CHeap U m G (L ++ T))
    (hcl : CClosed G (L ++ T)) (hext : Extends M m₀) {g : CEnt} (hgU : g ∈ U)
    (h1 : refs G (L ++ T) g.a = 1) (hL : g.a ∈ L)
    (hT' : ∀ a ∈ T', a ∈ T ∨ ∃ e ∈ G, a ∈ e.ws)
    (hobj : m₀'.objects = m₀.objects) (hglob : m₀'.globals = m₀.globals)
    (hbytes : ∀ b, b < 2 ^ 64 → (b < g.a ∨ g.a + g.s ≤ b) →
      m₀'.byte (UInt64.ofNat b) = m₀.byte (UInt64.ofNat b)) :
    ExtendsV R T' M m₀' := by
  have hLc := List.count_pos_iff.mpr hL
  have hne : ∀ a, CReach G T' a → a ≠ g.a := by
    intro a ha heq
    unfold refs at h1
    rw [List.count_append] at h1
    cases ha with
    | root ha =>
      rw [heq] at ha
      rcases hT' _ ha with ha | ⟨e, he, hq⟩
      · have := List.count_pos_iff.mpr ha; omega
      · have h2 := List.count_pos_iff.mpr hq
        have := nat_le_sum_of_mem
          (List.mem_map.mpr ⟨_, he, rfl⟩ : _ ∈ G.map fun e => e.ws.count g.a)
        omega
    | field he _ hq =>
      rw [heq] at hq
      have h2 := List.count_pos_iff.mpr hq
      have := nat_le_sum_of_mem
        (List.mem_map.mpr ⟨_, he, rfl⟩ : _ ∈ G.map fun e => e.ws.count g.a)
      omega
  have hvalid : ∀ a, CReach G T' a → a % 2 = 1 ∨ a ∈ G.map CEnt.a := by
    intro a ha
    cases ha with
    | root ha =>
      rcases hT' _ ha with ha | ⟨e, he, hq⟩
      · exact hcl _ (List.mem_append_left _ (List.mem_append_right _ ha))
      · exact hcl _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, he, hq⟩))
    | field he _ hq => exact hcl _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, he, hq⟩))
  refine ⟨fun i o hi hf => by rw [hobj]; exact hext.objects i o hi hf,
    fun p s h => by rw [globalAt_of_objects hobj hglob]; exact hext.globalAt p s h,
    hglob.trans hext.globals, fun v a ha hr hrel => ?_⟩
  refine RObj_frameP (P := CReach G T') ⟨hv, hh, hvalid,
    fun e he hP q hq => .field he hP hq, hobj, hglob, fun e he hP b hb1 hb2 => hbytes b ?_ ?_⟩
    v a hr (.root ha) (RObj_mono_ext hext v a hrel)
  · obtain ⟨o, -, -, -, -, -, hlt⟩ := (hh.obj e he).obj
    omega
  · have := (hh.udisj.disj e (hh.sub e he) g hgU (hne _ hP)).2
    omega

/-! ## The unique reset in the invariant -/

/-- **The unique reset as a step of the owned-only invariant with the generalised view relation.** On the
    counted heap `G` with the references `g.a :: L ++ T` (`g.a`: the object reset, a counted
    constructor object with one reference, held by the running code), with the view extending the
    start view `M`, the write `m_other := 0` of the emitted reset gives: the counted heap with the
    token `{g with ws := []}` (count `1`, the reference `g.a`) and the old fields `g.ws` held
    outside; the view after the same write; and `ExtendsV R (g.ws ++ L ++ T) M` of it. -/
theorem reset_step {R : RtCtx} [NoKinds R] {U G : List CEnt} {m m₁ M m₀ : MemoryState} {D L T : List Nat}
    {g : CEnt} {tg : Nat}
    (hv : CountViewD (U.map CEnt.a) D m₀ m) (hinv : HeapInv m₀) (hext : Extends M m₀)
    (hh : CHeap U m G (g.a :: (L ++ T))) (hcl : CClosed G (g.a :: (L ++ T)))
    (hgG : g ∈ G) (h1 : refs G (g.a :: (L ++ T)) g.a = 1)
    (htg : BytesVal m (g.a + 7) 1 tg) (h245 : tg ≠ 245)
    (hs : m.llvmStore (ptrAt (g.a + 6)) (.int 8 (.val 0#8)) = .ok m₁) :
    ∃ (m₀' : MemoryState) (s t : List CEnt), G = s ++ g :: t ∧
      CountViewD ((reuseU U g []).map CEnt.a) D m₀' m₁ ∧ HeapInv m₀' ∧
      CHeap (reuseU U g []) m₁ ({ g with ws := [] } :: (s ++ t)) (g.a :: (g.ws ++ (L ++ T))) ∧
      CClosed ({ g with ws := [] } :: (s ++ t)) (g.a :: (g.ws ++ (L ++ T))) ∧
      ExtendsV R (g.ws ++ (L ++ T)) M m₀' := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem hgG
  have hgU := hh.sub g hgG
  have hc := hh.obj g hgG
  have hco : CObj m g _ := hc.cObj_of_tag htg h245
  have hlt := hco.lt
  have hsz := hco.size
  obtain ⟨tc, htc, htcv⟩ := hco.tag
  have htt : tc = tg := htcv.byte_unique htg
  subst htt
  have hso : SameOutside m m₁ (g.a + 6) 1 := by
    have := sameOutside_llvmStore hs (by omega) (by omega); simpa using this
  obtain ⟨hh', htok, hT0, hgws, hws, hne⟩ := reset_unique hh h1 htcv h245 hso
  -- the bytes written
  have hoth : BytesVal m₁ (g.a + 6) 1 0 := by
    refine ⟨by decide, fun j hj => ?_⟩
    simp only [leBytes_length] at hj
    obtain rfl : j = 0 := by omega
    have := llvmStore_int_bytes' (w := 8) (n := 0) (j := 0) (by simp) (by decide) (by omega) hs
      (by decide)
    simpa [leBytes_getElem] using this
  have htag1 : BytesVal m₁ (g.a + 7) 1 tc :=
    BytesVal.congr htcv fun j hj => hso.bytes _ (by omega) (by omega)
  -- the token joins the heap with no fields
  have hst : ReuseStores m₁ m₁ g [] :=
    ⟨⟨rfl, rfl, fun _ _ _ => rfl⟩, htok.count, ⟨tc, htc, htag1⟩, by simpa using hoth,
      fun k hk => absurd hk (by simp)⟩
  have hT0' : (g.ws ++ (L ++ T)).count g.a = 0 := by
    rw [List.count_append, List.count_eq_zero.mpr hgws]; omega
  have hch := reuse_inplace0 (ys := []) (by simpa using hh') hgU htok hne hT0' hws (by simp)
    (by simp; omega) (by simp) (by simp; have := hh.udisj.size g hgU; omega) hst
  -- the view after the same write
  obtain ⟨o, hoi, hl, hf, hob, hos, holt⟩ := hco.obj
  have hgi : g.i < m₀.objects.size := by
    have := hv.size; have := (Array.getElem?_eq_some_iff.mp hoi).1; omega
  have hvo := hv.objects g.i hgi
  rw [hoi] at hvo
  have hko : m₀.objects[g.i] = o := by
    have h' := Option.some.inj hvo
    unfold killIf at h'
    split at h'
    · rw [h'] at hl; simp at hl
    · exact h'.symm
  obtain ⟨m₀', hs₀⟩ := llvmStore_int_ok (w := 8) (.inl rfl)
    ⟨o, by rw [← hko]; exact Array.getElem_mem hgi, hl, by omega, by omega, by omega⟩
    (by omega : g.a + 6 ≠ 0) 0#8
  have hso₀ : SameOutside m₀ m₀' (g.a + 6) 1 := by
    have := sameOutside_llvmStore hs₀ (by omega) (by omega); simpa using this
  have hb6 : m₀'.byte (UInt64.ofNat (g.a + 6)) = m₁.byte (UInt64.ofNat (g.a + 6)) := by
    have e1 := llvmStore_int_bytes' (w := 8) (n := 0) (j := 0) (by simp) (by decide) (by omega) hs
      (by decide)
    have e2 := llvmStore_int_bytes' (w := 8) (n := 0) (j := 0) (by simp) (by decide) (by omega) hs₀
      (by decide)
    simp only [Nat.add_zero] at e1 e2
    rw [e1, e2]
  refine ⟨m₀', s, t, rfl, ?_, ?_, hch, ?_, ?_⟩
  · rw [reuseU_map_a]
    refine ⟨by rw [hso.objects, hso₀.objects, hv.size], fun i hi => ?_, by
      rw [hso₀.globals, hso.globals, hv.globals], fun b hb hC => ?_⟩
    · have key : ∀ (A : Array MemoryObject) (hA : A = m₀.objects) (hi : i < A.size),
          m.objects[i]? = some (killIf D i A[i]) := by
        intro A hA hi; subst hA; exact hv.objects i hi
      rw [hso.objects]
      exact key _ hso₀.objects hi
    · by_cases hb6' : b = g.a + 6
      · subst hb6'; exact hb6
      · rw [hso₀.bytes b hb (by omega), hso.bytes b hb (by omega), hv.bytes b hb hC]
  · unfold HeapInv GlobalsInRange at hinv ⊢; rw [hso₀.objects, hso₀.globals]; exact hinv
  · -- closedness: the same references, the token's address kept
    intro p hp
    have hmapa : ({ g with ws := [] } :: (s ++ t)).map CEnt.a = g.a :: (s ++ t).map CEnt.a := by
      simp
    rw [hmapa]
    have hold : p ∈ (g.a :: (L ++ T)) ++ (s ++ g :: t).flatMap CEnt.ws := by
      rcases List.mem_append.mp hp with hp | hp
      · rcases List.mem_cons.mp hp with rfl | hp
        · exact List.mem_append_left _ List.mem_cons_self
        · rcases List.mem_append.mp hp with hp | hp
          · apply List.mem_append_right
            rw [List.flatMap_append, List.flatMap_cons]
            exact List.mem_append_right _ (List.mem_append_left _ hp)
          · exact List.mem_append_left _ (List.mem_cons_of_mem _ hp)
      · rw [List.flatMap_cons] at hp
        simp only [List.nil_append] at hp
        apply List.mem_append_right
        rw [List.flatMap_append] at hp ⊢
        rw [List.flatMap_cons]
        rcases List.mem_append.mp hp with hp | hp
        · exact List.mem_append_left _ hp
        · exact List.mem_append_right _ (List.mem_append_right _ hp)
    rcases hcl p hold with h | h
    · exact .inl h
    · right
      simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons] at h ⊢
      rcases h with h | h | h
      · exact .inr (.inl h)
      · exact .inl h
      · exact .inr (.inr h)
  · -- the protected references: the old fields, the running code's other references, the callers'
    have hh2 : CHeap U m (s ++ g :: t) ([g.a] ++ (L ++ T)) := hh
    have hcl2 : CClosed (s ++ g :: t) ([g.a] ++ (L ++ T)) := hcl
    refine extendsV_update' hv hh2 hcl2 hext hgU h1 (List.mem_singleton_self _) (fun a ha => ?_)
      hso₀.objects hso₀.globals fun b hb hd => hso₀.bytes b hb (by omega)
    rcases List.mem_append.mp ha with ha | ha
    · exact .inr ⟨g, hgG, ha⟩
    · exact .inl ha

end PureVeir.Proof
