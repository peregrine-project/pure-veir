module

public import PureVeir.Proof.Arena.NumGuard
public import PureVeir.Proof.Arena.Start
public import PureVeir.Proof.RcFree.Run
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation

/-!
# The run theorem with number objects

`RunArenaN lo hi m k r`: the run from `m` with the result `r` returned the number `k` of any size; every block of the used
region of the arena is on a free list; the objects outside of the arena that the run made are dead, but for the result: a
number object with count 1 and its digits.

`run_arenaN`: if the worlds with the model runtime end with `RunFreed` (the counted result and nothing else), the arena run
over the module's runtime fails or ends with `RunArenaN`.
-/

@[expose] public section

namespace PureVeir.Proof.Arena

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof.RcMain
open PureVeir.Proof.NumAlloc (RefU)
open PureVeir.Proof.Mpn.Cnt (RtSpec)
open PureVeir.Proof.RcMain.Free (cntRep cntMode StartM CNum idxs numWord idxs_num RunFreed)

/-- Digits start their object; nothing is said about addresses. -/
@[reducible] def arStart : StartM := ⟨True, False⟩

/-- The number object `e` with count `n`, for the code of the runtime. -/
def CNumA (m : MemoryState) (e : CEnt) (n : Nat) : Prop := @CNum (@cntMode arStart) m e n

theorem CNumA.objAt {m : MemoryState} {e : CEnt} {n : Nat} (h : CNumA m e n) : ObjAt m e.i e.a e.s :=
  letI : StartM := arStart
  letI : PureVeir.Proof.RcMain.Free.NumM := cntMode
  CNum.obj h

/-- **The end of a run with a result of any size.** -/
def RunArenaN (lo hi : Nat) (m : MemoryState) (k : Nat) (r : MemoryState × Array RuntimeValue) : Prop :=
  ∃ p : Pointer, r.2 = #[.addr (.val p)] ∧ NatObj cntRep r.1 p.address.toNat k ∧ ArFreed lo hi r.1 ∧
    ∃ U : List CEnt, (k < 2 ^ 63 → U = []) ∧
      (2 ^ 63 ≤ k → ∃ e, U = [e] ∧ e.a = p.address.toNat ∧ CNumA r.1 e 1) ∧
      ∀ (j : Nat) (o : MemoryObject), r.1.objects[j]? = some o → m.objects.size ≤ j →
        (∀ o₀ ∈ m.objects, o₀.base.toNat + o₀.size < o.base.toNat) ∧
        (o.frame = none → o.live = true → ∃ e ∈ U, j ∈ idxs e)

/-! ## The number object of the arena run -/

section
variable {m₀ m : MemoryState}

/-- A new object and any other one do not overlap. -/
theorem NInv.excl (h : NInv m₀ m) {i a s : Nat} (ho : ObjAt m i a s) (hi : m₀.objects.size ≤ i) (j : Nat)
    (o : MemoryObject) (hj : m.objects[j]? = some o) (hne : j ≠ i) :
    o.base.toNat + o.size < a ∨ a + s < o.base.toNat := by
  obtain ⟨o', h1, -, -, h2, h3, -⟩ := ho
  rcases Nat.lt_or_ge j i with h4 | h4
  · have := h.ord i o' h1 hi j o h4 hj; omega
  · have := h.ord j o hj (by omega) i o' (by omega) h1; omega

variable {lo hi : Nat} {Comp : ByteArray → Prop} {H L : List Cell} {M : W → MemoryState}

/-- **A number cell with the count `x` is a number object with that count in the arena run.** -/
theorem numCell_cnum (hI : NInv m₀ m) (h : @MR (numB m₀.objects.size) lo hi Comp H L M m none) {c t : Cell} {n x : Nat}
    (hc : NumCell H L M m c n) (htL : t ∈ L) (htc : t ≠ c) (htf : t.fr = none) (htN : t.num = true)
    (hw : WordAt m (c.y + 24) t.y) (hx : BytesVal (M none) (c.base none) 4 x)
    (hmid : BytesVal (M none) (c.base none + 4) 3 0) :
    ∃ e j s, e.a = c.y ∧ e.ws = [numWord j] ∧ CNumA m e x ∧ ObjAt m j t.y s := by
  letI : NumB := numB m₀.objects.size
  obtain ⟨p, B, F, ha⟩ := h.ar
  obtain ⟨-, -, hown⟩ := ha.own _ rfl
  obtain ⟨i, si, hi, hoi, hsi⟩ := hown c hc.memL hc.fr hc.num
  obtain ⟨j, sj, hj, hoj, hsj⟩ := hown t htL htf htN
  have hc32 := hc.size
  have ht8 := (h.small t htL htf).1
  have hji : j ≠ i := by
    rintro rfl
    obtain ⟨o, a1, -, -, a2, -⟩ := hoi
    obtain ⟨o', b1, -, -, b2, -⟩ := hoj
    rw [a1] at b1; cases b1
    have := ArInv.disj ⟨p, B, F, ha⟩ hc.memL htL (fun e => htc e.symm)
    omega
  have hcl := h.w0 c hc.memL hc.fr
  have hcnt : BytesVal m c.y 4 x := by
    have := (clean_val (M := M) (m := m) (w₀ := none) (off := 0) (hcl.sub (by omega) (by omega)) hx).2
    simpa using this
  have hmid' : BytesVal m (c.y + 4) 3 0 := (clean_val (M := M) (m := m) (w₀ := none) (hcl.sub (by omega) (by omega)) hmid).2
  obtain ⟨h63, d, ls, hob, hnorm, hval⟩ := hc.val
  have hd : d = t.y := bytesVal_unique (BytesVal.of_scalarAt hob.digits) (BytesVal.of_scalarAt hw)
  subst hd
  have hpos : 0 < ls.length := by
    rcases Nat.eq_zero_or_pos ls.length with h0 | h0
    · rw [List.length_eq_zero_iff.1 h0] at hval
      have h2 : (0 : Nat) = n := hval
      omega
    · exact h0
  have hfit : t.y + 8 * ls.length ≤ t.y + sj := by
    obtain ⟨o, hom, -, -, h3, h4, -⟩ := hob.limbs.1
    obtain ⟨k, hk⟩ := Array.mem_iff_getElem?.mp hom
    by_cases hkj : k = j
    · subst hkj
      obtain ⟨o', b1, -, -, b2, b3, -⟩ := hoj
      rw [hk] at b1; cases b1; omega
    · have := hI.excl hoj hj k o hk hkj; omega
  have h0 := (h.numHolds hc.memL hc.fr hc.num).2
  refine ⟨⟨c.y, [numWord j], i, si⟩, j, sj, rfl, rfl, ?_, hoj⟩
  letI : StartM := arStart
  letI : PureVeir.Proof.RcMain.Free.NumM := cntMode
  show CNum m _ x
  exact ⟨hob.even, by show c.y ≠ 0; omega, by show 32 ≤ si; omega, hoi,
    fun k o hk hb _ _ _ => hI.baseUniq hoi hi k o hk hb,
    hcnt, BytesVal.of_scalarAt hob.tag, hmid', fun k o hk hne _ => by
      have := hI.excl hoi hi k o hk hne
      show _ ≤ c.y ∨ c.y + si ≤ _
      omega,
    ⟨j, t.y, sj, t.y, ls.length, rfl, hji, hoj, BytesVal.of_scalarAt hob.size, BytesVal.of_scalarAt hw,
      ⟨hpos, Nat.le_refl _, hfit⟩, fun k o hk hne _ => by have := hI.excl hoj hj k o hk hne; omega⟩,
    fun _ => ⟨j, t.y, sj, rfl, hoj, BytesVal.of_scalarAt hw, fun h => h.elim⟩⟩

/-- **The end of the arena run**, from the end of the worlds. -/
theorem end_arenaN {Comp : ByteArray → Bool} (hI : NInv m₀ m) (h : @MS (numB m₀.objects.size) lo hi Comp H L M m)
    {v : W → RuntimeValue} {u : RuntimeValue} (hv : HV H v u) {k : Nat}
    (hr : ∀ w, @RunFreed alStart m₀.objects.size k (M w, #[v w]))
    (hd : ∀ (i : Nat) (o : MemoryObject), (M none).objects[i]? = some o → i < m₀.objects.size → o.frame = none →
      o.live = false) : RunArenaN lo hi m₀ k (m, #[u]) := by
  letI : NumB := numB m₀.objects.size
  letI : StartM := alStart
  letI : PureVeir.Proof.RcMain.Free.NumM := cntMode
  have hmr := h.mr
  have hG := hmr.st.geo
  have hp : ∀ w, ∃ p : Pointer, v w = .addr (.val p) ∧ MArg (M w) p.address.toNat k := by
    intro w
    obtain ⟨p, hp, h1, -, h2, h3⟩ := hr w
    have he : (ptrAt p).address.toNat = p := ptrAt_address hp
    refine ⟨ptrAt p, by simpa [ptrAt] using h1, by rw [he]; exact h2, fun hk => ?_⟩
    rw [he]
    rcases h3 with ⟨h3, -⟩ | ⟨-, e, rfl, h4, -⟩
    · omega
    · obtain ⟨_, _, _, _, _, _, h5⟩ := h4.start trivial
      exact (h5 trivial).1
  obtain ⟨n, q, hu, hn, hq, hcase⟩ := arg_rel hmr hv (p := fun w => Classical.choose (hp w))
    (fun w => (Classical.choose_spec (hp w)).1) (a := fun _ => k) (fun w => (Classical.choose_spec (hp w)).2)
  have hnk : k = n := hn none
  subst hnk
  have hvp := fun w => (Classical.choose_spec (hp w)).1
  -- the live heap cells are objects of the run in the world `none`
  have hcell : ∀ d ∈ L, d.fr = none → ∃ i, m₀.objects.size ≤ i ∧ (M none).objects[i]? = some (d.obj none) := by
    intro d hdL hdf
    have hmem : d.obj none ∈ (M none).objects.toList.filter (·.live) := by
      rw [hmr.st.live none]; exact List.mem_map_of_mem hdL
    obtain ⟨h6, h7⟩ := List.mem_filter.1 hmem
    obtain ⟨i, hi⟩ := Array.mem_iff_getElem?.mp (Array.mem_toList_iff.1 h6)
    refine ⟨i, Nat.le_of_not_lt fun hlt => ?_, hi⟩
    have := hd i _ hi hlt hdf
    rw [this] at h7; cases h7
  obtain ⟨-, hlive, -⟩ : m₀.objects.size ≤ m.objects.size ∧ _ := by
    obtain ⟨p, B, F, ha⟩ := hmr.ar; exact ha.own _ rfl
  have hord : ∀ (j : Nat) (o : MemoryObject), m.objects[j]? = some o → m₀.objects.size ≤ j →
      ∀ o₀ ∈ m₀.objects, o₀.base.toNat + o₀.size < o.base.toNat := by
    intro j o hj hs o₀ ho
    obtain ⟨i, hi⟩ := Array.mem_iff_getElem?.mp ho
    obtain ⟨o', h1, h2, h3⟩ := hI.old i o₀ hi
    have hlt := (Array.getElem?_eq_some_iff.mp hi).1
    rw [← h2, ← h3]
    exact hI.ord j o hj hs i o' (by omega) h1
  have hfreed : (∀ d ∈ L, d.fr = none → d.num = true) → ArFreed lo hi m := by
    intro hL
    obtain ⟨p, B, F, ha⟩ := hmr.ar
    refine ⟨p, B, F, ha.le, ha.ptr, ha.tiles, ha.all_free fun d hd he => ?_, ha.node, ha.slots⟩
    obtain ⟨h1, h2⟩ := Cell.af_none.1 he
    rw [hL d hd h1] at h2; cases h2
  obtain ⟨p, hplt, hvn, -, -, hend⟩ := hr none
  rcases hend with ⟨hk, -, hdead⟩ | ⟨hk, e, rfl, hce, hidx⟩
  · -- a box
    have hno : ∀ d ∈ L, d.fr ≠ none := by
      intro d hdL hdf
      obtain ⟨i, hi, ho⟩ := hcell d hdL hdf
      have := hdead i _ ho hi hdf
      cases this
    refine ⟨q, by rw [hu], hq, hfreed fun d hdL hdf => absurd hdf (hno d hdL), [], fun _ => rfl, fun h => by omega,
      fun j o hj hs => ⟨hord j o hj hs, fun hf hl => ?_⟩⟩
    obtain ⟨d, hdL, hdf, -⟩ := hlive j o hj hs hl hf
    exact absurd hdf (hno d hdL)
  · -- a number object
    rcases hcase with ⟨h1, -⟩ | ⟨c, hc, hpc, rfl⟩
    · omega
    obtain ⟨t, htL, htc, htf, htN, hw, hwW⟩ := hc.digs
    have hcb : e.a = c.base none := by
      have h1 := hvp none
      rw [hpc none] at h1
      have h2 : v none = .addr (.val (ptrAt e.a)) := by simpa [ptrAt] using hvn
      rw [h2] at h1
      have h3 : ptrAt e.a = ptrAt (c.base none) := by simpa using h1
      have h4 := congrArg (fun p : Pointer => p.address.toNat) h3
      have h5 := Cell.base_lt hG hc.memH none
      simp only [ptrAt_address hplt, ptrAt_address (show c.base none < 2 ^ 64 by omega)] at h4
      exact h4
    obtain ⟨e', j', s', a1, a2, a3, a4⟩ := numCell_cnum hI hmr hc htL htc htf htN hw (x := 1)
      (hcb ▸ hce.count) (hcb ▸ hce.mid)
    -- two live cells with the same base are the same
    have hsame : ∀ d ∈ L, ∀ d' ∈ L, d.base none = d'.base none → d = d' := by
      intro d hdL d' hdL' hb
      apply Classical.byContradiction
      intro hne
      have := base_disj hG (hmr.st.sub d hdL) (hmr.st.sub d' hdL') hne none
      omega
    obtain ⟨jw, bw, sw, b1, b2, b3, -⟩ := hce.start trivial
    have hbt : bw = t.base none := bytesVal_unique b3 (by rw [hcb]; exact hwW none)
    have honly : ∀ d ∈ L, d.fr = none → d = c ∨ d = t := by
      intro d hdL hdf
      obtain ⟨i, hi, ho⟩ := hcell d hdL hdf
      have h1 := hidx i _ ho hi hdf rfl
      have hbd : (d.obj none).base.toNat = d.base none := by
        have := Cell.base_lt hG (hmr.st.sub d hdL) none
        exact UInt64.toNat_ofNat_of_lt' (show d.base none < 2 ^ 64 by omega)
      rw [idxs_num b1] at h1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl
      · obtain ⟨o, c1, -, -, c2, -⟩ := hce.obj
        rw [ho] at c1; cases c1
        exact .inl (hsame d hdL c hc.memL (by omega))
      · obtain ⟨o, c1, -, -, c2, -⟩ := b2
        rw [ho] at c1; cases c1
        exact .inr (hsame d hdL t htL (by omega))
    refine ⟨ptrAt c.y, by rw [hu], hq, hfreed fun d hdL hdf => ?_, [e'], fun h => by omega, fun _ =>
      ⟨e', rfl, ?_, a3⟩, fun j o hj hs => ⟨hord j o hj hs, fun hf hl => ⟨e', by simp, ?_⟩⟩⟩
    · rcases honly d hdL hdf with rfl | rfl
      · exact hc.num
      · exact htN
    · have := (hmr.numHolds hc.memL hc.fr hc.num).1.lt
      rw [a1, ptrAt_address (by omega)]
    · obtain ⟨d, hdL, hdf, -, hy⟩ := hlive j o hj hs hl hf
      have hoj : ObjAt m j o.base.toNat o.size :=
        ⟨o, hj, hl, hf, rfl, rfl, (hI.heap.2 o (Array.mem_of_getElem? hj)).1⟩
      have hbu := hI.baseUniq hoj hs
      rw [idxs_num a2]
      rcases honly d hdL hdf with rfl | rfl
      · obtain ⟨o₁, c1, -, -, c2, -⟩ := a3.objAt
        have := hbu e'.i o₁ c1 (by omega)
        simp [this]
      · obtain ⟨o₁, c1, -, -, c2, -⟩ := a4
        have := hbu j' o₁ c1 (by omega)
        simp [this]
end

/-! ## The run theorem -/

variable {T : MTy → TypeAttr}

theorem ArStart.ninv {lo hi : Nat} {m : MemoryState} (h : ArStart lo hi m) : NInv m m :=
  .refl h.inv fun o ho k hk _ => by rw [h.noframe o ho] at hk; cases hk

/-- **The run theorem for one function, with number objects.** `hw`: every world with the model runtime fails or ends
    with the counted result and nothing else. The arena must have a positive length. -/
theorem run_arenaN {t : List (ByteArray × MFunc)} {C : List ByteArray} {fi fuel n lo hi : Nat} (hT : TyOK T)
    (hs : TabOK C t) {f : ByteArray} (hf : sigOf (rtTabR t) f = some ([], .ptr)) (hfC : f ∉ C) (h1 : f ≠ sym "pg_alloc")
    (h2 : f ≠ sym "pg_free") {rt : CallOracle} (hS : RtSpec rt) (hF : FreeRun rt) (hlh : lo < hi) {m : MemoryState}
    (h : ArStart lo hi m) {k : Nat}
    (hnf : ∀ e, @knotWR (numB m.objects.size) mRt T fi (fueled fuel t) n none f #[] (startW m none) ≠ .fail e)
    (hw : ∀ w, OkOrFail (@knotWR (numB m.objects.size) mRt T fi (fueled fuel t) n w f #[] (startW m w)) fun r =>
      @RunFreed alStart m.objects.size k r ∧ ∀ (i : Nat) (o : MemoryObject), r.1.objects[i]? = some o →
        i < m.objects.size → o.frame = none → o.live = false) :
    OkOrFail (knotAR (rtN rt) T fi (fueled fuel t) n f #[] m) (RunArenaN lo hi m k) := by
  letI : NumB := numB m.objects.size
  have key : OkOrFail (knotAR (rtG (NInv m) rt) T fi (fueled fuel t) n f #[] m) (RunArenaN lo hi m k) := by
    have hO := knot_soundR (lo := lo) (hi := hi) (fi := fi) hT hs (rtG_rtR (m₀ := m) hlh hS hF) fuel n
    have hc : decide (f ∈ C) = false := by simpa using hfC
    rcases hO.fn f [] .ptr hf hc h1 h2 [] [] _ m (mr_startK h fun K hK => by cases hK; rfl) (fun _ => []) [] .nil with
      ⟨e, he⟩ | ⟨e, he⟩ | ⟨w, e, he⟩ | ⟨a, b, ha, hb, hP⟩
    · exact .inl ⟨e, he⟩
    · exact absurd he (hnf e)
    · have he' : knotWR mRt T fi (fueled fuel t) n w f #[] (startW m w) = .ub e := he
      rcases hw w with ⟨_, h⟩ | ⟨_, h, -⟩ <;> · rw [he'] at h; cases h
    · obtain ⟨H', L', M', m', v, u, -, hMS, -, -, h3, h4, h5⟩ := hP
      have hI := (knotR_keep (ninv_keeps m) rtG_keep (fueled fuel t) n f #[] m b hb h.ninv).1
      have hr : ∀ w, @RunFreed alStart m.objects.size k (a w) ∧ ∀ (i : Nat) (o : MemoryObject),
          (a w).1.objects[i]? = some o → i < m.objects.size → o.frame = none → o.live = false := by
        intro w
        have he' : knotWR mRt T fi (fueled fuel t) n w f #[] (startW m w) = .ok (a w) := ha w
        rcases hw w with ⟨_, h⟩ | ⟨r, h, h6⟩
        · rw [he'] at h; cases h
        · rw [he'] at h; cases h; exact h6
      refine .inr ⟨b, hb, ?_⟩
      subst h4
      exact end_arenaN hI hMS h5 (fun w => h3 w ▸ (hr w).1) (by have := (hr none).2; rw [h3 none] at this; exact this)
  rcases knotR_refU (ninv_keeps m) rtG_keep rtG_ref (T := T) (fi := fi) (fueled fuel t) n f #[] m h.ninv with
    ⟨e, he⟩ | he
  · unfold knotAR at key
    rw [he] at key
    rcases key with ⟨_, h⟩ | ⟨_, h, -⟩ <;> cases h
  · unfold knotAR at key ⊢
    rw [← he]; exact key

end PureVeir.Proof.Arena
