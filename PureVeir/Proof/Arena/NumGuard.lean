module

public import PureVeir.Proof.Arena.KeepR
public import PureVeir.Proof.Arena.KnotRS
public import PureVeir.Proof.Arena.NumRt
public import PureVeir.Proof.RcNumRt.Spec
public import PureVeir.Proof.RcNumRt.LinkCnt
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation

/-!
# The number runtime of a module against the model runtime

`NInv m₀ m`: `m` is a memory of a run that started at `m₀`: `HeapInv`, `NLA`, the objects of `m₀` have their places, and
every new object lies behind all objects before it. Live number objects are allowed.

* `rtN rt`: the nineteen entry points of `rt`; other symbols fail. `rtG I rt`: the same with a failure on a memory without
  `I`, and undefined behaviour where a result breaks `I`.
* `rtG_rtR`: with the contracts `RtSpec` and `FreeRun` of the code, the entry points `rtG (NInv m₀) rt` keep the relation of
  the arena simulation to the model runtime (`RtR`).
* `freeRun_cnt`: the module's runtime has `FreeRun`.
-/

@[expose] public section

namespace PureVeir.Proof.Arena

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof.RcMain
open PureVeir.Proof.NumAlloc (SameO RefU RefU.refl)
open PureVeir.Proof.Mpn (argPtr argWord toLimbs toLimbs_lval lval Norm Writes KernelRuns Wrapper gep_ptr NatCmp2N dmOp
  digitsOff)
open PureVeir.Proof.Mpn.Cnt (Own RetN HasCount FnC2 FnCN FnM2 WordSpecC OvfSpecC RtSpec Big2 kill kill_get kill_shape
  kill_size objAt_kill kill_heapInv kill_nla ViewC natObj_viewC natObj_parity DmCase RetM ArgInc cntRuntime
  cntRuntime_freeBig baseOracleC baseOracleC_free freeBigFn ptr_two)
open PureVeir.Proof.RcMain.Free (cntRep BigArg)

/-! ## The invariant -/

/-- The memories of a run that started at `m₀`. -/
structure NInv (m₀ m : MemoryState) : Prop where
  heap : HeapInv m
  nla : NLA m
  old : ∀ (i : Nat) (o : MemoryObject), m₀.objects[i]? = some o →
    ∃ o', m.objects[i]? = some o' ∧ o'.base = o.base ∧ o'.size = o.size
  ord : ∀ (j : Nat) (o : MemoryObject), m.objects[j]? = some o → m₀.objects.size ≤ j →
    ∀ (i : Nat) (o' : MemoryObject), i < j → m.objects[i]? = some o' → o'.base.toNat + o'.size < o.base.toNat

variable {m₀ m m' : MemoryState}

theorem NInv.refl (h : HeapInv m) (hn : NLA m) : NInv m m :=
  ⟨h, hn, fun _ o ho => ⟨o, ho, rfl, rfl⟩, fun j o hj hs => by
    have := (Array.getElem?_eq_some_iff.mp hj).1; omega⟩

/-- The same places, with other liveness. -/
theorem NInv.shape (h : NInv m₀ m) (hh : HeapInv m') (hn : NLA m')
    (h1 : ∀ (i : Nat) (o : MemoryObject), m.objects[i]? = some o → ∃ o', m'.objects[i]? = some o' ∧ o'.base = o.base ∧ o'.size = o.size)
    (h2 : ∀ (i : Nat) (o' : MemoryObject), m'.objects[i]? = some o' → ∃ o, m.objects[i]? = some o ∧ o'.base = o.base ∧ o'.size = o.size) :
    NInv m₀ m' := by
  refine ⟨hh, hn, fun i o hi => ?_, fun j o hj hs i o' hij hi => ?_⟩
  · obtain ⟨o1, a1, a2, a3⟩ := h.old i o hi
    obtain ⟨o2, b1, b2, b3⟩ := h1 i o1 a1
    exact ⟨o2, b1, b2.trans a2, b3.trans a3⟩
  · obtain ⟨o1, a1, a2, -⟩ := h2 j o hj
    obtain ⟨o2, b1, b2, b3⟩ := h2 i o' hi
    rw [a2, b2, b3]; exact h.ord j o1 a1 hs i o2 hij b1

theorem NInv.same (h : NInv m₀ m) (hs : SameO m m') : NInv m₀ m' := by
  obtain ⟨ho, hg, hd⟩ := hs
  refine h.shape ⟨fun s i hi => ?_, fun o hoo => h.heap.2 o (ho ▸ hoo)⟩ (h.nla.of_objects ho hd)
    (fun i o hi => ⟨o, by rw [ho]; exact hi, rfl, rfl⟩) fun i o hi => ⟨o, by rw [← ho]; exact hi, rfl, rfl⟩
  rw [ho]; exact h.heap.1 s i (hg ▸ hi)

theorem ninv_keeps (m₀ : MemoryState) : Keeps (NInv m₀) := by
  refine ⟨fun m m' h hs => h.same hs, fun m h => ⟨h.heap, h.nla.depth_succ, h.old, h.ord⟩, fun m d h hd => ?_,
    fun m m' n p h ha => ?_⟩
  · refine h.shape (heapInv_popFrame h.heap d) (popFrame_nla h.nla hd) (fun i o hi => ?_) fun i o' h' => ?_
    · refine ⟨if o.frame = some (d + 1) then { o with live := false } else o, ?_, ?_, ?_⟩
      · simp only [MemoryState.popFrame, Array.getElem?_map, hi, Option.map_some]
      · split <;> rfl
      · split <;> rfl
    · simp only [MemoryState.popFrame, Array.getElem?_map, Option.map_eq_some_iff] at h'
      obtain ⟨o, ho, rfl⟩ := h'
      exact ⟨o, ho, by split <;> rfl, by split <;> rfl⟩
  · obtain ⟨hn, hd⟩ := alloc_nla h.nla ha
    obtain ⟨rfl, hlt, hb, -, hp⟩ := alloc_ok ha
    refine ⟨⟨⟨fun s i hi => ?_, fun o ho => ?_⟩, hn, fun i o hi => ?_, fun j o hj hs i o' hij hi => ?_⟩, hd⟩
    · have := h.heap.1 s i hi
      simp only [Array.size_push]; omega
    · rcases Array.mem_push.1 ho with ho | rfl
      · exact h.heap.2 o ho
      · exact ⟨hlt, fun _ => by show 0 < p.address.toNat; omega⟩
    · obtain ⟨o', h1, h2⟩ := h.old i o hi
      refine ⟨o', ?_, h2⟩
      have := (Array.getElem?_eq_some_iff.mp h1).1
      simp only [Array.getElem?_push]
      rw [ite_eq_right (by omega)]; exact h1
    · have hjs := (Array.getElem?_eq_some_iff.mp hj).1
      simp only [Array.size_push] at hjs
      simp only [Array.getElem?_push] at hj hi
      rw [ite_eq_right (by omega)] at hi
      split at hj
      · cases hj; exact hb o' (Array.mem_of_getElem? hi)
      · exact h.ord j o hj hs i o' hij hi

/-- A run that only makes objects. -/
theorem NInv.own {X : List Nat} (h : NInv m₀ m) (hO : Own m m' X) : NInv m₀ m' := by
  have hold : ∀ (j : Nat) (o : MemoryObject), m'.objects[j]? = some o → j < m.objects.size → m.objects[j]? = some o := by
    intro j o hj hlt
    have h1 := hO.grow.objs j _ (Array.getElem?_eq_getElem hlt)
    rw [hj] at h1; cases h1; exact Array.getElem?_eq_getElem hlt
  refine ⟨hO.heap, fun o ho k hk hlt => ?_, fun i o hi => ?_, fun j o hj hs i o' hij hi => ?_⟩
  · obtain ⟨j, hj⟩ := Array.mem_iff_getElem?.mp ho
    rcases Nat.lt_or_ge j m.objects.size with h1 | h1
    · exact h.nla o (Array.mem_of_getElem? (hold j o hj h1)) k hk (by rw [← hO.depth]; exact hlt)
    · rw [(hO.new j o hj h1).1] at hk; cases hk
  · obtain ⟨o', h1, h2⟩ := h.old i o hi
    exact ⟨o', hO.grow.objs i o' h1, h2⟩
  · rcases Nat.lt_or_ge j m.objects.size with h1 | h1
    · exact h.ord j o (hold j o hj h1) hs i o' hij (hold i o' hi (by omega))
    · exact hO.grow.ord j o hj h1 i o' hij hi

theorem NInv.kill {i : Nat} (h : NInv m₀ m) : NInv m₀ (kill i m) := by
  refine h.shape (kill_heapInv h.heap) (kill_nla h.nla) (fun k o hk => ?_) fun k o' hk => ?_
  · refine ⟨if i = k then { o with live := false } else o, ?_, by split <;> rfl, by split <;> rfl⟩
    rw [kill_get, hk]; split <;> rfl
  · obtain ⟨o, h1, h2, h3, -⟩ := kill_shape hk
    exact ⟨o, h1, h2, h3⟩

/-- **The base of a new object is that of no other object.** -/
theorem NInv.baseUniq (h : NInv m₀ m) {i a s : Nat} (ho : ObjAt m i a s) (hi : m₀.objects.size ≤ i) :
    BaseUniq m i a := by
  obtain ⟨o, h1, -, -, h2, -⟩ := ho
  intro k o' hk hb
  rcases Nat.lt_trichotomy k i with h3 | h3 | h3
  · have := h.ord i o h1 hi k o' h3 hk; omega
  · exact h3
  · have := h.ord k o' hk (by omega) i o h3 h1; omega

/-! ## The guarded runtime -/

/-- `s` is an entry point of the runtime. -/
def IsRt (s : ByteArray) : Prop := ∃ q ∈ rtDecls, q.1 = s

open Classical in
/-- **The entry points of the runtime `rt`**; other symbols fail. -/
noncomputable def rtN (rt : CallOracle) : CallOracle := fun s a m => if IsRt s then rt s a m else .fail none

open Classical in
/-- `rtN rt` with a failure on a memory without `I`, and undefined behaviour where the result breaks `I`. -/
noncomputable def rtG (I : MemoryState → Prop) (rt : CallOracle) : CallOracle := fun s a m =>
  if I m then
    match rtN rt s a m with
    | .ok r => if I r.1 ∧ r.1.depth = m.depth then .ok r else .ub none
    | .fail e => .fail e
    | .ub e => .ub e
  else .fail none

variable {I : MemoryState → Prop} {rt : CallOracle}

theorem rtG_ok {s : ByteArray} {a : Array RuntimeValue} {r : MemoryState × Array RuntimeValue}
    (h : rtG I rt s a m = .ok r) : rtN rt s a m = .ok r ∧ I r.1 ∧ r.1.depth = m.depth := by
  unfold rtG at h
  split at h
  · split at h
    · rename_i hg
      split at h
      · rename_i hr; cases h; exact ⟨hg, hr⟩
      · cases h
    · cases h
    · cases h
  · cases h

theorem rtG_keep : KeepO I (rtG I rt) := fun _ _ _ _ h _ => (rtG_ok h).2

theorem rtG_ref : RefO I (rtG I rt) (rtN rt) := by
  intro s a m hm
  unfold rtG
  rw [ite_eq_left hm]
  cases rtN rt s a m with
  | ok r =>
    dsimp only
    split
    · exact .inr rfl
    · exact .inl ⟨none, rfl⟩
  | fail e => exact .inr rfl
  | ub e => exact .inl ⟨e, rfl⟩

theorem rtG_spec {s : ByteArray} (hs : IsRt s) {a : Array RuntimeValue} {Q : MemoryState × Array RuntimeValue → Prop}
    (h : I m → OkOrFail (rt s a m) fun r => Q r ∧ I r.1 ∧ r.1.depth = m.depth) : OkOrFail (rtG I rt s a m) Q := by
  unfold rtG
  by_cases hm : I m
  · rw [ite_eq_left hm]
    have e : rtN rt s a m = rt s a m := by unfold rtN; rw [ite_eq_left hs]
    rw [e]
    rcases h hm with ⟨op, h1⟩ | ⟨r, h1, h2, h3⟩
    · rw [h1]; exact .inl ⟨op, rfl⟩
    · rw [h1]; exact .inr ⟨r, by dsimp only; rw [ite_eq_left h3], h2⟩
  · rw [ite_eq_right hm]; exact .inl ⟨none, rfl⟩

/-! ## The contracts for the arena run -/

section
variable {s : ByteArray}

theorem retN_inv {n : Nat} {r : MemoryState × Array RuntimeValue} (h : NInv m₀ m) (hr : RetN m n r) :
    RetN m n r ∧ NInv m₀ r.1 ∧ r.1.depth = m.depth := by
  obtain ⟨X, p, h1, h2, h3, h4⟩ := id hr
  exact ⟨hr, h.own h3, h3.depth⟩

theorem rtOp2_of {P : Nat → Nat → Prop} {op : Nat → Nat → Nat} (hs : IsRt s) (h : FnC2 (rt s) P op) :
    RtOp2 (rtG (NInv m₀) rt s) P op := by
  intro m p q a b ha hb hP
  refine rtG_spec hs fun hi => ?_
  rw [ptr_two]
  exact (h m _ _ a b hi.heap hi.nla p.address.toNat_lt q.address.toNat_lt ha hb hP).mono fun r hr => retN_inv hi hr

/-- A linked primitive of two numbers. -/
theorem rtOp2_ofN {op : List Nat → Nat} (hs : IsRt s) (h : FnCN (rt s) 2 op) :
    RtOp2 (rtG (NInv m₀) rt s) (fun _ _ => True) fun a b => op [a, b] := by
  intro m p q a b ha hb _
  exact rtG_spec hs fun hi => (h m [(p, a), (q, b)] hi.heap hi.nla rfl (by simp [ha, hb])).mono fun r hr => retN_inv hi hr

/-- A linked primitive of one number. -/
theorem rtOp1_of {op : List Nat → Nat} (hs : IsRt s) (h : FnCN (rt s) 1 op) :
    RtOp1 (rtG (NInv m₀) rt s) fun a => op [a] := by
  intro m p a ha
  exact rtG_spec hs fun hi => (h m [(p, a)] hi.heap hi.nla rfl (by simp [ha])).mono fun r hr => retN_inv hi hr

theorem rtCmp2_of {rel : Nat → Nat → Bool} (hs : IsRt s) (h : NatCmp2N cntRep (rt s) rel) :
    RtCmp2 (rtG (NInv m₀) rt s) rel BigArg := by
  intro m p q a b ha hb hP
  refine rtG_spec hs fun hi => ?_
  refine (h m p q a b hi.heap hi.nla ha hb hP).mono fun r hr => ⟨hr, ?_⟩
  rw [hr.1]; exact ⟨hi, rfl⟩

theorem rtDiv_of (hs : IsRt s) (h : FnM2 (rt s) true) : RtOp2 (rtG (NInv m₀) rt s) (fun _ _ => True) (· / ·) := by
  intro m p q a b ha hb _
  refine rtG_spec hs fun hi => ?_
  obtain ⟨as, va, rfl⟩ := natObj_viewC ha
  obtain ⟨bs, vb, rfl⟩ := natObj_viewC hb
  rw [ptr_two]
  refine (h m _ _ as bs hi.heap hi.nla p.address.toNat_lt q.address.toNat_lt va vb (fun h => by cases h)).mono fun r hr => ?_
  rcases hr with ⟨hr, -⟩ | ⟨-, hr⟩
  · exact retN_inv hi hr
  · cases hr.1

theorem viewC_len {a n : Nat} {ls : List Nat} (h : ViewC m a ls) (hn : lval ls = n) (h0 : n ≠ 0) :
    (toLimbs n).length = ls.length := by
  rcases h with ⟨x, h1, -, rfl⟩ | ⟨d, -, h2, -⟩
  · have hx : x = n := by rw [← hn, PureVeir.Proof.Mpn.lval_singleton]
    subst hx
    have hN : Norm [x] := PureVeir.Proof.Mpn.norm_singleton_iff.mpr ⟨by omega, h0⟩
    rw [← hn, toLimbs_lval hN]; rfl
  · rw [← hn, toLimbs_lval h2]

/-- The case of the code is that of the model. -/
theorem modArg_iff {a b : Nat} {as bs : List Nat} (va : ViewC m a as) (vb : ViewC m b bs) :
    DmCase a false as bs ↔ ModArg (lval as) (lval bs) := by
  have hp := natObj_parity va.natObj
  unfold DmCase ModArg
  rw [hp]
  refine ⟨fun ⟨_, h1, h2⟩ => ⟨h1, ?_⟩, fun ⟨h1, h2⟩ => ⟨rfl, h1, ?_⟩⟩
  · rw [viewC_len va rfl (by omega)]
    by_cases h0 : lval bs = 0
    · exact .inl h0
    · rw [viewC_len vb rfl h0]; exact h2
  · rw [viewC_len va rfl (by omega)] at h2
    by_cases h0 : lval bs = 0
    · exact .inl h0
    · rw [viewC_len vb rfl h0] at h2; exact h2

theorem rtMod_of (hs : IsRt s) (h : FnM2 (rt s) false) : RtMod (rtG (NInv m₀) rt s) := by
  intro m p q a b ha hb hc
  refine rtG_spec hs fun hi => ?_
  obtain ⟨as, va, rfl⟩ := natObj_viewC ha
  obtain ⟨bs, vb, rfl⟩ := natObj_viewC hb
  rw [ptr_two]
  refine (h m _ _ as bs hi.heap hi.nla p.address.toNat_lt q.address.toNat_lt va vb (fun _ => hc)).mono fun r hr => ?_
  rcases hr with ⟨hr, hn⟩ | ⟨⟨h1, h2, -, h4, h5⟩, hy⟩
  · obtain ⟨h1, h2⟩ := retN_inv hi hr
    exact ⟨.inl ⟨h1, fun h => hn ((modArg_iff va vb).mpr h)⟩, h2⟩
  · refine ⟨.inr ⟨⟨?_, h4, h5⟩, (modArg_iff va vb).mp hy⟩, hi.same ⟨h4.objects, h4.globals, h4.depth⟩, h4.depth⟩
    rw [h1]; simp only [argPtr, PureVeir.Proof.ptrAt_toNat]

/-- **The run of `pg_free_big` on a number object**: the digits die, then the object. -/
def FreeRun (rt : CallOracle) : Prop :=
  ∀ (m : MemoryState) (i j a b s s' : Nat), NLA m → ObjAt m i a s → 32 ≤ s → j ≠ i → ObjAt m j b s' → 0 < s' →
    WordAt m (a + 24) b → BaseUniq m i a → BaseUniq m j b →
    OkOrFail (rt (sym "pg_free_big") #[.addr (.val (ptrAt a))] m) fun r =>
      r = (kill i (kill j m), #[.addr (.val (ptrAt a))])

theorem isRt_free : IsRt (sym "pg_free_big") := ⟨rtDecl "pg_free_big" [.ptr] .ptr, by simp [rtDecls], rfl⟩

theorem rtFree_of (h : FreeRun rt) : @RtFree (numB m₀.objects.size) (rtG (NInv m₀) rt (sym "pg_free_big")) := by
  intro m i j a b s s' hK hi hs hji hj hs' hw
  obtain ⟨k1, k2⟩ := hK _ rfl
  refine rtG_spec isRt_free fun hI => ?_
  have u1 := hI.baseUniq hi k1
  have u2 := hI.baseUniq hj k2
  refine (h m i j a b s s' hI.nla hi hs hji hj hs' hw u1 u2).mono fun r hr => ?_
  subst hr
  exact ⟨⟨u1, u2, rfl⟩, hI.kill.kill, rfl⟩
end

/-! ## The entry points are related -/

/-- **The guarded entry points of a runtime with its contracts keep the relation** to the model runtime. -/
theorem rtG_rtR {lo hi : Nat} {Comp : ByteArray → Bool} (hlh : lo < hi) (hS : RtSpec rt) (hF : FreeRun rt) :
    @RtR (numB m₀.objects.size) lo hi Comp mRt (rtG (NInv m₀) rt) := by
  letI : NumB := numB m₀.objects.size
  have hk : NumB.k ≠ none := fun h => by cases h
  have hm : ∀ q ∈ rtDecls, IsRt q.1 := fun q hq => ⟨q, hq, rfl⟩
  have hbit : ∀ o : BitOp, IsRt (sym o.big) → FunR lo hi Comp [.ptr, .ptr] .ptr (fun w => mRt w (sym o.big))
      (rtG (NInv m₀) rt (sym o.big)) := fun o hs => by
    simp only [mRt_bit]; exact op2_fun hk (rtOp2_of hs (hS.bit o))
  refine ⟨fun q hq => ?_, fun f hf a m => ?_⟩
  · have hs := hm q hq
    simp only [rtDecls, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [rtDecl] at hs ⊢
    · simp only [mRt_add]; exact op2_fun hk (rtOp2_of hs hS.add)
    · simp only [mRt_sub]; exact op2_fun hk (rtOp2_of hs hS.sub)
    · simp only [mRt_mul]; exact op2_fun hk (rtOp2_of hs hS.mul)
    · simp only [mRt_div]; exact op2_fun hk (rtDiv_of hs hS.div)
    · simp only [mRt_mod]; exact mod_fun hk (rtMod_of hs hS.mod)
    · simp only [mRt_eq]; exact cmp2_fun (rtCmp2_of hs hS.eq)
    · simp only [mRt_lt]; exact cmp2_fun (rtCmp2_of hs hS.lt)
    · simp only [mRt_le]; exact cmp2_fun (rtCmp2_of hs hS.le)
    · simp only [mRt_word]
      exact word_fun hk fun m x => rtG_spec hs fun hi => (hS.word m x hi.heap hi.nla).mono fun r hr => retN_inv hi hr
    · simp only [mRt_ovf]
      exact ovf_fun hk fun m x y => rtG_spec hs fun hi => (hS.ovf m x y hi.heap hi.nla).mono fun r hr => retN_inv hi hr
    · simp only [mRt_pow]; exact op2_fun hk (rtOp2_ofN hs (hS.calls _ (List.getElem_mem (l := natCalls) (n := 0) (by decide))))
    · simp only [mRt_shiftl]; exact op2_fun hk (rtOp2_ofN hs (hS.calls _ (List.getElem_mem (l := natCalls) (n := 1) (by decide))))
    · simp only [mRt_shiftr]; exact op2_fun hk (rtOp2_of hs hS.shiftr)
    · exact hbit .land hs
    · exact hbit .lor hs
    · exact hbit .xor hs
    · simp only [mRt_gcd]; exact op2_fun hk (rtOp2_ofN hs (hS.calls _ (List.getElem_mem (l := natCalls) (n := 2) (by decide))))
    · simp only [mRt_log2]; exact op1_fun hk (rtOp1_of hs (hS.calls _ (List.getElem_mem (l := natCalls) (n := 3) (by decide))))
    · simp only [mRt_free]; exact free_fun hlh hk (rtFree_of hF)
  · have hn : ¬ IsRt f := fun ⟨q, hq, he⟩ => hf q hq he
    refine ⟨none, ?_⟩
    unfold rtG rtN
    rw [ite_eq_right hn]
    split <;> rfl

/-! ## `pg_free_big` of the module's runtime -/

theorem kill_pop {i j : Nat} (h : NLA m) :
    (kill i (kill j { m with depth := m.depth + 1 })).popFrame m.depth = kill i (kill j m) := by
  have h1 : NLA (kill i (kill j m)) := kill_nla (kill_nla h)
  exact popFrame_depth_nla h1

/-- **The code of `pg_free_big`**, from the two objects alone. -/
theorem freeBigFn_raw {T : MTy → TypeAttr} {call : CallOracle} {pa : LLVM.PointerType}
    (hP : (T .ptr).val = .llvmPointerType pa) (hfree : ∀ a m, call (sym "pg_free") a m = pgFreeModel a m)
    {i j a b s s' : Nat} (hn : NLA m) (hi : ObjAt m i a s) (hs : 32 ≤ s) (hji : j ≠ i) (hj : ObjAt m j b s')
    (hs' : 0 < s') (h24 : WordAt m (a + 24) b) (ui : BaseUniq m i a) (uj : BaseUniq m j b) (F : Nat) :
    runFuncCFG T call (F + 1) freeBigFn #[argPtr a] m = .ok (kill i (kill j m), #[argPtr a]) := by
  have hlt : a < 2 ^ 64 := by have := PureVeir.Proof.RcMain.Free.objAt_lt hi; omega
  let me : MemoryState := { m with depth := m.depth + 1 }
  have hl : me.llvmLoad (ptrAt (a + 24)) (T .ptr) = .ok (.addr (.val (ptrAt b))) :=
    llvmLoad_ptr_of_wordAt (m := me) h24 (by omega) hP
  have k1 : pgFreeModel #[.addr (.val (ptrAt b))] me = .ok (kill j me, #[.addr (.val (ptrAt b))]) :=
    pgFree_at (m := me) hj hs' fun k o hk hb _ _ _ => uj k o hk hb
  have k2 : pgFreeModel #[.addr (.val (ptrAt a))] (kill j me) = .ok (kill i (kill j me), #[.addr (.val (ptrAt a))]) :=
    pgFree_at (objAt_kill (m := me) hi hji.symm) (by omega) fun k o hk hb _ _ _ => ui.kill (j := j) k o hk hb
  have hg : gepSem (.val (ptrAt a)) digitsOff = .val (ptrAt (a + 24)) := gep_ptr a 24 hlt
  have hp := kill_pop (i := i) (j := j) hn
  simp only [me] at hl k1 k2
  simp [runFuncCFG, freeBigFn, bindArgs, bindInto, runFrom_succ, execOps, execOp, Regs.set, argPtr, hg, hl, hfree,
    k1, k2, termExit, hp]

theorem freeRun_cnt {T : MTy → TypeAttr} {W : Wrapper} (hW : W.Ok)
    (hTp : ∃ pa : LLVM.PointerType, (T .ptr).val = .llvmPointerType pa) (F : Nat) (K : CallOracle) :
    FreeRun (cntRuntime W T F K) := by
  obtain ⟨pa, hP⟩ := hTp
  intro m i j a b s s' hn hi hs hji hj hs' hw ui uj
  rw [cntRuntime_freeBig]
  refine hW.ok _ _ _ _ _ ?_
  cases F with
  | zero => exact .inl ⟨none, by simp [runFuncCFG, freeBigFn, bindArgs, runFrom]⟩
  | succ F => exact .inr ⟨_, freeBigFn_raw hP (fun a m => by rw [baseOracleC_free]) hn hi hs hji hj hs' hw ui uj F, rfl⟩

end PureVeir.Proof.Arena
