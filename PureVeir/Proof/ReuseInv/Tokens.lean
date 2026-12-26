module

public import PureVeir.Proof.ReuseInv.General
public import PureVeir.Proof.ReuseInv.GenEq
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory
import all Veir.Data.LLVM.Int.Basic
import Std.Data.String.ToNat

/-!
# The counting invariant with tokens

Between a reset and its reuse, the token is the memory of a detached object of the universe that no
counted object and no reference held outside points to. `CHeapK U m G T K` is the owned-only counting
invariant `CHeap U m G T` with the tokens `K` (`TokOK`). It is kept by the heap operations of the owned-only
emitted code: an increment (`CHeapK.inc`, the owned-only `incCall_spec`), a decrement (`CHeapK.dec`,
`decCall_spec`), an allocation (`CHeapK.alloc`, `CHeap.alloc`) and a change of frame
(`CHeapK.frame`); the unique reset adds its token (`CHeapK.reset`) and the reuse in place consumes
one (`CHeapK.reuse`). These are the invariant steps a fragment rule for reset/reuse composes.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure

/-- The token `g` beside the counted heap `G` with the references `T`: the memory of a detached
    object of the universe, not an object of the heap and referenced neither from outside nor
    from a field. -/
structure TokOK (U G : List CEnt) (m : MemoryState) (T : List Nat) (g : CEnt) : Prop where
  tok : Token m g
  mem : g ∈ U
  notG : ∀ e ∈ G, e.a ≠ g.a
  notT : T.count g.a = 0
  notWs : ∀ e ∈ G, g.a ∉ e.ws

/-- **The counting invariant with the tokens `K`.** -/
structure CHeapK (U : List CEnt) (m : MemoryState) (G : List CEnt) (T : List Nat)
    (K : List CEnt) : Prop where
  heap : CHeap U m G T
  toks : ∀ g ∈ K, TokOK U G m T g
  nodup : (K.map CEnt.a).Nodup

/-! ## The token across allocations and stores -/

theorem Token.newObj {m m' : MemoryState} {g e : CEnt} (ht : Token m g) (hN : NewObj m m' e) :
    Token m' g := by
  have hlt := ht.lt
  have hsz := ht.size
  obtain ⟨o, hoi, hl, hf, hob, hos, holt⟩ := ht.obj
  obtain ⟨on, hobjs, hb, hs, -, -⟩ := hN.objects
  have hpast := hN.past o (Array.mem_of_getElem? hoi)
  have hgi : g.i < m.objects.size := (Array.getElem?_eq_some_iff.mp hoi).1
  refine ⟨ht.even, ht.ne0, ht.lt, ht.len, ht.size, ⟨o, ?_, hl, hf, hob, hos, holt⟩,
    fun j o' hj hb' hf' hl' hs' => ?_, ⟨ht.count.1, fun j hj => ?_⟩, fun j o' hj hji hs' => ?_⟩
  · rw [hobjs, Array.getElem?_push]
    simp only [Nat.ne_of_lt hgi, ite_false]
    exact hoi
  · rw [hobjs, Array.getElem?_push] at hj
    split at hj
    · cases hj; omega
    · exact ht.uniq j o' hj hb' hf' hl' hs'
  · simp only [leBytes_length] at hj
    rw [hN.bytes _ (by omega) (by omega)]
    exact ht.count.2 j (by simpa using hj)
  · rw [hobjs, Array.getElem?_push] at hj
    split at hj
    · cases hj; exact .inr (by omega)
    · exact ht.excl j o' hj hji hs'

theorem Token.of_store {m m' : MemoryState} {g : CEnt} {q len : Nat} (ht : Token m g)
    (hs : SameOutside m m' q len) (hd : q + len ≤ g.a ∨ g.a + g.s ≤ q) : Token m' g := by
  have hlt := ht.lt
  have hsz := ht.size
  obtain ⟨o, hoi, hl, hf, hob, hos, holt⟩ := ht.obj
  exact ⟨ht.even, ht.ne0, ht.lt, ht.len, ht.size,
    ⟨o, by rw [hs.objects]; exact hoi, hl, hf, hob, hos, holt⟩,
    fun j o' hj => ht.uniq j o' (by rw [← hs.objects]; exact hj),
    ht.count.of_sameOutside hs (by omega) (by omega),
    fun j o' hj => ht.excl j o' (by rw [← hs.objects]; exact hj)⟩

theorem count_tail_zero {a c : Nat} {T : List Nat} (h : (a :: T).count c = 0) : T.count c = 0 := by
  rw [List.count_cons] at h
  exact (Nat.add_eq_zero_iff.mp h).1

/-! ## The heap operations of the owned-only code keep the tokens -/

/-- **An increment** (the owned-only `incCall_spec`: `pg_inc` of a reference `p`) keeps the tokens. -/
theorem CHeapK.inc {U G : List CEnt} {m m' : MemoryState} {T : List Nat} {K : List CEnt} {p : Nat}
    (h : CHeapK U m G T K) (hp : p % 2 = 1 ∨ p ∈ T ++ G.flatMap CEnt.ws)
    (h' : CHeap U m' G (p :: T)) (hf : DFrame G m m') : CHeapK U m' G (p :: T) K := by
  refine ⟨h', fun g hg => ?_, h.nodup⟩
  have hk := h.toks g hg
  have hpg : p ≠ g.a := by
    rintro rfl
    rcases hp with hp | hp
    · have := hk.tok.even; omega
    · rcases List.mem_append.mp hp with hp | hp
      · exact (List.count_eq_zero.mp hk.notT) hp
      · obtain ⟨e, he, hpe⟩ := List.mem_flatMap.mp hp
        exact hk.notWs e he hpe
  refine ⟨hk.tok.dframe hf (tokDisj_of_cheap h.heap hk.mem hk.notG), hk.mem, hk.notG, ?_, hk.notWs⟩
  rw [List.count_cons, hk.notT]
  simp [hpg]

/-- **A decrement** (the owned-only `decCall_spec`: `pg_dec` of a reference held outside, which may free
    objects) keeps the tokens. -/
theorem CHeapK.dec {U G G' : List CEnt} {m m' : MemoryState} {T : List Nat} {K : List CEnt}
    {a : Nat} (h : CHeapK U m G (a :: T) K) (h' : CHeap U m' G' T) (hsub : G'.Sublist G)
    (hf : DFrame G m m') : CHeapK U m' G' T K := by
  refine ⟨h', fun g hg => ?_, h.nodup⟩
  have hk := h.toks g hg
  exact ⟨hk.tok.dframe hf (tokDisj_of_cheap h.heap hk.mem hk.notG), hk.mem,
    fun e he => hk.notG e (hsub.subset he), count_tail_zero hk.notT,
    fun e he => hk.notWs e (hsub.subset he)⟩

/-- **An allocation** (the owned-only `CHeap.alloc`: a new counted object with the fields `Lf`) keeps the
    tokens. -/
theorem CHeapK.alloc {U G : List CEnt} {m m' : MemoryState} {Lf Tk : List Nat} {K : List CEnt}
    {e : CEnt} (h : CHeapK U m G (Lf ++ Tk) K) (hcl : CClosed G (Lf ++ Tk)) (hN : NewObj m m' e)
    (hws : e.ws = Lf) (hc : CObj m' e 1) : CHeapK (e :: U) m' (e :: G) (e.a :: Tk) K := by
  obtain ⟨hch, -, -⟩ := CHeap.alloc h.heap hcl hN hws hc
  refine ⟨hch, fun g hg => ?_, h.nodup⟩
  have hk := h.toks g hg
  obtain ⟨o, ho, hob, hos⟩ := h.heap.uobj g hk.mem
  have hpast := hN.past o (Array.mem_of_getElem? ho)
  have hne : e.a ≠ g.a := by omega
  have hLT := hk.notT
  rw [List.count_append] at hLT
  refine ⟨hk.tok.newObj hN, List.mem_cons_of_mem _ hk.mem, fun e' he' => ?_, ?_, fun e' he' => ?_⟩
  · rcases List.mem_cons.mp he' with rfl | he'
    · exact hne
    · exact hk.notG e' he'
  · rw [List.count_cons]; simp [hne]; omega
  · rcases List.mem_cons.mp he' with rfl | he'
    · rw [hws]; exact List.count_eq_zero.mp (by omega)
    · exact hk.notWs e' he'

/-- **A change of frame** (a call's frame, the return: the owned-only `DFrame` with the heap unchanged)
    keeps the tokens. -/
theorem CHeapK.frame {U G : List CEnt} {m m' : MemoryState} {T : List Nat} {K : List CEnt}
    (h : CHeapK U m G T K) (h' : CHeap U m' G T) (hf : DFrame G m m') : CHeapK U m' G T K :=
  ⟨h', fun g hg => let hk := h.toks g hg
    ⟨hk.tok.dframe hf (tokDisj_of_cheap h.heap hk.mem hk.notG), hk.mem, hk.notG, hk.notT, hk.notWs⟩,
    h.nodup⟩

/-! ## Reset and reuse -/

/-- **The unique reset adds its token**: the object `g` of count `1` leaves the heap, its fields
    are held outside, its memory is a new token. -/
theorem CHeapK.reset {U s t : List CEnt} {m m' : MemoryState} {T : List Nat} {K : List CEnt}
    {g : CEnt} (h : CHeapK U m (s ++ g :: t) (g.a :: T) K)
    (h1 : refs (s ++ g :: t) (g.a :: T) g.a = 1) {tg : Nat} (htg : BytesVal m (g.a + 7) 1 tg) (h245 : tg ≠ 245)
    (hs : SameOutside m m' (g.a + 6) 1) :
    CHeapK U m' (s ++ t) (g.ws ++ T) (g :: K) := by
  obtain ⟨hc, htok, hT0, hself, hws, hne⟩ := reset_unique h.heap h1 htg h245 hs
  have hgG : g ∈ s ++ g :: t := by simp
  have hgU : g ∈ U := h.heap.sub g hgG
  have hsub : ∀ e ∈ s ++ t, e ∈ s ++ g :: t := fun e he => by
    rcases List.mem_append.mp he with he | he
    · exact List.mem_append_left _ he
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ he)
  refine ⟨hc, fun g' hg' => ?_, ?_⟩
  · rcases List.mem_cons.mp hg' with rfl | hg'
    · exact ⟨htok, hgU, hne, by rw [List.count_append, hT0, List.count_eq_zero.mpr hself], hws⟩
    · have hk := h.toks g' hg'
      have hgg : g.a ≠ g'.a := hk.notG g hgG
      have hd := h.heap.udisj.disj g hgU g' hk.mem hgg
      have h8 := h.heap.udisj.size g hgU
      refine ⟨hk.tok.of_store hs (by omega), hk.mem, fun e he => hk.notG e (hsub e he), ?_,
        fun e he => hk.notWs e (hsub e he)⟩
      rw [List.count_append, count_tail_zero hk.notT, List.count_eq_zero.mpr (hk.notWs g hgG)]
  · refine List.nodup_cons.mpr ⟨fun hm => ?_, h.nodup⟩
    obtain ⟨g', hg', hga⟩ := List.mem_map.mp hm
    exact (h.toks g' hg').notG g hgG hga.symm

/-- **The reuse in place consumes a token**: the stores of the header and the fields `ys` into the
    token `g` put `{g with ws := ys}` into the heap; the other tokens stay. -/
theorem CHeapK.reuse {U G : List CEnt} {m m' : MemoryState} {T : List Nat} {K : List CEnt}
    {g : CEnt} {ys : List Nat} (h : CHeapK U m G (ys ++ T) (g :: K)) (hys : g.a ∉ ys)
    (hlen : ys.length = g.ws.length) (hst : ReuseStores m m' g ys) :
    CHeapK (reuseU U g ys) m' ({ g with ws := ys } :: G) (g.a :: T) K := by
  have hk := h.toks g (by simp)
  have hT0 : T.count g.a = 0 := by
    have := hk.notT; rw [List.count_append] at this; omega
  have hch := reuse_inplace h.heap hk.mem hk.tok hk.notG hT0 hk.notWs hys hlen hst
  obtain ⟨hgK, hnd⟩ := List.nodup_cons.mp h.nodup
  refine ⟨hch, fun g' hg' => ?_, hnd⟩
  have hk' := h.toks g' (List.mem_cons_of_mem _ hg')
  have hne : g'.a ≠ g.a := fun he => hgK (List.mem_map.mpr ⟨g', hg', he⟩)
  have hd := h.heap.udisj.disj g' hk'.mem g hk.mem hne
  have hsz := hk.tok.size
  have hYT := hk'.notT
  rw [List.count_append] at hYT
  refine ⟨hk'.tok.of_store hst.same (by rw [hlen]; omega), ?_, fun e he => ?_, ?_,
    fun e he => ?_⟩
  · have := mem_reuseU ys hk'.mem (g := g)
    simpa [hne] using this
  · rcases List.mem_cons.mp he with rfl | he
    · exact Ne.symm hne
    · exact hk'.notG e he
  · rw [List.count_cons]; simp [Ne.symm hne]; omega
  · rcases List.mem_cons.mp he with rfl | he
    · show g'.a ∉ ys
      exact List.count_eq_zero.mp (by omega)
    · exact hk'.notWs e he

/-! ## The emitted reuse in place on the invariant with tokens -/

section
variable {T : MTy → TypeAttr} {call : CallOracle}

/-- The decrements of the unique path keep every token disjoint from the heap. -/
theorem reset_dec_loopK {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) {sg16 : IntegerType.Signedness}
    (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩) {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fd : Nat)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fd + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    {U : List CEnt} {g : CEnt} (hgU : g ∈ U) (M : Nat) :
    ∀ (ks : List Nat) (c : Nat) (regs : Regs) (m : MemoryState) (G : List CEnt) (L : List Nat),
      (∀ k ∈ ks, k < g.ws.length) → regs "x0" = some (.addr (.val ⟨UInt64.ofNat g.a⟩)) →
      Token m g → FieldsAt m g → (∀ e ∈ G, e.a ≠ g.a) → CHeap U m G (selK g M false ks ++ L) →
      OkOrFail (execOps T call (rmOps "pg_dec" false M ks c) (regs, m)) fun r =>
        r.1 "x0" = regs "x0" ∧ Token r.2 g ∧ FieldsAt r.2 g ∧
          ∃ G', G'.Sublist G ∧ CHeap U r.2 G' L ∧
            ∀ g' : CEnt, Token m g' → TokDisj G g' → Token r.2 g'
  | [], c, regs, m, G, L, _, _, ht, hfa, _, h => by
    simp only [rmOps, execOps_nil]
    exact .ok ⟨rfl, ht, hfa, G, List.Sublist.refl _, by simpa [selK] using h, fun _ h1 _ => h1⟩
  | k :: ks, c, regs, m, G, L, hks, hx, ht, hfa, hne, h => by
    have hk := hks k (by simp)
    have hks' : ∀ k ∈ ks, k < g.ws.length := fun k' hk' => hks k' (by simp [hk'])
    by_cases hb : M.testBit k = false
    · have hsel : selK g M false (k :: ks) = g.ws[k] :: selK g M false ks := by
        simp [selK, hb, List.getElem?_eq_getElem hk]
      rw [hsel] at h
      simp only [rmOps, hb, ite_true]
      rw [execOps_append]
      have hlt := ht.lt
      have hsz := ht.size
      have hw : WordAt m (g.a + 8 + 8 * k) g.ws[k] := ht.obj.scalarAt (by omega) (by omega) (hfa k hk)
      have hwl : g.ws[k] < 2 ^ 64 := hw.1
      have hL := llvmLoad_ptr_of_wordAt hw (by omega) hTp
      have hg' := gep_field g.a k (by omega)
      have hD := decCall_spec hT8 hT hT16 hTp fd hdec hfree h hwl
      refine OkOrFail.bind (Q := fun r : Regs × MemoryState => r.1 "x0" = regs "x0" ∧
          ∃ G'', G''.Sublist G ∧ CHeap U r.2 G'' (selK g M false ks ++ L) ∧ DFrame G m r.2) ?_ ?_
      · simp only [execOps_cons, execOp, hx, hg', Interp.bind_ok, Regs.set_same, hL,
          Interp.pure_eq, List.mapM_cons, List.mapM_nil, Option.pure_def, Option.bind_eq_bind,
          Option.bind_some]
        have hnil : ∀ x : Interp (Regs × MemoryState), (x >>= execOps T call []) = x := fun x => by
          cases x <;> rfl
        rw [hnil]
        refine OkOrFail.bind hD fun r hr => ?_
        obtain ⟨hr2, G'', hsub, hch, hfr⟩ := hr
        rw [hr2]
        simp only
        refine OkOrFail.ok ⟨?_, G'', hsub, hch, hfr⟩
        dsimp only
        rw [Regs.set_other _ _ (Ne.symm (v_ne_x0 _)), Regs.set_other _ _ (Ne.symm (v_ne_x0 _)),
          Regs.set_other _ _ (Ne.symm (a_ne_x0 _)), hx]
      · rintro ⟨regs', m'⟩ ⟨hx', G'', hsub, hch, hfr⟩
        simp only at hx' hch hfr
        have hd := tokDisj_of_cheap h hgU hne
        have ht' := ht.dframe hfr hd
        have hfa' := hfa.dframe ht hfr hd
        refine (reset_dec_loopK hT8 hT hT16 hTp fd hdec hfree hgU M ks (c + 3) regs' m' G'' L hks'
          (hx'.trans hx) ht' hfa' (fun e he => hne e (hsub.subset he)) hch).mono ?_
        rintro r ⟨h1, h2, h3, G3, hs3, hc3, hk3⟩
        exact ⟨h1.trans hx', h2, h3, G3, hs3.trans hsub, hc3, fun g' hg1 hg2 =>
          hk3 g' (hg1.dframe hfr hg2) (hg2.sublist hsub)⟩
    · have hsel : selK g M false (k :: ks) = selK g M false ks := by simp [selK, hb]
      rw [hsel] at h
      simp only [rmOps, hb]
      exact reset_dec_loopK hT8 hT hT16 hTp fd hdec hfree hgU M ks c regs m G L hks' hx ht hfa hne h

theorem mem_selK {g : CEnt} {M : Nat} {b : Bool} {ks : List Nat} {x : Nat}
    (h : x ∈ selK g M b ks) : x ∈ g.ws := by
  obtain ⟨k, -, hk⟩ := List.mem_filterMap.mp h
  split at hk
  · exact List.mem_of_getElem? hk
  · cases hk

theorem count_selK_zero {g : CEnt} {M : Nat} {b : Bool} {ks : List Nat} {x : Nat} (h : x ∉ g.ws) :
    (selK g M b ks).count x = 0 :=
  List.count_eq_zero.mpr fun hm => h (mem_selK hm)

/-- The invariant with tokens after a unique reset: the reset's token joins the others. -/
theorem cheapK_after_reset {U s t G' : List CEnt} {m m₁ : MemoryState} {Tk : List Nat}
    {K : List CEnt} {g : CEnt} {M n : Nat} (h : CHeapK U m (s ++ g :: t) (g.a :: Tk) K)
    (h1 : refs (s ++ g :: t) (g.a :: Tk) g.a = 1) {tg : Nat} (htg : BytesVal m (g.a + 7) 1 tg) (h245 : tg ≠ 245)
    (hch : CHeap U m₁ G' (selK g M true (List.range n) ++ Tk)) (hsub : G'.Sublist (s ++ t))
    (htok : Token m₁ g) (hK : ∀ g' ∈ K, Token m₁ g') :
    CHeapK U m₁ G' (selK g M true (List.range n) ++ Tk) (g :: K) := by
  obtain ⟨-, -, hT0, hself, hws, hne⟩ := reset_unique h.heap h1 htg h245 (m' := m) ⟨rfl, rfl, fun _ _ _ => rfl⟩
  have hgG : g ∈ s ++ g :: t := by simp
  have hgU : g ∈ U := h.heap.sub g hgG
  have hsub' : ∀ e ∈ G', e ∈ s ++ g :: t := fun e he => by
    rcases List.mem_append.mp (hsub.subset he) with he | he
    · exact List.mem_append_left _ he
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ he)
  refine ⟨hch, fun g' hg' => ?_, ?_⟩
  · rcases List.mem_cons.mp hg' with rfl | hg'
    · exact ⟨htok, hgU, fun e he => hne e (hsub.subset he),
        by rw [List.count_append, count_selK_zero hself, hT0], fun e he => hws e (hsub.subset he)⟩
    · have hk := h.toks g' hg'
      exact ⟨hK g' hg', hk.mem, fun e he => hk.notG e (hsub' e he),
        by rw [List.count_append, count_selK_zero (hk.notWs g hgG), count_tail_zero hk.notT],
        fun e he => hk.notWs e (hsub' e he)⟩
  · refine List.nodup_cons.mpr ⟨fun hm => ?_, h.nodup⟩
    obtain ⟨g', hg', hga⟩ := List.mem_map.mp hm
    exact (h.toks g' hg').notG g hgG hga.symm

/-- **The emitted masked reset on a unique object adds its token**, for every mask, and keeps the
    other tokens. -/
theorem resetMLitG_uniqueK {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) {sg16 : IntegerType.Signedness}
    (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩) {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fd : Nat)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fd + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    (name : String) (n M : Nat) {U s t : List CEnt} {m : MemoryState} {Tk : List Nat} {g : CEnt}
    {K : List CEnt} (hK : CHeapK U m (s ++ g :: t) (g.a :: Tk) K)
    (h1 : refs (s ++ g :: t) (g.a :: Tk) g.a = 1) {tg : Nat} (htg : BytesVal m (g.a + 7) 1 tg) (h245 : tg ≠ 245)
    (hn : g.ws.length = n) (f : Nat) :
    OkOrFail (runFuncCFG T call (f + 2) (resetMLitG name n M) #[.addr (.val ⟨UInt64.ofNat g.a⟩)] m)
      fun r => r.2 = #[.addr (.val ⟨UInt64.ofNat g.a⟩)] ∧ ∃ m₁ G', r.1 = m₁.popFrame m.depth ∧
        G'.Sublist (s ++ t) ∧ CHeapK U m₁ G' (selK g M true (List.range n) ++ Tk) (g :: K) := by
  have h := hK.heap
  have hgG : g ∈ s ++ g :: t := by simp
  have hgU : g ∈ U := h.sub g hgG
  have hc : CObj m g 1 := ((h1 ▸ h.obj g hgG : CAny m g 1)).cObj_of_tag htg h245
  have hlt := hc.lt
  have hsz := hc.size
  have hs1 : ScalarAt m g.a 4 1 := hc.obj.scalarAt (Nat.le_refl _) (by omega) hc.count
  have hP : (⟨UInt64.ofNat g.a⟩ : Pointer).address.toNat = g.a :=
    UInt64.toNat_ofNat_of_lt (show g.a < 2 ^ 64 by omega)
  have hL := load_depth_i32' hT (a := ⟨UInt64.ofNat g.a⟩) (m := m) (w := 1)
    (by rw [hP]; exact hc.ne0) (by rw [hP]; exact hs1)
  obtain ⟨hd0, htok0, -, -, -, hne⟩ := reset_unique h h1 htg h245 (m' := m) ⟨rfl, rfl, fun _ _ _ => rfl⟩
  let md : MemoryState := { m with depth := m.depth + 1 }
  have hd : CHeap U md (s ++ t)
      (selK g M false (List.range n) ++ (selK g M true (List.range n) ++ Tk)) := by
    have := hd0.frame (DFrame.depth [] m (m.depth + 1)) (by simp) (by simp)
    refine this.perm ?_
    rw [← List.append_assoc, ← hn]
    exact (ws_perm_selK g M).append_right _
  have htok : Token md g :=
    ⟨htok0.even, htok0.ne0, htok0.lt, htok0.len, htok0.size, htok0.obj, htok0.uniq, htok0.count,
      htok0.excl⟩
  have hfa : FieldsAt md g := fun k hk => hc.fields k hk
  have hsub' : ∀ e ∈ s ++ t, e ∈ s ++ g :: t := fun e he => by
    rcases List.mem_append.mp he with he | he
    · exact List.mem_append_left _ he
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ he)
  have hKmd : ∀ g' ∈ K, Token md g' := fun g' hg' =>
    (hK.toks g' hg').tok.dframe (DFrame.depth [] m _) (fun e he => by simp at he)
  have hKd : ∀ g' ∈ K, TokDisj (s ++ t) g' := fun g' hg' =>
    tokDisj_of_cheap hd (hK.toks g' hg').mem (fun e he => (hK.toks g' hg').notG e (hsub' e he))
  have hicmp : (LLVM.Int.val (BitVec.ofNat 32 1)).icmp (LLVM.Int.val (BitVec.ofInt 32 1))
      LLVM.IntPred.eq = LLVM.Int.val 1#1 := by decide
  have h11 : ((1#1 : BitVec 1) = 1) = True := by decide
  simp only [runFuncCFG, resetMLitG, bindArgs, Option.map, runFrom,
    execOps_cons, execOp, Regs.set_same, hL, Interp.bind_ok, Interp.pure_eq]
  simp only [Regs.int, regs_set_apply, String.reduceEq, ↓reduceIte, ↓reduceDIte, LLVM.IntPred.fromNat,
    hicmp, h11, blockOf, List.find?, String.reduceBEq, List.mapM_nil, Option.pure_def, bindInto,
    Interp.bind_ok, execOps_nil]
  rw [execOps_append]
  let regsS : Regs := (((Regs.set (fun _ => none) "x0" (.addr (.val ⟨UInt64.ofNat g.a⟩))).set "v1"
    (.int 32 (.val 1#32))).set "c2" (.int 32 (.val (BitVec.ofInt 32 1)))).set "v3" (.int 1 (.val 1#1))
  have hxS : regsS "x0" = some (.addr (.val ⟨UInt64.ofNat g.a⟩)) := by simp [regsS, regs_set_apply]
  have hloop := reset_dec_loopK (call := call) hT8 hT hT16 hTp fd hdec hfree hgU M (List.range n) 4 regsS md
    (s ++ t) (selK g M true (List.range n) ++ Tk) (fun k hk => by simp at hk; omega) hxS htok hfa hne hd
  refine OkOrFail.bind (Q := fun p : RuntimeValue × MemoryState =>
      p.1 = .addr (.val ⟨UInt64.ofNat g.a⟩) ∧ ∃ G', G'.Sublist (s ++ t) ∧
        CHeap U p.2 G' (selK g M true (List.range n) ++ Tk) ∧ Token p.2 g ∧
          ∀ g' ∈ K, Token p.2 g') ?_ ?_
  · refine OkOrFail.bind (Q := fun st : Regs × MemoryState =>
        st.1 "x0" = some (.addr (.val ⟨UInt64.ofNat g.a⟩)) ∧ ∃ G', G'.Sublist (s ++ t) ∧
          CHeap U st.2 G' (selK g M true (List.range n) ++ Tk) ∧ Token st.2 g ∧
            ∀ g' ∈ K, Token st.2 g') ?_ ?_
    · refine OkOrFail.bind hloop ?_
      rintro ⟨regs', m'⟩ ⟨hx', ht', -, G', hsub, hch, hk3⟩
      simp only at hx' ht' hch hk3
      rw [hxS] at hx'
      have hg6 := ptr_add6 (a := g.a) (by omega)
      have hz : BitVec.ofInt 8 0 = 0#8 := by decide
      have e1 : s!"c{rmNext false M (List.range n) 4}" ≠ s!"a{rmNext false M (List.range n) 4 + 1}" :=
        c_ne_a _ _
      simp only [execOps_cons, execOp, Regs.set_same, Regs.set_other _ _ e1,
        Regs.set_other _ _ (Ne.symm (c_ne_x0 _)), hx', hg6, hz, Interp.bind_ok]
      have hlt' := ht'.lt
      cases hst : m'.llvmStore (ptrAt (g.a + 6)) (.int 8 (.val 0#8)) with
      | ok m₁ =>
        have hso := sameOutside_llvmStore hst (by omega) (by omega)
        simp only [Interp.bind_ok, Interp.pure_eq]
        refine OkOrFail.ok ⟨?_, G', hsub,
          hch.frameIn hgU (fun e he => hne e (hsub.subset he)) hso (by omega) (by omega),
          ht'.of_sameOutside hso, fun g' hg' => ?_⟩
        · dsimp only
          rw [Regs.set_other _ _ (Ne.symm (a_ne_x0 _)), Regs.set_other _ _ (Ne.symm (c_ne_x0 _)), hx']
        have hk := hK.toks g' hg'
        have hgg : g.a ≠ g'.a := hk.notG g hgG
        have hdj := h.udisj.disj g hgU g' hk.mem hgg
        have h8 := h.udisj.size g hgU
        exact (hk3 g' (hKmd g' hg') (hKd g' hg')).of_store hso (by omega)
      | ub o =>
        exfalso
        obtain ⟨o', hoi, hl, -, hob, hos, holt⟩ := ht'.obj
        have hsz' := ht'.size
        obtain ⟨m'', hm''⟩ := llvmStore_int_ok (m := m') (a := g.a + 6) (w := 8) (.inl rfl)
          ⟨o', Array.mem_of_getElem? hoi, hl, by omega, by omega, by omega⟩ (by omega) 0#8
        rw [hm''] at hst; cases hst
      | fail o => exact .inl ⟨o, rfl⟩
    · rintro ⟨regs2, m2⟩ ⟨hv, G', hsub, hch, ht, hkk⟩
      simp only at hv hch ht hkk ⊢
      rw [hv]
      exact OkOrFail.ok ⟨rfl, G', hsub, hch, ht, hkk⟩
  · rintro ⟨rv, m2⟩ ⟨hv, G', hsub, hch, ht, hkk⟩
    simp only at hv hch ht hkk
    subst hv
    exact OkOrFail.ok ⟨rfl, m2, G', rfl, hsub, cheapK_after_reset hK h1 htg h245 hch hsub ht hkk⟩

/-- The end of the shared path keeps every token disjoint from the heap. -/
theorem reset_tailCK {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) {sg16 : IntegerType.Signedness}
    (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩) {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fd : Nat)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fd + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    (cs : Nat) {U G : List CEnt} {L : List Nat} {a : Nat} {regs : Regs} {m : MemoryState}
    (hx : regs "x0" = some (.addr (.val ⟨UInt64.ofNat a⟩))) (h : CHeap U m G (a :: L))
    (ha : a < 2 ^ 64) :
    OkOrFail (execOps T call
        [MOp.call s!"v{cs}" MTy.ptr "pg_dec" [("x0", MTy.ptr)],
         MOp.const s!"c{cs + 1}" (MTy.i 64) 1,
         MOp.cast s!"v{cs + 2}" "inttoptr" (MTy.i 64) MTy.ptr s!"c{cs + 1}"] (regs, m))
      fun r => r.1 s!"v{cs + 2}" = some (.addr (.val (ptrAt 1))) ∧
        ∃ G', G'.Sublist G ∧ CHeap U r.2 G' L ∧
          ∀ g' : CEnt, Token m g' → TokDisj G g' → Token r.2 g' := by
  have hd := decCall_spec hT8 hT hT16 hTp fd hdec hfree h ha
  have hpf : ∀ mm : MemoryState, mm.ptrFromInt (.val (BitVec.ofInt 64 1)) = .val (ptrAt 1) :=
    fun mm => by simpa using ptrFromInt_ofInt mm (a := 1) (by decide)
  simp only [execOps_cons, execOp, hx, List.mapM_cons, List.mapM_nil, Option.pure_def,
    Option.bind_eq_bind, Option.bind_some]
  have e1 : s!"v{cs + 2}" ≠ s!"v{cs}" := v_ne_v (by omega)
  refine OkOrFail.bind (OkOrFail.bind hd (R := fun s : Regs × MemoryState =>
      s.1 = regs.set s!"v{cs}" (.addr (.val ⟨UInt64.ofNat a⟩)) ∧
        ∃ G', G'.Sublist G ∧ CHeap U s.2 G' L ∧
          ∀ g' : CEnt, Token m g' → TokDisj G g' → Token s.2 g') fun r hr => ?_) fun st hst => ?_
  · obtain ⟨hr2, G', hsub, hch, hfr⟩ := hr
    rw [hr2]
    exact OkOrFail.ok ⟨rfl, G', hsub, hch, fun g' h1 h2 => h1.dframe hfr h2⟩
  · obtain ⟨hreg, G', hsub, hch, htk⟩ := hst
    obtain ⟨regs2, m2⟩ := st
    simp only at hreg hch
    subst hreg
    simp only [execOps_cons, execOps_nil, execOp, Regs.set_same, castSem, dite_true, hpf,
      Interp.bind_ok]
    exact OkOrFail.ok ⟨Regs.set_same _ _ _, G', hsub, hch, htk⟩

/-- The increments of the shared path keep every token disjoint from the heap. -/
theorem reset_incM_loopK {sg : IntegerType.Signedness} (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hinc : ∀ args m, call (sym "pg_inc") args m = runFuncCFG T call (fi + 4) incFnLit args m)
    {U G : List CEnt} {g : CEnt} (hg : g ∈ G) (M : Nat) {tg : Nat} (h245 : tg ≠ 245) :
    ∀ (ks : List Nat) (c : Nat) (regs : Regs) (m : MemoryState) (L : List Nat),
      (∀ k ∈ ks, k < g.ws.length) → regs "x0" = some (.addr (.val ⟨UInt64.ofNat g.a⟩)) →
      CHeap U m G L → BytesVal m (g.a + 7) 1 tg → CClosed G L → total G L + ks.length < 2 ^ 32 →
      OkOrFail (execOps T call (rmOps "pg_inc" true M ks c) (regs, m)) fun r =>
        r.1 "x0" = regs "x0" ∧ CHeap U r.2 G ((selK g M true ks).reverse ++ L) ∧
          CClosed G ((selK g M true ks).reverse ++ L) ∧
          total G ((selK g M true ks).reverse ++ L) < 2 ^ 32 ∧
          ∀ g' : CEnt, Token m g' → TokDisj G g' → Token r.2 g'
  | [], c, regs, m, L, _, _, h, _, hcl, hb => by
    simp only [rmOps, execOps_nil, selK, List.filterMap_nil, List.reverse_nil, List.nil_append]
    exact .ok ⟨rfl, h, hcl, by simp at hb; omega, fun _ h1 _ => h1⟩
  | k :: ks, c, regs, m, L, hks, hx, h, htg, hcl, hb => by
    have hk := hks k (by simp)
    have hks' : ∀ k ∈ ks, k < g.ws.length := fun k' hk' => hks k' (by simp [hk'])
    by_cases hbit : M.testBit k = true
    · have hsel : selK g M true (k :: ks) = g.ws[k] :: selK g M true ks := by
        simp [selK, hbit, List.getElem?_eq_getElem hk]
      rw [hsel]
      simp only [rmOps, hbit, ite_true]
      rw [execOps_append]
      have hc := (h.obj g hg).cObj_of_tag htg h245
      have hlt := hc.lt
      have hsz := hc.size
      have hw : WordAt m (g.a + 8 + 8 * k) g.ws[k] :=
        hc.obj.scalarAt (by omega) (by omega) (hc.fields k hk)
      have hwl : g.ws[k] < 2 ^ 64 := hw.1
      have hL := llvmLoad_ptr_of_wordAt hw (by omega) hTp
      have hg' := gep_field g.a k (by omega)
      have hp : g.ws[k] ∈ L ++ G.flatMap CEnt.ws :=
        List.mem_append_right _ (List.mem_flatMap.mpr ⟨g, hg, List.getElem_mem hk⟩)
      obtain ⟨m', hcall, hch', hfr⟩ := incCall_spec hT fi hinc h hcl (.inr hp)
        (by simp at hb; omega) hwl
      let regs1 := ((regs.set s!"a{c}" (.addr (.val (ptrAt (g.a + 8 + 8 * k))))).set
        s!"v{c + 1}" (.addr (.val ⟨UInt64.ofNat g.ws[k]⟩))).set s!"v{c + 2}"
          (.addr (.val ⟨UInt64.ofNat g.ws[k]⟩))
      have hx1 : regs1 "x0" = regs "x0" := by
        simp only [regs1]
        rw [Regs.set_other _ _ (Ne.symm (v_ne_x0 _)), Regs.set_other _ _ (Ne.symm (v_ne_x0 _)),
          Regs.set_other _ _ (Ne.symm (a_ne_x0 _))]
      have hstep : execOps T call [MOp.gep s!"a{c}" "x0" ((8 + 8 * k : Nat) : Int),
          MOp.load s!"v{c + 1}" MTy.ptr s!"a{c}",
          MOp.call s!"v{c + 2}" MTy.ptr "pg_inc" [(s!"v{c + 1}", MTy.ptr)]] (regs, m) =
            .ok (regs1, m') := by
        simp only [execOps_cons, execOp, hx, hg', Interp.bind_ok, Regs.set_same, hL,
          Interp.pure_eq, List.mapM_cons, List.mapM_nil, Option.pure_def, Option.bind_eq_bind,
          Option.bind_some]
        rw [hcall]
        rfl
      rw [hstep, Interp.bind_ok]
      have hcl' : CClosed G (g.ws[k] :: L) := hcl.cons_field hg (List.getElem_mem hk)
      have hb' : total G (g.ws[k] :: L) + ks.length < 2 ^ 32 := by
        rw [total_cons]; simp at hb; omega
      refine (reset_incM_loopK hT hTp fi hinc hg M h245 ks (c + 3) regs1 m' (g.ws[k] :: L) hks'
        (hx1.trans hx) hch' (h.tag_frame hg hfr htg) hcl' hb').mono ?_
      rintro r ⟨h1, h2, h3, h4, h5⟩
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
      exact ⟨h1.trans hx1, h2, h3, h4, fun g' hg1 hg2 => h5 g' (hg1.dframe hfr hg2) hg2⟩
    · have hsel : selK g M true (k :: ks) = selK g M true ks := by simp [selK, hbit]
      rw [hsel]
      simp only [rmOps, hbit]
      exact reset_incM_loopK hT hTp fi hinc hg M h245 ks c regs m L hks' hx h htg hcl
        (by simp at hb; omega)

/-- The invariant with tokens after a shared reset. -/
theorem cheapK_after_shared {U G G' : List CEnt} {m m₁ : MemoryState} {Tk : List Nat}
    {K : List CEnt} {g : CEnt} {M n : Nat} (h : CHeapK U m G (g.a :: Tk) K) (hg : g ∈ G)
    (hch : CHeap U m₁ G' (selK g M true (List.range n) ++ Tk)) (hsub : G'.Sublist G)
    (hK : ∀ g' ∈ K, Token m₁ g') :
    CHeapK U m₁ G' (selK g M true (List.range n) ++ Tk) K := by
  refine ⟨hch, fun g' hg' => ?_, h.nodup⟩
  have hk := h.toks g' hg'
  exact ⟨hK g' hg', hk.mem, fun e he => hk.notG e (hsub.subset he),
    by rw [List.count_append, count_selK_zero (hk.notWs g hg), count_tail_zero hk.notT],
    fun e he => hk.notWs e (hsub.subset he)⟩

/-- **The emitted masked reset on a shared object keeps the tokens**, for every mask. -/
theorem resetMLitG_sharedK {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) {sg16 : IntegerType.Signedness}
    (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩) {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi fd : Nat)
    (hinc : ∀ args m, call (sym "pg_inc") args m = runFuncCFG T call (fi + 4) incFnLit args m)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fd + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    (name : String) (n M : Nat) {U G : List CEnt} {m : MemoryState} {Tk : List Nat} {g : CEnt}
    {K : List CEnt} (hK : CHeapK U m G (g.a :: Tk) K) (hg : g ∈ G) (hcl : CClosed G (g.a :: Tk))
    {tg : Nat} (htg : BytesVal m (g.a + 7) 1 tg) (h245 : tg ≠ 245)
    (hb : total G (g.a :: Tk) + n < 2 ^ 32) (hn : g.ws.length = n)
    (h2 : refs G (g.a :: Tk) g.a ≠ 1) (f : Nat) :
    OkOrFail (runFuncCFG T call (f + 2) (resetMLitG name n M) #[.addr (.val ⟨UInt64.ofNat g.a⟩)] m)
      fun r => r.2 = #[.addr (.val (ptrAt 1))] ∧ ∃ m₁ G', r.1 = m₁.popFrame m.depth ∧
        G'.Sublist G ∧ CHeapK U m₁ G' (selK g M true (List.range n) ++ Tk) K := by
  have h := hK.heap
  have hc := h.obj g hg
  have hlt := hc.lt
  have hsz := hc.size
  have hs1 : ScalarAt m g.a 4 (refs G (g.a :: Tk) g.a) :=
    hc.obj.scalarAt (Nat.le_refl _) (by omega) hc.count
  have hP : (⟨UInt64.ofNat g.a⟩ : Pointer).address.toNat = g.a :=
    UInt64.toNat_ofNat_of_lt (show g.a < 2 ^ 64 by omega)
  have hL := load_depth_i32' hT (a := ⟨UInt64.ofNat g.a⟩) (m := m)
    (by rw [hP]; exact hc.ne0) (by rw [hP]; exact hs1)
  have hr32 : refs G (g.a :: Tk) g.a < 2 ^ 32 := hs1.1
  have hd : CHeap U ({ m with depth := m.depth + 1 } : MemoryState) G (g.a :: Tk) :=
    h.frame (DFrame.depth [] m _) (by simp) (by simp)
  have hKmd : ∀ g' ∈ K, Token ({ m with depth := m.depth + 1 } : MemoryState) g' := fun g' hg' =>
    (hK.toks g' hg').tok.dframe (DFrame.depth [] m _) (fun e he => by simp at he)
  have hKd : ∀ g' ∈ K, TokDisj G g' := fun g' hg' =>
    tokDisj_of_cheap hd (hK.toks g' hg').mem (hK.toks g' hg').notG
  simp only [runFuncCFG, resetMLitG, bindArgs, Option.map, runFrom,
    execOps_cons, execOp, Regs.set_same, hL, Interp.bind_ok, Interp.pure_eq]
  have hicmp : (LLVM.Int.val (BitVec.ofNat 32 (refs G (g.a :: Tk) g.a))).icmp
      (LLVM.Int.val (BitVec.ofInt 32 1)) LLVM.IntPred.eq = LLVM.Int.val 0#1 := by
    have hne : BitVec.ofNat 32 (refs G (g.a :: Tk) g.a) ≠ BitVec.ofInt 32 1 := by
      intro he
      have := congrArg BitVec.toNat he
      simp only [BitVec.toNat_ofNat, BitVec.ofInt_ofNat] at this
      rw [Nat.mod_eq_of_lt hr32] at this
      exact h2 (by simpa using this)
    have hbf : (BitVec.ofNat 32 (refs G (g.a :: Tk) g.a) == BitVec.ofInt 32 1) = false := by
      simpa using hne
    simp only [LLVM.Int.icmp, LLVM.IntPred.eval, Id.run, hbf]
    rfl
  have h01 : ((0#1 : BitVec 1) = 1) = False := by decide
  simp only [Regs.int, regs_set_apply, String.reduceEq, ↓reduceIte, ↓reduceDIte, LLVM.IntPred.fromNat,
    hicmp, h01, blockOf, List.find?, String.reduceBEq, List.mapM_nil, Option.pure_def, bindInto,
    Interp.bind_ok, execOps_nil]
  rw [execOps_append]
  let regsS : Regs := (((Regs.set (fun _ => none) "x0" (.addr (.val ⟨UInt64.ofNat g.a⟩))).set "v1"
    (.int 32 (.val (BitVec.ofNat 32 (refs G (g.a :: Tk) g.a))))).set "c2"
      (.int 32 (.val (BitVec.ofInt 32 1)))).set "v3" (.int 1 (.val 0#1))
  have hxS : regsS "x0" = some (.addr (.val ⟨UInt64.ofNat g.a⟩)) := by simp [regsS, regs_set_apply]
  have hloop := reset_incM_loopK (call := call) hT hTp fi hinc hg M h245 (List.range n)
    (rmNext false M (List.range n) 4 + 2) regsS ({ m with depth := m.depth + 1 } : MemoryState)
    (g.a :: Tk) (fun k hk => by simp at hk; omega) hxS hd htg hcl (by simpa using hb)
  refine OkOrFail.bind (Q := fun p : RuntimeValue × MemoryState => p.1 = .addr (.val (ptrAt 1)) ∧
      ∃ G', G'.Sublist G ∧ CHeap U p.2 G' (selK g M true (List.range n) ++ Tk) ∧
        ∀ g' ∈ K, Token p.2 g') ?_ ?_
  · refine OkOrFail.bind (Q := fun st : Regs × MemoryState =>
        st.1 s!"v{rmNext true M (List.range n) (rmNext false M (List.range n) 4 + 2) + 2}" =
          some (.addr (.val (ptrAt 1))) ∧
          ∃ G', G'.Sublist G ∧ CHeap U st.2 G' (selK g M true (List.range n) ++ Tk) ∧
            ∀ g' ∈ K, Token st.2 g') ?_ ?_
    · refine OkOrFail.bind hloop ?_
      rintro ⟨regs', m'⟩ ⟨hx', hch', -, -, hk1⟩
      simp only at hx' hch' hk1
      have hch'' : CHeap U m' G (g.a :: ((selK g M true (List.range n)).reverse ++ Tk)) :=
        hch'.perm List.perm_middle
      refine (reset_tailCK hT8 hT hT16 hTp fd hdec hfree _ (hx'.trans hxS) hch''
        (by omega)).mono ?_
      rintro ⟨regs2, m2⟩ ⟨hv, G', hsub, hch2, hk2⟩
      exact ⟨hv, G', hsub, hch2.perm ((List.reverse_perm _).append_right _),
        fun g' hg' => hk2 g' (hk1 g' (hKmd g' hg') (hKd g' hg')) (hKd g' hg')⟩
    · rintro ⟨regs2, m2⟩ ⟨hv, G', hsub, hch2, hk2⟩
      simp only at hv hch2 hk2 ⊢
      rw [hv]
      exact OkOrFail.ok ⟨rfl, G', hsub, hch2, hk2⟩
  · rintro ⟨rv, m2⟩ ⟨hv, G', hsub, hch2, hk2⟩
    simp only at hv hch2 hk2
    subst hv
    exact OkOrFail.ok ⟨rfl, m2, G', rfl, hsub, cheapK_after_shared hK hg hch2 hsub hk2⟩

/-- **The emitted reuse in place consumes its token** and keeps the other tokens, for every tag
    below 245 and every number of fields. -/
theorem reuseLit_inplaceK {U G : List CEnt} {m : MemoryState} {Tk : List Nat} {K : List CEnt}
    {g : CEnt} {t : Nat} {ys : List Pointer} (ht : t < 245)
    (h : CHeapK U m G (ys.map (·.address.toNat) ++ Tk) (g :: K))
    (hys : g.a ∉ ys.map (·.address.toNat)) (hlen : g.ws.length = ys.length) (f : Nat) :
    OkOrFail (runFuncCFG T call (f + 2) (reuseLit t ys.length)
        ((RuntimeValue.addr (.val ⟨UInt64.ofNat g.a⟩) :: ys.map fun q => .addr (.val q)).toArray) m)
      fun r => r.2 = #[.addr (.val ⟨UInt64.ofNat g.a⟩)] ∧ ∃ m₃, r.1 = m₃.popFrame m.depth ∧
        CHeapK (reuseU U g (ys.map (·.address.toNat))) m₃
          ({ g with ws := ys.map (·.address.toNat) } :: G) (g.a :: Tk) K := by
  have htok := (h.toks g (by simp)).tok
  have hlt := htok.lt
  have hsz := htok.size
  have hl256 := htok.len
  rw [hlen] at hlt hsz hl256
  rw [reuseLit_inplace t ys.length ys rfl hlt htok.even m f]
  have hd : CHeapK U ({ m with depth := m.depth + 1 } : MemoryState) G
      (ys.map (·.address.toNat) ++ Tk) (g :: K) :=
    h.frame (h.heap.frame (DFrame.depth [] m _) (by simp) (by simp)) (DFrame.depth G m _)
  obtain ⟨o, hoi, hl, -, hob, hos, holt⟩ := htok.obj
  have hlive : ∀ b k, g.a ≤ b → b + k ≤ g.a + 8 + 8 * ys.length →
      LiveHolds ({ m with depth := m.depth + 1 } : MemoryState) b k :=
    fun b k h1 h2 => ⟨o, Array.mem_of_getElem? hoi, hl, by omega, by omega, by omega⟩
  cases h1 : ({ m with depth := m.depth + 1 } : MemoryState).llvmStore (ptrAt g.a)
      (.int 64 (.val (BitVec.ofNat 64 (RC.initWord t ys.length (ctorBytes ys.length 0 0))))) with
  | ok m₁ =>
    simp only [Interp.bind_ok]
    obtain ⟨ho1, -, -, -⟩ := MemoryState.llvmStore_objects h1
    cases h2 : storeWords m₁ (g.a + 8) ys with
    | ok m₃ =>
      have hst := reuseStores_gen ys ht hl256 hlt h1 h2
      exact .inr ⟨_, rfl, rfl, m₃, rfl, CHeapK.reuse hd hys (by simp [hlen]) hst⟩
    | ub o' =>
      exfalso
      have hlv : LiveHolds m₁ (g.a + 8) (8 * ys.length) := by
        obtain ⟨o', ho', hl', hb1, hb2, hb3⟩ := hlive (g.a + 8) (8 * ys.length) (by omega) (by omega)
        exact ⟨o', by rw [ho1]; exact ho', hl', hb1, hb2, hb3⟩
      obtain ⟨m₃, hm₃⟩ := storeWords_ok ys m₁ (g.a + 8) hlv (by omega)
      rw [hm₃] at h2; cases h2
    | fail o' => exact .inl ⟨o', rfl⟩
  | ub o' =>
    exfalso
    obtain ⟨m₁, hm₁⟩ := llvmStore_int_ok (w := 64) (.inr (.inr (.inr rfl)))
      (hlive g.a 8 (Nat.le_refl _) (by omega)) htok.ne0
      (BitVec.ofNat 64 (RC.initWord t ys.length (ctorBytes ys.length 0 0)))
    rw [hm₁] at h1; cases h1
  | fail o' => exact .inl ⟨o', rfl⟩

/-- **The emitted reuse on a box keeps the invariant with tokens**, for every tag `t < 245` and number
    of fields: the new object `e` with fields `ys` and count `1` joins the counted heap and the
    universe; the references of the fields move into it, the result holds its reference. -/
theorem reuseLit_freshK (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m) (t : Nat)
    {w : Nat} {ys : List Pointer} (ht : t < 245) (hn : ys.length < 256) (hodd : w % 2 = 1)
    (hw : w < 2 ^ 64) {U G : List CEnt} {m : MemoryState} {Tk : List Nat} {K : List CEnt}
    (hK : CHeapK U m G (ys.map (·.address.toNat) ++ Tk) K)
    (hcl : CClosed G (ys.map (·.address.toNat) ++ Tk)) (f : Nat) :
    OkOrFail (runFuncCFG T call (f + 2) (reuseLit t ys.length)
        ((RuntimeValue.addr (.val ⟨UInt64.ofNat w⟩) :: ys.map fun q => .addr (.val q)).toArray) m)
      fun r => ∃ (m₁ : MemoryState) (e : CEnt), r.1 = m₁.popFrame m.depth ∧
        r.2 = #[.addr (.val ⟨UInt64.ofNat e.a⟩)] ∧
        e.ws = ys.map (·.address.toNat) ∧ CHeapK (e :: U) m₁ (e :: G) (e.a :: Tk) K := by
  have h := hK.heap
  rw [reuseLit_freshRun hcall t ys.length ys rfl hn hodd hw m f]
  have hd : CHeap U ({ m with depth := m.depth + 1 } : MemoryState) G
      (ys.map (·.address.toNat) ++ Tk) := h.frame (DFrame.depth [] m _) (by simp) (by simp)
  have hdK : CHeapK U ({ m with depth := m.depth + 1 } : MemoryState) G
      (ys.map (·.address.toNat) ++ Tk) K := hK.frame hd (DFrame.depth G m _)
  have hcb : ctorBytes ys.length 0 0 = 8 + 8 * ys.length := by simp [ctorBytes]
  cases ha : ({ m with depth := m.depth + 1 } : MemoryState).alloc
      (UInt64.ofNat (ctorBytes ys.length 0 0)) none with
  | ok r =>
    obtain ⟨m₁, P⟩ := r
    have hPP : (⟨UInt64.ofNat P.address.toNat⟩ : Pointer) = P := by cases P; simp
    obtain ⟨hm1, hPlt, -, h16, h64k⟩ := alloc_ok ha
    have hbn : (UInt64.ofNat (ctorBytes ys.length 0 0)).toNat = ctorBytes ys.length 0 0 :=
      UInt64.toNat_ofNat_of_lt' (by rw [hcb]; have : UInt64.size = 2 ^ 64 := rfl; omega)
    rw [hbn] at hPlt hm1
    have hlive1 : ∀ b k, P.address.toNat ≤ b → b + k ≤ P.address.toNat + ctorBytes ys.length 0 0 →
        LiveHolds m₁ b k := fun b k hb1 hb2 => by
      rw [hm1]
      exact ⟨_, Array.mem_push_self, rfl, hb1, hb2, hPlt⟩
    simp only [Interp.bind_ok]
    cases h1 : m₁.llvmStore (ptrAt P.address.toNat)
        (.int 64 (.val (BitVec.ofNat 64 (RC.initWord t ys.length (ctorBytes ys.length 0 0))))) with
    | ok m₂ =>
      simp only [Interp.bind_ok]
      obtain ⟨ho1, -, -, -⟩ := MemoryState.llvmStore_objects h1
      cases h2 : storeWords m₂ (P.address.toNat + 8) ys with
      | ok m₃ =>
        obtain ⟨hN, hc⟩ := freshInit_facts ha ht hn h1 h2
        exact .inr ⟨_, rfl, m₃, _, rfl, by simp only [hPP], rfl, CHeapK.alloc hdK hcl hN rfl hc⟩
      | ub o =>
        exfalso
        have hlv : LiveHolds m₂ (P.address.toNat + 8) (8 * ys.length) := by
          obtain ⟨o', ho', hl', hb1, hb2, hb3⟩ := hlive1 (P.address.toNat + 8) (8 * ys.length)
            (by omega) (by omega)
          exact ⟨o', by rw [ho1]; exact ho', hl', hb1, hb2, hb3⟩
        obtain ⟨m₃, hm₃⟩ := storeWords_ok ys m₂ (P.address.toNat + 8) hlv (by omega)
        rw [hm₃] at h2; cases h2
      | fail o => exact .inl ⟨o, rfl⟩
    | ub o =>
      exfalso
      obtain ⟨m₂, hm₂⟩ := llvmStore_int_ok (w := 64) (.inr (.inr (.inr rfl)))
        (hlive1 P.address.toNat 8 (Nat.le_refl _) (by omega)) (by omega)
        (BitVec.ofNat 64 (RC.initWord t ys.length (ctorBytes ys.length 0 0)))
      rw [hm₂] at h1; cases h1
    | fail o => exact .inl ⟨o, rfl⟩
  | ub o =>
    exfalso
    unfold MemoryState.alloc at ha
    dsimp only at ha
    split at ha <;> cases ha
  | fail o => exact .inl ⟨o, rfl⟩

/-- **The function that `reuseFn` emits consumes its token** (`reuseLit_inplaceK` by `reuseFn_eq`). -/
theorem reuseFn_inplaceK {P : IProg} {t : Nat} {ys : List Pointer} {fn : MFunc}
    (hfn : reuseFn P t ys.length false = .ok fn) {U G : List CEnt} {m : MemoryState}
    {Tk : List Nat} {K : List CEnt} {g : CEnt} (ht : t < 245)
    (h : CHeapK U m G (ys.map (·.address.toNat) ++ Tk) (g :: K))
    (hys : g.a ∉ ys.map (·.address.toNat)) (hlen : g.ws.length = ys.length) (f : Nat) :
    OkOrFail (runFuncCFG T call (f + 2) fn
        ((RuntimeValue.addr (.val ⟨UInt64.ofNat g.a⟩) :: ys.map fun q => .addr (.val q)).toArray) m)
      fun r => r.2 = #[.addr (.val ⟨UInt64.ofNat g.a⟩)] ∧ ∃ m₃, r.1 = m₃.popFrame m.depth ∧
        CHeapK (reuseU U g (ys.map (·.address.toNat))) m₃
          ({ g with ws := ys.map (·.address.toNat) } :: G) (g.a :: Tk) K := by
  rw [reuseFn_eq] at hfn
  cases hfn
  exact reuseLit_inplaceK ht h hys hlen f

end

section
variable {T : MTy → TypeAttr} {call : CallOracle}

/-- **The function that `resetMFn` emits, on a unique object, adds its token** to the invariant with
    tokens (`resetMLitG_uniqueK` by `resetMFn_eq`). -/
theorem resetMFn_uniqueK {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) {sg16 : IntegerType.Signedness}
    (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩) {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fd : Nat)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fd + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    {P : IProg} {n M : Nat} {fn : MFunc} (hfn : resetMFn P n M = .ok fn)
    {U s t : List CEnt} {m : MemoryState} {Tk : List Nat} {g : CEnt} {K : List CEnt}
    (hK : CHeapK U m (s ++ g :: t) (g.a :: Tk) K) (h1 : refs (s ++ g :: t) (g.a :: Tk) g.a = 1)
    {tg : Nat} (htg : BytesVal m (g.a + 7) 1 tg) (h245 : tg ≠ 245)
    (hn : g.ws.length = n) (f : Nat) :
    OkOrFail (runFuncCFG T call (f + 2) fn #[.addr (.val ⟨UInt64.ofNat g.a⟩)] m)
      fun r => r.2 = #[.addr (.val ⟨UInt64.ofNat g.a⟩)] ∧ ∃ m₁ G', r.1 = m₁.popFrame m.depth ∧
        G'.Sublist (s ++ t) ∧ CHeapK U m₁ G' (selK g M true (List.range n) ++ Tk) (g :: K) := by
  rw [resetMFn_eq] at hfn
  cases hfn
  exact resetMLitG_uniqueK hT8 hT hT16 hTp fd hdec hfree _ n M hK h1 htg h245 hn f

end

section
variable {T : MTy → TypeAttr} {call : CallOracle}

/-- **The function that `resetMFn` emits, on a shared object, keeps the tokens.** -/
theorem resetMFn_sharedK {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) {sg16 : IntegerType.Signedness}
    (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩) {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi fd : Nat)
    (hinc : ∀ args m, call (sym "pg_inc") args m = runFuncCFG T call (fi + 4) incFnLit args m)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fd + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    {P : IProg} {n M : Nat} {fn : MFunc} (hfn : resetMFn P n M = .ok fn)
    {U G : List CEnt} {m : MemoryState} {Tk : List Nat} {g : CEnt} {K : List CEnt}
    (hK : CHeapK U m G (g.a :: Tk) K) (hg : g ∈ G) (hcl : CClosed G (g.a :: Tk))
    {tg : Nat} (htg : BytesVal m (g.a + 7) 1 tg) (h245 : tg ≠ 245)
    (hb : total G (g.a :: Tk) + n < 2 ^ 32) (hn : g.ws.length = n)
    (h2 : refs G (g.a :: Tk) g.a ≠ 1) (f : Nat) :
    OkOrFail (runFuncCFG T call (f + 2) fn #[.addr (.val ⟨UInt64.ofNat g.a⟩)] m)
      fun r => r.2 = #[.addr (.val (ptrAt 1))] ∧ ∃ m₁ G', r.1 = m₁.popFrame m.depth ∧
        G'.Sublist G ∧ CHeapK U m₁ G' (selK g M true (List.range n) ++ Tk) K := by
  rw [resetMFn_eq] at hfn
  cases hfn
  exact resetMLitG_sharedK hT8 hT hT16 hTp fi fd hinc hdec hfree _ n M hK hg hcl htg h245 hb hn h2 f

/-- **The function that `reuseFn` emits, on a box, keeps the tokens.** -/
theorem reuseFn_freshK (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m)
    {P : IProg} {t : Nat} {ys : List Pointer} {fn : MFunc}
    (hfn : reuseFn P t ys.length false = .ok fn) {w : Nat} (ht : t < 245) (hn : ys.length < 256)
    (hodd : w % 2 = 1) (hw : w < 2 ^ 64) {U G : List CEnt} {m : MemoryState} {Tk : List Nat}
    {K : List CEnt} (hK : CHeapK U m G (ys.map (·.address.toNat) ++ Tk) K)
    (hcl : CClosed G (ys.map (·.address.toNat) ++ Tk)) (f : Nat) :
    OkOrFail (runFuncCFG T call (f + 2) fn
        ((RuntimeValue.addr (.val ⟨UInt64.ofNat w⟩) :: ys.map fun q => .addr (.val q)).toArray) m)
      fun r => ∃ (m₁ : MemoryState) (e : CEnt), r.1 = m₁.popFrame m.depth ∧
        r.2 = #[.addr (.val ⟨UInt64.ofNat e.a⟩)] ∧
        e.ws = ys.map (·.address.toNat) ∧ CHeapK (e :: U) m₁ (e :: G) (e.a :: Tk) K := by
  rw [reuseFn_eq] at hfn
  cases hfn
  exact reuseLit_freshK hcall t ht hn hodd hw hK hcl f

end

/-! ## The call specifications of the emitted reset and reuse -/

theorem CHeapK.permK {U G : List CEnt} {m : MemoryState} {T : List Nat} {K K' : List CEnt}
    (h : CHeapK U m G T K) (hp : K.Perm K') : CHeapK U m G T K' :=
  ⟨h.heap, fun g hg => h.toks g (hp.mem_iff.mpr hg), (hp.map CEnt.a).nodup_iff.mp h.nodup⟩

section
variable {T : MTy → TypeAttr} {call : CallOracle}

/-- **The call specification of the emitted reset**, for every shape and mask: on an object `g` of
    the heap the call returns either `g`'s address, a new token (count `1`), or the box `0`
    (otherwise); in both cases the fields in the mask are held outside and the tokens kept. -/
theorem resetMFn_spec {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) {sg16 : IntegerType.Signedness}
    (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩) {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi fd : Nat)
    (hinc : ∀ args m, call (sym "pg_inc") args m = runFuncCFG T call (fi + 4) incFnLit args m)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fd + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    {P : IProg} {n M : Nat} {fn : MFunc} (hfn : resetMFn P n M = .ok fn)
    {U G : List CEnt} {m : MemoryState} {Tk : List Nat} {g : CEnt} {K : List CEnt}
    (hK : CHeapK U m G (g.a :: Tk) K) (hg : g ∈ G) (hcl : CClosed G (g.a :: Tk))
    {tg : Nat} (htg : BytesVal m (g.a + 7) 1 tg) (h245 : tg ≠ 245)
    (hb : total G (g.a :: Tk) + n < 2 ^ 32) (hn : g.ws.length = n) (f : Nat) :
    OkOrFail (runFuncCFG T call (f + 2) fn #[.addr (.val ⟨UInt64.ofNat g.a⟩)] m)
      fun r => ∃ m₁ G', r.1 = m₁.popFrame m.depth ∧ G'.Sublist G ∧
        ((r.2 = #[.addr (.val ⟨UInt64.ofNat g.a⟩)] ∧
            CHeapK U m₁ G' (selK g M true (List.range n) ++ Tk) (g :: K)) ∨
          (r.2 = #[.addr (.val (ptrAt 1))] ∧
            CHeapK U m₁ G' (selK g M true (List.range n) ++ Tk) K)) := by
  by_cases h1 : refs G (g.a :: Tk) g.a = 1
  · obtain ⟨s, t, rfl⟩ := List.append_of_mem hg
    refine (resetMFn_uniqueK hT8 hT hT16 hTp fd hdec hfree hfn hK h1 htg h245 hn f).mono ?_
    rintro r ⟨hr, m₁, G', hpop, hsub, hch⟩
    exact ⟨m₁, G', hpop, hsub.trans ((List.sublist_cons_self g t).append_left s), .inl ⟨hr, hch⟩⟩
  · refine (resetMFn_sharedK hT8 hT hT16 hTp fi fd hinc hdec hfree hfn hK hg hcl htg h245 hb hn h1 f).mono ?_
    rintro r ⟨hr, m₁, G', hpop, hsub, hch⟩
    exact ⟨m₁, G', hpop, hsub, .inr ⟨hr, hch⟩⟩

/-- **The call specification of the emitted reuse**, for every tag below 245 and number of fields
    below 256: on the box `0` or on a token with as many fields, the call returns a new counted
    object `e` with the fields `ys` and count `1`; the fields' references move into it, a token
    used in place leaves the tokens. -/
theorem reuseFn_spec (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m)
    {P : IProg} {t : Nat} {ys : List Pointer} {fn : MFunc}
    (hfn : reuseFn P t ys.length false = .ok fn) (ht : t < 245) (hn : ys.length < 256)
    {U G : List CEnt} {m : MemoryState} {Tk : List Nat} {K : List CEnt} {w : Nat}
    (hK : CHeapK U m G (ys.map (·.address.toNat) ++ Tk) K)
    (hcl : CClosed G (ys.map (·.address.toNat) ++ Tk))
    (hw : w = 1 ∨ ∃ g ∈ K, w = g.a ∧ g.ws.length = ys.length) (f : Nat) :
    OkOrFail (runFuncCFG T call (f + 2) fn
        ((RuntimeValue.addr (.val ⟨UInt64.ofNat w⟩) :: ys.map fun q => .addr (.val q)).toArray) m)
      fun r => ∃ (m₁ : MemoryState) (U' : List CEnt) (e : CEnt) (K' : List CEnt),
        r.1 = m₁.popFrame m.depth ∧ r.2 = #[.addr (.val ⟨UInt64.ofNat e.a⟩)] ∧
        e.ws = ys.map (·.address.toNat) ∧ K'.Sublist K ∧ CHeapK U' m₁ (e :: G) (e.a :: Tk) K' := by
  rcases hw with rfl | ⟨g, hgK, rfl, hlen⟩
  · refine (reuseFn_freshK hcall hfn ht hn (by decide) (by decide) hK hcl f).mono ?_
    rintro r ⟨m₁, e, hpop, hr, hws, hch⟩
    exact ⟨m₁, e :: U, e, K, hpop, hr, hws, List.Sublist.refl _, hch⟩
  · obtain ⟨K₁, K₂, rfl⟩ := List.append_of_mem hgK
    have hK' : CHeapK U m G (ys.map (·.address.toNat) ++ Tk) (g :: (K₁ ++ K₂)) :=
      hK.permK List.perm_middle
    have hys : g.a ∉ ys.map (·.address.toNat) := by
      have := (hK'.toks g (by simp)).notT
      rw [List.count_append] at this
      exact List.count_eq_zero.mp (by omega)
    refine (reuseFn_inplaceK hfn ht hK' hys hlen f).mono ?_
    rintro r ⟨hr, m₃, hpop, hch⟩
    exact ⟨m₃, _, { g with ws := ys.map (·.address.toNat) }, K₁ ++ K₂, hpop, hr, rfl,
      (List.sublist_cons_self g K₂).append_left K₁, hch⟩

end

/-! ## The obstacle in the owned-only view for a fragment rule of reuse

The owned-only simulation invariant relates the memory to a view (`CountViewD`: equal bytes outside the
counted headers' first six bytes) and requires the view at the end of a piece of code to extend the
view at its start (`Extends`: equal bytes at every address of a live heap object of the start view).
A reuse in place rewrites the fields of an object that the start view holds, so no view of the
memory after the reuse extends the start view: `reuse_not_extends`. A fragment rule for reuse
therefore needs the owned-only view relation weakened (for example, `Extends` restricted to the objects
reachable from the live variables); it is not a rule over the owned-only invariant as it stands. -/

/-- The views of a memory agree with it at a field word of a counted object. -/
theorem CountViewD.field_byte {C D : List Nat} {m₀ m : MemoryState} (hv : CountViewD C D m₀ m)
    {b : Nat} (hb : b < 2 ^ 64) (hC : ∀ c ∈ C, b < c ∨ c + 6 ≤ b) :
    m₀.byte (UInt64.ofNat b) = m.byte (UInt64.ofNat b) :=
  hv.bytes b hb hC

/-- **No view after a change of a held byte extends the start view**: if the start view `M` holds
    the byte at `b` in a live heap object, the memory `m'` (seen through any view `m₀'`) has a
    different byte there, and `b` lies outside the counted headers, then `Extends M m₀'` fails. -/
theorem reuse_not_extends {C D : List Nat} {M m₀' m' : MemoryState} {b : Nat}
    (hheld : HeapHolds M b 1) (hb : b < 2 ^ 64) (hC : ∀ c ∈ C, b < c ∨ c + 6 ≤ b)
    (hv : CountViewD C D m₀' m') (hdiff : m'.byte (UInt64.ofNat b) ≠ M.byte (UInt64.ofNat b)) :
    ¬ Extends M m₀' := fun he => hdiff ((hv.field_byte hb hC).symm.trans (he.bytes b hheld))

end PureVeir.Proof
