module

public import PureVeir.Proof.RcFree.RtMem
public import PureVeir.Proof.RcBig.MpnG.Runtime
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory

/-!
# The verified number functions meet the contract of counted numbers

`rtCnt_cntRt`: an oracle `E` with `GoodRt E` (the numbers it returns are boxes, arguments or new objects with
count 0, and it only adds objects), restricted to the memories with `NLA`, gives a runtime
`cntRt (guardOracle E)` that meets `RtCnt cntRep`.

`rtCnt_fullRuntime`: the runtime of VeIR functions `fullRuntime` of the addition development to the full number-runtime development has `GoodRt`, so
its wrapped form meets the contract, for kernels with `KernelRuns` and `KernelNLA`. The kernels need
nothing new. Without the wrapper the contract is false for `fullRuntime`: its numbers have count 0.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Free

open PureVeir.Proof.RcBig (Grow enterF NumNew)
open PureVeir.Proof.RcBig.MpnG (RetNumA RetNum GoodRt GoodFn2 fullRuntime_good)
open PureVeir.Proof.Mpn (argPtr limbRep guardOracle okOrFail_guard)
open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof

attribute [local instance] cntMode

variable [StartM]

section
variable {E : CallOracle} {s : ByteArray} {args : Array RuntimeValue} {m : MemoryState} {ps : List Nat}
  {inc : Prop}

/-- The first half of `cntRt`: the run of `E` on the arguments with counts 0. -/
theorem cntRt_pre (hA : ArgsOK inc m ps) : ∃ m1, setCnts (fun _ => 0) ps m = .ok m1 ∧ SetAt ps m m1 ∧
    ∀ p ∈ ps, BytesVal m1 p 4 0 :=
  setCnts_ok _ ps m hA.cnts fun _ _ => by decide

/-- The second half: the counts are given back. -/
theorem cntRt_post (hA : ArgsOK inc m ps) {m1 m2 : MemoryState} (h1 : SetAt ps m m1)
    (h0 : ∀ p ∈ ps, BytesVal m1 p 4 0) (hg : Grow m1 m2) :
    ∃ m3, setCnts (fun p => rd m p 4) ps m2 = .ok m3 ∧ SetAt ps m2 m3 ∧ Grow m m3 ∧
      ∀ p ∈ ps, ∀ c, BytesVal m p 4 c → BytesVal m3 p 4 c := by
  have hO : CntsOK m2 ps := by
    refine ⟨fun p hp => ?_, hA.cnts.sep⟩
    obtain ⟨i, s, k, h2, h3, h4, -⟩ := hA.cnts.obj p hp
    have h5 := h1.objAt h2
    exact ⟨i, s, 0, hg.objAt h5, h3, h4, hg.byteVal h5 (h0 p hp) (Nat.le_refl _) (by omega)⟩
  have hrd : ∀ p ∈ ps, ∀ c, BytesVal m p 4 c → rd m p 4 = c := fun p _ c h => rd_of_bytesVal h
  obtain ⟨m3, e3, s3, b3⟩ := setCnts_ok (fun p => rd m p 4) ps m2 hO fun p hp => by
    obtain ⟨i, s, k, -, -, -, h5⟩ := hA.cnts.obj p hp
    show rd m p 4 < _
    rw [hrd p hp k h5]; exact h5.1
  have hb : ∀ p ∈ ps, ∀ c, BytesVal m p 4 c → BytesVal m3 p 4 c := fun p hp c h => by
    have := b3 p hp
    rw [hrd p hp c h] at this; exact this
  refine ⟨m3, e3, s3, grow_restore h1 hg s3 fun p hp => ?_, hb⟩
  obtain ⟨i, s, k, -, -, -, h5⟩ := hA.cnts.obj p hp
  exact ⟨k, h5, hb p hp k h5⟩

/-- **An entry point with a number result.** `hns`: the mode does not ask that the digits start their object. -/
theorem cntRt_num (hns : ¬ StartM.start) (hps : ptrArgs args = ps) (hinv : HeapInv m) (hA : ArgsOK True m ps) {A : Nat → Prop}
    (hAp : ∀ p, A p → p % 2 = 0 → p ∈ ps) {n : Nat}
    (hrun : ∀ m1, HeapInv m1 → (∀ p ∈ ps, ∀ v, cntRep.At m p v → limbRep.At m1 p v) →
      OkOrFail (E s args m1) (RetNumA A m1 n)) :
    OkOrFail (cntRt E s args m) fun r => CntMem (fun x => x.address.toNat ∈ ps) m r ∧
      ∃ x : Pointer, r.2 = #[.addr (.val x)] ∧ NatObj cntRep r.1 x.address.toNat n := by
  obtain ⟨m1, e1, s1, b1⟩ := cntRt_pre hA
  have hinv1 := s1.heapInv hinv
  rcases hrun m1 hinv1 fun p hp v hv => hA.zero s1 b1 hp hv with ⟨op, he⟩ | ⟨⟨m2, rs⟩, he, hal, a, ha, hrs, hn, hres⟩
  · exact .inl ⟨op, by simp only [cntRt, hps, e1, Interp.bind_ok, he]; rfl⟩
  simp only at hrs hn hres
  subst hrs
  obtain ⟨m3, e3, s3, hg3, b3⟩ := cntRt_post hA s1 b1 hal.grow
  have hinv3 := s3.heapInv hal.heap
  have hPa : (ptrAt a).address.toNat = a := ptrAt_address ha
  have hsz : m1.objects.size = m.objects.size := by rw [s1.objects]
  by_cases hodd : a % 2 = 1
  · -- a box
    refine .inr ⟨(killNew m.objects.size [] m3, #[argPtr a]), ?_, ⟨killNew_heapInv hinv3,
      .inl ⟨quiet_killNew hg3, fun p hp => ?_⟩⟩, ptrAt a, rfl, ?_⟩
    · simp only [cntRt, hps, e1, Interp.bind_ok, he, e3, argPtr, hPa, if_pos hodd]
    · simp only [argPtr, Array.mk.injEq, List.cons.injEq, RuntimeValue.addr.injEq, and_true] at hp
      cases hp; rw [hPa]; exact hodd
    · rw [hPa]
      rcases hn with h | ⟨-, h⟩
      · exact .inl h
      · have := (limbRep.tag h).2.1; omega
  have hn' : limbRep.At m2 a n := by
    rcases hn with ⟨-, h⟩ | ⟨-, h⟩
    · exact absurd (by rw [h]; unfold boxWord; omega) hodd
    · exact h
  have h63 : 2 ^ 63 ≤ n := hn'.1
  by_cases hap : a ∈ ps
  · -- an argument
    obtain ⟨e, c, rfl, hc, hbd⟩ := hA.num a hap
    have hse := hc.size
    have hc3 := hc.grow hg3
    have hc4 := hbd trivial
    obtain ⟨m4, e4, s4, b4⟩ := setCnt_ok hc3.obj (by omega) hc.ne0 hc3.count hc4
    have hrd : rd m e.a 4 + 1 = c + 1 + 1 := by rw [rd_of_bytesVal hc.count]
    have hq := quiet_killNew (m := m) hg3
    have hob : (killNew m.objects.size [] m4).objects = (killNew m.objects.size [] m3).objects := by
      simp only [killNew, s4.objects]
    have s5 : SetAt [e.a] (killNew m.objects.size [] m3) (killNew m.objects.size [] m4) :=
      ⟨hob, s4.globals, s4.depth, s4.bytes⟩
    refine .inr ⟨(killNew m.objects.size [] m4, #[argPtr e.a]), ?_, ⟨killNew_heapInv (s4.heapInv hinv3),
      .inr (.inl ⟨ptrAt e.a, rfl, by show (ptrAt e.a).address.toNat ∈ ps; rw [hPa]; exact hap, by rw [hPa]; exact hc.even, _, hq,
        by rw [hPa]; exact ⟨hob, s4.globals, fun b hb h => s4.bytes b hb fun p hp => by
          rw [List.mem_singleton.mp hp]; exact h⟩, fun n' k hk hnk => ?_⟩)⟩, ptrAt e.a, rfl, ?_⟩
    · simp only [cntRt, hps, e1, Interp.bind_ok, he, e3, argPtr, hPa, if_neg hodd, if_pos hap]
      rw [hrd, e4]; rfl
    · rw [hPa] at hk ⊢
      have : k = c + 1 := (rd_of_bytesVal hk).symm.trans (rd_of_bytesVal hc.count)
      subst this; exact ⟨_, b4, by have h : c + 1 = n' := hnk; show c + 2 = n' + 1; omega⟩
    · rw [hPa]
      refine .inr ⟨h63, ?_⟩
      -- the value of the argument is the result
      obtain ⟨v, hv⟩ := hA.val _ hap
      have h2 : limbRep.At m2 e.a v := limbRep.mono hal.ext (hA.zero s1 b1 hap hv)
      have hvn : v = n := cntRep_unique (cntAt_of_limbAt h2) (cntAt_of_limbAt hn')
      subst hvn
      have hcK := hc.grow hq.grow
      have hvK : cntRep.At (killNew m.objects.size [] m3) e.a v := by
        refine hc.move hv (fun i _ a s ho => hq.grow.objAt ho) fun b hb hr => hq.grow.bytes b hb ?_
        rcases hr with hr | ⟨j, c', s', -, -, ⟨o, h7, -, -, h8, h9, -⟩, h5, h6, -⟩
        · obtain ⟨o, h7, -, -, h8, h9, -⟩ := hc.obj
          exact ⟨o, Array.mem_of_getElem? h7, by omega, by omega⟩
        · exact ⟨o, Array.mem_of_getElem? h7, by omega, by omega⟩
      have hAK : ArgsOK False (killNew m.objects.size [] m3) [e.a] :=
        ⟨fun p hp => ⟨e, c, (List.mem_singleton.mp hp).symm, hcK, fun h => h.elim⟩,
          fun p hp q hq => .inl ((List.mem_singleton.mp hp).trans (List.mem_singleton.mp hq).symm),
          fun p hp => ⟨v, List.mem_singleton.mp hp ▸ hvK⟩⟩
      exact hAK.move s5 (by simp) hvK
  · -- a new number
    have hnew : NumNew m1 m2 a := by
      rcases hres with h | h | h
      · exact absurd h hodd
      · exact absurd (hAp a h (by omega)) hap
      · exact h
    obtain ⟨i, j, b0, s0, sd, d, l, hi, hj, hij, hoi, hs0, hoj, h16, h24, hb0, hb1⟩ := hnew
    obtain ⟨-, d', ls, ho, hN, hl⟩ := id hn'
    have hlt := objAt_lt hoi
    have hltj := objAt_lt hoj
    have el : l = ls.length := (rd_of_bytesVal h16).symm.trans (rd_of_bytesVal (BytesVal.of_scalarAt ho.size))
    have ed : d = d' := (rd_of_bytesVal h24).symm.trans (rd_of_bytesVal (BytesVal.of_scalarAt ho.digits))
    subst el ed
    have hl1 : 1 ≤ ls.length := by
      cases ls with
      | nil => rw [← hl] at h63; simp [Mpn.lval] at h63
      | cons => simp
    have ha0 : a ≠ 0 := by
      obtain ⟨o, h1, -, -, h2, h3, -⟩ := hoi
      have := (hal.heap.2 o (Array.mem_of_getElem? h1)).2 (by omega); omega
    -- the arguments lie before the new objects
    have hpast : ∀ p ∈ ps, p + 32 ≤ a ∧ p + 32 ≤ b0 := fun p hp => by
      obtain ⟨e, c, rfl, hc, -⟩ := hA.num p hp
      have hse := hc.size
      obtain ⟨o, h1, -, -, h2, h3, -⟩ := s1.objAt hc.obj
      obtain ⟨oi, h4, -, -, h5, -⟩ := hoi
      obtain ⟨oj, h6, -, -, h7, -⟩ := hoj
      have h8 := hal.grow.past i oi h4 hi o (Array.mem_of_getElem? h1)
      have h9 := hal.grow.past j oj h6 hj o (Array.mem_of_getElem? h1)
      omega
    have hdisj : a + s0 ≤ b0 ∨ b0 + sd ≤ a := by
      obtain ⟨oj, h6, -, -, h7, h8, -⟩ := id hoj
      have := hal.grow.excl_new hoi hi j oj h6 (fun h => hij h.symm) (by omega)
      omega
    have hoi3 := s3.objAt hoi
    have hoj3 := s3.objAt hoj
    have hct2 : BytesVal m2 a 4 0 := by
      have h8 := ho.header.2.2.1
      refine ⟨by decide, fun x hx => ?_⟩
      simp only [leBytes_length] at hx
      have := h8.2.2 x (by simp; omega)
      rw [this, leBytes_getElem, leBytes_getElem]
      congr 1
      rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) with rfl | rfl | rfl | rfl <;> decide
    have hmid2 : BytesVal m2 (a + 4) 3 0 := by
      have h8 := ho.header.2.2.1
      refine ⟨by decide, fun x hx => ?_⟩
      simp only [leBytes_length] at hx
      have := h8.2.2 (4 + x) (by simp; omega)
      rw [show a + 4 + x = a + (4 + x) by omega, this, leBytes_getElem, leBytes_getElem]
      congr 1
      rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2) with rfl | rfl | rfl <;> decide
    have hct3 : BytesVal m3 a 4 0 := s3.byteVal hct2 (by omega) fun p hp => by have := hpast p hp; omega
    obtain ⟨m4, e4, s4, b4⟩ := setCnt_ok hoi3 (by omega) ha0 hct3 (c := 1) (by decide)
    -- the bytes of the new objects, but the count
    have hby4 : ∀ {b k v : Nat}, BytesVal m2 b k v → b + k ≤ 2 ^ 64 →
        ((a + 4 ≤ b ∧ b + k ≤ a + s0) ∨ (b0 ≤ b ∧ b + k ≤ b0 + sd)) → BytesVal m4 b k v := fun h h1 h2 =>
      s4.byteVal (s3.byteVal h h1 fun p hp => by have := hpast p hp; omega) h1 fun p hp => by
        rw [List.mem_singleton.mp hp]; omega
    have hd4 : rd m4 (a + 24) 8 = d := rd_of_bytesVal (hby4 h24 (by omega) (.inl ⟨by omega, by omega⟩))
    have hg4 : Grow m m4 := by
      refine ⟨fun k o hk => by rw [s4.objects]; exact hg3.objs k o hk,
        fun k o' hk hle i' o hik hi' => ?_, fun b hb hob => ?_, s4.globals.trans hg3.globals⟩
      · rw [s4.objects] at hk hi'; exact hg3.ord k o' hk hle i' o hik hi'
      · rw [s4.bytes b hb fun p hp => ?_, hg3.bytes b hb hob]
        rw [List.mem_singleton.mp hp]
        obtain ⟨o, h1, h2, h3⟩ := hob
        obtain ⟨oi, h4, -, -, h5, -⟩ := hoi
        have := hal.grow.past i oi h4 hi o (by rw [s1.objects]; exact h1)
        omega
    have hgK := grow_killNew (ks := [a, d]) hg4
    have hoiK : ObjAt (killNew m.objects.size [a, d] m4) i a s0 :=
      killNew_objAt (s4.objAt hoi3) (x := a) (by simp) (Nat.le_refl _) (by omega)
    have hojK : ObjAt (killNew m.objects.size [a, d] m4) j b0 sd :=
      killNew_objAt (s4.objAt hoj3) (x := d) (by simp) hb0 (by omega)
    have hbK : ∀ {b k v : Nat}, BytesVal m4 b k v → BytesVal (killNew m.objects.size [a, d] m4) b k v :=
      fun h => h
    have hiK : m.objects.size ≤ i := by omega
    have hjK : m.objects.size ≤ j := by omega
    have ht7 := hbK (hby4 (BytesVal.of_scalarAt (limbRep.tag hn').2.2) (by omega) (.inl ⟨by omega, by omega⟩))
    have hm4 := hbK (hby4 hmid2 (by omega) (.inl ⟨by omega, by omega⟩))
    have hl16 := hbK (hby4 h16 (by omega) (.inl ⟨by omega, by omega⟩))
    have hd24 := hbK (hby4 h24 (by omega) (.inl ⟨by omega, by omega⟩))
    have hcN : CNum (killNew m.objects.size [a, d] m4) ⟨a, [numWord j], i, s0⟩ 1 := by
      refine ⟨by show a % 2 = 0; omega, ha0, hs0, hoiK, fun k o hk hb hf hl hp => ?_, hbK b4,
        ht7,
        hm4, hgK.excl_new hoiK hiK,
        ⟨j, b0, sd, d, ls.length, rfl, fun h => hij h.symm, hojK,
          hl16,
          hd24, ⟨hl1, hb0, hb1⟩, hgK.excl_new hojK hjK⟩, fun h => absurd h hns⟩
      apply Classical.byContradiction
      intro hki
      have hb' : o.base.toNat = a := hb
      have := hgK.excl_new hoiK hiK k o hk hki hp
      omega
    have hix : idxs (⟨a, [numWord j], i, s0⟩ : CEnt) = [i, j] := idxs_num rfl
    refine .inr ⟨(killNew m.objects.size [a, d] m4, #[argPtr a]), ?_, ⟨killNew_heapInv (s4.heapInv hinv3),
      .inr (.inr ⟨ptrAt a, ⟨a, [numWord j], i, s0⟩, rfl, hPa.symm, hgK, ⟨1, hcN, rfl⟩, fun k hk => ?_,
        fun _ k o hk hle hf hl => ?_⟩)⟩, ptrAt a, rfl, ?_⟩
    · simp only [cntRt, hps, e1, Interp.bind_ok, he, e3, argPtr, hPa, if_neg hodd, if_neg hap, e4, hd4]
    · rw [hix] at hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl <;> assumption
    · -- a live new object holds `a` or `d`
      obtain ⟨o₁, h1, h2, h3, -, h4⟩ := killNew_shape hk
      have h5 := (h4 hl).2 hle hf
      rw [hix]
      simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, holdsB, Bool.and_eq_true,
        decide_eq_true_eq] at h5
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      apply Classical.byContradiction
      intro hne
      have hki : k ≠ i := fun h => hne (.inl h)
      have hkj : k ≠ j := fun h => hne (.inr h)
      rw [← h2, ← h3] at h5
      have h6 := hgK.excl_new hoiK hiK k o hk hki (by omega)
      have h7 := hgK.excl_new hojK hjK k o hk hkj (by omega)
      omega
    · rw [hPa]
      refine .inr ⟨h63, h63, d, ls, ⟨by omega, hoiK.holds (Nat.le_refl _) (by omega), ?_, ?_, ?_, ?_,
        ⟨hojK.holds hb0 hb1, ho.limbs.2.1, fun k hk x hx => ?_⟩, ho.low⟩, hN, hl⟩
      · exact hoiK.scalarAt (by omega) (by omega)
          (hbK (hby4 (BytesVal.of_scalarAt (limbRep.tag hn').2.2) (by omega) (.inl ⟨by omega, by omega⟩)))
      · exact hoiK.scalarAt (by omega) (by omega)
          (hbK (hby4 (BytesVal.of_scalarAt ho.sign) (by omega)
            (.inl ⟨by omega, by omega⟩)))
      · exact hoiK.scalarAt (by omega) (by omega) (hbK (hby4 h16 (by omega) (.inl ⟨by omega, by omega⟩)))
      · exact hoiK.scalarAt (by omega) (by omega) (hbK (hby4 h24 (by omega) (.inl ⟨by omega, by omega⟩)))
      · show m4.byte _ = _
        rw [s4.bytes _ (by omega) fun p hp => by rw [List.mem_singleton.mp hp]; omega,
          s3.bytes _ (by omega) fun p hp => by have := hpast p hp; omega]
        exact ho.limbs.2.2 k hk x hx

/-- **An entry point with a scalar result that changes no memory.** -/
theorem cntRt_int (hps : ptrArgs args = ps) (hinv : HeapInv m) (hA : ArgsOK inc m ps) {w : Nat}
    {v : LLVM.Int w}
    (hrun : ∀ m1, HeapInv m1 → (∀ p ∈ ps, ∀ v, cntRep.At m p v → limbRep.At m1 p v) →
      OkOrFail (E s args m1) fun r => r.1 = m1 ∧ r.2 = #[.int w v]) :
    OkOrFail (cntRt E s args m) fun r => CntMem (fun _ => False) m r ∧ r.2 = #[.int w v] := by
  obtain ⟨m1, e1, s1, b1⟩ := cntRt_pre hA
  have hinv1 := s1.heapInv hinv
  rcases hrun m1 hinv1 fun p hp v hv => hA.zero s1 b1 hp hv with ⟨op, he⟩ | ⟨⟨m2, rs⟩, he, h2, hrs⟩
  · exact .inl ⟨op, by simp only [cntRt, hps, e1, Interp.bind_ok, he]; rfl⟩
  simp only at h2 hrs
  subst h2 hrs
  obtain ⟨m3, e3, s3, hg3, b3⟩ := cntRt_post hA s1 b1 (Grow.refl _)
  refine .inr ⟨(killNew m.objects.size [] m3, #[.int w v]), ?_, ⟨killNew_heapInv (s3.heapInv hinv1),
    .inl ⟨quiet_killNew hg3, fun p hp => by simp at hp⟩⟩, rfl⟩
  simp only [cntRt, hps, e1, Interp.bind_ok, he, e3]

end

/-! ## Two numbers as arguments -/

section
variable {m : MemoryState} {p q : Pointer} {a b : Nat}

/-- The numbers among two arguments. -/
theorem argsOK_two {inc : Prop} (ha : NatObj cntRep m p.address.toNat a) (hb : NatObj cntRep m q.address.toNat b)
    (hp : NumArg inc m p) (hq : NumArg inc m q) (hs : NumSep m p q) :
    ArgsOK inc m (ptrArgs #[.addr (.val p), .addr (.val q)]) := by
  have hmem : ∀ x ∈ ptrArgs #[.addr (.val p), .addr (.val q)], x % 2 = 0 ∧
      (x = p.address.toNat ∨ x = q.address.toNat) := by
    intro x hx
    simp only [ptrArgs, List.mem_filterMap, List.mem_cons, List.not_mem_nil, or_false] at hx
    obtain ⟨v, rfl | rfl, h⟩ := hx <;> simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h <;>
      obtain ⟨h1, rfl⟩ := h
    · exact ⟨h1, .inl rfl⟩
    · exact ⟨h1, .inr rfl⟩
  have key : ∀ {a : Nat}, (∃ (e : CEnt) (n c : Nat), e.a = a ∧ CNum m e c ∧ CntOK n c ∧ 1 ≤ n ∧
      (inc → n + 1 < 2 ^ 32)) → ∃ (e : CEnt) (n : Nat), e.a = a ∧ CNum m e (n + 1) ∧ (inc → n + 2 < 2 ^ 32) := by
    rintro a ⟨e, n, c, h1, h2, h3, h4, h5⟩
    obtain rfl : c = n := h3
    obtain ⟨k, rfl⟩ : ∃ k, c = k + 1 := ⟨c - 1, by omega⟩
    exact ⟨e, k, h1, h2, h5⟩
  refine ⟨fun x hx => ?_, fun x hx y hy => ?_, fun x hx => ?_⟩
  · obtain ⟨h0, rfl | rfl⟩ := hmem x hx
    · exact key (hp.resolve_left (by omega))
    · exact key (hq.resolve_left (by omega))
  · obtain ⟨h0, h1⟩ := hmem x hx
    obtain ⟨h0', h2⟩ := hmem y hy
    have key : p.address.toNat % 2 = 0 → q.address.toNat % 2 = 0 → p.address.toNat = q.address.toNat ∨
        ∃ (e e' : CEnt) (n n' : Nat), e.a = p.address.toNat ∧ e'.a = q.address.toNat ∧ CNum m e n ∧
          CNum m e' n' ∧ Sep e e' := fun h3 h4 => by
      rcases hs with h | h | h | h
      · omega
      · omega
      · exact .inl (by rw [h])
      · exact .inr h
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    · exact .inl rfl
    · exact key h0 h0'
    · rcases key h0' h0 with h | ⟨e, e', n, n', h1, h2, h3, h4, h5⟩
      · exact .inl h.symm
      · exact .inr ⟨e', e, n', n, h2, h1, h4, h3, fun i hi hi' => h5.1 i hi' hi, h5.2.symm⟩
    · exact .inl rfl
  · obtain ⟨h0, rfl | rfl⟩ := hmem x hx
    · rcases ha with ⟨-, h⟩ | ⟨-, h⟩
      · rw [h] at h0; unfold boxWord at h0; omega
      · exact ⟨a, h⟩
    · rcases hb with ⟨-, h⟩ | ⟨-, h⟩
      · rw [h] at h0; unfold boxWord at h0; omega
      · exact ⟨b, h⟩

theorem mem_ptrArgs_two {x : Nat} (hx : x % 2 = 0) (h : x = p.address.toNat ∨ x = q.address.toNat) :
    x ∈ ptrArgs #[.addr (.val p), .addr (.val q)] := by
  simp only [ptrArgs, List.mem_filterMap, List.mem_cons, List.not_mem_nil, or_false]
  rcases h with rfl | rfl
  · exact ⟨_, .inl rfl, by simp only [if_pos hx]⟩
  · exact ⟨_, .inr rfl, by simp only [if_pos hx]⟩

/-- One argument. -/
theorem argsOK_one {inc : Prop} (ha : NatObj cntRep m p.address.toNat a) (hp : NumArg inc m p) :
    ArgsOK inc m (ptrArgs #[.addr (.val p)]) := by
  have h := argsOK_two ha ha hp hp (.inr (.inr (.inl rfl)))
  have hs : ∀ x ∈ ptrArgs #[.addr (.val p)], x ∈ ptrArgs #[.addr (.val p), .addr (.val p)] := by
    intro x hx
    simp only [ptrArgs, List.mem_filterMap, List.mem_cons, List.not_mem_nil, or_false, or_self] at hx ⊢
    exact hx
  exact ⟨fun x hx => h.1 x (hs x hx), fun x hx y hy => h.2 x (hs x hx) y (hs y hy), fun x hx => h.3 x (hs x hx)⟩

/-- The numbers of the arguments for the wrapped oracle. -/
theorem natObj_zero {ps : List Nat} {m1 : MemoryState} {x v : Nat}
    (hz : ∀ p ∈ ps, ∀ v, cntRep.At m p v → limbRep.At m1 p v) (hx : x % 2 = 0 → x ∈ ps)
    (h : NatObj cntRep m x v) : NatObj limbRep m1 x v :=
  h.imp id fun ⟨h1, h2⟩ => ⟨h1, hz x (hx (cntRep.tag h2).2.1) v h2⟩

end

theorem cfn2_cntRt (hns : ¬ StartM.start) {E : CallOracle} {s : ByteArray} {P : Nat → Nat → Prop}
    {op : Nat → Nat → Nat} (h : GoodFn2 (E s) P op) : CFn2 cntRep (cntRt (guardOracle E) s) P op := by
  intro m p q a b hinv ha hb hp hq hs hP
  refine (cntRt_num hns (A := fun x => x = p.address.toNat ∨ x = q.address.toNat) rfl hinv
    (argsOK_two ha hb hp hq hs) (fun x hx h2 => mem_ptrArgs_two h2 hx) (n := op a b)
    fun m1 hinv1 hz => ?_).mono fun r ⟨h1, h2⟩ => ⟨h1.mono fun x hx => ?_, h2⟩
  · refine okOrFail_guard.mpr fun hn => ?_
    have := h m1 p.address.toNat q.address.toNat a b hinv1 hn p.address.toNat_lt q.address.toNat_lt
      (natObj_zero hz (fun h => mem_ptrArgs_two h (.inl rfl)) ha)
      (natObj_zero hz (fun h => mem_ptrArgs_two h (.inr rfl)) hb) hP
    simpa only [argPtr, ptrAt_toNat] using this
  · have hinj : ∀ {y : Pointer}, x.address.toNat = y.address.toNat → x = y := fun {y} h => by
      rw [← ptrAt_toNat x, h, ptrAt_toNat]
    simp only [ptrArgs, List.mem_filterMap, List.mem_cons, List.not_mem_nil, or_false] at hx
    obtain ⟨v, rfl | rfl, h⟩ := hx <;> simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h
    · exact .inl (hinj h.2.symm)
    · exact .inr (hinj h.2.symm)

theorem ccmp2_cntRt {E : CallOracle} {s : ByteArray} {rel : Nat → Nat → Bool}
    (h : Mpn.NatCmp2N limbRep (E s) rel) : CCmp2 cntRep (cntRt (guardOracle E) s) rel := by
  intro m p q a b hinv ha hb hp hq hs hP
  refine cntRt_int rfl hinv (argsOK_two ha hb hp hq hs) fun m1 hinv1 hz => ?_
  refine okOrFail_guard.mpr fun hn => ?_
  exact h m1 p q a b hinv1 hn (natObj_zero hz (fun h => mem_ptrArgs_two h (.inl rfl)) ha)
    (natObj_zero hz (fun h => mem_ptrArgs_two h (.inr rfl)) hb) hP

/-- An entry point of one number whose result is a box. -/
theorem cfn1_cntRt (hns : ¬ StartM.start) {E : CallOracle} {s : ByteArray} {op : Nat → Nat}
    (h : Mpn.NatBox1N limbRep (E s) op) : CFn1 cntRep (cntRt (guardOracle E) s) op := by
  intro m p a hinv ha hp
  have hmem : p.address.toNat % 2 = 0 → p.address.toNat ∈ ptrArgs #[.addr (.val p)] := fun h0 => by
    simp only [ptrArgs, List.mem_filterMap, List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨_, rfl, by simp only [if_pos h0]⟩
  refine (cntRt_num hns (A := fun _ => False) rfl hinv (argsOK_one ha hp) (fun _ h => h.elim) (n := op a)
    fun m1 hinv1 hz => ?_).mono fun r ⟨h1, h2⟩ => ⟨h1.mono fun x hx => ?_, h2⟩
  · refine okOrFail_guard.mpr fun hn => (h m1 p a hinv1 hn (natObj_zero hz hmem ha)).mono ?_
    rintro ⟨m', rs⟩ ⟨h1, h2, h3⟩
    simp only at h1 h3
    subst h1 h3
    exact ⟨PureVeir.Proof.RcBig.MpnG.RtAlloc.refl hinv1, _, boxWord_lt h2, rfl, .inl ⟨h2, rfl⟩,
      .inl (by unfold boxWord; omega)⟩
  · simp only [ptrArgs, List.mem_filterMap, List.mem_cons, List.not_mem_nil, or_false] at hx
    obtain ⟨v, rfl, h⟩ := hx
    simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h
    rw [← ptrAt_toNat x, ← h.2, ptrAt_toNat]

/-- **The contract of counted numbers from an oracle whose numbers have count 0**, in the mode that does not ask
    that the digits of a number start their heap object: a wrapped oracle may leave them inside a work array. -/
theorem rtCnt_cntRt (hns : ¬ StartM.start) {E : CallOracle} (h : GoodRt E) :
    RtCnt cntRep (cntRt (guardOracle E)) := by
  refine ⟨cfn2_cntRt hns h.add, cfn2_cntRt hns h.sub, cfn2_cntRt hns (h.mul.good _), ?_, ?_, ccmp2_cntRt h.eq,
    ccmp2_cntRt h.lt, ccmp2_cntRt h.le, fun m x hinv hx => ?_, fun m x y hinv => ?_,
    cfn2_cntRt hns (h.pow.good _), cfn2_cntRt hns (h.shiftl.good _), cfn2_cntRt hns (h.shiftr.good _),
    fun o => cfn2_cntRt hns (h.bit o), cfn2_cntRt hns h.gcd, cfn1_cntRt hns h.log2⟩
  · exact fun m p q a b h1 h2 h3 h4 h5 h6 _ => cfn2_cntRt hns h.div m p q a b h1 h2 h3 h4 h5 h6 trivial
  · exact fun m p q a b h1 h2 h3 h4 h5 h6 _ => cfn2_cntRt hns h.mod m p q a b h1 h2 h3 h4 h5 h6 trivial
  · exact (cntRt_num hns (A := fun _ => False) (ps := []) rfl hinv ArgsOK.nil (fun _ h => h.elim)
      fun m1 hinv1 _ => okOrFail_guard.mpr fun hn => h.word m1 x hinv1 hn hx).mono
      fun r ⟨h1, h2⟩ => ⟨h1.mono fun _ h => (by cases h), h2⟩
  · exact (cntRt_num hns (A := fun _ => False) (ps := []) rfl hinv ArgsOK.nil (fun _ h => h.elim)
      fun m1 hinv1 _ => okOrFail_guard.mpr fun hn => h.ovf m1 x y hinv1 hn).mono
      fun r ⟨h1, h2⟩ => ⟨h1.mono fun _ h => (by cases h), h2⟩

/-- **The verified number functions meet the contract through the wrapper**, at every fuel, for kernels
    with the hypotheses of `fullRuntime_models`. -/
theorem rtCnt_fullRuntime (hns : ¬ StartM.start) {T : MTy → TypeAttr} {W : Mpn.Wrapper} (hW : W.Ok)
    (hTi : ∀ w, ∃ sg : IntegerType.Signedness, (T (.i w)).val = .integerType ⟨w, sg⟩)
    (hTp : ∃ pa : LLVM.PointerType, (T .ptr).val = .llvmPointerType pa) (F : Nat)
    {K : CallOracle} (hK : Mpn.KernelRuns K) (hKn : Mpn.KernelNLA K) :
    RtCnt cntRep (cntRt (guardOracle (Mpn.fullRuntime W T F K))) :=
  rtCnt_cntRt hns (fullRuntime_good hW hTi hTp F hK hKn)

end PureVeir.Proof.RcMain.Free
