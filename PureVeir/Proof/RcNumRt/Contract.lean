module

public import PureVeir.Proof.RcNumRt.DivMod
public import PureVeir.Proof.Mpn.Log2Box
public import PureVeir.Proof.RcFree.RtCnt
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation

/-!
# From owned numbers to the contract `RtCnt`

`RetN` gives `NewNum` or a box (`RetN.cnt`), `ArgInc` gives the clause of `CntMem` for a returned argument
(`RetA.cnt`). `cfn2_of_fn`, `cfn2_of_fnA`, `ccmp2_of_cmp`, `cfn1_of_box`: the fields of `RtCnt`, for an oracle restricted to the
memories with `NLA` (`guardOracle`).
-/

@[expose] public section

namespace PureVeir.Proof.Mpn.Cnt

open PureVeir.Proof.RcBig (Grow)
open PureVeir.Proof.RcMain.Free (CntObj cntRep CNum NewNum CntMem Quiet NumArg NumSep CFn1 CFn2 CCmp2 ArgsOK SetAt
  numWord idxs idxs_num argsOK_two mem_ptrArgs_two ptrArgs cntMode BigArg StartM)
open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof

/-- **The digits of every number of this runtime are the start of a heap object** (`pg_limbs_nat` takes the array
    over), as its `pg_free_big` needs. -/
@[reducible] def cntStart : StartM := ⟨True, False⟩

attribute [local instance] cntStart cntMode

section
variable {m m' : MemoryState} {L : List Nat} {i j p n : Nat}

/-- An owned number object is a number entry with count 1. -/
theorem NumAt.cnum (h : NumAt m' i j p n) (hO : Own m m' L) (hi : m.objects.size ≤ i)
    (hj : m.objects.size ≤ j) : CNum m' ⟨p, [numWord j], i, 32⟩ 1 := by
  obtain ⟨d, s, ls, h1, h2, h3, h4, h5⟩ := h.dig
  have h0 : p ≠ 0 := live_ne_zero hO.heap (LiveHolds.of_heapHolds h3.holds) (by decide)
  have hl := ls_pos (by rw [h5]; exact h.big)
  exact ⟨h3.even, h0, Nat.le_refl _, h.hdr, hO.uniq h.hdr hi (by decide), h.count, BytesVal.of_scalarAt h3.tag,
    h.mid, hO.excl h.hdr hi, ⟨j, d, s, d, ls.length, rfl, fun h' => h.ne h'.symm, h1, BytesVal.of_scalarAt h3.size,
      BytesVal.of_scalarAt h3.digits, ⟨hl, Nat.le_refl _, by omega⟩, hO.excl h1 hj⟩,
    fun _ => ⟨j, d, s, rfl, h1, BytesVal.of_scalarAt h3.digits, fun h => h.elim⟩⟩

theorem NumAt.newNum (h : NumAt m' i j p n) (hO : Own m m' [i, j]) (hi : m.objects.size ≤ i)
    (hj : m.objects.size ≤ j) : NewNum m m' ⟨p, [numWord j], i, 32⟩ := by
  have hx : idxs (⟨p, [numWord j], i, 32⟩ : CEnt) = [i, j] := idxs_num rfl
  refine ⟨hO.grow, ⟨1, h.cnum hO hi hj, rfl⟩, fun k hk => ?_, fun _ k o hk hle _ hl => ?_⟩
  · rw [hx] at hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl <;> assumption
  · rw [hx]; exact (hO.new k o hk hle).2 hl

theorem Own.quiet (h : Own m m' []) : Quiet m m' :=
  ⟨h.grow, fun _ j o hj hle _ => by
    cases hl : o.live with
    | false => rfl
    | true => exact absurd ((h.new j o hj hle).2 hl) (by simp)⟩

theorem quiet_refl (m : MemoryState) : Quiet m m :=
  ⟨Grow.refl m, fun _ j o hj hle _ => by have := (Array.getElem?_eq_some_iff.mp hj).1; omega⟩

/-- The value of an entry point, as the contract states it. -/
def CntVal (m : MemoryState) (A : Pointer → Prop) (n : Nat) (r : MemoryState × Array RuntimeValue) : Prop :=
  CntMem A m r ∧ ∃ x : Pointer, r.2 = #[.addr (.val x)] ∧ NatObj cntRep r.1 x.address.toNat n

theorem RetN.cnt {A : Pointer → Prop} {r : MemoryState × Array RuntimeValue} (h : RetN m n r) : CntVal m A n r := by
  obtain ⟨m', rs⟩ := r
  obtain ⟨L, p, hp, h2, h3, h4⟩ := h
  simp only at h2 h3 h4
  subst h2
  have hPa : (ptrAt p).address.toNat = p := ptrAt_address hp
  refine ⟨⟨h3.heap, ?_⟩, ptrAt p, rfl, by rw [hPa]; exact h4.natObj⟩
  rcases h4 with ⟨-, rfl, rfl⟩ | ⟨i, j, rfl, hi, hj, h⟩
  · refine .inl ⟨h3.quiet, fun q hq => ?_⟩
    simp only [argPtr, Array.mk.injEq, List.cons.injEq, RuntimeValue.addr.injEq, and_true] at hq
    cases hq; rw [hPa]; simp only [boxWord]; omega
  · exact .inr (.inr ⟨ptrAt p, _, rfl, hPa.symm, h.newNum h3 hi hj⟩)

theorem RetA.cnt {A : Pointer → Prop} {a : Pointer} (hinv : HeapInv m) (hA : A a) (hc : NumArg True m a)
    {r : MemoryState × Array RuntimeValue} (h : RetA a.address.toNat m n r) : CntVal m A n r := by
  rcases h with h | ⟨h1, h2, h3, hw, k, h4, h5⟩
  · exact h.cnt
  obtain ⟨m', rs⟩ := r
  simp only at h1 hw h5
  subst h1
  have hPa : ptrAt a.address.toNat = a := ptrAt_toNat a
  have hs : SetAt [a.address.toNat] m m' := ⟨hw.objects, hw.globals, hw.depth, fun b hb hd =>
    hw.bytes b hb (hd _ (List.mem_singleton_self _))⟩
  refine ⟨⟨hw.heapInv hinv, .inr (.inl ⟨a, by rw [argPtr, hPa], hA, h2, m, quiet_refl m,
    ⟨hw.objects, hw.globals, fun b hb hd => hw.bytes b hb hd⟩, fun n' c hcb hcn => ?_⟩)⟩, a,
    by rw [argPtr, hPa], ?_⟩
  · have hcn : c = n' := hcn
    have : c = k + 1 := (PureVeir.Proof.RcMain.Free.rd_of_bytesVal hcb).symm.trans
      (PureVeir.Proof.RcMain.Free.rd_of_bytesVal h4)
    exact ⟨_, h5, by show k + 2 = n' + 1; omega⟩
  · rcases h3 with ⟨-, h3⟩ | ⟨h6, h3⟩
    · rw [h3] at h2; simp only [boxWord] at h2; omega
    refine .inr ⟨h6, ?_⟩
    obtain ⟨e, n', c, e1, e2, e3, e4, -⟩ := hc.resolve_left (by omega)
    obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by have : c = n' := e3; omega⟩
    have hAK : ArgsOK False m [a.address.toNat] :=
      ⟨fun p hp => ⟨e, c', e1.trans (List.mem_singleton.mp hp).symm, e2, fun h => h.elim⟩,
        fun p hp q hq => .inl ((List.mem_singleton.mp hp).trans (List.mem_singleton.mp hq).symm),
        fun p hp => ⟨n, List.mem_singleton.mp hp ▸ h3⟩⟩
    exact hAK.move hs (List.mem_singleton_self _) h3

theorem hasCount_of_arg {a : Pointer} (h : NumArg True m a) : HasCount m a.address.toNat := by
  intro h0
  obtain ⟨e, n, c, h1, h2, h3, h4, h5⟩ := h.resolve_left (by omega)
  have h3 : c = n := h3
  subst h3
  obtain ⟨k, rfl⟩ : ∃ k, c = k + 1 := ⟨c - 1, by omega⟩
  exact ⟨k, h1 ▸ h2.count, h5 trivial⟩

end

/-! ## The fields -/

section
variable {E : CallOracle} {s : ByteArray}

theorem ptr_two (p q : Pointer) : (#[.addr (.val p), .addr (.val q)] : Array RuntimeValue) =
    #[argPtr p.address.toNat, argPtr q.address.toNat] := by simp only [argPtr, ptrAt_toNat]

theorem cfn2_of_fn {P : Nat → Nat → Prop} {op : Nat → Nat → Nat} (h : FnC2 (E s) P op) :
    CFn2 cntRep (guardOracle E s) P op := by
  intro m p q a b hinv ha hb _ _ _ hP
  rw [ptr_two]
  exact okOrFail_guard.mpr fun hn => (h m _ _ a b hinv hn p.address.toNat_lt q.address.toNat_lt ha hb hP).mono
    fun _ h => h.cnt

theorem cfn2_of_fnA {P : Nat → Nat → Prop} {op : Nat → Nat → Nat} (h : FnA2 (E s) op) :
    CFn2 cntRep (guardOracle E s) P op := by
  intro m p q a b hinv ha hb hp _ _ _
  rw [ptr_two]
  exact okOrFail_guard.mpr fun hn => (h m _ _ a b hinv hn p.address.toNat_lt q.address.toNat_lt ha hb
    (hasCount_of_arg hp)).mono fun _ h => h.cnt hinv (.inl rfl) hp

theorem ccmp2_of_cmp {rel : Nat → Nat → Bool} (h : NatCmp2N cntRep (E s) rel) :
    CCmp2 cntRep (guardOracle E s) rel := by
  intro m p q a b hinv ha hb _ _ _ hP
  refine okOrFail_guard.mpr fun hn => (h m p q a b hinv hn ha hb hP).mono ?_
  rintro ⟨m', rs⟩ ⟨h1, h2⟩
  simp only at h1 h2
  subst h1 h2
  exact ⟨⟨hinv, .inl ⟨quiet_refl _, fun p hp => by simp at hp⟩⟩, rfl⟩

theorem cfn1_of_box {op : Nat → Nat} (h : NatBox1N cntRep (E s) op) : CFn1 cntRep (guardOracle E s) op := by
  intro m p a hinv ha _
  refine okOrFail_guard.mpr fun hn => (h m p a hinv hn ha).mono ?_
  rintro ⟨m', rs⟩ ⟨h1, h2, h3⟩
  simp only at h1 h3
  subst h1 h3
  have hPa : (ptrAt (boxWord (op a))).address.toNat = boxWord (op a) := ptrAt_address (boxWord_lt h2)
  refine ⟨⟨hinv, .inl ⟨quiet_refl _, fun q hq => ?_⟩⟩, _, rfl, .inl ⟨h2, hPa⟩⟩
  simp only [argPtr, Array.mk.injEq, List.cons.injEq, RuntimeValue.addr.injEq, and_true] at hq
  cases hq; rw [hPa]; simp only [boxWord]; omega

end

end PureVeir.Proof.Mpn.Cnt
