module

public import PureVeir.Proof.RCApplyLit
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory
import all Veir.Data.LLVM.Int.Basic
import all Lean.Compiler.LCNF.Basic
import all Veir.ForLean
import all Veir.Data.LLVM.Byte.Basic
import all Veir.Data.LLVM.Ptr.Basic
import all Veir.Data.Pointer.Basic
import all Veir.IR.Attribute
import all Std.Data.ByteSlice
import all Init.Data.ByteArray.Extra

/-!
# `pg_apply_1` under the counted heap, for closures without captured arguments

`CloSpec1C R Pg call f Bf Pre`: the named hypothesis on the code that `pg_apply_1` calls through
the code pointer of a closure of `f` (unknown code, the companion `f._clo`): called on a stack
array of one word `x` (a reference held outside the counted heap), it returns one reference to
the value of `callDecl Pg _ f [vx]`, with the counting invariant.

`applySpecC_clo1`: an oracle that runs the emitted `pg_apply_1` (`applyRCLit`) satisfies
`ApplySpecC` for the closures `pap f []` of a declaration `f` of arity `1`, under `CloSpec1C` for
the oracle it calls: the closure's count decides between `pg_free` (count `1`) and `pg_dec`.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {T : MTy → TypeAttr} {call : CallOracle}

/-- **The specification of the code of the closures of `f` at its companion symbol** (a named
    hypothesis: the code `pg_apply_1` calls through the closure's code pointer), on an argument
    array of one word. -/
structure CloSpec1C (R : RtCtx) (Pg : IProg) (call : CallOracle) (f : Name) (Bf : IVal → Nat)
    (Pre : IVal → Prop) : Prop where
  spec : ∀ (U G : List CEnt) (Ap : Pointer) (x : Nat) (Tx : List Nat) (vx : IVal) (k : Nat)
      (m m₀ : MemoryState) (D : List Nat),
    CountViewD (U.map CEnt.a) D m₀ m → HeapInv m₀ → GlobalsOK m₀ →
    LiveHolds m Ap.address.toNat 8 →
    (∀ j < 8, m.byte (UInt64.ofNat (Ap.address.toNat + j)) = ⟨UInt8.ofNat (x / 2 ^ (8 * j)), 0⟩) →
    RObj R m₀ vx x → x < 2 ^ 64 → CHeap U m G (x :: Tx) → CClosed G (x :: Tx) →
    total G (x :: Tx) + (Bf vx + k) < 2 ^ 32 → Pre vx →
    OkOrFail (call (R.cloSym f) #[.addr (.val Ap)] m)
      fun r => ∃ w, (∃ n, callDecl Pg n f [vx] = .ok w) ∧ IVal.FirstClass w ∧ ∃ p,
        r.2 = #[.addr (.val ⟨UInt64.ofNat p⟩)] ∧ p < 2 ^ 64 ∧
        ∃ (U' : List CEnt) (m₀' : MemoryState) (D' : List Nat) (G' : List CEnt),
          CountViewD (U'.map CEnt.a) D' m₀' r.1 ∧ HeapInv m₀' ∧ Extends m₀ m₀' ∧ RObj R m₀' w p ∧
          CHeap U' r.1 G' (p :: Tx) ∧ CClosed G' (p :: Tx) ∧ total G' (p :: Tx) + k < 2 ^ 32

/-! ## Facts -/

/-- A counted object with the tag byte `245` is a closure. -/
theorem CAny.cClo_of_tag {m : MemoryState} {e : CEnt} {n : Nat} (hc : CAny m e n)
    (ht : BytesVal m (e.a + 7) 1 245) : CClo m e n := by
  rcases hc with c | c
  · obtain ⟨t, htl, htv⟩ := c.tag
    have := htv.byte_unique ht
    omega
  · exact c

/-- Two bytes hold one value. -/
theorem BytesVal.unique2 {m : MemoryState} {b v v' : Nat} (h : BytesVal m b 2 v)
    (h' : BytesVal m b 2 v') : v = v' := by
  have e0 := h.2 0 (by simp)
  have e0' := h'.2 0 (by simp)
  have e1 := h.2 1 (by simp)
  have e1' := h'.2 1 (by simp)
  rw [e0] at e0'
  rw [e1] at e1'
  simp only [leBytes_getElem, MemoryByte.mk.injEq, and_true] at e0' e1'
  have a0 := congrArg UInt8.toNat e0'
  have a1 := congrArg UInt8.toNat e1'
  have hv := h.1
  have hv' := h'.1
  simp at a0 a1 hv hv'
  omega

theorem FreshAbove.heapHolds {m m' : MemoryState} {A : Nat} (hF : FreshAbove m m' A) {a n : Nat}
    (h : HeapHolds m a n) : HeapHolds m' a n := by
  obtain ⟨o, ho, hl, hf, h1, h2, h3⟩ := h
  obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem ho
  exact ⟨_, Array.mem_of_getElem? (hF.objs i _ (Array.getElem?_eq_getElem hi)), hl, hf, h1, h2, h3⟩

theorem FreshAbove.scalarAt {m m' : MemoryState} {A : Nat} (hF : FreshAbove m m' A) {b k v : Nat}
    (h : ScalarAt m b k v) (hb : b + k ≤ A) : ScalarAt m' b k v := by
  refine ⟨h.1, ?_, fun i hi => ?_⟩
  · exact hF.heapHolds h.2.1
  · rw [hF.bytes _ (by simp at hi; omega)]; exact h.2.2 i hi

/-- The view resolves the global symbols' objects as the memory. -/
theorem CountViewD.globalAt {C D : List Nat} {m₀ m : MemoryState} (hv : CountViewD C D m₀ m)
    (hg : GlobalsInRange m₀) (p : Pointer) : m.globalAt? p = m₀.globalAt? p := by
  symm
  refine globalAt?_of_bases (m := m) (m' := m₀) hv.globals (fun s i hx => ?_) p
  rw [← hv.globals] at hx
  have hi := hg s i hx
  simp only [hv.objects i hi, Array.getElem?_eq_getElem hi, Option.map_some]
  unfold killIf; split <;> rfl

/-- The pointer `pg_apply_1` stores the argument through (`gepDyn` by `0`). -/
theorem gep0_eq (A : Nat) :
    ({ address := UInt64.ofInt (A : Int) + UInt64.ofInt 0 } : Pointer) = ptrAt A := by
  have h0 : UInt64.ofInt 0 = 0 := rfl
  rw [uint64_ofInt_nat, h0]
  simp [ptrAt]

theorem ObjAt.heapHolds {m : MemoryState} {i a s b k : Nat} (ho : ObjAt m i a s) (h1 : a ≤ b)
    (h2 : b + k ≤ a + s) : HeapHolds m b k := by
  obtain ⟨o, hoi, hl, hf, hb', hs, hlt⟩ := ho
  exact ⟨o, Array.mem_of_getElem? hoi, hl, hf, by omega, by omega, by omega⟩

/-- **The closure facts `pg_apply_1` reads**, for a closure `pap f []` held by the reference `c` at
    the head of the counted heap: `c` is a counted closure `g` of `G` without captured
    arguments, whose arity, number of captured arguments, count and code pointer are in the
    memory; the code pointer names the companion symbol in the view. -/
theorem cloFacts0 {R : RtCtx} {U G : List CEnt} {D : List Nat} {m₀ m : MemoryState} {c : Nat}
    {Tk : List Nat} {f : Name} (hv : CountViewD (U.map CEnt.a) D m₀ m) (hch : CHeap U m G (c :: Tk))
    (hcl : CClosed G (c :: Tk)) (hrc : RObj R m₀ (.pap f []) c) :
    ∃ g ∈ G, g.a = c ∧ g.ws = [] ∧ CClo m g (refs G (c :: Tk) c) ∧
      HalfAt m (c + 16) (R.arity f) ∧ HalfAt m (c + 18) 0 ∧
      ScalarAt m c 4 (refs G (c :: Tk) c) ∧
      ∃ fp, PtrAt m (c + 8) fp ∧ m₀.globalAt? ⟨UInt64.ofNat fp⟩ = some (R.cloSym f) := by
  simp only [RObj] at hrc
  obtain ⟨⟨hhdr, ⟨fp, hfp, hgl⟩, har, hnf, -⟩, -, -⟩ := hrc
  have heven : c % 2 = 0 := hhdr.2.2.2
  have hcG : c ∈ G.map CEnt.a := by
    rcases hcl c (List.mem_append_left _ List.mem_cons_self) with h | h
    · omega
    · exact h
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hcG
  have hgU := hch.sub g hg
  have hc := hch.obj g hg
  have htag := CAny.tag_of_header hv hch.udisj hgU hc hhdr
  have hcc := hc.cClo_of_tag htag
  have hgs := hcc.size
  have hglt := hcc.lt
  have hhalf : ∀ {b v : Nat}, g.a + 6 ≤ b → b + 2 ≤ g.a + 24 → HalfAt m₀ b v → HalfAt m b v :=
    fun h1 h2 h => hv.scalarAt h (hch.udisj.rcAvoid hgU h1 (by omega))
      (hcc.obj.heapHolds (by omega) (by omega))
  have har' : HalfAt m (g.a + 16) (R.arity f) := hhalf (by omega) (by omega) har
  have hnf' : HalfAt m (g.a + 18) 0 := hhalf (by omega) (by omega) hnf
  have hws : g.ws = [] := by
    have e := BytesVal.unique2 hcc.nfix (BytesVal.of_scalarAt hnf')
    exact List.eq_nil_of_length_eq_zero e
  refine ⟨g, hg, rfl, hws, hcc, har', hnf', hcc.obj.scalarAt (by omega) (by omega) hcc.count, fp,
    hv.ptrAt hfp (hch.udisj.rcAvoid hgU (by omega) (by omega))
      (hcc.obj.heapHolds (by omega) (by omega)), hgl⟩

/-! ## The argument array on the stack -/

/-- The view's objects end where the memory's do. -/
theorem CountViewD.objs_past {C D : List Nat} {m₀ m : MemoryState} (hv : CountViewD C D m₀ m)
    {A : Nat} (hpast : ∀ o ∈ m.objects, o.base.toNat + o.size < A) :
    ∀ o ∈ m₀.objects, o.base.toNat + o.size < A := by
  intro o ho
  obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem ho
  have h := hpast _ (Array.mem_of_getElem? (hv.objects i hi))
  unfold killIf at h; split at h <;> exact h

/-- **The argument array of `pg_apply_1`'s full path**: the stack allocation of one word in the
    frame of the call and the store of the argument `q` into it, done on the memory and on its
    view, keep the view, the invariant and the extension of the view; the new object lies past
    every object of `m`, is live, holds `q`'s bytes, and changes no byte below it. -/
theorem apArray_view {C D : List Nat} {m₀ m m1 m2 : MemoryState} (hv : CountViewD C D m₀ m)
    (hinv : HeapInv m₀) (hgl : GlobalsOK m₀) {d : Nat} {Ap : Pointer}
    (hal : ({ m with depth := d } : MemoryState).alloc 8 (some d) = .ok (m1, Ap)) {q : Pointer}
    (hst : m1.llvmStore (ptrAt Ap.address.toNat) (.addr (.val q)) = .ok m2) :
    ∃ m₀' D', CountViewD C D' m₀' m2 ∧ HeapInv m₀' ∧ Extends m₀ m₀' ∧ GlobalsOK m₀' ∧
      FreshAbove m m2 Ap.address.toNat ∧ LiveHolds m2 Ap.address.toNat 8 ∧
      (∀ j < 8, m2.byte (UInt64.ofNat (Ap.address.toNat + j)) =
        ⟨UInt8.ofNat (q.address.toNat / 2 ^ (8 * j)), 0⟩) ∧ m2.globals = m.globals := by
  obtain ⟨hm1, hlt, hpast, -, h64k⟩ := alloc_ok hal
  have h8 : (8 : UInt64).toNat = 8 := rfl
  rw [h8] at hlt
  simp only [h8] at hm1
  let o : MemoryObject := { base := Ap.address, size := 8, frame := some d }
  have hpast₀ := hv.objs_past hpast
  have hv1 := hv.push o
  let m₀1 : MemoryState := { m₀ with objects := m₀.objects.push o }
  have hv1' : CountViewD C (D.filter (· < m₀.objects.size)) m₀1 m1 := by
    subst hm1; exact ⟨hv1.1, hv1.2, hv1.3, hv1.4⟩
  have hA : Ap.address.toNat < 2 ^ 64 := by omega
  have hA0 : Ap.address.toNat ≠ 0 := by omega
  have hlive₀ : LiveHolds m₀1 Ap.address.toNat 8 :=
    ⟨o, Array.mem_push_self, rfl, Nat.le_refl _, Nat.le_refl _, by simp [o]; omega⟩
  obtain ⟨m₀2, hs₀⟩ := llvmStore_ptr_ok hlive₀ hA0 q
  have hv2 := hv1'.store_ptr (by omega) hA hst hs₀
  -- the invariant and the extension of the view
  have hobj : ∀ i < m₀.objects.size, m₀1.objects[i]? = m₀.objects[i]? :=
    fun i hi => by simp only [m₀1]; rw [Array.getElem?_push_lt hi, Array.getElem?_eq_getElem hi]
  have hinv1 : HeapInv m₀1 := by
    refine ⟨fun s i hs => ?_, fun o' ho' => ?_⟩
    · have := hinv.1 s i hs
      simp [m₀1]; omega
    · simp only [m₀1, Array.mem_push] at ho'
      rcases ho' with ho' | rfl
      · exact hinv.2 o' ho'
      · exact ⟨by simp [o]; omega, fun _ => by simp [o]; omega⟩
  have hga := globalAt?_congr (m' := m₀1) hinv.1 rfl hobj
  have hext1 : Extends m₀ m₀1 := by
    refine ⟨fun i o' hi _ => ?_, fun a _ => rfl, fun q s hq => by rw [hga]; exact hq, rfl⟩
    have : i < m₀.objects.size := by
      rcases Nat.lt_or_ge i m₀.objects.size with h | h
      · exact h
      · simp [Array.getElem?_eq_none h] at hi
    rw [hobj i this]; exact hi
  have hpa : (ptrAt Ap.address.toNat).address.toNat = Ap.address.toNat := ptrAt_address hA
  have hext2 : Extends m₀ m₀2 := extends_llvmStore hext1 hs₀ (by rw [hpa]; simp [storeBytes]; omega)
    fun a ha => by
      obtain ⟨o', ho', -, -, h1, h2, -⟩ := ha
      have := hpast₀ o' ho'
      rw [hpa]; omega
  refine ⟨m₀2, _, hv2, HeapInv.of_llvmStore hs₀ hinv1, hext2, hgl.ext hext2, ?_, ?_, ?_, ?_⟩
  · -- freshness
    obtain ⟨ho2, hg2, -, -⟩ := MemoryState.llvmStore_objects hst
    refine ⟨hpast, fun j o' hj => ?_, fun j o' hj hle => ?_, fun b hb => ?_⟩
    · rw [ho2, hm1]
      have hjs : j < m.objects.size := (Array.getElem?_eq_some_iff.mp hj).1
      simp only
      rw [Array.getElem?_push_lt hjs]; rw [← Array.getElem?_eq_getElem hjs]; exact hj
    · rw [ho2, hm1] at hj
      simp only [Array.getElem?_push] at hj
      split at hj
      · cases hj; simp
      · rename_i hne
        have : j < m.objects.size := by
          rcases Nat.lt_or_ge j m.objects.size with h | h
          · exact h
          · simp [Array.getElem?_eq_none (show m.objects.size ≤ j from h)] at hj
        omega
    · rw [llvmStore_byte_other hst (by omega) (by rw [hpa]; simp [storeBytes]; omega)
        (by rw [hpa]; omega), hm1]
      rfl
  · obtain ⟨ho2, -, -, -⟩ := MemoryState.llvmStore_objects hst
    refine ⟨o, ?_, rfl, Nat.le_refl _, Nat.le_refl _, by simp [o]; omega⟩
    rw [ho2, hm1]; exact Array.mem_push_self
  · intro j hj
    have e := ptrAt_add (j := j) hA
    rw [← e, llvmStore_ptr_bytes hst hj]
  · obtain ⟨-, hg2, -, -⟩ := MemoryState.llvmStore_objects hst
    rw [hg2, hm1]

/-- The argument array is the object after those of `m`, in the frame `d`, at depth `d`. -/
theorem apArray_obj {m m1 m2 : MemoryState} {d : Nat} {Ap : Pointer}
    (hal : ({ m with depth := d } : MemoryState).alloc 8 (some d) = .ok (m1, Ap)) {q : Pointer}
    (hst : m1.llvmStore (ptrAt Ap.address.toNat) (.addr (.val q)) = .ok m2) :
    m2.objects[m.objects.size]? = some { base := Ap.address, size := 8, frame := some d } ∧
      m2.depth = d := by
  obtain ⟨hm1, -, -, -, -⟩ := alloc_ok hal
  obtain ⟨ho2, -, -, hd2⟩ := MemoryState.llvmStore_objects hst
  rw [ho2, hd2, hm1]
  simp

/-! ## The release of the closure -/

set_option maxHeartbeats 4000000 in
/-- **`pg_dec` on an object of count `k + 2`**: the count word is decremented and the frame of the
    call popped; no other object changes liveness, no other byte changes. -/
theorem decCall_decr_frames {sg : IntegerType.Signedness}
    (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) (fi : Nat)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    {m : MemoryState} {c k : Nat} (hc : c < 2 ^ 64) (he : c % 2 = 0) (hc0 : c ≠ 0)
    (hs : ScalarAt m c 4 (k + 2)) :
    ∃ m', call (sym "pg_dec") #[.addr (.val ⟨UInt64.ofNat c⟩)] m =
        .ok (m', #[.addr (.val ⟨UInt64.ofNat c⟩)]) ∧
      m'.objects = m.objects.map (fun o => if o.frame = some (m.depth + 1) then { o with live := false } else o) ∧
      m'.globals = m.globals ∧ m'.depth = m.depth ∧
      (∀ b, b < 2 ^ 64 → (b < c ∨ c + 4 ≤ b) → m'.byte (UInt64.ofNat b) = m.byte (UInt64.ofNat b)) ∧
      ScalarAt m' c 4 (k + 1) := by
  have hP : (⟨UInt64.ofNat c⟩ : Pointer).address.toNat = c := UInt64.toNat_ofNat_of_lt hc
  have hs' : ScalarAt ({ m with depth := m.depth + 1 } : MemoryState) (⟨UInt64.ofNat c⟩ : Pointer).address.toNat 4 (k + 2) := by
    rw [hP]; exact hs
  obtain ⟨m'', hrun, hsc, hso⟩ := decTop_decr (call := call) (x0v := .addr (.val ⟨UInt64.ofNat c⟩)) hT ⟨UInt64.ofNat c⟩ _ fi
    (Regs.set (Regs.set (fun _ => none) "x0" (.addr (.val ⟨UInt64.ofNat c⟩))) "o1"
      (.addr (.val ⟨UInt64.ofNat c⟩))) (by simp [Regs.set]) (by rw [hP]; exact he) (by rw [hP]; exact hc0)
    hs' (by simp [Regs.set])
  rw [hP] at hsc hso
  rw [hdec, show fi + 6 = (fi + 5) + 1 from rfl, decFnLit_entry, hrun]
  refine ⟨m''.popFrame m.depth, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [MemoryState.popFrame, hso.objects]
  · simp only [MemoryState.popFrame, hso.globals]
  · simp [MemoryState.popFrame]
  · intro b hb hd
    exact hso.bytes b hb hd
  · exact ⟨hsc.1, ⟨by
      obtain ⟨o, ho, hl, hf, h1, h2, h3⟩ := hsc.2.1
      refine ⟨o, ?_, hl, hf, h1, h2, h3⟩
      simp only [MemoryState.popFrame]
      exact Array.mem_map.mpr ⟨o, ho, by simp [hf]⟩, hsc.2.2⟩⟩

/-! ## The indirect call and the return -/

set_option maxHeartbeats 4000000 in
/-- **The block `call` of `pg_apply_1` and its return** under `CloSpec1C`: on a memory `m3` with
    the counted heap of the argument `x` and the remaining references, the argument array at `Ap`
    and the code pointer naming the companion symbol in the view, the indirect call and the
    return (`popFrame`) give the postcondition of `ApplySpecC` for `pap f []`. -/
theorem apCall_tail {R : RtCtx} {Pg : IProg} {f : Name} {Bf : IVal → Nat} {Pre : IVal → Prop}
    (hspec : CloSpec1C R Pg call f Bf Pre) (hPar : Pg.arity? f = some 1)
    {U G : List CEnt} {Tx : List Nat} {x : Nat} {vx : IVal} {k : Nat} {m₀ m₀' m3 : MemoryState}
    {D : List Nat} {fp : Nat} {Ap : Pointer} {regs : Regs} (fu dd : Nat)
    (hv : CountViewD (U.map CEnt.a) D m₀' m3) (hinv : HeapInv m₀') (hgl : GlobalsOK m₀')
    (hext : Extends m₀ m₀') (hrx : RObj R m₀' vx x) (hx : x < 2 ^ 64)
    (hch : CHeap U m3 G (x :: Tx)) (hcl : CClosed G (x :: Tx))
    (hbud : total G (x :: Tx) + (Bf vx + k) < 2 ^ 32) (hpre : Pre vx)
    (hlive : LiveHolds m3 Ap.address.toNat 8)
    (hbytes : ∀ j < 8, m3.byte (UInt64.ofNat (Ap.address.toNat + j)) =
      ⟨UInt8.ofNat (x / 2 ^ (8 * j)), 0⟩)
    (hglob : m₀'.globalAt? ⟨UInt64.ofNat fp⟩ = some (R.cloSym f))
    (h44 : regs "v44" = some (.addr (.val ⟨UInt64.ofNat fp⟩)))
    (h41 : regs "a41" = some (.addr (.val Ap))) :
    OkOrFail (runFrom T call applyRCLit.blocks (fu + 1) apCall.ops.toList apCall.term regs m3)
      fun a => ∃ w, (∃ n, applyVal Pg n (.pap f []) [vx] = .ok w) ∧ IVal.FirstClass w ∧ ∃ p,
        (#[a.1] : Array RuntimeValue) = #[.addr (.val ⟨UInt64.ofNat p⟩)] ∧ p < 2 ^ 64 ∧
        ∃ (U' : List CEnt) (m₀'' : MemoryState) (D' : List Nat) (G' : List CEnt),
          CountViewD (U'.map CEnt.a) D' m₀'' (a.2.popFrame dd) ∧ HeapInv m₀'' ∧ Extends m₀ m₀'' ∧
          RObj R m₀'' w p ∧ CHeap U' (a.2.popFrame dd) G' (p :: Tx) ∧ CClosed G' (p :: Tx) ∧
          total G' (p :: Tx) + k < 2 ^ 32 := by
  have hga : m3.globalAt? ⟨UInt64.ofNat fp⟩ = some (R.cloSym f) := by
    rw [hv.globalAt hinv.1]; exact hglob
  rcases hspec.spec U G Ap x Tx vx k m3 m₀' D hv hinv hgl hlive hbytes hrx hx hch hcl hbud hpre with
    ⟨op, hop⟩ | ⟨⟨m4, rs⟩, hr, w, hcd, hfc, p, hr2, hplt, U', m₀'', D', G', hv', hinv', hext', hrw,
      hch', hcl', hb'⟩
  · exact .inl ⟨op, apCall_fail fu regs m3 h44 h41 hga hop⟩
  · simp only at hr2 hv' hch'
    subst hr2
    rw [apCall_run fu regs m3 m4 h44 h41 hga hr]
    obtain ⟨n, hn⟩ := hcd
    cases n with
    | zero => rw [callDecl_zero] at hn; cases hn
    | succ n =>
      refine OkOrFail.ok ⟨w, ⟨n + 2, ?_⟩, hfc, p, rfl, hplt, U', m₀''.popFrame dd, D', G',
        hv'.popFrame _, heapInv_popFrame hinv' _, hext.trans (hext'.trans (extends_popFrame _ _)),
        RObj_mono_ext (extends_popFrame _ _) w p hrw,
        hch'.frame (DFrame.popFrame [] _ _) (by simp) (by simp), hcl', hb'⟩
      rw [applyVal_pap_exact (P := Pg) (n := n) f [] [vx] 1 (by simp) hPar rfl, List.nil_append]
      exact hn

/-! ## The full path of `pg_apply_1` for a closure without captured arguments -/

theorem alloc_cases (m : MemoryState) (n : UInt64) (fr : Option Nat) :
    m.alloc n fr = .fail none ∨ ∃ r, m.alloc n fr = .ok r := by
  unfold MemoryState.alloc
  dsimp only
  split
  · exact .inl rfl
  · exact .inr ⟨_, rfl⟩

set_option maxHeartbeats 4000000 in
/-- The block `full` whose stack allocation fails: the run fails. -/
theorem apFull_allocFail (m : MemoryState) (f : Nat) (regs : Regs)
    (h6 : regs "v6" = some (.int 64 (.val (BitVec.ofNat 64 1))))
    (h9 : regs "c9" = some (.int 64 (.val (BitVec.ofNat 64 8))))
    (hal : m.alloc 8 (some m.depth) = .fail none) :
    runFrom T call applyRCLit.blocks (f + 1) apFull.ops.toList apFull.term regs m = .fail none := by
  simp (maxSteps := 2000000) [apFull, applyRCLit, runFrom, execOps, execOp, regs_set_apply,
    binopSem, Regs.int, blockOf, Id.run, h6, h9, LLVM.Int.mul, hal]

set_option maxHeartbeats 16000000 in
/-- **`ApplySpecC` for the emitted `pg_apply_1` on the closures of a declaration of arity `1`
    without captured arguments**: an oracle `call'` that runs `applyRCLit` (with the runtime
    functions of `call`) satisfies `ApplySpecC` for `pap f []` under `CloSpec1C` for `call` at the
    companion symbol of `f`. The run reads the closure, stores the argument in a stack array of
    one word, releases the closure (`pg_free` at count `1`, `pg_dec` otherwise), calls the code
    pointer on the array and returns its result. -/
theorem applySpecC_clo1 {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    {call' : CallOracle} {F : Nat}
    (happ : ∀ args m, call' (sym "pg_apply_1") args m = runFuncCFG T call F applyRCLit args m)
    {R : RtCtx} {Pg : IProg} {f : Name} {Bf : IVal → Nat} {Pre : IVal → Prop}
    (har : R.arity f = 1) (hPar : Pg.arity? f = some 1) (hspec : CloSpec1C R Pg call f Bf Pre) :
    ApplySpecC R Pg call' (fun _ vx => Bf vx) (fun vc vx => vc = .pap f [] ∧ Pre vx) := by
  refine ⟨fun U G c x Tx vc vx k m m₀ D hv hinv hgl hrc hrx hc hx hch hcl hbud hpre => ?_⟩
  obtain ⟨rfl, hpre⟩ := hpre
  obtain ⟨g, hg, rfl, hws, hcc, har', hnf', hcnt, fp, hfp, hglob⟩ := cloFacts0 hv hch hcl hrc
  rw [har] at har'
  have hgs := hcc.size
  have hglt := hcc.lt
  have hc0 := hcc.ne0
  have heven := hcc.even
  have hgU := hch.sub g hg
  rw [hws] at hglt hgs
  simp only [List.length_nil, Nat.mul_zero, Nat.add_zero] at hglt hgs
  obtain ⟨og, hog, -, -, hogb, hogs, -⟩ := hcc.obj
  have hgi : g.i < m.objects.size := (Array.getElem?_eq_some_iff.mp hog).1
  have hxP : (⟨UInt64.ofNat x⟩ : Pointer).address.toNat = x := UInt64.toNat_ofNat_of_lt hx
  rw [happ, applyRCLit_entry]
  refine OkOrFail.bind ?_ (fun a ha => OkOrFail.ok ha)
  refine okOrFail_runFrom 6 (fun fu => ?_) F
  obtain ⟨r1, e0, e1, e6, e7, e9, e12, e16, ⟨b, e15, hb⟩, hrun1⟩ :=
    apEntry_full (call := call) hT16 hT g.a (by omega) hc0 ({ m with depth := m.depth + 1 }) (fu + 5)
      (Regs.set (Regs.set (fun _ => none) "x1" (.addr (.val ⟨UInt64.ofNat x⟩))) "x0"
        (.addr (.val ⟨UInt64.ofNat g.a⟩))) (by simp [Regs.set]) har' hnf' hcnt (by decide) (by decide)
  rw [show fu + 6 = (fu + 5) + 1 from rfl, hrun1]
  rcases alloc_cases ({ m with depth := m.depth + 1 } : MemoryState) 8 (some (m.depth + 1)) with
    hal | ⟨⟨m1, Ap⟩, hal⟩
  · rw [show fu + 5 = (fu + 4) + 1 from rfl, apFull_allocFail _ (fu + 4) r1 e6 e9 hal]
    exact .inl ⟨none, rfl⟩
  obtain ⟨hm1, hlt, hpast, -, h64k⟩ := alloc_ok hal
  have h8 : (8 : UInt64).toNat = 8 := rfl
  rw [h8] at hlt
  have hlive1 : LiveHolds m1 Ap.address.toNat 8 := by
    refine ⟨{ base := Ap.address, size := 8, frame := some (m.depth + 1) }, ?_, rfl, Nat.le_refl _,
      Nat.le_refl _, by simp; omega⟩
    rw [hm1]; exact Array.mem_push_self
  obtain ⟨m2, hst⟩ := llvmStore_ptr_ok hlive1 (by omega) ⟨UInt64.ofNat x⟩
  obtain ⟨m₀2, D2, hv2, hinv2, hext2, hgl2, hfr, hlive2, hbytes2, hglob2⟩ :=
    apArray_view (d := m.depth + 1) hv hinv hgl hal hst
  obtain ⟨hobj2, hd2⟩ := apArray_obj (d := m.depth + 1) hal hst
  rw [hxP] at hbytes2
  have hgA : g.a + 24 ≤ Ap.address.toNat := by
    have := hpast og (Array.mem_of_getElem? hog); omega
  have hfp2 : PtrAt m2 (g.a + 8) fp := hfr.scalarAt hfp (by omega)
  have hst' : m1.llvmStore ⟨UInt64.ofInt ↑Ap.address.toNat + UInt64.ofInt 0⟩
      (.addr (.val ⟨UInt64.ofNat x⟩)) = .ok m2 := by
    rw [gep0_eq]; exact hst
  have hx1 : r1 "x1" = some (.addr (.val ⟨UInt64.ofNat x⟩)) := by rw [e1]; simp [Regs.set]
  have hx0 : r1 "x0" = some (.addr (.val ⟨UInt64.ofNat g.a⟩)) := by rw [e0]; simp [Regs.set]
  have hglob2' : m₀2.globalAt? ⟨UInt64.ofNat fp⟩ = some (R.cloSym f) := hext2.globalAt _ _ hglob
  have hrx2 : RObj R m₀2 vx x := RObj_mono_ext hext2 vx x hrx
  have hch2 : CHeap U m2 G (g.a :: x :: Tx) := hch.fresh hfr
  have hN := refs_cons_self G (x :: Tx) g.a
  by_cases h1 : refs G (g.a :: x :: Tx) g.a = 1
  · -- a unique closure: `pg_free`
    have hb1 : b = 1#1 := hb.mpr h1
    subst hb1
    obtain ⟨r2, f0, f41, f44, hrun2⟩ := apFull_run0u hTp g.a (by omega) _ m1 m2 (fu + 4) r1 hx0 hx1
      e6 e9 e12 e16 e15 hal hst' hfp2
    rw [show fu + 5 = (fu + 4) + 1 from rfl, hrun2]
    have hobj2' : ObjAt m2 g.i g.a g.s := hfr.objAt hcc.obj
    have hpf := pgFree_at hobj2' (by omega) (hfr.objUniq hcc.obj hcc.uniq)
    have hfr' := hpf
    rw [← hfree] at hfr'
    rw [show fu + 4 = (fu + 3) + 1 from rfl, apFu_run (fu + 3) r2 m2 _ (by rw [f0]; exact hx0) hfr']
    obtain ⟨s, t, rfl⟩ := List.append_of_mem hg
    obtain ⟨hchd, -, -, hne⟩ := hch2.detach h1
    rw [hws, List.nil_append] at hchd
    have hch3 := hchd.frame (DFrame.kill_at g) (by simpa using hgU) (by simpa using hne)
    obtain ⟨i3, hv3⟩ := hv2.free hpf
    have hsub : (s ++ t).Sublist (s ++ g :: t) :=
      List.Sublist.append_left (List.sublist_cons_self g t) s
    have hcl3 := hcl.after hsub hch3 hch.sub
    have hbud3 : total (s ++ t) (x :: Tx) + (Bf vx + k) < 2 ^ 32 := by
      have := sum_length_sublist hsub
      simp only [total, List.length_cons] at hbud ⊢; omega
    have hlive3 : LiveHolds ({ m2 with objects := m2.objects.modify g.i fun o => { o with live := false } } :
        MemoryState) Ap.address.toNat 8 := by
      refine ⟨{ base := Ap.address, size := 8, frame := some (m.depth + 1) }, ?_, rfl, Nat.le_refl _,
        Nat.le_refl _, by simp; omega⟩
      apply Array.mem_of_getElem? (i := m.objects.size)
      simp only [Array.getElem?_modify, show g.i ≠ m.objects.size by omega, ite_false]
      exact hobj2
    exact apCall_tail hspec hPar (fu + 2) m.depth hv3 hinv2 hgl2 hext2 hrx2 hx hch3 hcl3 hbud3 hpre
      hlive3 hbytes2 hglob2' (by simp [Regs.set, f44]) (by simp [Regs.set, f41])
  · -- a shared closure: `pg_dec`
    obtain ⟨k', hk'⟩ : ∃ k', refs G (g.a :: x :: Tx) g.a = k' + 2 := ⟨refs G (g.a :: x :: Tx) g.a - 2, by omega⟩
    have hb1 : b ≠ 1#1 := fun h => h1 (hb.mp h)
    obtain ⟨r2, f0, f41, f44, f7, hrun2⟩ := apFull_run0s hTp g.a (by omega) _ m1 m2 (fu + 4) r1 hx0 hx1
      e6 e9 e12 e16 e15 hb1 hal hst' hfp2
    rw [show fu + 5 = (fu + 4) + 1 from rfl, hrun2]
    obtain ⟨r3, g0, g41, g44, hrun3⟩ := apFs_run0 (call := call) (T := T) (fu + 2) r2 m2 (by rw [f7]; exact e7)
    rw [show fu + 4 = (fu + 2) + 2 from rfl, hrun3]
    have hcnt2 : ScalarAt m2 g.a 4 (k' + 2) := by
      rw [← hk']; exact hfr.scalarAt hcnt (by omega)
    obtain ⟨m3, hcall3, hobjs3, -, -, hbytes3, -⟩ :=
      decCall_decr_frames hT fi hdec (by omega) heven hc0 hcnt2
    rw [show fu + 2 = (fu + 1) + 1 from rfl,
      apFdone_run (fu + 1) r3 m2 m3 (by rw [g0, f0]; exact hx0) hcall3]
    let P : MemoryState → Prop := fun m₀' => GlobalsOK m₀' ∧ Extends m₀ m₀' ∧ RObj R m₀' vx x ∧
      m₀'.globalAt? ⟨UInt64.ofNat fp⟩ = some (R.cloSym f)
    have hcm2 : CMem U P (g.a :: x :: Tx) [] (Bf vx + k) m2 :=
      ⟨m₀2, D2, G, hv2, hinv2, ⟨hgl2, hext2, hrx2, hglob2'⟩, hch2, hcl, hbud, fun _ h => by cases h⟩
    have hdecm := CMem.dec hT8 hT hT16 hTp fi hdec hfree hcm2 (by omega)
    rw [hcall3] at hdecm
    rcases hdecm with ⟨op, hop⟩ | ⟨r, hr, -, hcm3⟩
    · cases hop
    cases hr
    obtain ⟨m₀3, D3, G3, hv3, hinv3, ⟨hgl3, hext3, hrx3, hglob3⟩, hch3, hcl3, hb3, -⟩ := hcm3
    have hlive3 : LiveHolds m3 Ap.address.toNat 8 := by
      refine ⟨{ base := Ap.address, size := 8, frame := some (m.depth + 1) }, ?_, rfl, Nat.le_refl _,
        Nat.le_refl _, by simp; omega⟩
      apply Array.mem_of_getElem? (i := m.objects.size)
      rw [hobjs3, Array.getElem?_map, hobj2, hd2]
      simp
    have hbytes3' : ∀ j < 8, m3.byte (UInt64.ofNat (Ap.address.toNat + j)) =
        ⟨UInt8.ofNat (x / 2 ^ (8 * j)), 0⟩ := fun j hj => by
      rw [hbytes3 _ (by omega) (by omega)]; exact hbytes2 j hj
    exact apCall_tail hspec hPar fu m.depth hv3 hinv3 hgl3 hext3 hrx3 hx hch3 hcl3 (by omega) hpre
      hlive3 hbytes3' hglob3 (by simp [Regs.set, g44, f44]) (by simp [Regs.set, g41, f41])

/-! ## In the knot -/

/-- **`ApplySpecC` is antitone in the precondition**. -/
theorem ApplySpecC.mono_pre {R : RtCtx} {Pg : IProg} {Bf : IVal → IVal → Nat}
    {Pre Pre' : IVal → IVal → Prop} (h : ApplySpecC R Pg call Bf Pre)
    (hle : ∀ vc vx, Pre' vc vx → Pre vc vx) : ApplySpecC R Pg call Bf Pre' :=
  ⟨fun U G c x Tx vc vx k m m₀ D hv hinv hgl hrc hrx hc hx hch hcl hbud hpre =>
    h.spec U G c x Tx vc vx k m m₀ D hv hinv hgl hrc hrx hc hx hch hcl hbud (hle vc vx hpre)⟩

/-- **`ApplySpecC` in a knot whose `pg_apply_1` is the emitted one**: at every level, for the
    closures `pap f []` of a declaration of arity `1`, under `CloSpec1C` at every level (the named
    hypothesis on the code at `f`'s companion symbol). -/
theorem applySpecC_knot_clo1 [OvfRt] {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) {fi : Nat}
    {fns : List (ByteArray × Nat × MFunc)} {s : ByteArray} {F : Nat}
    (hfns : fns.find? (fun q => q.1 == sym "pg_apply_1") = some (s, F, applyRCLit))
    {R : RtCtx} {Pg : IProg} {f : Name} {Bf : IVal → Nat} {Pre : IVal → Prop}
    (har : R.arity f = 1) (hPar : Pg.arity? f = some 1)
    (hspec : ∀ n, CloSpec1C R Pg (knotRC T fi fns n) f Bf Pre) :
    ∀ n, ApplySpecC R Pg (knotRC T fi fns n) (fun _ vx => Bf vx)
      (fun vc vx => vc = .pap f [] ∧ Pre vx) := by
  have hs1 : sym "pg_apply_1" ≠ sym "pg_inc" := sym_ne (by decide)
  have hs2 : sym "pg_apply_1" ≠ sym "pg_dec" := sym_ne (by decide)
  have hs3 : sym "pg_apply_1" ≠ sym "pg_free" := sym_ne (by decide)
  have hs4 : sym "pg_apply_1" ≠ sym "pg_alloc" := sym_ne (by decide)
  intro n
  cases n with
  | zero => exact applySpecC_of_fail fun a m => ⟨none, knotRC_zero_fn hs1 hs2 hs3 hs4 a m⟩
  | succ n =>
    obtain ⟨-, hde, hfr, -⟩ := knotRC_rt T fi fns n
    refine applySpecC_clo1 hT8 hT hT16 hTp fi hde hfr (F := F) (fun a m => ?_) har hPar (hspec n)
    show rcLim T fi [] _ (sym "pg_apply_1") a m = _
    rw [rcLim_other hs1 hs2 hs3 hs4]
    simp only [hfns]

/-! ## The companion wrapper of a declaration with one object parameter -/

/-- The function `compileClo` emits for a declaration with one object parameter and an object
    result, of mangled name `s`: the argument is loaded from the array, the declaration called,
    its result returned. -/
def cloBlock1 (s : String) : MBlock :=
  { label := "entry",
    args := [("x0", MTy.ptr)],
    ops := #[MOp.load "v1" MTy.ptr "x0",
             MOp.call "v2" MTy.ptr s [("v1", MTy.ptr)]],
    term := MTerm.ret ("v2", MTy.ptr) }

def cloLit1 (s : String) : MFunc :=
  { name := s ++ "._clo", params := [MTy.ptr], ret := MTy.ptr, blocks := [cloBlock1 s] }

set_option maxHeartbeats 4000000 in
/-- The run of the wrapper: the argument loaded from the array, the declaration's call. -/
theorem cloLit1_run {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (s : String)
    (f : Nat) (m : MemoryState) {Ap : Pointer} {x : Nat} (hx : x < 2 ^ 64)
    (hl : LiveHolds m Ap.address.toNat 8)
    (hb : ∀ j < 8, m.byte (UInt64.ofNat (Ap.address.toNat + j)) = ⟨UInt8.ofNat (x / 2 ^ (8 * j)), 0⟩)
    (ha : Ap.address.toNat ≠ 0) :
    runFuncCFG T call (f + 1) (cloLit1 s) #[.addr (.val Ap)] m =
      (call (sym s) #[.addr (.val ⟨UInt64.ofNat x⟩)] { m with depth := m.depth + 1 } >>= fun r =>
        match r.2.toList with
        | [rv] => .ok (r.1.popFrame m.depth, #[rv])
        | _ => .fail none) := by
  have hl' : LiveHolds ({ m with depth := m.depth + 1 } : MemoryState) Ap.address.toNat
      (leBytes 8 x).length := by rw [leBytes_length]; exact hl
  have hld := llvmLoad_ptr_of_live (m := ({ m with depth := m.depth + 1 } : MemoryState)) hx
    ⟨hl', fun i hi => by rw [leBytes_getElem]; exact hb i (by simpa using hi)⟩ ha hTp
  have hAp : ptrAt Ap.address.toNat = Ap := by simp [ptrAt]
  rw [hAp] at hld
  simp only [runFuncCFG, cloLit1, cloBlock1, bindArgs, runFrom, execOps, execOp, regs_set_apply, Regs.set,
    blockOf, Option.map_some, List.zip, List.foldl]
  simp [hld, Regs.set]
  cases hc : call (sym s) #[.addr (.val ⟨UInt64.ofNat x⟩)] { m with depth := m.depth + 1 } with
  | fail op => simp
  | ub op => simp
  | ok r =>
    obtain ⟨m', rs⟩ := r
    simp only [Interp.bind_ok]
    cases h : rs.toList with
    | nil => simp [h]
    | cons rv t =>
      cases t with
      | nil => simp [h]
      | cons _ _ => simp [h]

/-- A live range of positive length in a memory with a view under the invariant does not start
    at address `0`. -/
theorem CountViewD.live_ne0 {C D : List Nat} {m₀ m : MemoryState} (hv : CountViewD C D m₀ m)
    (hinv : HeapInv m₀) {a n : Nat} (hl : LiveHolds m a n) (hn : 0 < n) : a ≠ 0 := by
  obtain ⟨o, ho, -, h1, h2, -⟩ := hl
  obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem ho
  have hi' : i < m₀.objects.size := by rw [← hv.size]; exact hi
  have hoi := hv.objects i hi'
  rw [Array.getElem?_eq_getElem hi] at hoi
  have he := Option.some.inj hoi
  have h0 := (hinv.2 _ (Array.getElem_mem hi')).2
  have hk : (killIf D i m₀.objects[i]).base = m₀.objects[i].base ∧
      (killIf D i m₀.objects[i]).size = m₀.objects[i].size := by
    unfold killIf; split <;> exact ⟨rfl, rfl⟩
  rw [he, hk.1] at h1
  rw [he, hk.1, hk.2] at h2
  have := h0 (by omega)
  omega

/-- **`CloSpec1C` from the wrapper and the declaration**: an oracle whose companion symbol of `f`
    runs `cloLit1` (the function `compileClo` emits for a declaration with one object parameter)
    with the runtime of `call` satisfies `CloSpec1C` when `call` satisfies `CallSpecC` of `f`. -/
theorem cloSpec1C_of_callSpecC {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa)
    {R : RtCtx} {Pg : IProg} {f : Name} {Bf : List IVal → Nat} {Pre : List IVal → Prop}
    {call' : CallOracle} {Fw : Nat}
    (hw : ∀ a m, call' (R.cloSym f) a m = runFuncCFG T call Fw (cloLit1 (mangle (nameStr f))) a m)
    (hcs : CallSpecC R Pg call f 1 Bf Pre) :
    CloSpec1C R Pg call' f (fun vx => Bf [vx]) (fun vx => Pre [vx]) := by
  refine ⟨fun U G Ap x Tx vx k m m₀ D hv hinv hgl hlive hbytes hrx hx hch hcl hbud hpre => ?_⟩
  rw [hw]
  cases Fw with
  | zero => exact .inl ⟨none, by simp [runFuncCFG, cloLit1, cloBlock1, bindArgs, runFrom]⟩
  | succ fw =>
    have ha := hv.live_ne0 hinv hlive (by decide)
    rw [cloLit1_run hTp _ fw m hx hlive hbytes ha]
    have hv1 := hv.depth (m.depth + 1)
    have hch1 : CHeap U ({ m with depth := m.depth + 1 } : MemoryState) G ([x] ++ Tx) :=
      hch.frame (DFrame.depth [] m _) (by simp) (by simp)
    rcases hcs.spec U G [x] Tx [vx] k _ m₀ D hv1 hinv hgl rfl rfl
        (fun j h1 h2 => by
          cases j with
          | zero => exact hrx
          | succ j => simp at h1)
        (by simpa using hx) hch1 hcl hbud hpre with
      ⟨op, hop⟩ | ⟨⟨m4, rs⟩, hr, w, hcd, hfc, p, hr2, hplt, U', m₀', D', G', hv', hinv', hext', hrw,
        hch', hcl', hb'⟩
    · refine .inl ⟨op, ?_⟩
      have hop' : call (sym (mangle (nameStr f))) #[.addr (.val ⟨UInt64.ofNat x⟩)]
          ({ m with depth := m.depth + 1 } : MemoryState) = .fail op := by simpa using hop
      rw [hop']; rfl
    · simp only at hr2 hv' hch'
      subst hr2
      have hr' : call (sym (mangle (nameStr f))) #[.addr (.val ⟨UInt64.ofNat x⟩)]
          ({ m with depth := m.depth + 1 } : MemoryState) = .ok (m4, #[.addr (.val ⟨UInt64.ofNat p⟩)]) := by
        simpa using hr
      rw [hr']
      exact OkOrFail.ok ⟨w, hcd, hfc, p, rfl, hplt, U', m₀'.popFrame m.depth, D', G', hv'.popFrame _,
        heapInv_popFrame hinv' _, hext'.trans (extends_popFrame _ _),
        RObj_mono_ext (extends_popFrame _ _) w p hrw,
        hch'.frame (DFrame.popFrame [] _ _) (by simp) (by simp), hcl', hb'⟩

/-- **`CloSpec1C` in a knot holding the wrapper**: at every level, when the knot's functions hold
    `cloLit1` at `f`'s companion symbol and `CallSpecC` of `f` holds at every level. -/
theorem cloSpec1C_knot [OvfRt] {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa)
    {fi : Nat} {fns : List (ByteArray × Nat × MFunc)} {R : RtCtx} {Pg : IProg} {f : Name}
    {Bf : List IVal → Nat} {Pre : List IVal → Prop} {s : ByteArray} {Fw : Nat}
    (hfw : fns.find? (fun q => q.1 == R.cloSym f) = some (s, Fw, cloLit1 (mangle (nameStr f))))
    (hs1 : R.cloSym f ≠ sym "pg_inc") (hs2 : R.cloSym f ≠ sym "pg_dec")
    (hs3 : R.cloSym f ≠ sym "pg_free") (hs4 : R.cloSym f ≠ sym "pg_alloc")
    (hcs : ∀ n, CallSpecC R Pg (knotRC T fi fns n) f 1 Bf Pre) :
    ∀ n, CloSpec1C R Pg (knotRC T fi fns n) f (fun vx => Bf [vx]) (fun vx => Pre [vx]) := by
  intro n
  cases n with
  | zero => exact ⟨fun _ _ _ _ _ _ _ m _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      .inl ⟨none, knotRC_zero_fn hs1 hs2 hs3 hs4 _ m⟩⟩
  | succ n =>
    refine cloSpec1C_of_callSpecC hTp (Fw := Fw) (fun a m => ?_) (hcs n)
    show rcLim T fi [] _ (R.cloSym f) a m = _
    rw [rcLim_other hs1 hs2 hs3 hs4]
    simp only [hfw]

/-! ## Several declarations -/

/-- **`ApplySpecC` for the closures without captured arguments of several declarations of arity
    `1`**: the precondition names the declaration `f` (in `Fs`) of the closure. -/
theorem applySpecC_clo1_all {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    {call' : CallOracle} {F : Nat}
    (happ : ∀ args m, call' (sym "pg_apply_1") args m = runFuncCFG T call F applyRCLit args m)
    {R : RtCtx} {Pg : IProg} {Fs : List Name} {Bf : IVal → Nat} {Pre : Name → IVal → Prop}
    (har : ∀ f ∈ Fs, R.arity f = 1) (hPar : ∀ f ∈ Fs, Pg.arity? f = some 1)
    (hspec : ∀ f ∈ Fs, CloSpec1C R Pg call f Bf (Pre f)) :
    ApplySpecC R Pg call' (fun _ vx => Bf vx) (fun vc vx => ∃ f ∈ Fs, vc = .pap f [] ∧ Pre f vx) :=
  ⟨fun U G c x Tx vc vx k m m₀ D hv hinv hgl hrc hrx hc hx hch hcl hbud hpre => by
    obtain ⟨f, hf, hvc, hp⟩ := hpre
    exact (applySpecC_clo1 hT8 hT hT16 hTp fi hdec hfree happ (har f hf) (hPar f hf)
      (hspec f hf)).spec U G c x Tx vc vx k m m₀ D hv hinv hgl hrc hrx hc hx hch hcl hbud ⟨hvc, hp⟩⟩

/-- `applySpecC_clo1_all` at every level of a knot whose `pg_apply_1` is `applyRCLit`. -/
theorem applySpecC_knot_clo1_all [OvfRt] {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) {fi : Nat}
    {fns : List (ByteArray × Nat × MFunc)} {s : ByteArray} {F : Nat}
    (hfns : fns.find? (fun q => q.1 == sym "pg_apply_1") = some (s, F, applyRCLit))
    {R : RtCtx} {Pg : IProg} {Fs : List Name} {Bf : IVal → Nat} {Pre : Name → IVal → Prop}
    (har : ∀ f ∈ Fs, R.arity f = 1) (hPar : ∀ f ∈ Fs, Pg.arity? f = some 1)
    (hspec : ∀ n, ∀ f ∈ Fs, CloSpec1C R Pg (knotRC T fi fns n) f Bf (Pre f)) :
    ∀ n, ApplySpecC R Pg (knotRC T fi fns n) (fun _ vx => Bf vx)
      (fun vc vx => ∃ f ∈ Fs, vc = .pap f [] ∧ Pre f vx) := by
  have hs1 : sym "pg_apply_1" ≠ sym "pg_inc" := sym_ne (by decide)
  have hs2 : sym "pg_apply_1" ≠ sym "pg_dec" := sym_ne (by decide)
  have hs3 : sym "pg_apply_1" ≠ sym "pg_free" := sym_ne (by decide)
  have hs4 : sym "pg_apply_1" ≠ sym "pg_alloc" := sym_ne (by decide)
  intro n
  cases n with
  | zero => exact applySpecC_of_fail fun a m => ⟨none, knotRC_zero_fn hs1 hs2 hs3 hs4 a m⟩
  | succ n =>
    obtain ⟨-, hde, hfr, -⟩ := knotRC_rt T fi fns n
    refine applySpecC_clo1_all hT8 hT hT16 hTp fi hde hfr (F := F) (fun a m => ?_) har hPar (hspec n)
    show rcLim T fi [] _ (sym "pg_apply_1") a m = _
    rw [rcLim_other hs1 hs2 hs3 hs4]
    simp only [hfns]

/-! ## `pg_inc` and the caller's frame -/

/-- **`pg_inc` keeps the caller's frame**: as `incCall_spec`, and the call only pops its own frame
    (objects of frame `m.depth + 1` die) and changes no byte outside the count word at `p`. The
    objects of the caller's frame (a stack array of `pg_apply_1`) stay live. -/
theorem incCall_frames {sg : IntegerType.Signedness} (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    (fi : Nat) (hinc : ∀ args m, call (sym "pg_inc") args m = runFuncCFG T call (fi + 4) incFnLit args m)
    {U G : List CEnt} {m : MemoryState} {Tk : List Nat} {p : Nat} (h : CHeap U m G Tk)
    (hcl : CClosed G Tk) (hp : p % 2 = 1 ∨ p ∈ Tk ++ G.flatMap CEnt.ws) (hb : total G Tk + 1 < 2 ^ 32)
    (hlt : p < 2 ^ 64) :
    ∃ m', call (sym "pg_inc") #[.addr (.val ⟨UInt64.ofNat p⟩)] m =
        .ok (m', #[.addr (.val ⟨UInt64.ofNat p⟩)]) ∧ CHeap U m' G (p :: Tk) ∧ DFrame G m m' ∧
      m'.objects = m.objects.map (fun o => if o.frame = some (m.depth + 1) then { o with live := false } else o) ∧
      m'.depth = m.depth ∧
      (∀ b, b < 2 ^ 64 → (p % 2 = 1 ∨ b < p ∨ p + 4 ≤ b) →
        m'.byte (UInt64.ofNat b) = m.byte (UInt64.ofNat b)) := by
  obtain ⟨m', hrun, hch', hfr⟩ := incCall_spec hT fi hinc h hcl hp hb hlt
  refine ⟨m', hrun, hch', hfr, ?_⟩
  have hP : (⟨UInt64.ofNat p⟩ : Pointer).address.toNat = p := UInt64.toNat_ofNat_of_lt hlt
  have hodd : p % 2 = 1 ∨ p ∈ G.map CEnt.a := by
    rcases hp with hp | hp
    · exact .inl hp
    · exact hcl p hp
  rcases hodd with hodd | hmem
  · have hr2 := incFnLit_box (T := T) (call := call) ⟨UInt64.ofNat p⟩ m (fi + 2) (by rw [hP]; exact hodd)
    rw [← hinc] at hr2
    rw [hr2] at hrun
    cases hrun
    exact ⟨rfl, rfl, fun _ _ _ => rfl⟩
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
    obtain ⟨m'', hrun', -, hso⟩ := incFnLit_count (call := call) hT ⟨UInt64.ofNat g.a⟩ m fi
      (by rw [hP]; exact hc.even) (by rw [hP]; exact hc.ne0) (by rw [hP]; exact hcnt) (by omega)
    rw [hP] at hso
    rw [← hinc, hrun] at hrun'
    cases hrun'
    refine ⟨?_, rfl, fun b hb hd => ?_⟩
    · simp only [MemoryState.popFrame, hso.objects]
    · have he := hc.even
      rcases hd with hd | hd
      · omega
      · exact hso.bytes b hb hd

/-! ## `memcpy` on the memory and on its view -/

theorem copyLoop_depth (dst src : Pointer) : ∀ (l : List Nat) {m m' : MemoryState},
    copyLoop dst src l m = .ok m' → m'.depth = m.depth
  | [], m, m', h => by simp only [copyLoop, Interp.ok.injEq] at h; subst h; rfl
  | i :: is, m, m', h => by
    simp only [copyLoop] at h
    obtain ⟨v, -, h⟩ := Interp.bind_eq_ok h
    obtain ⟨m1, hs, h⟩ := Interp.bind_eq_ok h
    rw [copyLoop_depth dst src is h, (MemoryState.llvmStore_objects hs).2.2.2]

/-- **A copy of clean bytes, done on the memory and on its view, keeps the view**: a `memcpy`
    from bytes without poison bit outside the counted headers to a destination past the source,
    also outside them; the view's copy succeeds, changes only the destination, and keeps the
    objects and symbols. -/
theorem memcpy_view {C D : List Nat} {m₀ m m' : MemoryState} (hv : CountViewD C D m₀ m)
    {dst src : Pointer} {len : Nat} (hov : src.address.toNat + len ≤ dst.address.toNat)
    (hl₀s : LiveHolds m₀ src.address.toNat len) (hl₀d : LiveHolds m₀ dst.address.toNat len)
    (hs0 : src.address.toNat ≠ 0)
    (hclean : ∀ i < len, ∃ v, m.byte (UInt64.ofNat (src.address.toNat + i)) = ⟨v, 0⟩)
    (hsC : ∀ i < len, ∀ c ∈ C, src.address.toNat + i < c ∨ c + 6 ≤ src.address.toNat + i)
    (hdC : ∀ i < len, ∀ c ∈ C, dst.address.toNat + i < c ∨ c + 6 ≤ dst.address.toNat + i)
    (hcp : m.memcpy dst src len = .ok m') :
    ∃ m₀', m₀.memcpy dst src len = .ok m₀' ∧ CountViewD C D m₀' m' ∧ m₀'.objects = m₀.objects ∧
      m₀'.globals = m₀.globals ∧
      (∀ b, b < 2 ^ 64 → (b < dst.address.toNat ∨ dst.address.toNat + len ≤ b) →
        m₀'.byte (UInt64.ofNat b) = m₀.byte (UInt64.ofNat b)) := by
  have hdl := hl₀d.lt
  have hov' : ¬(dst.address.toNat ≠ src.address.toNat ∧ dst.address.toNat < src.address.toNat + len ∧
      src.address.toNat < dst.address.toNat + len) := by omega
  rw [memcpy_eq _ _ _ _ hov'] at hcp
  have hmem : ∀ i, i ∈ List.range' 0 len ↔ i < len := fun i => by simp [List.mem_range']
  obtain ⟨m₀', h₀⟩ := copyLoop_ok dst src (List.range' 0 len) m₀ fun i hi => by
    have := (hmem i).1 hi
    exact ⟨hl₀d.sub (by omega) (by omega), hl₀s.sub (by omega) (by omega), by omega, by omega⟩
  have hlt : ∀ i ∈ List.range' 0 len, dst.address.toNat + i < 2 ^ 64 ∧ src.address.toNat + i < 2 ^ 64 :=
    fun i hi => by have := (hmem i).1 hi; omega
  have hdisj : ∀ i ∈ List.range' 0 len, ∀ j ∈ List.range' 0 len,
      src.address.toNat + i ≠ dst.address.toNat + j :=
    fun i hi j hj => by have := (hmem i).1 hi; have := (hmem j).1 hj; omega
  obtain ⟨ho, hg, hb, hc⟩ := copyLoop_spec dst src _ hcp List.nodup_range' hlt hdisj
  obtain ⟨ho₀, hg₀, hb₀, hc₀⟩ := copyLoop_spec dst src _ h₀ List.nodup_range' hlt hdisj
  refine ⟨m₀', by rw [memcpy_eq _ _ _ _ hov']; exact h₀, ⟨by rw [ho, ho₀, hv.size],
    fun i hi => by
      have hi' : i < m₀.objects.size := by rw [← ho₀]; exact hi
      have := hv.objects i hi'
      simp only [ho, ho₀]
      exact this,
    by rw [hg, hg₀, hv.globals], fun b hb64 hC => ?_⟩, ho₀, hg₀, fun b hb64 hd => ?_⟩
  · by_cases hr : dst.address.toNat ≤ b ∧ b < dst.address.toNat + len
    · obtain ⟨v, hv1⟩ := hclean (b - dst.address.toNat) (by omega)
      have hv0 : m₀.byte (UInt64.ofNat (src.address.toNat + (b - dst.address.toNat))) = ⟨v, 0⟩ := by
        rw [hv.bytes _ (by omega) (hsC _ (by omega))]; exact hv1
      have e1 := hc (b - dst.address.toNat) ((hmem _).2 (by omega)) v hv1
      have e0 := hc₀ (b - dst.address.toNat) ((hmem _).2 (by omega)) v hv0
      rw [show dst.address.toNat + (b - dst.address.toNat) = b by omega] at e1 e0
      rw [e0, e1]
    · have hne : ∀ i ∈ List.range' 0 len, b ≠ dst.address.toNat + i :=
        fun i hi => by have := (hmem i).1 hi; omega
      rw [hb b hb64 hne, hb₀ b hb64 hne, hv.bytes b hb64 hC]
  · exact hb₀ b hb64 fun i hi => by have := (hmem i).1 hi; omega

/-- **The argument array of `pg_apply_1`'s full path with captured arguments**: the stack
    allocation of `nf + 1` words, the copy of the `nf` captured words from `c + 24`, and the store
    of the argument `q` after them, on the memory and on its view. The array holds the words `ws`
    then `q`; the view, invariant, extension and freshness are as in `apArray_view`. -/
theorem apArrayN_view {C D : List Nat} {m₀ m m1 m1' m2 : MemoryState} (hv : CountViewD C D m₀ m)
    (hinv : HeapInv m₀) (hgl : GlobalsOK m₀) {d nf c : Nat} {ws : List Nat} (hlen : ws.length = nf)
    (hnf : 0 < nf) {Ap : Pointer}
    (hal : ({ m with depth := d } : MemoryState).alloc (UInt64.ofNat (8 * (nf + 1))) (some d) = .ok (m1, Ap))
    (hsz : 8 * (nf + 1) < 2 ^ 64)
    (hcp : m1.memcpy Ap (ptrAt (c + 24)) (8 * nf) = .ok m1') {q : Pointer}
    (hst : m1'.llvmStore (ptrAt (Ap.address.toNat + 8 * nf)) (.addr (.val q)) = .ok m2)
    (hc0 : c + 24 ≠ 0) (hcl : c + 24 + 8 * nf < 2 ^ 64)
    (hsrc₀ : LiveHolds m₀ (c + 24) (8 * nf))
    (hws : ∀ k (hk : k < ws.length), ∀ j < 8,
      m.byte (UInt64.ofNat (c + 24 + 8 * k + j)) = ⟨UInt8.ofNat (ws[k] / 2 ^ (8 * j)), 0⟩)
    (hsC : ∀ i < 8 * nf, ∀ c' ∈ C, c + 24 + i < c' ∨ c' + 6 ≤ c + 24 + i)
    (hU : ∀ c' ∈ C, ∃ o ∈ m.objects, o.base.toNat = c' ∧ 6 ≤ o.size) :
    ∃ m₀' D', CountViewD C D' m₀' m2 ∧ HeapInv m₀' ∧ Extends m₀ m₀' ∧ GlobalsOK m₀' ∧
      FreshAbove m m2 Ap.address.toNat ∧ LiveHolds m2 Ap.address.toNat (8 * (nf + 1)) ∧
      m2.objects[m.objects.size]? = some { base := Ap.address, size := 8 * (nf + 1), frame := some d } ∧
      m2.depth = d ∧ m2.globals = m.globals ∧ c + 24 + 8 * nf ≤ Ap.address.toNat ∧
      (∀ k (hk : k < ws.length), ∀ j < 8, m2.byte (UInt64.ofNat (Ap.address.toNat + 8 * k + j)) =
        ⟨UInt8.ofNat (ws[k] / 2 ^ (8 * j)), 0⟩) ∧
      (∀ j < 8, m2.byte (UInt64.ofNat (Ap.address.toNat + 8 * nf + j)) =
        ⟨UInt8.ofNat (q.address.toNat / 2 ^ (8 * j)), 0⟩) := by
  obtain ⟨hm1, hlt, hpast, -, h64k⟩ := alloc_ok hal
  have hsn : (UInt64.ofNat (8 * (nf + 1))).toNat = 8 * (nf + 1) := UInt64.toNat_ofNat_of_lt' hsz
  rw [hsn] at hlt
  simp only [hsn] at hm1
  obtain ⟨o, ho_def⟩ : ∃ o : MemoryObject, o = { base := Ap.address, size := 8 * (nf + 1), frame := some d } :=
    ⟨_, rfl⟩
  have hm1o : m1.objects = m.objects.push o := by rw [hm1, ho_def]
  have hm1b : ∀ b, m1.byte b = m.byte b := fun b => by rw [hm1]; rfl
  have hm1g : m1.globals = m.globals := by rw [hm1]
  have hpast₀ := hv.objs_past hpast
  obtain ⟨m₀1, hm₀1⟩ : ∃ m₀1 : MemoryState, m₀1 = { m₀ with objects := m₀.objects.push o } := ⟨_, rfl⟩
  have hv1 : CountViewD C (D.filter (· < m₀.objects.size)) m₀1 m1 := by
    have h := hv.push o
    subst hm1 hm₀1 ho_def; exact ⟨h.1, h.2, h.3, h.4⟩
  have hA : Ap.address.toNat < 2 ^ 64 := by omega
  -- the source lies below the array
  have hsrcm : c + 24 + 8 * nf ≤ Ap.address.toNat := by
    obtain ⟨o', ho', -, h1, h2, -⟩ := hsrc₀
    have := hpast₀ o' ho'; omega
  -- the copy, on the memory and on the view
  have hl₀d : LiveHolds m₀1 Ap.address.toNat (8 * nf) :=
    ⟨o, by rw [hm₀1]; exact Array.mem_push_self, by rw [ho_def], by simp [ho_def],
      by simp [ho_def]; omega, by simp [ho_def]; omega⟩
  have hl₀s : LiveHolds m₀1 (ptrAt (c + 24)).address.toNat (8 * nf) := by
    rw [ptrAt_address (by omega)]
    obtain ⟨o', ho', h1, h2, h3, h4⟩ := hsrc₀
    exact ⟨o', by rw [hm₀1]; exact Array.mem_push_of_mem _ ho', h1, h2, h3, h4⟩
  have hpc : (ptrAt (c + 24)).address.toNat = c + 24 := ptrAt_address (by omega)
  have hclean : ∀ i < 8 * nf, ∃ v, m1.byte (UInt64.ofNat ((ptrAt (c + 24)).address.toNat + i)) = ⟨v, 0⟩ := by
    intro i hi
    rw [hpc, hm1b]
    have hk : i / 8 < ws.length := by rw [hlen]; omega
    have := hws (i / 8) hk (i % 8) (by omega)
    rw [show c + 24 + 8 * (i / 8) + i % 8 = c + 24 + i by omega] at this
    exact ⟨_, this⟩
  have hdC : ∀ i < 8 * nf, ∀ c' ∈ C, Ap.address.toNat + i < c' ∨ c' + 6 ≤ Ap.address.toNat + i := by
    intro i hi c' hc'
    obtain ⟨o', ho', hb, hs⟩ := hU c' hc'
    have := hpast o' ho'; omega
  obtain ⟨m₀1', hcp₀, hv1', ho₀', hg₀', hb₀'⟩ := memcpy_view hv1 (by rw [hpc]; omega) hl₀s hl₀d
    (by rw [hpc]; exact hc0) hclean (by rw [hpc]; exact hsC) hdC hcp
  -- facts of the copy on the memory
  have hov' : ¬(Ap.address.toNat ≠ (ptrAt (c + 24)).address.toNat ∧
      Ap.address.toNat < (ptrAt (c + 24)).address.toNat + 8 * nf ∧
      (ptrAt (c + 24)).address.toNat < Ap.address.toNat + 8 * nf) := by rw [hpc]; omega
  have hmem : ∀ i, i ∈ List.range' 0 (8 * nf) ↔ i < 8 * nf := fun i => by simp [List.mem_range']
  obtain ⟨ho1', hg1', hb1', hc1'⟩ := copyLoop_spec Ap (ptrAt (c + 24)) _
    (by rw [memcpy_eq _ _ _ _ hov'] at hcp; exact hcp) List.nodup_range'
    (fun i hi => by have := (hmem i).1 hi; rw [hpc]; omega)
    (fun i hi j hj => by have := (hmem i).1 hi; have := (hmem j).1 hj; rw [hpc]; omega)
  -- the store, on the view
  have hlive₀ : LiveHolds m₀1' (Ap.address.toNat + 8 * nf) 8 := by
    refine ⟨o, ?_, by rw [ho_def], by simp [ho_def], by simp [ho_def]; omega,
      by simp [ho_def]; omega⟩
    rw [ho₀', hm₀1]; exact Array.mem_push_self
  obtain ⟨m₀2, hs₀⟩ := llvmStore_ptr_ok hlive₀ (by omega) q
  have hv2 := hv1'.store_ptr (by omega) (by omega) hst hs₀
  -- the invariant and the extension of the view
  have hobj : ∀ i < m₀.objects.size, m₀1.objects[i]? = m₀.objects[i]? :=
    fun i hi => by rw [hm₀1]; simp only; rw [Array.getElem?_push_lt hi, Array.getElem?_eq_getElem hi]
  have hinv1 : HeapInv m₀1 := by
    refine ⟨fun s i hs => ?_, fun o' ho' => ?_⟩
    · rw [hm₀1] at hs ⊢
      have := hinv.1 s i hs
      simp; omega
    · rw [hm₀1] at ho'
      simp only [Array.mem_push] at ho'
      rcases ho' with ho' | rfl
      · exact hinv.2 o' ho'
      · exact ⟨by rw [ho_def]; simp; omega, fun _ => by rw [ho_def]; simp; omega⟩
  have hinv1' : HeapInv m₀1' := by
    unfold HeapInv GlobalsInRange; rw [ho₀', hg₀']; exact hinv1
  have hga := globalAt?_congr (m' := m₀1) hinv.1 (by rw [hm₀1]) hobj
  have hext1 : Extends m₀ m₀1 := by
    refine ⟨fun i o' hi _ => ?_, fun a _ => by rw [hm₀1]; rfl, fun q s hq => by rw [hga]; exact hq,
      by rw [hm₀1]⟩
    have : i < m₀.objects.size := by
      rcases Nat.lt_or_ge i m₀.objects.size with h | h
      · exact h
      · simp [Array.getElem?_eq_none h] at hi
    rw [hobj i this]; exact hi
  have hext1' : Extends m₀ m₀1' := by
    refine ⟨fun i o' hi hf => by rw [ho₀']; exact hext1.objects i o' hi hf, fun a ha => ?_,
      fun q s hq => ?_, by rw [hg₀', hm₀1]⟩
    · have hlt' : a < Ap.address.toNat := by
        obtain ⟨o', ho', -, -, h1, h2, -⟩ := ha
        have := hpast₀ o' ho'; omega
      rw [hb₀' a (by omega) (.inl hlt'), hm₀1]
      rfl
    · have : m₀1'.globalAt? q = m₀1.globalAt? q := by
        unfold MemoryState.globalAt? MemoryState.pointerToGlobal; rw [ho₀', hg₀']
      rw [this]; exact hext1.globalAt q s hq
  have hpa : (ptrAt (Ap.address.toNat + 8 * nf)).address.toNat = Ap.address.toNat + 8 * nf :=
    ptrAt_address (by omega)
  have hext2 : Extends m₀ m₀2 := extends_llvmStore hext1' hs₀ (by rw [hpa]; simp [storeBytes]; omega)
    fun a ha => by
      obtain ⟨o', ho', -, -, h1, h2, -⟩ := ha
      have := hpast₀ o' ho'
      rw [hpa]; omega
  obtain ⟨ho2, hg2, -, hd2⟩ := MemoryState.llvmStore_objects hst
  refine ⟨m₀2, _, hv2, HeapInv.of_llvmStore hs₀ hinv1', hext2, hgl.ext hext2, ?_, ?_, ?_, ?_, ?_,
    hsrcm, ?_, ?_⟩
  · -- freshness
    refine ⟨hpast, fun j o' hj => ?_, fun j o' hj hle => ?_, fun b hb => ?_⟩
    · rw [ho2, ho1', hm1o]
      have hjs : j < m.objects.size := (Array.getElem?_eq_some_iff.mp hj).1
      rw [Array.getElem?_push_lt hjs]; rw [← Array.getElem?_eq_getElem hjs]; exact hj
    · rw [ho2, ho1', hm1o] at hj
      simp only [Array.getElem?_push] at hj
      split at hj
      · cases hj; rw [ho_def]; simp
      · have : j < m.objects.size := by
          rcases Nat.lt_or_ge j m.objects.size with h | h
          · exact h
          · simp [Array.getElem?_eq_none (show m.objects.size ≤ j from h)] at hj
        omega
    · rw [llvmStore_byte_other hst (by omega) (by rw [hpa]; simp [storeBytes]; omega)
        (by rw [hpa]; omega), hb1' b (by omega) (fun i hi => by have := (hmem i).1 hi; omega), hm1b]
  · refine ⟨o, ?_, by rw [ho_def], by simp [ho_def], by simp [ho_def], by simp [ho_def]; omega⟩
    rw [ho2, ho1', hm1o]; exact Array.mem_push_self
  · rw [ho2, ho1', hm1o, ho_def]; simp
  · rw [hd2, copyLoop_depth _ _ _ (by rw [memcpy_eq _ _ _ _ hov'] at hcp; exact hcp), hm1]
  · rw [hg2, hg1', hm1g]
  · intro k hk j hj
    have hi : 8 * k + j < 8 * nf := by rw [← hlen]; omega
    rw [llvmStore_byte_other hst (by omega) (by rw [hpa]; simp [storeBytes]; omega)
      (by rw [hpa]; omega)]
    have e := hc1' (8 * k + j) ((hmem _).2 hi) _ (by
      rw [hpc, hm1b]
      have := hws k hk j hj
      rw [show c + 24 + (8 * k + j) = c + 24 + 8 * k + j by omega]
      exact this)
    rw [show Ap.address.toNat + 8 * k + j = Ap.address.toNat + (8 * k + j) by omega]
    exact e
  · intro j hj
    have e := ptrAt_add (j := j) (show Ap.address.toNat + 8 * nf < 2 ^ 64 by omega)
    rw [← e, llvmStore_ptr_bytes hst hj]

/-! ## The block `full` with captured arguments -/

set_option maxHeartbeats 4000000 in
/-- **The block `full` with `nf ≥ 1` captured arguments**, for a unique closure (`v15 = 1`): the
    argument array of `nf + 1` words, the copy of the captured words, the argument stored after
    them, the code pointer loaded; to `fu`. -/
theorem apFull_runNu {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa)
    (c nf : Nat) (hc : c + 24 + 8 * nf < 2 ^ 64) (hnf : 0 < nf) (hnf' : nf + 1 < 65536)
    (m m1 m1' m2 : MemoryState) (f : Nat) (regs : Regs)
    (hr0 : regs "x0" = some (.addr (.val ⟨UInt64.ofNat c⟩)))
    {xv : RuntimeValue} (hr1 : regs "x1" = some xv)
    (h6 : regs "v6" = some (.int 64 (.val (BitVec.ofNat 64 (nf + 1)))))
    (h9 : regs "c9" = some (.int 64 (.val (BitVec.ofNat 64 8))))
    (h12 : regs "v12" = some (.int 64 (.val (BitVec.ofNat 64 (8 * nf)))))
    (h16 : regs "a16" = some (.addr (.val (ptrAt (c + 24)))))
    (h15 : regs "v15" = some (.int 1 (.val 1#1)))
    {Ap : Pointer} (hal : m.alloc (UInt64.ofNat (8 * (nf + 1))) (some m.depth) = .ok (m1, Ap))
    (hcp : m1.memcpy Ap (ptrAt (c + 24)) (8 * nf) = .ok m1')
    (hst : m1'.llvmStore (ptrAt (Ap.address.toNat + 8 * nf)) xv = .ok m2)
    {fp : Nat} (hfp : PtrAt m2 (c + 8) fp) :
    ∃ regs', regs' "x0" = regs "x0" ∧ regs' "a41" = some (.addr (.val Ap)) ∧
      regs' "v44" = some (.addr (.val ⟨UInt64.ofNat fp⟩)) ∧ regs' "v7" = regs "v7" ∧
      runFrom T call applyRCLit.blocks (f + 1) apFull.ops.toList apFull.term regs m =
        runFrom T call applyRCLit.blocks f apFu.ops.toList apFu.term regs' m2 := by
  have hApl := (alloc_ok hal).2.1
  rw [UInt64.toNat_ofNat_of_lt' (show 8 * (nf + 1) < UInt64.size by unfold UInt64.size; omega)] at hApl
  have l8 := llvmLoad_ptr_of_wordAt hfp (by omega) hTp
  have hcm : c % 18446744073709551616 = c := Nat.mod_eq_of_lt (by omega)
  have hm8 : BitVec.ofNat 64 (nf + 1) * BitVec.ofNat 64 8 = BitVec.ofNat 64 (8 * (nf + 1)) :=
    ofNat64_mul8' (by omega)
  have hal' : m.alloc ⟨BitVec.ofNat 64 (8 * (nf + 1))⟩ (some m.depth) = .ok (m1, Ap) := hal
  have hal2 : m.alloc (OfNat.ofNat (8 * (nf + 1))) (some m.depth) = .ok (m1, Ap) := hal
  have hnz : (8 * nf = 0) = False := by simp; omega
  have hlen : (BitVec.ofNat 64 (8 * nf)).toNat = 8 * nf := by simp; omega
  have hti : (BitVec.ofNat 64 (8 * nf)).toInt = ((8 * nf : Nat) : Int) := by
    rw [BitVec.toInt_eq_toNat_of_lt (by simp; omega)]
    simp; omega
  have hgd2 : ({ address := (UInt64.ofInt ↑Ap.address.toNat + UInt64.ofInt (BitVec.ofNat 64 (8 * nf)).toInt) } :
      Pointer) = ptrAt (Ap.address.toNat + 8 * nf) := by
    rw [hti, uint64_ofInt_nat, uint64_ofInt_nat]
    simp only [ptrAt, Pointer.mk.injEq]
    apply UInt64.toNat_inj.mp
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat']
    omega
  have hst2 : m1'.llvmStore
      { address := (UInt64.ofInt ↑Ap.address.toNat + UInt64.ofInt (BitVec.ofNat 64 (8 * nf)).toInt) } xv =
      .ok m2 := by rw [hgd2]; exact hst
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  rotate_left 5
  · simp (maxSteps := 2000000) [apEntry, apPartial, apPu, apPs, apPl, apPlb, apPdone, apFull, apFu,
      apFs, apFl, apFlb, apFdone, apCall, applyRCLit, runFrom, execOps, execOp,
      regs_set_apply, binopSem, Regs.int, blockOf, bindInto, Id.run, gepSem_lit, hr0, hr1, h6, h9, h12,
      h16, h15, LLVM.Int.mul, hm8, hal', hal2, hnz, hlen, hcp, hcm, hst2, l8]
    rfl
  all_goals simp [regs_set_apply]

set_option maxHeartbeats 4000000 in
/-- The block `full` with `nf ≥ 1` captured arguments, for a shared closure (`v15 ≠ 1`): to `fs`. -/
theorem apFull_runNs {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa)
    (c nf : Nat) (hc : c + 24 + 8 * nf < 2 ^ 64) (hnf : 0 < nf) (hnf' : nf + 1 < 65536)
    (m m1 m1' m2 : MemoryState) (f : Nat) (regs : Regs)
    (hr0 : regs "x0" = some (.addr (.val ⟨UInt64.ofNat c⟩)))
    {xv : RuntimeValue} (hr1 : regs "x1" = some xv)
    (h6 : regs "v6" = some (.int 64 (.val (BitVec.ofNat 64 (nf + 1)))))
    (h9 : regs "c9" = some (.int 64 (.val (BitVec.ofNat 64 8))))
    (h12 : regs "v12" = some (.int 64 (.val (BitVec.ofNat 64 (8 * nf)))))
    (h16 : regs "a16" = some (.addr (.val (ptrAt (c + 24)))))
    {b : BitVec 1} (h15 : regs "v15" = some (.int 1 (.val b))) (hb : b ≠ 1#1)
    {Ap : Pointer} (hal : m.alloc (UInt64.ofNat (8 * (nf + 1))) (some m.depth) = .ok (m1, Ap))
    (hcp : m1.memcpy Ap (ptrAt (c + 24)) (8 * nf) = .ok m1')
    (hst : m1'.llvmStore (ptrAt (Ap.address.toNat + 8 * nf)) xv = .ok m2)
    {fp : Nat} (hfp : PtrAt m2 (c + 8) fp) :
    ∃ regs', regs' "x0" = regs "x0" ∧ regs' "a41" = some (.addr (.val Ap)) ∧
      regs' "v44" = some (.addr (.val ⟨UInt64.ofNat fp⟩)) ∧ regs' "v7" = regs "v7" ∧
      regs' "a16" = regs "a16" ∧
      runFrom T call applyRCLit.blocks (f + 1) apFull.ops.toList apFull.term regs m =
        runFrom T call applyRCLit.blocks f apFs.ops.toList apFs.term regs' m2 := by
  have hApl := (alloc_ok hal).2.1
  rw [UInt64.toNat_ofNat_of_lt' (show 8 * (nf + 1) < UInt64.size by unfold UInt64.size; omega)] at hApl
  have l8 := llvmLoad_ptr_of_wordAt hfp (by omega) hTp
  have hcm : c % 18446744073709551616 = c := Nat.mod_eq_of_lt (by omega)
  have hm8 : BitVec.ofNat 64 (nf + 1) * BitVec.ofNat 64 8 = BitVec.ofNat 64 (8 * (nf + 1)) :=
    ofNat64_mul8' (by omega)
  have hal' : m.alloc ⟨BitVec.ofNat 64 (8 * (nf + 1))⟩ (some m.depth) = .ok (m1, Ap) := hal
  have hal2 : m.alloc (OfNat.ofNat (8 * (nf + 1))) (some m.depth) = .ok (m1, Ap) := hal
  have hnz : (8 * nf = 0) = False := by simp; omega
  have hlen : (BitVec.ofNat 64 (8 * nf)).toNat = 8 * nf := by simp; omega
  have hti : (BitVec.ofNat 64 (8 * nf)).toInt = ((8 * nf : Nat) : Int) := by
    rw [BitVec.toInt_eq_toNat_of_lt (by simp; omega)]
    simp; omega
  have hgd2 : ({ address := (UInt64.ofInt ↑Ap.address.toNat + UInt64.ofInt (BitVec.ofNat 64 (8 * nf)).toInt) } :
      Pointer) = ptrAt (Ap.address.toNat + 8 * nf) := by
    rw [hti, uint64_ofInt_nat, uint64_ofInt_nat]
    simp only [ptrAt, Pointer.mk.injEq]
    apply UInt64.toNat_inj.mp
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat']
    omega
  have hst2 : m1'.llvmStore
      { address := (UInt64.ofInt ↑Ap.address.toNat + UInt64.ofInt (BitVec.ofNat 64 (8 * nf)).toInt) } xv =
      .ok m2 := by rw [hgd2]; exact hst
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  rotate_left 6
  · simp (maxSteps := 2000000) [apEntry, apPartial, apPu, apPs, apPl, apPlb, apPdone, apFull, apFu,
      apFs, apFl, apFlb, apFdone, apCall, applyRCLit, runFrom, execOps, execOp,
      regs_set_apply, binopSem, Regs.int, blockOf, bindInto, Id.run, gepSem_lit, hr0, hr1, h6, h9, h12,
      h16, h15, hb, LLVM.Int.mul, hm8, hal', hal2, hnz, hlen, hcp, hcm, hst2, l8]
    rfl
  all_goals simp [regs_set_apply]

/-! ## The increment loop of the shared full path -/

set_option maxHeartbeats 4000000 in
/-- The block `fs`: the loop counter `0`, to `fl`. -/
theorem apFs_enter (f : Nat) (regs : Regs) (m : MemoryState) :
    ∃ regs', regs' "x0" = regs "x0" ∧ regs' "a41" = regs "a41" ∧ regs' "v44" = regs "v44" ∧
      regs' "v7" = regs "v7" ∧ regs' "a16" = regs "a16" ∧
      regs' "k47" = some (.int 64 (.val (BitVec.ofNat 64 0))) ∧
      runFrom T call applyRCLit.blocks (f + 1) apFs.ops.toList apFs.term regs m =
        runFrom T call applyRCLit.blocks f apFl.ops.toList apFl.term regs' m := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  rotate_left 7
  · simp (maxSteps := 2000000) [apEntry, apPartial, apPu, apPs, apPl, apPlb, apPdone, apFull, apFu,
      apFs, apFl, apFlb, apFdone, apCall, applyRCLit, runFrom, execOps, execOp, regs_set_apply,
      Regs.int, blockOf, bindInto, Id.run]
    rfl
  all_goals simp [regs_set_apply]

set_option maxHeartbeats 4000000 in
/-- The block `fl` at the end of the loop (`k = nf`): to `fdone`. -/
theorem apFl_exit (f : Nat) (regs : Regs) (m : MemoryState) {nf : Nat} (hnf : nf < 65536)
    (hr : regs "k47" = some (.int 64 (.val (BitVec.ofNat 64 nf))))
    (h7 : regs "v7" = some (.int 64 (.val (BitVec.ofNat 64 nf)))) :
    ∃ regs', regs' "x0" = regs "x0" ∧ regs' "a41" = regs "a41" ∧ regs' "v44" = regs "v44" ∧
      runFrom T call applyRCLit.blocks (f + 1) apFl.ops.toList apFl.term regs m =
        runFrom T call applyRCLit.blocks f apFdone.ops.toList apFdone.term regs' m := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  rotate_left 4
  · simp (maxSteps := 2000000) [apEntry, apPartial, apPu, apPs, apPl, apPlb, apPdone, apFull, apFu,
      apFs, apFl, apFlb, apFdone, apCall, applyRCLit, runFrom, execOps, execOp, regs_set_apply,
      Regs.int, blockOf, bindInto, Id.run, LLVM.Int.icmp, LLVM.IntPred.eval, LLVM.IntPred.fromNat,
      hr, h7, ofNat64_ult' hnf hnf]
    rfl
  all_goals simp [regs_set_apply]

set_option maxHeartbeats 4000000 in
/-- **An iteration of the loop `fl`/`flb`** (`k < nf`): the captured word `k` of the closure is
    loaded and `pg_inc` called on it; the counter becomes `k + 1`. -/
theorem apFl_step {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (f : Nat)
    (regs : Regs) (m m' : MemoryState) {c k nf w : Nat} (hc : c + 24 + 8 * nf < 2 ^ 64)
    (hk : k < nf) (hnf : nf < 65536)
    (hr : regs "k47" = some (.int 64 (.val (BitVec.ofNat 64 k))))
    (h7 : regs "v7" = some (.int 64 (.val (BitVec.ofNat 64 nf))))
    (h16 : regs "a16" = some (.addr (.val (ptrAt (c + 24)))))
    (hw : PtrAt m (c + 24 + 8 * k) w) {rv : RuntimeValue}
    (hinc : call (sym "pg_inc") #[.addr (.val ⟨UInt64.ofNat w⟩)] m = .ok (m', #[rv])) :
    ∃ regs', regs' "x0" = regs "x0" ∧ regs' "a41" = regs "a41" ∧ regs' "v44" = regs "v44" ∧
      regs' "v7" = regs "v7" ∧ regs' "a16" = regs "a16" ∧
      regs' "k47" = some (.int 64 (.val (BitVec.ofNat 64 (k + 1)))) ∧
      runFrom T call applyRCLit.blocks (f + 2) apFl.ops.toList apFl.term regs m =
        runFrom T call applyRCLit.blocks f apFl.ops.toList apFl.term regs' m' := by
  have hld := llvmLoad_ptr_of_wordAt hw (by omega) hTp
  have hm8 : BitVec.ofNat 64 k * BitVec.ofNat 64 8 = BitVec.ofNat 64 (8 * k) := ofNat64_mul8' (by omega)
  have hti : (BitVec.ofNat 64 (8 * k)).toInt = ((8 * k : Nat) : Int) := by
    rw [BitVec.toInt_eq_toNat_of_lt (by simp; omega)]
    simp; omega
  have hptr : ({ address := (UInt64.ofInt ↑(ptrAt (c + 24)).address.toNat +
      UInt64.ofInt 8 * UInt64.ofInt ↑k) } : Pointer) = ptrAt (c + 24 + 8 * k) := by
    rw [ptrAt_address (by omega), uint64_ofInt_nat, uint64_ofInt_nat,
      show UInt64.ofInt 8 = 8 from rfl]
    simp only [ptrAt, Pointer.mk.injEq]
    apply UInt64.toNat_inj.mp
    simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat']
    rw [show UInt64.toNat 8 = 8 from rfl]
    omega
  have hld2 : m.llvmLoad { address := (UInt64.ofInt ↑(ptrAt (c + 24)).address.toNat +
      UInt64.ofInt 8 * UInt64.ofInt ↑k) } (T .ptr) = .ok (.addr (.val ⟨UInt64.ofNat w⟩)) := by
    rw [hptr]; exact hld
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  rotate_left 7
  · simp (maxSteps := 2000000) [apEntry, apPartial, apPu, apPs, apPl, apPlb, apPdone, apFull, apFu,
      apFs, apFl, apFlb, apFdone, apCall, applyRCLit, runFrom, execOps, execOp, regs_set_apply,
      Regs.int, binopSem, blockOf, bindInto, Id.run, LLVM.Int.icmp, LLVM.IntPred.eval,
      LLVM.IntPred.fromNat, LLVM.Int.mul, LLVM.Int.add, hr, h7, h16, ofNat64_ult' (by omega : k < 65536) hnf,
      (show decide (k < nf) = true by simp; omega), hm8, hti, hld2, hinc,
      ofNat64_add1' (by omega : k < 65536)]
    rfl
  all_goals simp [regs_set_apply]

theorem CClosed.cons {G : List CEnt} {Tk : List Nat} {p : Nat} (h : CClosed G Tk)
    (hp : p % 2 = 1 ∨ p ∈ G.map CEnt.a) : CClosed G (p :: Tk) := by
  intro q hq
  rcases List.mem_append.mp hq with hq | hq
  · rcases List.mem_cons.mp hq with rfl | hq
    · exact hp
    · exact h q (List.mem_append_left _ hq)
  · exact h q (List.mem_append_right _ hq)

theorem CClosed.perm {G : List CEnt} {Tk Tk' : List Nat} (h : CClosed G Tk) (hp : Tk.Perm Tk') :
    CClosed G Tk' := fun q hq => h q (by
  rcases List.mem_append.mp hq with hq | hq
  · exact List.mem_append_left _ (hp.symm.subset hq)
  · exact List.mem_append_right _ hq)

theorem take_succ_reverse {ws : List Nat} {k : Nat} (hk : k < ws.length) :
    (ws.take (k + 1)).reverse = ws[k] :: (ws.take k).reverse := by
  rw [List.take_succ_eq_append_getElem hk, List.reverse_append]
  rfl

/-- **The increment loop of `pg_apply_1`'s shared full path**: from iteration `k` with `j`
    iterations left, `pg_inc` on the captured words `k … nf − 1` of the closure `g`, then `fdone`;
    the references of the captured words are added to those held outside, the view is kept, the
    argument array (object `iA` of the caller's frame `d`) stays live with its bytes. -/
theorem apLoop {sg : IntegerType.Signedness} (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hinc : ∀ args m, call (sym "pg_inc") args m = runFuncCFG T call (fi + 4) incFnLit args m)
    {U G : List CEnt} {m₀ : MemoryState} {g : CEnt} (hg : g ∈ G) {Tk0 : List Nat} {B d iA : Nat}
    {oA : MemoryObject} (hfA : oA.frame = some d) (hnf : g.ws.length < 65536)
    (hAbove : ∀ e ∈ U, e.a + 4 ≤ oA.base.toNat) :
    ∀ (j k : Nat) (regs : Regs) (Mk : MemoryState) (f : Nat), k + j = g.ws.length →
      (∃ D, CountViewD (U.map CEnt.a) D m₀ Mk) →
      CHeap U Mk G ((g.ws.take k).reverse ++ Tk0) → CClosed G ((g.ws.take k).reverse ++ Tk0) →
      total G ((g.ws.take k).reverse ++ Tk0) + (j + B) < 2 ^ 32 →
      BytesVal Mk (g.a + 7) 1 245 →
      Mk.objects[iA]? = some oA → Mk.depth = d →
      regs "k47" = some (.int 64 (.val (BitVec.ofNat 64 k))) →
      regs "v7" = some (.int 64 (.val (BitVec.ofNat 64 g.ws.length))) →
      regs "a16" = some (.addr (.val (ptrAt (g.a + 24)))) →
      ∃ regs' Mn, runFrom T call applyRCLit.blocks (f + 2 * j + 1) apFl.ops.toList apFl.term regs Mk =
          runFrom T call applyRCLit.blocks f apFdone.ops.toList apFdone.term regs' Mn ∧
        regs' "x0" = regs "x0" ∧ regs' "a41" = regs "a41" ∧ regs' "v44" = regs "v44" ∧
        (∃ D, CountViewD (U.map CEnt.a) D m₀ Mn) ∧
        CHeap U Mn G (g.ws.reverse ++ Tk0) ∧ CClosed G (g.ws.reverse ++ Tk0) ∧
        total G (g.ws.reverse ++ Tk0) + B < 2 ^ 32 ∧ BytesVal Mn (g.a + 7) 1 245 ∧
        Mn.objects[iA]? = some oA ∧ Mn.depth = d ∧
        (∀ b, b < 2 ^ 64 → oA.base.toNat ≤ b → Mn.byte (UInt64.ofNat b) = Mk.byte (UInt64.ofNat b))
  | 0, k, regs, Mk, f, hkj, hv, hch, hcl, hb, htag, hoA, hd, hk, h7, h16 => by
    obtain rfl : k = g.ws.length := by omega
    rw [List.take_of_length_le (Nat.le_refl _)] at hch hcl hb
    obtain ⟨regs', e0, e41, e44, hrun⟩ := apFl_exit (T := T) (call := call) f regs Mk hnf hk h7
    exact ⟨regs', Mk, by rw [Nat.mul_zero, Nat.add_zero]; exact hrun, e0, e41, e44, hv, hch, hcl,
      by omega, htag, hoA, hd, fun _ _ _ => rfl⟩
  | j + 1, k, regs, Mk, f, hkj, ⟨D, hv⟩, hch, hcl, hb, htag, hoA, hd, hk, h7, h16 => by
    have hkl : k < g.ws.length := by omega
    have hgU := hch.sub g hg
    have hcc := (hch.obj g hg).cClo_of_tag htag
    have hgs := hcc.size
    have hglt := hcc.lt
    have hfld := hcc.fields k hkl
    have hw : PtrAt Mk (g.a + 24 + 8 * k) g.ws[k] := by
      have h8 := hcc.obj.scalarAt (b := g.a + 24 + 8 * k) (k := 8) (by omega) (by omega)
        (by unfold cloObjOff at hfld; rwa [show g.a + (24 + 8 * k) = g.a + 24 + 8 * k by omega] at hfld)
      exact h8
    have hwlt : g.ws[k] < 2 ^ 64 := by have := hfld.1; simpa using this
    have hp : g.ws[k] % 2 = 1 ∨ g.ws[k] ∈ ((g.ws.take k).reverse ++ Tk0) ++ G.flatMap CEnt.ws :=
      .inr (List.mem_append_right _ (List.mem_flatMap.mpr ⟨g, hg, List.getElem_mem hkl⟩))
    obtain ⟨Mk', hrun, hch', hfr, hobj', hd', hby'⟩ :=
      incCall_frames hT fi hinc hch hcl hp (by omega) hwlt
    obtain ⟨D', hv'⟩ := hv.ofDFrame hfr fun e he => List.mem_map.mpr ⟨e, hch.sub e he, rfl⟩
    have hpG : g.ws[k] % 2 = 1 ∨ g.ws[k] ∈ G.map CEnt.a :=
      hcl _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨g, hg, List.getElem_mem hkl⟩))
    -- bytes away from the count words are kept
    have hkeep : ∀ b, b < 2 ^ 64 → (∀ e ∈ U, b < e.a ∨ e.a + 4 ≤ b) →
        Mk'.byte (UInt64.ofNat b) = Mk.byte (UInt64.ofNat b) := by
      intro b hb64 hbU
      apply hby' b hb64
      rcases hpG with hodd | hmem
      · exact .inl hodd
      · obtain ⟨e, he, hea⟩ := List.mem_map.mp hmem
        rw [← hea]; exact .inr (hbU e (hch.sub e he))
    have hgav : ∀ b, g.a + 6 ≤ b → b < g.a + g.s → ∀ e ∈ U, b < e.a ∨ e.a + 4 ≤ b := by
      intro b h1 h2 e he
      have := hch.udisj.rcAvoid hgU (b := b) (k := 1) h1 (by omega) e.a (List.mem_map.mpr ⟨e, he, rfl⟩)
      omega
    have htag' : BytesVal Mk' (g.a + 7) 1 245 :=
      htag.congr fun i hi => hkeep _ (by omega) (hgav _ (by omega) (by simp at hi; omega))
    have hoA' : Mk'.objects[iA]? = some oA := by
      rw [hobj', Array.getElem?_map, hoA, hd]; simp [hfA]
    obtain ⟨regs1, f0, f41, f44, f7, f16, fk, hstep⟩ :=
      apFl_step (T := T) hTp (f + 2 * j + 1) regs Mk Mk' (c := g.a) (by omega) hkl hnf hk h7 h16 hw hrun
    have hch1 : CHeap U Mk' G ((g.ws.take (k + 1)).reverse ++ Tk0) := by
      rw [take_succ_reverse hkl]; exact hch'
    have hcl1 : CClosed G ((g.ws.take (k + 1)).reverse ++ Tk0) := by
      rw [take_succ_reverse hkl]; exact hcl.cons hpG
    have hb1 : total G ((g.ws.take (k + 1)).reverse ++ Tk0) + (j + B) < 2 ^ 32 := by
      rw [take_succ_reverse hkl]
      simp only [total, List.cons_append, List.length_cons, List.length_append] at hb ⊢; omega
    obtain ⟨regs', Mn, hrun', e0, e41, e44, hvn, hchn, hcln, hbn, htagn, hoAn, hdn, hbyn⟩ :=
      apLoop hT hTp fi hinc hg hfA hnf hAbove j (k + 1) regs1 Mk' f (by omega) ⟨D', hv'⟩ hch1 hcl1 hb1
        htag' hoA' (by rw [hd', hd]) fk (by rw [f7]; exact h7) (by rw [f16]; exact h16)
    refine ⟨regs', Mn, ?_, by rw [e0, f0], by rw [e41, f41], by rw [e44, f44], hvn, hchn, hcln, hbn,
      htagn, hoAn, hdn, fun b hb64 hbA => ?_⟩
    · rw [show f + 2 * (j + 1) + 1 = (f + 2 * j + 1) + 2 by omega, hstep]; exact hrun'
    · rw [hbyn b hb64 hbA, hkeep b hb64 fun e he => .inr (by have := hAbove e he; omega)]

/-! ## The companion on an argument array of `n` words -/

/-- **The specification of the code of the closures of `f` at its companion symbol, on an
    argument array of `n` words** (a named hypothesis; `CloSpec1C` is the case `n = 1` with one
    argument): the words `as`, references held outside the counted heap, realise `vs`. -/
structure CloSpecNC (R : RtCtx) (Pg : IProg) (call : CallOracle) (f : Name) (n : Nat)
    (Bf : List IVal → Nat) (Pre : List IVal → Prop) : Prop where
  spec : ∀ (U G : List CEnt) (Ap : Pointer) (as Tx : List Nat) (vs : List IVal) (k : Nat)
      (m m₀ : MemoryState) (D : List Nat),
    CountViewD (U.map CEnt.a) D m₀ m → HeapInv m₀ → GlobalsOK m₀ → vs.length = as.length →
    as.length = n → LiveHolds m Ap.address.toNat (8 * n) →
    (∀ i (hi : i < as.length), ∀ j < 8, m.byte (UInt64.ofNat (Ap.address.toNat + 8 * i + j)) =
      ⟨UInt8.ofNat (as[i] / 2 ^ (8 * j)), 0⟩) →
    (∀ j (h1 : j < vs.length) (h2 : j < as.length), RObj R m₀ vs[j] as[j]) →
    (∀ a ∈ as, a < 2 ^ 64) → CHeap U m G (as ++ Tx) → CClosed G (as ++ Tx) →
    total G (as ++ Tx) + (Bf vs + k) < 2 ^ 32 → Pre vs →
    OkOrFail (call (R.cloSym f) #[.addr (.val Ap)] m)
      fun r => ∃ w, (∃ n, callDecl Pg n f vs = .ok w) ∧ IVal.FirstClass w ∧ ∃ p,
        r.2 = #[.addr (.val ⟨UInt64.ofNat p⟩)] ∧ p < 2 ^ 64 ∧
        ∃ (U' : List CEnt) (m₀' : MemoryState) (D' : List Nat) (G' : List CEnt),
          CountViewD (U'.map CEnt.a) D' m₀' r.1 ∧ HeapInv m₀' ∧ Extends m₀ m₀' ∧ RObj R m₀' w p ∧
          CHeap U' r.1 G' (p :: Tx) ∧ CClosed G' (p :: Tx) ∧ total G' (p :: Tx) + k < 2 ^ 32

def cloBlock2 (s : String) : MBlock :=
  { label := "entry",
    args := [("x0", MTy.ptr)],
    ops := #[MOp.load "v1" MTy.ptr "x0",
             MOp.gep "a2" "x0" 8,
             MOp.load "v3" MTy.ptr "a2",
             MOp.call "v4" MTy.ptr s [("v1", MTy.ptr), ("v3", MTy.ptr)]],
    term := MTerm.ret ("v4", MTy.ptr) }

/-- The function `compileClo` emits for a declaration with two object parameters and an object
    result, of mangled name `s`. -/
def cloLit2 (s : String) : MFunc :=
  { name := s ++ "._clo", params := [MTy.ptr], ret := MTy.ptr, blocks := [cloBlock2 s] }

set_option maxHeartbeats 4000000 in
/-- The run of the two-word wrapper. -/
theorem cloLit2_run {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (s : String)
    (f : Nat) (m : MemoryState) {Ap : Pointer} {x0 x1 : Nat} (hx0 : x0 < 2 ^ 64) (hx1 : x1 < 2 ^ 64)
    (hl : LiveHolds m Ap.address.toNat 16)
    (hb0 : ∀ j < 8, m.byte (UInt64.ofNat (Ap.address.toNat + j)) = ⟨UInt8.ofNat (x0 / 2 ^ (8 * j)), 0⟩)
    (hb1 : ∀ j < 8, m.byte (UInt64.ofNat (Ap.address.toNat + 8 + j)) = ⟨UInt8.ofNat (x1 / 2 ^ (8 * j)), 0⟩)
    (ha : Ap.address.toNat ≠ 0) :
    runFuncCFG T call (f + 1) (cloLit2 s) #[.addr (.val Ap)] m =
      (call (sym s) #[.addr (.val ⟨UInt64.ofNat x0⟩), .addr (.val ⟨UInt64.ofNat x1⟩)]
          { m with depth := m.depth + 1 } >>= fun r =>
        match r.2.toList with
        | [rv] => .ok (r.1.popFrame m.depth, #[rv])
        | _ => .fail none) := by
  have hlt := hl.lt
  have hl0 : LiveHolds ({ m with depth := m.depth + 1 } : MemoryState) Ap.address.toNat
      (leBytes 8 x0).length := by rw [leBytes_length]; exact hl.sub (Nat.le_refl _) (by omega)
  have hl1 : LiveHolds ({ m with depth := m.depth + 1 } : MemoryState) (Ap.address.toNat + 8)
      (leBytes 8 x1).length := by rw [leBytes_length]; exact hl.sub (by omega) (by omega)
  have hld0 := llvmLoad_ptr_of_live (m := ({ m with depth := m.depth + 1 } : MemoryState)) hx0
    ⟨hl0, fun i hi => by rw [leBytes_getElem]; exact hb0 i (by simpa using hi)⟩ ha hTp
  have hld1 := llvmLoad_ptr_of_live (m := ({ m with depth := m.depth + 1 } : MemoryState)) hx1
    ⟨hl1, fun i hi => by rw [leBytes_getElem]; exact hb1 i (by simpa using hi)⟩ (by omega) hTp
  have hAp : ptrAt Ap.address.toNat = Ap := by simp [ptrAt]
  rw [hAp] at hld0
  have hg8 := gepPtr_eq (p := Ap) (off := 8) (by omega)
  simp only [runFuncCFG, cloLit2, cloBlock2, bindArgs, runFrom, execOps, execOp, regs_set_apply, Regs.set,
    blockOf, Option.map_some, List.zip, List.foldl]
  simp [hld0, Regs.set, gepSem_lit, hg8, hld1]
  cases hc : call (sym s) #[.addr (.val ⟨UInt64.ofNat x0⟩), .addr (.val ⟨UInt64.ofNat x1⟩)]
      { m with depth := m.depth + 1 } with
  | fail op => simp
  | ub op => simp
  | ok r =>
    obtain ⟨m', rs⟩ := r
    simp only [Interp.bind_ok]
    cases h : rs.toList with
    | nil => simp [h]
    | cons rv t =>
      cases t with
      | nil => simp [h]
      | cons _ _ => simp [h]

/-- **`CloSpecNC` for two words from the wrapper and the declaration**: an oracle whose companion
    symbol of `f` runs `cloLit2` with the runtime of `call` satisfies `CloSpecNC … 2` when `call`
    satisfies `CallSpecC` of `f` with two parameters. -/
theorem cloSpec2C_of_callSpecC {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa)
    {R : RtCtx} {Pg : IProg} {f : Name} {Bf : List IVal → Nat} {Pre : List IVal → Prop}
    {call' : CallOracle} {Fw : Nat}
    (hw : ∀ a m, call' (R.cloSym f) a m = runFuncCFG T call Fw (cloLit2 (mangle (nameStr f))) a m)
    (hcs : CallSpecC R Pg call f 2 Bf Pre) : CloSpecNC R Pg call' f 2 Bf Pre := by
  refine ⟨fun U G Ap as Tx vs k m m₀ D hv hinv hgl hlv hlen hlive hbytes hrel has hch hcl hbud hpre => ?_⟩
  rw [hw]
  match as, hlen with
  | [a0, a1], _ =>
  cases Fw with
  | zero => exact .inl ⟨none, by simp [runFuncCFG, cloLit2, cloBlock2, bindArgs, runFrom]⟩
  | succ fw =>
    have ha := hv.live_ne0 hinv hlive (by decide)
    have hb0 : ∀ j < 8, m.byte (UInt64.ofNat (Ap.address.toNat + j)) =
        ⟨UInt8.ofNat (a0 / 2 ^ (8 * j)), 0⟩ := fun j hj => by
      have := hbytes 0 (by simp) j hj; simpa using this
    have hb1 : ∀ j < 8, m.byte (UInt64.ofNat (Ap.address.toNat + 8 + j)) =
        ⟨UInt8.ofNat (a1 / 2 ^ (8 * j)), 0⟩ := fun j hj => by
      have := hbytes 1 (by simp) j hj; simpa using this
    rw [cloLit2_run hTp _ fw m (has a0 (by simp)) (has a1 (by simp)) hlive hb0 hb1 ha]
    have hv1 := hv.depth (m.depth + 1)
    have hch1 : CHeap U ({ m with depth := m.depth + 1 } : MemoryState) G ([a0, a1] ++ Tx) :=
      hch.frame (DFrame.depth [] m _) (by simp) (by simp)
    rcases hcs.spec U G [a0, a1] Tx vs k _ m₀ D hv1 hinv hgl hlv rfl hrel has hch1 hcl hbud hpre with
      ⟨op, hop⟩ | ⟨⟨m4, rs⟩, hr, w, hcd, hfc, p, hr2, hplt, U', m₀', D', G', hv', hinv', hext', hrw,
        hch', hcl', hb'⟩
    · refine .inl ⟨op, ?_⟩
      have hop' : call (sym (mangle (nameStr f))) #[.addr (.val ⟨UInt64.ofNat a0⟩),
          .addr (.val ⟨UInt64.ofNat a1⟩)] ({ m with depth := m.depth + 1 } : MemoryState) = .fail op := by
        simpa using hop
      rw [hop']; rfl
    · simp only at hr2 hv' hch'
      subst hr2
      have hr' : call (sym (mangle (nameStr f))) #[.addr (.val ⟨UInt64.ofNat a0⟩),
          .addr (.val ⟨UInt64.ofNat a1⟩)] ({ m with depth := m.depth + 1 } : MemoryState) =
          .ok (m4, #[.addr (.val ⟨UInt64.ofNat p⟩)]) := by simpa using hr
      rw [hr']
      exact OkOrFail.ok ⟨w, hcd, hfc, p, rfl, hplt, U', m₀'.popFrame m.depth, D', G', hv'.popFrame _,
        heapInv_popFrame hinv' _, hext'.trans (extends_popFrame _ _),
        RObj_mono_ext (extends_popFrame _ _) w p hrw,
        hch'.frame (DFrame.popFrame [] _ _) (by simp) (by simp), hcl', hb'⟩

/-- `cloSpec2C_of_callSpecC` at every level of a knot holding the two-word wrapper. -/
theorem cloSpec2C_knot [OvfRt] {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa)
    {fi : Nat} {fns : List (ByteArray × Nat × MFunc)} {R : RtCtx} {Pg : IProg} {f : Name}
    {Bf : List IVal → Nat} {Pre : List IVal → Prop} {s : ByteArray} {Fw : Nat}
    (hfw : fns.find? (fun q => q.1 == R.cloSym f) = some (s, Fw, cloLit2 (mangle (nameStr f))))
    (hs1 : R.cloSym f ≠ sym "pg_inc") (hs2 : R.cloSym f ≠ sym "pg_dec")
    (hs3 : R.cloSym f ≠ sym "pg_free") (hs4 : R.cloSym f ≠ sym "pg_alloc")
    (hcs : ∀ n, CallSpecC R Pg (knotRC T fi fns n) f 2 Bf Pre) :
    ∀ n, CloSpecNC R Pg (knotRC T fi fns n) f 2 Bf Pre := by
  intro n
  cases n with
  | zero => exact ⟨fun _ _ _ _ _ _ _ m _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      .inl ⟨none, knotRC_zero_fn hs1 hs2 hs3 hs4 _ m⟩⟩
  | succ n =>
    refine cloSpec2C_of_callSpecC hTp (Fw := Fw) (fun a m => ?_) (hcs n)
    show rcLim T fi [] _ (R.cloSym f) a m = _
    rw [rcLim_other hs1 hs2 hs3 hs4]
    simp only [hfw]

/-! ## The full path with captured arguments -/

/-- **The closure facts with captured arguments**: as `cloFacts0` for `pap f us`; the closure's
    captured words `g.ws` realise `us` in the view, and its fields are live in the view. -/
theorem cloFactsN {R : RtCtx} {U G : List CEnt} {D : List Nat} {m₀ m : MemoryState} {c : Nat}
    {Tk : List Nat} {f : Name} {us : List IVal} (hv : CountViewD (U.map CEnt.a) D m₀ m)
    (hch : CHeap U m G (c :: Tk)) (hcl : CClosed G (c :: Tk)) (hrc : RObj R m₀ (.pap f us) c) :
    ∃ g ∈ G, g.a = c ∧ g.ws.length = us.length ∧ CClo m g (refs G (c :: Tk) c) ∧
      HalfAt m (c + 16) (R.arity f) ∧ HalfAt m (c + 18) us.length ∧
      ScalarAt m c 4 (refs G (c :: Tk) c) ∧
      (∀ k (h1 : k < us.length) (h2 : k < g.ws.length), RObj R m₀ us[k] g.ws[k]) ∧
      LiveHolds m₀ (c + 24) (8 * us.length) ∧ us.length < R.arity f ∧
      ∃ fp, PtrAt m (c + 8) fp ∧ m₀.globalAt? ⟨UInt64.ofNat fp⟩ = some (R.cloSym f) := by
  simp only [RObj] at hrc
  obtain ⟨⟨hhdr, ⟨fp, hfp, hgl⟩, har, hnf, hhold⟩, hfs, hlt⟩ := hrc
  have heven : c % 2 = 0 := hhdr.2.2.2
  have hcG : c ∈ G.map CEnt.a := by
    rcases hcl c (List.mem_append_left _ List.mem_cons_self) with h | h
    · omega
    · exact h
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hcG
  have hgU := hch.sub g hg
  have hc := hch.obj g hg
  have htag := CAny.tag_of_header hv hch.udisj hgU hc hhdr
  have hcc := hc.cClo_of_tag htag
  have hgs := hcc.size
  have hglt := hcc.lt
  have hhalf : ∀ {b v : Nat}, g.a + 6 ≤ b → b + 2 ≤ g.a + 24 → HalfAt m₀ b v → HalfAt m b v :=
    fun h1 h2 h => hv.scalarAt h (hch.udisj.rcAvoid hgU h1 (by omega))
      (hcc.obj.heapHolds (by omega) (by omega))
  have har' : HalfAt m (g.a + 16) (R.arity f) := hhalf (by omega) (by omega) har
  have hnf' : HalfAt m (g.a + 18) us.length := hhalf (by omega) (by omega) hnf
  have hws : g.ws.length = us.length :=
    BytesVal.unique2 hcc.nfix (BytesVal.of_scalarAt hnf')
  have hfs' := (RFields_iff us _).1 hfs
  refine ⟨g, hg, rfl, hws, hcc, har', hnf', hcc.obj.scalarAt (by omega) (by omega) hcc.count,
    fun k h1 h2 => ?_, ?_, hlt, fp,
    hv.ptrAt hfp (hch.udisj.rcAvoid hgU (by omega) (by omega))
      (hcc.obj.heapHolds (by omega) (by omega)), hgl⟩
  · obtain ⟨q, hq, hrq⟩ := hfs' k h1
    have hfld := hcc.fields k h2
    have hm : PtrAt m (g.a + cloObjOff 0 + 8 * k) g.ws[k] := by
      have := hcc.obj.scalarAt (b := g.a + cloObjOff k) (k := 8) (by unfold cloObjOff; omega)
        (by unfold cloObjOff; omega) hfld
      unfold cloObjOff at this ⊢
      rwa [show g.a + (24 + 8 * 0) + 8 * k = g.a + (24 + 8 * k) by omega]
    have hq' := hv.ptrAt hq (hch.udisj.rcAvoid hgU (by unfold cloObjOff; omega)
      (by unfold cloObjOff; omega)) (hm.2.1)
    rw [hq'.unique hm] at hrq
    exact hrq
  · obtain ⟨o, ho, hl, hf, h1, h2, h3⟩ := hhold
    unfold cloObjOff at h2
    exact ⟨o, ho, hl, by omega, by omega, h3⟩

set_option maxHeartbeats 4000000 in
/-- The block `full` with captured arguments whose stack allocation fails. -/
theorem apFull_allocFailN (m : MemoryState) (f : Nat) (regs : Regs) {nf : Nat} (hnf : nf + 1 < 65536)
    (h6 : regs "v6" = some (.int 64 (.val (BitVec.ofNat 64 (nf + 1)))))
    (h9 : regs "c9" = some (.int 64 (.val (BitVec.ofNat 64 8))))
    (hal : m.alloc (UInt64.ofNat (8 * (nf + 1))) (some m.depth) = .fail none) :
    runFrom T call applyRCLit.blocks (f + 1) apFull.ops.toList apFull.term regs m = .fail none := by
  have hm8 : BitVec.ofNat 64 (nf + 1) * BitVec.ofNat 64 8 = BitVec.ofNat 64 (8 * (nf + 1)) :=
    ofNat64_mul8' hnf
  have hal2 : m.alloc (OfNat.ofNat (8 * (nf + 1))) (some m.depth) = .fail none := hal
  simp (maxSteps := 2000000) [apFull, applyRCLit, runFrom, execOps, execOp,
    binopSem, Regs.int, blockOf, Id.run, h6, h9, LLVM.Int.mul, hm8, hal2]

set_option maxHeartbeats 4000000 in
/-- **The block `call` and the return for a closure with captured arguments** under `CloSpecNC`:
    as `apCall_tail`, the array holding the captured words `ws` and the argument `x`. -/
theorem apCall_tailN {R : RtCtx} {Pg : IProg} {f : Name} {n : Nat} {Bf : List IVal → Nat}
    {Pre : List IVal → Prop} (hspec : CloSpecNC R Pg call f (n + 1) Bf Pre)
    (hPar : Pg.arity? f = some (n + 1))
    {U G : List CEnt} {Tx ws : List Nat} {x : Nat} {us : List IVal} {vx : IVal} {k : Nat}
    {m₀ m₀' m3 : MemoryState} {D : List Nat} {fp : Nat} {Ap : Pointer} {regs : Regs} (fu dd : Nat)
    (hlw : ws.length = n) (hlu : us.length = n)
    (hv : CountViewD (U.map CEnt.a) D m₀' m3) (hinv : HeapInv m₀') (hgl : GlobalsOK m₀')
    (hext : Extends m₀ m₀')
    (hrel : ∀ j (h1 : j < (us ++ [vx]).length) (h2 : j < (ws ++ [x]).length),
      RObj R m₀' (us ++ [vx])[j] (ws ++ [x])[j])
    (has : ∀ a ∈ ws ++ [x], a < 2 ^ 64)
    (hch : CHeap U m3 G (ws ++ x :: Tx)) (hcl : CClosed G (ws ++ x :: Tx))
    (hbud : total G (ws ++ x :: Tx) + (Bf (us ++ [vx]) + k) < 2 ^ 32) (hpre : Pre (us ++ [vx]))
    (hlive : LiveHolds m3 Ap.address.toNat (8 * (n + 1)))
    (hbytes : ∀ i (hi : i < (ws ++ [x]).length), ∀ j < 8,
      m3.byte (UInt64.ofNat (Ap.address.toNat + 8 * i + j)) = ⟨UInt8.ofNat ((ws ++ [x])[i] / 2 ^ (8 * j)), 0⟩)
    (hglob : m₀'.globalAt? ⟨UInt64.ofNat fp⟩ = some (R.cloSym f))
    (h44 : regs "v44" = some (.addr (.val ⟨UInt64.ofNat fp⟩)))
    (h41 : regs "a41" = some (.addr (.val Ap))) :
    OkOrFail (runFrom T call applyRCLit.blocks (fu + 1) apCall.ops.toList apCall.term regs m3)
      fun a => ∃ w, (∃ n, applyVal Pg n (.pap f us) [vx] = .ok w) ∧ IVal.FirstClass w ∧ ∃ p,
        (#[a.1] : Array RuntimeValue) = #[.addr (.val ⟨UInt64.ofNat p⟩)] ∧ p < 2 ^ 64 ∧
        ∃ (U' : List CEnt) (m₀'' : MemoryState) (D' : List Nat) (G' : List CEnt),
          CountViewD (U'.map CEnt.a) D' m₀'' (a.2.popFrame dd) ∧ HeapInv m₀'' ∧ Extends m₀ m₀'' ∧
          RObj R m₀'' w p ∧ CHeap U' (a.2.popFrame dd) G' (p :: Tx) ∧ CClosed G' (p :: Tx) ∧
          total G' (p :: Tx) + k < 2 ^ 32 := by
  have hga : m3.globalAt? ⟨UInt64.ofNat fp⟩ = some (R.cloSym f) := by
    rw [hv.globalAt hinv.1]; exact hglob
  have hch' : CHeap U m3 G ((ws ++ [x]) ++ Tx) := by simpa using hch
  have hcl' : CClosed G ((ws ++ [x]) ++ Tx) := by simpa using hcl
  have hbud' : total G ((ws ++ [x]) ++ Tx) + (Bf (us ++ [vx]) + k) < 2 ^ 32 := by simpa using hbud
  rcases hspec.spec U G Ap (ws ++ [x]) Tx (us ++ [vx]) k m3 m₀' D hv hinv hgl (by simp [hlw, hlu])
      (by simp [hlw]) hlive hbytes hrel has hch' hcl' hbud' hpre with
    ⟨op, hop⟩ | ⟨⟨m4, rs⟩, hr, w, hcd, hfc, p, hr2, hplt, U', m₀'', D', G', hv', hinv', hext', hrw,
      hch'', hcl'', hb'⟩
  · exact .inl ⟨op, apCall_fail fu regs m3 h44 h41 hga hop⟩
  · simp only at hr2 hv' hch''
    subst hr2
    rw [apCall_run fu regs m3 m4 h44 h41 hga hr]
    obtain ⟨n', hn⟩ := hcd
    cases n' with
    | zero => rw [callDecl_zero] at hn; cases hn
    | succ n' =>
      refine OkOrFail.ok ⟨w, ⟨n' + 2, ?_⟩, hfc, p, rfl, hplt, U', m₀''.popFrame dd, D', G',
        hv'.popFrame _, heapInv_popFrame hinv' _, hext.trans (hext'.trans (extends_popFrame _ _)),
        RObj_mono_ext (extends_popFrame _ _) w p hrw,
        hch''.frame (DFrame.popFrame [] _ _) (by simp) (by simp), hcl'', hb'⟩
      rw [applyVal_pap_exact (P := Pg) (n := n') f us [vx] (n + 1) (by simp) hPar (by simp [hlu])]
      exact hn

/-- `CClosed` after detaching an object of count 1. -/
theorem CClosed.detach {s t : List CEnt} {g : CEnt} {T : List Nat}
    (hcl : CClosed (s ++ g :: t) (g.a :: T)) (hT0 : T.count g.a = 0)
    (hws : ∀ e ∈ s ++ g :: t, g.a ∉ e.ws) : CClosed (s ++ t) (g.ws ++ T) := by
  intro q hq
  have hq' : q ∈ (g.a :: T) ++ (s ++ g :: t).flatMap CEnt.ws ∧ q ≠ g.a := by
    simp only [List.mem_append, List.mem_flatMap] at hq
    rcases hq with (hq | hq) | ⟨e, he, hqe⟩
    · exact ⟨List.mem_append_right _ (List.mem_flatMap.mpr ⟨g, by simp, hq⟩),
        fun h => hws g (by simp) (h ▸ hq)⟩
    · exact ⟨List.mem_append_left _ (List.mem_cons_of_mem _ hq),
        fun h => by rw [h] at hq; exact absurd (List.count_pos_iff.mpr hq) (by omega)⟩
    · have he' : e ∈ s ++ g :: t := by
        rcases he with h | h
        · exact List.mem_append_left _ h
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
      exact ⟨List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, he', hqe⟩), fun h => hws e he' (h ▸ hqe)⟩
  rcases hcl q hq'.1 with h | h
  · exact .inl h
  · refine .inr ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    rcases List.mem_append.mp he with he | he
    · exact List.mem_map.mpr ⟨e, List.mem_append_left _ he, rfl⟩
    · rcases List.mem_cons.mp he with rfl | he
      · exact absurd rfl hq'.2
      · exact List.mem_map.mpr ⟨e, List.mem_append_right _ he, rfl⟩

/-- The budget of `applySpecC_cloN`: that of the call on the captured values and the argument,
    and one for each captured reference that the shared path increments. -/
def cloBudget (Bf : List IVal → Nat) (vc vx : IVal) : Nat :=
  match vc with
  | .pap _ us => Bf (us ++ [vx]) + us.length
  | _ => 0

theorem getElem_append_single {α : Type} {l : List α} {a : α} {j : Nat} (h : j < (l ++ [a]).length) :
    (l ++ [a])[j] = if hj : j < l.length then l[j] else a := by
  split
  · rw [List.getElem_append_left]
  · rename_i hj
    rw [List.getElem_append_right (by omega)]
    simp

set_option maxHeartbeats 32000000 in
/-- **`ApplySpecC` for the emitted `pg_apply_1` on closures with captured arguments**: closures
    `pap f us` with `us.length = nf ≥ 1` and `R.arity f = nf + 1` (the application saturates),
    under `CloSpecNC` for `f` with `nf + 1` words. The run copies the captured words into the
    stack array, stores the argument after them, releases the closure (`pg_free` at count `1`:
    the captured references move into the array; otherwise `pg_inc` on each captured word, then
    `pg_dec` of the closure), and calls the code pointer on the array. -/
theorem applySpecC_cloN {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hinc : ∀ args m, call (sym "pg_inc") args m = runFuncCFG T call (fi + 4) incFnLit args m)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    {call' : CallOracle} {F : Nat}
    (happ : ∀ args m, call' (sym "pg_apply_1") args m = runFuncCFG T call F applyRCLit args m)
    {R : RtCtx} {Pg : IProg} {f : Name} {nf : Nat} (hnf : 0 < nf) (hnf' : nf + 1 < 65536)
    {Bf : List IVal → Nat} {Pre : List IVal → Prop}
    (har : R.arity f = nf + 1) (hPar : Pg.arity? f = some (nf + 1))
    (hspec : CloSpecNC R Pg call f (nf + 1) Bf Pre) :
    ApplySpecC R Pg call' (cloBudget Bf)
      (fun vc vx => ∃ us, vc = .pap f us ∧ us.length = nf ∧ Pre (us ++ [vx])) := by
  refine ⟨fun U G c x Tx vc vx k m m₀ D hv hinv hgl hrc hrx hc hx hch hcl hbud hpre => ?_⟩
  obtain ⟨us, rfl, hus, hpre⟩ := hpre
  simp only [cloBudget, hus] at hbud
  obtain ⟨g, hg, rfl, hws, hcc, har', hnf'', hcnt, hrus, hsrc₀, -, fp, hfp, hglob⟩ :=
    cloFactsN hv hch hcl hrc
  rw [har] at har'
  rw [hus] at hnf'' hsrc₀ hws
  have hgs := hcc.size
  have hglt := hcc.lt
  have hc0 := hcc.ne0
  have heven := hcc.even
  have hgU := hch.sub g hg
  rw [hws] at hglt hgs
  have hgobj := hcc.obj
  obtain ⟨og, hog, hogl, hogf, hogb, hogs, -⟩ := hgobj
  have hgi : g.i < m.objects.size := (Array.getElem?_eq_some_iff.mp hog).1
  have hxP : (⟨UInt64.ofNat x⟩ : Pointer).address.toNat = x := UInt64.toNat_ofNat_of_lt hx
  have hwlt : ∀ i (hi : i < g.ws.length), g.ws[i] < 2 ^ 64 := fun i hi => by
    have := (hcc.fields i hi).1; simpa using this
  rw [happ, applyRCLit_entry]
  refine OkOrFail.bind ?_ (fun a ha => OkOrFail.ok ha)
  refine okOrFail_runFrom (2 * nf + 6) (fun fu => ?_) F
  obtain ⟨r1, e0, e1, e6, e7, e9, e12, e16, ⟨b, e15, hb⟩, hrun1⟩ :=
    apEntry_full (call := call) hT16 hT g.a (by omega) hc0 ({ m with depth := m.depth + 1 })
      (fu + 2 * nf + 5)
      (Regs.set (Regs.set (fun _ => none) "x1" (.addr (.val ⟨UInt64.ofNat x⟩))) "x0"
        (.addr (.val ⟨UInt64.ofNat g.a⟩))) (by simp [Regs.set]) har' hnf'' hcnt hnf' (Nat.le_refl _)
  rw [show fu + (2 * nf + 6) = (fu + 2 * nf + 5) + 1 by omega, hrun1]
  rcases alloc_cases ({ m with depth := m.depth + 1 } : MemoryState) (UInt64.ofNat (8 * (nf + 1)))
      (some (m.depth + 1)) with hal | ⟨⟨m1, Ap⟩, hal⟩
  · rw [show fu + 2 * nf + 5 = (fu + 2 * nf + 4) + 1 by omega,
      apFull_allocFailN _ (fu + 2 * nf + 4) r1 hnf' e6 e9 hal]
    exact .inl ⟨none, rfl⟩
  have hsz : 8 * (nf + 1) < 2 ^ 64 := by omega
  obtain ⟨hm1, hlt, hpast, -, h64k⟩ := alloc_ok hal
  have hsn : (UInt64.ofNat (8 * (nf + 1))).toNat = 8 * (nf + 1) := UInt64.toNat_ofNat_of_lt' hsz
  rw [hsn] at hlt
  have hgA : g.a + g.s < Ap.address.toNat := by
    have := hpast og (Array.mem_of_getElem? hog); omega
  -- the copy succeeds
  obtain ⟨oA, hoA⟩ : ∃ oA : MemoryObject,
      oA = { base := Ap.address, size := 8 * (nf + 1), frame := some (m.depth + 1) } := ⟨_, rfl⟩
  have hm1o : m1.objects = m.objects.push oA := by rw [hm1, hsn, hoA]
  obtain ⟨m1', hcp⟩ : ∃ m1', m1.memcpy Ap (ptrAt (g.a + 24)) (8 * nf) = .ok m1' := by
    have hpc : (ptrAt (g.a + 24)).address.toNat = g.a + 24 := ptrAt_address (by omega)
    rw [memcpy_eq _ _ _ _ (by rw [hpc]; omega)]
    apply copyLoop_ok
    intro i hi
    simp [List.mem_range'] at hi
    rw [hpc]
    refine ⟨⟨oA, by rw [hm1o]; exact Array.mem_push_self, by rw [hoA], by simp [hoA],
      by simp [hoA]; omega, by simp [hoA]; omega⟩,
      ⟨og, by rw [hm1o]; exact Array.mem_push_of_mem _ (Array.mem_of_getElem? hog), hogl, by omega,
        by omega, by omega⟩, by omega, by omega⟩
  have hov' : ¬(Ap.address.toNat ≠ (ptrAt (g.a + 24)).address.toNat ∧
      Ap.address.toNat < (ptrAt (g.a + 24)).address.toNat + 8 * nf ∧
      (ptrAt (g.a + 24)).address.toNat < Ap.address.toNat + 8 * nf) := by
    rw [ptrAt_address (by omega)]; omega
  have ho1' : m1'.objects = m1.objects := (copyLoop_spec Ap (ptrAt (g.a + 24)) _
    (by rw [memcpy_eq _ _ _ _ hov'] at hcp; exact hcp) List.nodup_range'
    (fun i hi => by simp [List.mem_range'] at hi; rw [ptrAt_address (by omega)]; omega)
    (fun i hi j hj => by
      simp [List.mem_range'] at hi hj; rw [ptrAt_address (by omega)]; omega)).1
  have hlive1 : LiveHolds m1' (Ap.address.toNat + 8 * nf) 8 :=
    ⟨oA, by rw [ho1', hm1o]; exact Array.mem_push_self, by rw [hoA], by simp [hoA],
      by simp [hoA]; omega, by simp [hoA]; omega⟩
  obtain ⟨m2, hst⟩ := llvmStore_ptr_ok hlive1 (by omega) ⟨UInt64.ofNat x⟩
  have hU : ∀ c' ∈ U.map CEnt.a, ∃ o ∈ m.objects, o.base.toNat = c' ∧ 6 ≤ o.size := by
    intro c' hc'
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc'
    obtain ⟨o, ho, hb', hs'⟩ := hch.uobj e he
    have := hch.udisj.size e he
    exact ⟨o, Array.mem_of_getElem? ho, hb', by omega⟩
  have hwsb : ∀ k (hk : k < g.ws.length), ∀ j < 8,
      m.byte (UInt64.ofNat (g.a + 24 + 8 * k + j)) = ⟨UInt8.ofNat (g.ws[k] / 2 ^ (8 * j)), 0⟩ := by
    intro k hk j hj
    have := (hcc.fields k hk).2 j (by simp; omega)
    rw [leBytes_getElem] at this
    unfold cloObjOff at this
    rwa [show g.a + (24 + 8 * k) + j = g.a + 24 + 8 * k + j by omega] at this
  obtain ⟨m₀2, D2, hv2, hinv2, hext2, hgl2, hfr, hlive2, hobj2, hd2, -, hsrcm, hbw, hbx⟩ :=
    apArrayN_view (d := m.depth + 1) hv hinv hgl hws hnf hal hsz hcp hst (by omega) (by omega) hsrc₀ hwsb
      (fun i hi c' hc' => by
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc'
        have := hch.udisj.rcAvoid hgU (b := g.a + 24 + i) (k := 1) (by omega) (by omega) e.a
          (List.mem_map.mpr ⟨e, he, rfl⟩)
        omega) hU
  rw [hxP] at hbx
  have hfp2 : PtrAt m2 (g.a + 8) fp := hfr.scalarAt hfp (by omega)
  have hx1 : r1 "x1" = some (.addr (.val ⟨UInt64.ofNat x⟩)) := by rw [e1]; simp [Regs.set]
  have hx0 : r1 "x0" = some (.addr (.val ⟨UInt64.ofNat g.a⟩)) := by rw [e0]; simp [Regs.set]
  have hglob2' : m₀2.globalAt? ⟨UInt64.ofNat fp⟩ = some (R.cloSym f) := hext2.globalAt _ _ hglob
  have hrel2 : ∀ j (h1 : j < (us ++ [vx]).length) (h2 : j < (g.ws ++ [x]).length),
      RObj R m₀2 (us ++ [vx])[j] (g.ws ++ [x])[j] := by
    intro j h1 h2
    rw [getElem_append_single h1, getElem_append_single h2]
    by_cases hj : j < nf
    · simp only [show j < us.length by omega, show j < g.ws.length by omega, ↓reduceDIte]
      exact RObj_mono_ext hext2 _ _ (hrus j (by omega) (by omega))
    · simp only [show ¬ j < us.length by omega, show ¬ j < g.ws.length by omega, ↓reduceDIte]
      exact RObj_mono_ext hext2 _ _ hrx
  have has : ∀ a ∈ g.ws ++ [x], a < 2 ^ 64 := by
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      exact hwlt i hi
    · rw [List.mem_singleton.mp ha]; exact hx
  have hch2 : CHeap U m2 G (g.a :: x :: Tx) := hch.fresh hfr
  have hN := refs_cons_self G (x :: Tx) g.a
  have hbytesA : ∀ M : MemoryState, (∀ b, b < 2 ^ 64 → Ap.address.toNat ≤ b →
      M.byte (UInt64.ofNat b) = m2.byte (UInt64.ofNat b)) →
      ∀ i (hi : i < (g.ws ++ [x]).length), ∀ j < 8,
        M.byte (UInt64.ofNat (Ap.address.toNat + 8 * i + j)) =
          ⟨UInt8.ofNat ((g.ws ++ [x])[i] / 2 ^ (8 * j)), 0⟩ := by
    intro M hM i hi j hj
    have hil : i < nf + 1 := by simp [hws] at hi; omega
    rw [hM _ (by omega) (by omega), getElem_append_single hi]
    by_cases hin : i < g.ws.length
    · simp only [hin, ↓reduceDIte]; exact hbw i hin j hj
    · have hi' : i = nf := by omega
      simp only [hin, ↓reduceDIte]
      rw [hi']; exact hbx j hj
  by_cases h1 : refs G (g.a :: x :: Tx) g.a = 1
  · -- a unique closure: `pg_free`; the captured references move into the array
    have hb1 : b = 1#1 := hb.mpr h1
    subst hb1
    obtain ⟨r2, f0, f41, f44, f7, hrun2⟩ := apFull_runNu hTp g.a nf (by omega) hnf hnf' _ m1 m1' m2
      (fu + 2 * nf + 4) r1 hx0 hx1 e6 e9 e12 e16 e15 hal hcp hst hfp2
    rw [show fu + 2 * nf + 5 = (fu + 2 * nf + 4) + 1 by omega, hrun2]
    have hobj2' : ObjAt m2 g.i g.a g.s := hfr.objAt hcc.obj
    have hpf := pgFree_at hobj2' (by omega) (hfr.objUniq hcc.obj hcc.uniq)
    have hfr' := hpf
    rw [← hfree] at hfr'
    rw [show fu + 2 * nf + 4 = (fu + 2 * nf + 3) + 1 by omega,
      apFu_run (fu + 2 * nf + 3) r2 m2 _ (by rw [f0]; exact hx0) hfr']
    obtain ⟨s, t, rfl⟩ := List.append_of_mem hg
    obtain ⟨hchd, hT0, hwsd, hne⟩ := hch2.detach h1
    have hch3 := hchd.frame (DFrame.kill_at g) (by simpa using hgU) (by simpa using hne)
    obtain ⟨i3, hv3⟩ := hv2.free hpf
    have hcl3 : CClosed (s ++ t) (g.ws ++ x :: Tx) := hcl.detach hT0 hwsd
    have hbud3 : total (s ++ t) (g.ws ++ x :: Tx) + (Bf (us ++ [vx]) + k) < 2 ^ 32 := by
      simp only [total, List.length_cons, List.length_append, List.map_append, List.map_cons,
        List.sum_append, List.sum_cons] at hbud ⊢
      omega
    have hlive3 : LiveHolds ({ m2 with objects := m2.objects.modify g.i fun o => { o with live := false } } :
        MemoryState) Ap.address.toNat (8 * (nf + 1)) := by
      refine ⟨oA, ?_, by rw [hoA], by simp [hoA], by simp [hoA], by simp [hoA]; omega⟩
      apply Array.mem_of_getElem? (i := m.objects.size)
      simp only [Array.getElem?_modify, show g.i ≠ m.objects.size by omega, ite_false]
      rw [hobj2, hoA]
    exact apCall_tailN hspec hPar (fu + 2 * nf + 2) m.depth hws hus hv3 hinv2 hgl2 hext2 hrel2 has hch3
      hcl3 hbud3 hpre hlive3 (hbytesA _ (fun _ _ _ => rfl)) hglob2' (by simp [Regs.set, f44])
      (by simp [Regs.set, f41])
  · -- a shared closure: `pg_inc` on the captured words, then `pg_dec`
    obtain ⟨k', hk'⟩ : ∃ k', refs G (g.a :: x :: Tx) g.a = k' + 2 :=
      ⟨refs G (g.a :: x :: Tx) g.a - 2, by omega⟩
    have hb1 : b ≠ 1#1 := fun h => h1 (hb.mp h)
    obtain ⟨r2, f0, f41, f44, f7, f16, hrun2⟩ := apFull_runNs hTp g.a nf (by omega) hnf hnf' _ m1 m1'
      m2 (fu + 2 * nf + 4) r1 hx0 hx1 e6 e9 e12 e16 e15 hb1 hal hcp hst hfp2
    rw [show fu + 2 * nf + 5 = (fu + 2 * nf + 4) + 1 by omega, hrun2]
    obtain ⟨r3, g0, g41, g44, g7, g16, gk, hrun3⟩ :=
      apFs_enter (T := T) (call := call) (fu + 2 * nf + 3) r2 m2
    rw [show fu + 2 * nf + 4 = (fu + 2 * nf + 3) + 1 by omega, hrun3]
    have htag2 : BytesVal m2 (g.a + 7) 1 245 := hfr.byteVal hcc.tag (by omega)
    have hAbove : ∀ e ∈ U, e.a + 4 ≤ oA.base.toNat := by
      intro e he
      obtain ⟨o, ho, hb', hs'⟩ := hch.uobj e he
      have := hch.udisj.size e he
      have := hpast o (Array.mem_of_getElem? ho)
      rw [hoA]; simp; omega
    have hchL : CHeap U m2 G ((g.ws.take 0).reverse ++ g.a :: x :: Tx) := by simpa using hch2
    have hclL : CClosed G ((g.ws.take 0).reverse ++ g.a :: x :: Tx) := by simpa using hcl
    have hbL : total G ((g.ws.take 0).reverse ++ g.a :: x :: Tx) + (nf + (Bf (us ++ [vx]) + k)) <
        2 ^ 32 := by simp only [List.take_zero, List.reverse_nil, List.nil_append]; omega
    obtain ⟨r4, Mn, hrun4, h0', h41', h44', ⟨Dn, hvn⟩, hchn, hcln, hbn, -, hoAn, hdn, hbyn⟩ :=
      apLoop (B := Bf (us ++ [vx]) + k) hT hTp fi hinc hg (oA := oA) (iA := m.objects.size)
        (d := m.depth + 1) (by rw [hoA]) (by omega) hAbove nf 0 r3 m2 (fu + 2) (by omega) ⟨D2, hv2⟩
        hchL hclL hbL htag2 (by rw [hobj2, hoA]) hd2 gk (by rw [g7, f7, e7, hws])
        (by rw [g16, f16, e16])
    rw [show fu + 2 * nf + 3 = (fu + 2) + 2 * nf + 1 by omega, hrun4]
    have hcn : refs G (g.ws.reverse ++ g.a :: x :: Tx) g.a =
        refs G (g.a :: x :: Tx) g.a + g.ws.reverse.count g.a := by
      simp only [refs, List.count_append]; omega
    have hcntn : ScalarAt Mn g.a 4 ((k' + g.ws.reverse.count g.a) + 2) := by
      have hcA := hchn.obj g hg
      have := hcA.obj.scalarAt (by omega) (by have := hcA.size; omega) hcA.count
      rw [hcn, hk'] at this
      rwa [show k' + 2 + g.ws.reverse.count g.a = (k' + g.ws.reverse.count g.a) + 2 by omega] at this
    obtain ⟨m3, hcall3, hobjs3, -, -, hbytes3, -⟩ :=
      decCall_decr_frames hT fi hdec (by omega) heven hc0 hcntn
    rw [show fu + 2 = (fu + 1) + 1 by omega,
      apFdone_run (fu + 1) r4 Mn m3 (by rw [h0', g0, f0]; exact hx0) hcall3]
    let P : MemoryState → Prop := fun m₀' => GlobalsOK m₀' ∧ Extends m₀ m₀' ∧
      (∀ j (h1 : j < (us ++ [vx]).length) (h2 : j < (g.ws ++ [x]).length),
        RObj R m₀' (us ++ [vx])[j] (g.ws ++ [x])[j]) ∧
      m₀'.globalAt? ⟨UInt64.ofNat fp⟩ = some (R.cloSym f)
    have hpermA : (g.ws.reverse ++ g.a :: x :: Tx).Perm (g.a :: (g.ws.reverse ++ x :: Tx)) :=
      List.perm_middle
    have hcmn : CMem U P (g.a :: (g.ws.reverse ++ x :: Tx)) [] (Bf (us ++ [vx]) + k) Mn := by
      refine ⟨m₀2, Dn, G, hvn, hinv2, ⟨hgl2, hext2, hrel2, hglob2'⟩, hchn.perm hpermA,
        hcln.perm hpermA, ?_, fun _ h => by cases h⟩
      have := hpermA.length_eq
      simp only [total] at hbn ⊢; omega
    have hdecm := CMem.dec hT8 hT hT16 hTp fi hdec hfree hcmn (by omega)
    rw [hcall3] at hdecm
    rcases hdecm with ⟨op, hop⟩ | ⟨r, hr, -, hcm3⟩
    · cases hop
    cases hr
    obtain ⟨m₀3, D3, G3, hv3, hinv3, ⟨hgl3, hext3, hrel3, hglob3⟩, hch3, hcl3, hb3, -⟩ := hcm3
    have hpermB : (g.ws.reverse ++ x :: Tx).Perm (g.ws ++ x :: Tx) :=
      (List.reverse_perm g.ws).append_right _
    have hlive3 : LiveHolds m3 Ap.address.toNat (8 * (nf + 1)) := by
      refine ⟨oA, ?_, by rw [hoA], by simp [hoA], by simp [hoA], by simp [hoA]; omega⟩
      apply Array.mem_of_getElem? (i := m.objects.size)
      rw [hobjs3, Array.getElem?_map, hoAn, hdn, hoA]
      simp
    exact apCall_tailN hspec hPar fu m.depth hws hus hv3 hinv3 hgl3 hext3 hrel3 has (hch3.perm hpermB)
      (hcl3.perm hpermB) (by have := hpermB.length_eq; simp only [total] at hb3 ⊢; omega) hpre hlive3
      (hbytesA _ (fun b hb64 hbA => by
        rw [hbytes3 b hb64 (.inr (by omega)), hbyn b hb64 (by rw [hoA]; exact hbA)]))
      hglob3 (by simp [Regs.set, h44', g44, f44]) (by simp [Regs.set, h41', g41, f41])

/-- **`ApplySpecC` is monotone in the budget where the precondition holds**. -/
theorem ApplySpecC.mono_budget_pre {R : RtCtx} {Pg : IProg} {Bf Bf' : IVal → IVal → Nat}
    {Pre : IVal → IVal → Prop} (h : ApplySpecC R Pg call Bf Pre)
    (hle : ∀ vc vx, Pre vc vx → Bf vc vx ≤ Bf' vc vx) : ApplySpecC R Pg call Bf' Pre := by
  refine ⟨fun U G c x Tx vc vx k m m₀ D hv hinv hgl hrc hrx hc hx hch hcl hbud hpre => ?_⟩
  have hl := hle vc vx hpre
  refine (h.spec U G c x Tx vc vx (k + (Bf' vc vx - Bf vc vx)) m m₀ D hv hinv hgl hrc hrx hc hx hch
    hcl (by omega) hpre).mono ?_
  rintro r ⟨w, hcd, hfc, p, hr2, hplt, U', m₀', D', G', hv', hinv', hext, hrw, hch', hcl', hbud'⟩
  exact ⟨w, hcd, hfc, p, hr2, hplt, U', m₀', D', G', hv', hinv', hext, hrw, hch', hcl', by omega⟩

/-- `applySpecC_cloN` at every level of a knot whose `pg_apply_1` is `applyRCLit`. -/
theorem applySpecC_knot_cloN [OvfRt] {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) {fi : Nat}
    {fns : List (ByteArray × Nat × MFunc)} {s : ByteArray} {F : Nat}
    (hfns : fns.find? (fun q => q.1 == sym "pg_apply_1") = some (s, F, applyRCLit))
    {R : RtCtx} {Pg : IProg} {f : Name} {nf : Nat} (hnf : 0 < nf) (hnf' : nf + 1 < 65536)
    {Bf : List IVal → Nat} {Pre : List IVal → Prop}
    (har : R.arity f = nf + 1) (hPar : Pg.arity? f = some (nf + 1))
    (hspec : ∀ n, CloSpecNC R Pg (knotRC T fi fns n) f (nf + 1) Bf Pre) :
    ∀ n, ApplySpecC R Pg (knotRC T fi fns n) (cloBudget Bf)
      (fun vc vx => ∃ us, vc = .pap f us ∧ us.length = nf ∧ Pre (us ++ [vx])) := by
  have hs1 : sym "pg_apply_1" ≠ sym "pg_inc" := sym_ne (by decide)
  have hs2 : sym "pg_apply_1" ≠ sym "pg_dec" := sym_ne (by decide)
  have hs3 : sym "pg_apply_1" ≠ sym "pg_free" := sym_ne (by decide)
  have hs4 : sym "pg_apply_1" ≠ sym "pg_alloc" := sym_ne (by decide)
  intro n
  cases n with
  | zero => exact applySpecC_of_fail fun a m => ⟨none, knotRC_zero_fn hs1 hs2 hs3 hs4 a m⟩
  | succ n =>
    obtain ⟨hi, hde, hfr, -⟩ := knotRC_rt T fi fns n
    refine applySpecC_cloN hT8 hT hT16 hTp fi hi hde hfr (F := F) (fun a m => ?_) hnf hnf' har hPar
      (hspec n)
    show rcLim T fi [] _ (sym "pg_apply_1") a m = _
    rw [rcLim_other hs1 hs2 hs3 hs4]
    simp only [hfns]

/-- **Two specifications of `pg_apply_1` combine**: for closures satisfying either precondition,
    at the larger budget (e.g. `applySpecC_knot_clo1_all` with `applySpecC_knot_cloN`). -/
theorem ApplySpecC.or {R : RtCtx} {Pg : IProg} {Bf₁ Bf₂ : IVal → IVal → Nat}
    {Pre₁ Pre₂ : IVal → IVal → Prop} (h₁ : ApplySpecC R Pg call Bf₁ Pre₁)
    (h₂ : ApplySpecC R Pg call Bf₂ Pre₂) :
    ApplySpecC R Pg call (fun vc vx => max (Bf₁ vc vx) (Bf₂ vc vx))
      (fun vc vx => Pre₁ vc vx ∨ Pre₂ vc vx) := by
  refine ⟨fun U G c x Tx vc vx k m m₀ D hv hinv hgl hrc hrx hc hx hch hcl hbud hpre => ?_⟩
  rcases hpre with hp | hp
  · exact (h₁.mono_budget fun vc vx => Nat.le_max_left _ _).spec U G c x Tx vc vx k m m₀ D hv hinv
      hgl hrc hrx hc hx hch hcl hbud hp
  · exact (h₂.mono_budget fun vc vx => Nat.le_max_right _ _).spec U G c x Tx vc vx k m m₀ D hv hinv
      hgl hrc hrx hc hx hch hcl hbud hp


/-! ## The release paths of the partial path (groundwork) -/

set_option maxHeartbeats 4000000 in
/-- The block `ps`: the loop counter `0`, to `pl`. -/
theorem apPs_enter (f : Nat) (regs : Regs) (m : MemoryState) :
    ∃ regs', regs' "x0" = regs "x0" ∧ regs' "o20" = regs "o20" ∧ regs' "v44" = regs "v44" ∧
      regs' "v7" = regs "v7" ∧ regs' "a16" = regs "a16" ∧
      regs' "k30" = some (.int 64 (.val (BitVec.ofNat 64 0))) ∧
      runFrom T call applyRCLit.blocks (f + 1) apPs.ops.toList apPs.term regs m =
        runFrom T call applyRCLit.blocks f apPl.ops.toList apPl.term regs' m := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  rotate_left 7
  · simp (maxSteps := 2000000) [apEntry, apPartial, apPu, apPs, apPl, apPlb, apPdone, apFull, apFu,
      apFs, apFl, apPlb, apFdone, apCall, applyRCLit, runFrom, execOps, execOp, regs_set_apply,
      Regs.int, blockOf, bindInto, Id.run]
    rfl
  all_goals simp [regs_set_apply]

set_option maxHeartbeats 4000000 in
/-- The block `pl` at the end of the loop (`k = nf`): to `pdone`. -/
theorem apPl_exit (f : Nat) (regs : Regs) (m : MemoryState) {nf : Nat} (hnf : nf < 65536)
    (hr : regs "k30" = some (.int 64 (.val (BitVec.ofNat 64 nf))))
    (h7 : regs "v7" = some (.int 64 (.val (BitVec.ofNat 64 nf)))) :
    ∃ regs', regs' "x0" = regs "x0" ∧ regs' "o20" = regs "o20" ∧ regs' "v44" = regs "v44" ∧
      runFrom T call applyRCLit.blocks (f + 1) apPl.ops.toList apPl.term regs m =
        runFrom T call applyRCLit.blocks f apPdone.ops.toList apPdone.term regs' m := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  rotate_left 4
  · simp (maxSteps := 2000000) [apEntry, apPartial, apPu, apPs, apPl, apPlb, apPdone, apFull, apFu,
      apFs, apFl, apPlb, apFdone, apCall, applyRCLit, runFrom, execOps, execOp, regs_set_apply,
      Regs.int, blockOf, bindInto, Id.run, LLVM.Int.icmp, LLVM.IntPred.eval, LLVM.IntPred.fromNat,
      hr, h7, ofNat64_ult' hnf hnf]
    rfl
  all_goals simp [regs_set_apply]

set_option maxHeartbeats 4000000 in
/-- **An iteration of the loop `pl`/`plb`** (`k < nf`): the captured word `k` of the closure is
    loaded and `pg_inc` called on it; the counter becomes `k + 1`. -/
theorem apPl_step {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (f : Nat)
    (regs : Regs) (m m' : MemoryState) {c k nf w : Nat} (hc : c + 24 + 8 * nf < 2 ^ 64)
    (hk : k < nf) (hnf : nf < 65536)
    (hr : regs "k30" = some (.int 64 (.val (BitVec.ofNat 64 k))))
    (h7 : regs "v7" = some (.int 64 (.val (BitVec.ofNat 64 nf))))
    (h16 : regs "a16" = some (.addr (.val (ptrAt (c + 24)))))
    (hw : PtrAt m (c + 24 + 8 * k) w) {rv : RuntimeValue}
    (hinc : call (sym "pg_inc") #[.addr (.val ⟨UInt64.ofNat w⟩)] m = .ok (m', #[rv])) :
    ∃ regs', regs' "x0" = regs "x0" ∧ regs' "o20" = regs "o20" ∧ regs' "v44" = regs "v44" ∧
      regs' "v7" = regs "v7" ∧ regs' "a16" = regs "a16" ∧
      regs' "k30" = some (.int 64 (.val (BitVec.ofNat 64 (k + 1)))) ∧
      runFrom T call applyRCLit.blocks (f + 2) apPl.ops.toList apPl.term regs m =
        runFrom T call applyRCLit.blocks f apPl.ops.toList apPl.term regs' m' := by
  have hld := llvmLoad_ptr_of_wordAt hw (by omega) hTp
  have hm8 : BitVec.ofNat 64 k * BitVec.ofNat 64 8 = BitVec.ofNat 64 (8 * k) := ofNat64_mul8' (by omega)
  have hti : (BitVec.ofNat 64 (8 * k)).toInt = ((8 * k : Nat) : Int) := by
    rw [BitVec.toInt_eq_toNat_of_lt (by simp; omega)]
    simp; omega
  have hptr : ({ address := (UInt64.ofInt ↑(ptrAt (c + 24)).address.toNat +
      UInt64.ofInt 8 * UInt64.ofInt ↑k) } : Pointer) = ptrAt (c + 24 + 8 * k) := by
    rw [ptrAt_address (by omega), uint64_ofInt_nat, uint64_ofInt_nat,
      show UInt64.ofInt 8 = 8 from rfl]
    simp only [ptrAt, Pointer.mk.injEq]
    apply UInt64.toNat_inj.mp
    simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat']
    rw [show UInt64.toNat 8 = 8 from rfl]
    omega
  have hld2 : m.llvmLoad { address := (UInt64.ofInt ↑(ptrAt (c + 24)).address.toNat +
      UInt64.ofInt 8 * UInt64.ofInt ↑k) } (T .ptr) = .ok (.addr (.val ⟨UInt64.ofNat w⟩)) := by
    rw [hptr]; exact hld
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  rotate_left 7
  · simp (maxSteps := 2000000) [apEntry, apPartial, apPu, apPs, apPl, apPlb, apPdone, apFull, apFu,
      apFs, apFl, apPlb, apFdone, apCall, applyRCLit, runFrom, execOps, execOp, regs_set_apply,
      Regs.int, binopSem, blockOf, bindInto, Id.run, LLVM.Int.icmp, LLVM.IntPred.eval,
      LLVM.IntPred.fromNat, LLVM.Int.mul, LLVM.Int.add, hr, h7, h16, ofNat64_ult' (by omega : k < 65536) hnf,
      (show decide (k < nf) = true by simp; omega), hm8, hti, hld2, hinc,
      ofNat64_add1' (by omega : k < 65536)]
    rfl
  all_goals simp [regs_set_apply]


set_option maxHeartbeats 4000000 in
/-- The block `pu`: `pg_free` on the closure, then the return of the new closure `o20`. -/
theorem apPu_run (f : Nat) (regs : Regs) (m m' : MemoryState) {v r o : RuntimeValue}
    (h0 : regs "x0" = some v) (h20 : regs "o20" = some o)
    (hfr : call (sym "pg_free") #[v] m = .ok (m', #[r])) :
    runFrom T call applyRCLit.blocks (f + 1) apPu.ops.toList apPu.term regs m = .ok (o, m') := by
  simp (maxSteps := 2000000) [apPu, applyRCLit, runFrom, execOps, execOp, blockOf, h0, hfr,
    regs_set_apply, h20]

set_option maxHeartbeats 4000000 in
/-- The block `pdone`: `pg_dec` on the closure, then the return of the new closure `o20`. -/
theorem apPdone_run (f : Nat) (regs : Regs) (m m' : MemoryState) {v r o : RuntimeValue}
    (h0 : regs "x0" = some v) (h20 : regs "o20" = some o)
    (hd : call (sym "pg_dec") #[v] m = .ok (m', #[r])) :
    runFrom T call applyRCLit.blocks (f + 1) apPdone.ops.toList apPdone.term regs m = .ok (o, m') := by
  simp (maxSteps := 2000000) [apPdone, applyRCLit, runFrom, execOps, execOp, blockOf, h0, hd,
    regs_set_apply, h20]

/-- **The increment loop of `pg_apply_1`'s shared partial path**: from iteration `k` with `j`
    iterations left, `pg_inc` on the captured words `k … nf − 1` of the closure `g`, then `fdone`;
    the references of the captured words are added to those held outside, the view is kept, and
    an object `iA` above the universe that the calls' frames do not kill (frame other than
    `d + 1`, such as the new closure, of frame `none`) stays live with its bytes. -/
theorem apLoopP {sg : IntegerType.Signedness} (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hinc : ∀ args m, call (sym "pg_inc") args m = runFuncCFG T call (fi + 4) incFnLit args m)
    {U G : List CEnt} {m₀ : MemoryState} {g : CEnt} (hg : g ∈ G) {Tk0 : List Nat} {B d iA : Nat}
    {oA : MemoryObject} (hfA : oA.frame ≠ some (d + 1)) (hnf : g.ws.length < 65536)
    (hAbove : ∀ e ∈ U, e.a + 4 ≤ oA.base.toNat) :
    ∀ (j k : Nat) (regs : Regs) (Mk : MemoryState) (f : Nat), k + j = g.ws.length →
      (∃ D, CountViewD (U.map CEnt.a) D m₀ Mk) →
      CHeap U Mk G ((g.ws.take k).reverse ++ Tk0) → CClosed G ((g.ws.take k).reverse ++ Tk0) →
      total G ((g.ws.take k).reverse ++ Tk0) + (j + B) < 2 ^ 32 →
      BytesVal Mk (g.a + 7) 1 245 →
      Mk.objects[iA]? = some oA → Mk.depth = d →
      regs "k30" = some (.int 64 (.val (BitVec.ofNat 64 k))) →
      regs "v7" = some (.int 64 (.val (BitVec.ofNat 64 g.ws.length))) →
      regs "a16" = some (.addr (.val (ptrAt (g.a + 24)))) →
      ∃ regs' Mn, runFrom T call applyRCLit.blocks (f + 2 * j + 1) apPl.ops.toList apPl.term regs Mk =
          runFrom T call applyRCLit.blocks f apPdone.ops.toList apPdone.term regs' Mn ∧
        regs' "x0" = regs "x0" ∧ regs' "o20" = regs "o20" ∧ regs' "v44" = regs "v44" ∧
        (∃ D, CountViewD (U.map CEnt.a) D m₀ Mn) ∧
        CHeap U Mn G (g.ws.reverse ++ Tk0) ∧ CClosed G (g.ws.reverse ++ Tk0) ∧
        total G (g.ws.reverse ++ Tk0) + B < 2 ^ 32 ∧ BytesVal Mn (g.a + 7) 1 245 ∧
        Mn.objects[iA]? = some oA ∧ Mn.depth = d ∧
        (∀ b, b < 2 ^ 64 → oA.base.toNat ≤ b → Mn.byte (UInt64.ofNat b) = Mk.byte (UInt64.ofNat b)) ∧
        DFrame G Mk Mn
  | 0, k, regs, Mk, f, hkj, hv, hch, hcl, hb, htag, hoA, hd, hk, h7, h16 => by
    obtain rfl : k = g.ws.length := by omega
    rw [List.take_of_length_le (Nat.le_refl _)] at hch hcl hb
    obtain ⟨regs', e0, e41, e44, hrun⟩ := apPl_exit (T := T) (call := call) f regs Mk hnf hk h7
    exact ⟨regs', Mk, by rw [Nat.mul_zero, Nat.add_zero]; exact hrun, e0, e41, e44, hv, hch, hcl,
      by omega, htag, hoA, hd, fun _ _ _ => rfl, DFrame.refl G Mk⟩
  | j + 1, k, regs, Mk, f, hkj, ⟨D, hv⟩, hch, hcl, hb, htag, hoA, hd, hk, h7, h16 => by
    have hkl : k < g.ws.length := by omega
    have hgU := hch.sub g hg
    have hcc := (hch.obj g hg).cClo_of_tag htag
    have hgs := hcc.size
    have hglt := hcc.lt
    have hfld := hcc.fields k hkl
    have hw : PtrAt Mk (g.a + 24 + 8 * k) g.ws[k] := by
      have h8 := hcc.obj.scalarAt (b := g.a + 24 + 8 * k) (k := 8) (by omega) (by omega)
        (by unfold cloObjOff at hfld; rwa [show g.a + (24 + 8 * k) = g.a + 24 + 8 * k by omega] at hfld)
      exact h8
    have hwlt : g.ws[k] < 2 ^ 64 := by have := hfld.1; simpa using this
    have hp : g.ws[k] % 2 = 1 ∨ g.ws[k] ∈ ((g.ws.take k).reverse ++ Tk0) ++ G.flatMap CEnt.ws :=
      .inr (List.mem_append_right _ (List.mem_flatMap.mpr ⟨g, hg, List.getElem_mem hkl⟩))
    obtain ⟨Mk', hrun, hch', hfr, hobj', hd', hby'⟩ :=
      incCall_frames hT fi hinc hch hcl hp (by omega) hwlt
    obtain ⟨D', hv'⟩ := hv.ofDFrame hfr fun e he => List.mem_map.mpr ⟨e, hch.sub e he, rfl⟩
    have hpG : g.ws[k] % 2 = 1 ∨ g.ws[k] ∈ G.map CEnt.a :=
      hcl _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨g, hg, List.getElem_mem hkl⟩))
    -- bytes away from the count words are kept
    have hkeep : ∀ b, b < 2 ^ 64 → (∀ e ∈ U, b < e.a ∨ e.a + 4 ≤ b) →
        Mk'.byte (UInt64.ofNat b) = Mk.byte (UInt64.ofNat b) := by
      intro b hb64 hbU
      apply hby' b hb64
      rcases hpG with hodd | hmem
      · exact .inl hodd
      · obtain ⟨e, he, hea⟩ := List.mem_map.mp hmem
        rw [← hea]; exact .inr (hbU e (hch.sub e he))
    have hgav : ∀ b, g.a + 6 ≤ b → b < g.a + g.s → ∀ e ∈ U, b < e.a ∨ e.a + 4 ≤ b := by
      intro b h1 h2 e he
      have := hch.udisj.rcAvoid hgU (b := b) (k := 1) h1 (by omega) e.a (List.mem_map.mpr ⟨e, he, rfl⟩)
      omega
    have htag' : BytesVal Mk' (g.a + 7) 1 245 :=
      htag.congr fun i hi => hkeep _ (by omega) (hgav _ (by omega) (by simp at hi; omega))
    have hoA' : Mk'.objects[iA]? = some oA := by
      rw [hobj', Array.getElem?_map, hoA, hd]; simp [hfA]
    obtain ⟨regs1, f0, f41, f44, f7, f16, fk, hstep⟩ :=
      apPl_step (T := T) hTp (f + 2 * j + 1) regs Mk Mk' (c := g.a) (by omega) hkl hnf hk h7 h16 hw hrun
    have hch1 : CHeap U Mk' G ((g.ws.take (k + 1)).reverse ++ Tk0) := by
      rw [take_succ_reverse hkl]; exact hch'
    have hcl1 : CClosed G ((g.ws.take (k + 1)).reverse ++ Tk0) := by
      rw [take_succ_reverse hkl]; exact hcl.cons hpG
    have hb1 : total G ((g.ws.take (k + 1)).reverse ++ Tk0) + (j + B) < 2 ^ 32 := by
      rw [take_succ_reverse hkl]
      simp only [total, List.cons_append, List.length_cons, List.length_append] at hb ⊢; omega
    obtain ⟨regs', Mn, hrun', e0, e41, e44, hvn, hchn, hcln, hbn, htagn, hoAn, hdn, hbyn, hfrn⟩ :=
      apLoopP hT hTp fi hinc hg hfA hnf hAbove j (k + 1) regs1 Mk' f (by omega) ⟨D', hv'⟩ hch1 hcl1 hb1
        htag' hoA' (by rw [hd', hd]) fk (by rw [f7]; exact h7) (by rw [f16]; exact h16)
    refine ⟨regs', Mn, ?_, by rw [e0, f0], by rw [e41, f41], by rw [e44, f44], hvn, hchn, hcln, hbn,
      htagn, hoAn, hdn, fun b hb64 hbA => ?_, hfr.trans hfrn (fun e he => he)⟩
    · rw [show f + 2 * (j + 1) + 1 = (f + 2 * j + 1) + 2 by omega, hstep]; exact hrun'
    · rw [hbyn b hb64 hbA, hkeep b hb64 fun e he => .inr (by have := hAbove e he; omega)]


/-! ## The block `partial` (groundwork) -/

theorem trunc16_ofNat {n : Nat} (hn : n < 65536) (h : 64 > 16) :
    (LLVM.Int.val (BitVec.ofNat 64 n)).trunc 16 false false h = LLVM.Int.val (BitVec.ofNat 16 n) := by
  simp only [LLVM.Int.trunc, Id.run, Bool.false_and, Bool.false_eq_true, ite_false]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp <;> omega

set_option maxHeartbeats 4000000 in
/-- **The block `partial`** for a unique closure (`v15 = 1`): a new closure of `nf + 1` captured
    words (`pg_alloc`), the old closure's `8 * nf + 24` bytes copied into it, its header word, its
    number of captured arguments `nf + 1`, and the argument stored after the copied words; to
    `pu`. The header word is the one the block computes (`c21 ||| (v19 <<< 32)`). -/
theorem apPartial_runu (c nf : Nat) (hnf' : nf + 1 < 65536)
    (m m1 m2 m3 m4 m5 : MemoryState) (f : Nat) (regs : Regs)
    (hr0 : regs "x0" = some (.addr (.val ⟨UInt64.ofNat c⟩)))
    {xv : RuntimeValue} (hr1 : regs "x1" = some xv)
    (h9 : regs "c9" = some (.int 64 (.val (BitVec.ofNat 64 8))))
    (h10 : regs "v10" = some (.int 64 (.val (BitVec.ofNat 64 (nf + 1)))))
    (h12 : regs "v12" = some (.int 64 (.val (BitVec.ofNat 64 (8 * nf)))))
    (h15 : regs "v15" = some (.int 1 (.val 1#1)))
    {P : Pointer} (hP : P.address.toNat + 8 * nf + 32 < 2 ^ 64)
    (hal : call (sym "pg_alloc") #[.int 64 (.val (BitVec.ofNat 64 (8 * nf + 32)))] m =
      .ok (m1, #[.addr (.val P)]))
    (hcp : m1.memcpy P ⟨UInt64.ofNat c⟩ (8 * nf + 24) = .ok m2)
    (hst1 : m2.llvmStore P (.int 64 ((LLVM.Int.val 17654110539292344321#64).or
      ((LLVM.Int.val (BitVec.ofNat 64 (8 * nf + 32))).shl (LLVM.Int.val 32#64)))) = .ok m3)
    (hst2 : m3.llvmStore (ptrAt (P.address.toNat + 18)) (.int 16 (.val (BitVec.ofNat 16 (nf + 1)))) =
      .ok m4)
    (hst3 : m4.llvmStore (ptrAt (P.address.toNat + (8 * nf + 24))) xv = .ok m5) :
    ∃ regs', regs' "x0" = regs "x0" ∧ regs' "o20" = some (.addr (.val P)) ∧ regs' "v7" = regs "v7" ∧
      regs' "a16" = regs "a16" ∧
      runFrom T call applyRCLit.blocks (f + 1) apPartial.ops.toList apPartial.term regs m =
        runFrom T call applyRCLit.blocks f apPu.ops.toList apPu.term regs' m5 := by
  have hm8 : BitVec.ofNat 64 (8 * nf) + BitVec.ofNat 64 24 = BitVec.ofNat 64 (8 * nf + 24) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add] <;> omega
  have hm32 : BitVec.ofNat 64 (8 * nf + 24) + BitVec.ofNat 64 8 = BitVec.ofNat 64 (8 * nf + 32) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add] <;> omega
  have hmod : (8 * nf + 24) % 18446744073709551616 = 8 * nf + 24 := Nat.mod_eq_of_lt (by omega)
  have htr := trunc16_ofNat (n := nf + 1) hnf'
  have hti : (BitVec.ofNat 64 (8 * nf + 24)).toInt = ((8 * nf + 24 : Nat) : Int) := by
    rw [BitVec.toInt_eq_toNat_of_lt (by simp; omega)]
    simp; omega
  have hgd : ({ address := (UInt64.ofInt ↑P.address.toNat + UInt64.ofInt (BitVec.ofNat 64 (8 * nf + 24)).toInt) } :
      Pointer) = ptrAt (P.address.toNat + (8 * nf + 24)) := by
    rw [hti, uint64_ofInt_nat, uint64_ofInt_nat]
    simp only [ptrAt, Pointer.mk.injEq]
    apply UInt64.toNat_inj.mp
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat']
    omega
  have hst3' : m4.llvmStore
      { address := (UInt64.ofInt ↑P.address.toNat + UInt64.ofInt (BitVec.ofNat 64 (8 * nf + 24)).toInt) } xv =
      .ok m5 := by rw [hgd]; exact hst3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  rotate_left 5
  · simp (maxSteps := 2000000) [apEntry, apPartial, apPu, apPs, apPl, apPlb, apPdone, apFull, apFu,
      apFs, apFl, apFlb, apFdone, apCall, applyRCLit, runFrom, execOps, execOp, regs_set_apply,
      Regs.int, binopSem, castSem, blockOf, bindInto, Id.run, LLVM.Int.add, hr0, hr1, h9, h10, h12, h15,
      hm8, hm32, hal, gepSem_lit, hmod, hcp, hst1, htr, hst2, hst3']
    rfl
  all_goals simp [regs_set_apply]

set_option maxHeartbeats 4000000 in
/-- The block `partial` for a shared closure (`v15 ≠ 1`): as `apPartial_runu`, to `ps`. -/
theorem apPartial_runs (c nf : Nat) (hnf' : nf + 1 < 65536)
    (m m1 m2 m3 m4 m5 : MemoryState) (f : Nat) (regs : Regs)
    (hr0 : regs "x0" = some (.addr (.val ⟨UInt64.ofNat c⟩)))
    {xv : RuntimeValue} (hr1 : regs "x1" = some xv)
    (h9 : regs "c9" = some (.int 64 (.val (BitVec.ofNat 64 8))))
    (h10 : regs "v10" = some (.int 64 (.val (BitVec.ofNat 64 (nf + 1)))))
    (h12 : regs "v12" = some (.int 64 (.val (BitVec.ofNat 64 (8 * nf)))))
    {b : BitVec 1} (h15 : regs "v15" = some (.int 1 (.val b))) (hb : b ≠ 1#1)
    {P : Pointer} (hP : P.address.toNat + 8 * nf + 32 < 2 ^ 64)
    (hal : call (sym "pg_alloc") #[.int 64 (.val (BitVec.ofNat 64 (8 * nf + 32)))] m =
      .ok (m1, #[.addr (.val P)]))
    (hcp : m1.memcpy P ⟨UInt64.ofNat c⟩ (8 * nf + 24) = .ok m2)
    (hst1 : m2.llvmStore P (.int 64 ((LLVM.Int.val 17654110539292344321#64).or
      ((LLVM.Int.val (BitVec.ofNat 64 (8 * nf + 32))).shl (LLVM.Int.val 32#64)))) = .ok m3)
    (hst2 : m3.llvmStore (ptrAt (P.address.toNat + 18)) (.int 16 (.val (BitVec.ofNat 16 (nf + 1)))) =
      .ok m4)
    (hst3 : m4.llvmStore (ptrAt (P.address.toNat + (8 * nf + 24))) xv = .ok m5) :
    ∃ regs', regs' "x0" = regs "x0" ∧ regs' "o20" = some (.addr (.val P)) ∧ regs' "v7" = regs "v7" ∧
      regs' "a16" = regs "a16" ∧
      runFrom T call applyRCLit.blocks (f + 1) apPartial.ops.toList apPartial.term regs m =
        runFrom T call applyRCLit.blocks f apPs.ops.toList apPs.term regs' m5 := by
  have hm8 : BitVec.ofNat 64 (8 * nf) + BitVec.ofNat 64 24 = BitVec.ofNat 64 (8 * nf + 24) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add] <;> omega
  have hm32 : BitVec.ofNat 64 (8 * nf + 24) + BitVec.ofNat 64 8 = BitVec.ofNat 64 (8 * nf + 32) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add] <;> omega
  have hmod : (8 * nf + 24) % 18446744073709551616 = 8 * nf + 24 := Nat.mod_eq_of_lt (by omega)
  have htr := trunc16_ofNat (n := nf + 1) hnf'
  have hti : (BitVec.ofNat 64 (8 * nf + 24)).toInt = ((8 * nf + 24 : Nat) : Int) := by
    rw [BitVec.toInt_eq_toNat_of_lt (by simp; omega)]
    simp; omega
  have hgd : ({ address := (UInt64.ofInt ↑P.address.toNat + UInt64.ofInt (BitVec.ofNat 64 (8 * nf + 24)).toInt) } :
      Pointer) = ptrAt (P.address.toNat + (8 * nf + 24)) := by
    rw [hti, uint64_ofInt_nat, uint64_ofInt_nat]
    simp only [ptrAt, Pointer.mk.injEq]
    apply UInt64.toNat_inj.mp
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat']
    omega
  have hst3' : m4.llvmStore
      { address := (UInt64.ofInt ↑P.address.toNat + UInt64.ofInt (BitVec.ofNat 64 (8 * nf + 24)).toInt) } xv =
      .ok m5 := by rw [hgd]; exact hst3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  rotate_left 5
  · simp (maxSteps := 2000000) [apEntry, apPartial, apPu, apPs, apPl, apPlb, apPdone, apFull, apFu,
      apFs, apFl, apFlb, apFdone, apCall, applyRCLit, runFrom, execOps, execOp, regs_set_apply,
      Regs.int, binopSem, castSem, blockOf, bindInto, Id.run, LLVM.Int.add, hr0, hr1, h9, h10, h12, h15, hb,
      hm8, hm32, hal, gepSem_lit, hmod, hcp, hst1, htr, hst2, hst3']
    rfl
  all_goals simp [regs_set_apply]

/-- **The header word the block `partial` computes** is the counted header word of a closure of
    size `s` (count 1, `m_cs_sz = s`, tag 245): the `or` of fields in disjoint bits. -/
theorem partialHdr_eq {s : Nat} (hs : s < 2 ^ 16) :
    (LLVM.Int.val 17654110539292344321#64).or ((LLVM.Int.val (BitVec.ofNat 64 s)).shl (LLVM.Int.val 32#64)) =
      LLVM.Int.val (BitVec.ofNat 64 (RC.initWord cloTag 0 s)) := by
  have h64 : ¬ (32#64 ≥ ((64 : Nat) : BitVec 64)) := by decide
  simp only [LLVM.Int.or, LLVM.Int.shl, Id.run, h64, ite_false, Bool.false_eq_true, false_and]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft]
  have hlt : RC.initWord cloTag 0 s < 2 ^ 64 := by
    simp only [RC.initWord, headerWord, cloTag, if_pos hs]; omega
  have hs32 : s <<< 32 < 2 ^ 64 := by rw [Nat.shiftLeft_eq]; omega
  have hw : RC.initWord cloTag 0 s = (((245 <<< 24) <<< 32) ||| (s <<< 32)) ||| 1 := by
    rw [← Nat.shiftLeft_or_distrib, ← Nat.shiftLeft_add_eq_or_of_lt (show s < 2 ^ 24 by omega),
      ← Nat.shiftLeft_add_eq_or_of_lt (show 1 < 2 ^ 32 by decide)]
    simp only [RC.initWord, headerWord, cloTag, if_pos hs, Nat.shiftLeft_eq]
    omega
  have hc : (17654110539292344321 : Nat) = ((245 <<< 24) <<< 32) ||| 1 := by decide
  simp only [BitVec.toNat_ofNat, show (32#64).toNat = 32 from rfl]
  rw [Nat.mod_eq_of_lt (show s < 2 ^ 64 by omega), Nat.mod_eq_of_lt hs32, Nat.mod_eq_of_lt hlt, hw,
    show (17654110539292344321 : Nat) % 2 ^ 64 = 17654110539292344321 by decide, hc]
  rw [Nat.or_assoc, Nat.or_comm 1, ← Nat.or_assoc]
/-! ## A copy on the memory and on its view without clean bytes (groundwork) -/

/-- A `b8` load reads only the byte and the liveness: two memories that agree on the byte and
    allow the access load the same value. -/
theorem llvmLoad_b8_congr {m m₀ : MemoryState} {p : Pointer} (hb : m.byte p.address = m₀.byte p.address)
    (hc : m.checkAccess p ((8 / 8 : Nat).toUInt64) = .ok ())
    (hc₀ : m₀.checkAccess p ((8 / 8 : Nat).toUInt64) = .ok ()) :
    m.llvmLoad p byte8Type = m₀.llvmLoad p byte8Type := by
  unfold MemoryState.llvmLoad
  by_cases hnull : p = .null
  · simp [hnull]
  simp only [hnull, ite_false]
  have hty : byte8Type.val = .byteType ⟨8⟩ := rfl
  rw [hty]
  simp only [MemoryState.loadByte, Nat.reduceMod, ne_eq, not_true_eq_false, ite_false]
  unfold MemoryState.loadPoison MemoryState.load
  rw [hc, hc₀]
  have e1 : (⟨Array.ofFn fun i : Fin ((8 / 8 : Nat).toUInt64).toNat =>
      (m.byte (p.address + i.val.toUInt64)).value⟩ : ByteArray) =
      ⟨Array.ofFn fun i : Fin ((8 / 8 : Nat).toUInt64).toNat =>
      (m₀.byte (p.address + i.val.toUInt64)).value⟩ := by
    congr 1; apply Array.ext
    · simp
    · intro i h1 h2
      have : i = 0 := by simpa using h1
      subst this; simp [hb]
  have e2 : (⟨Array.ofFn fun i : Fin ((8 / 8 : Nat).toUInt64).toNat =>
      (m.byte (p.address + i.val.toUInt64)).poison⟩ : ByteArray) =
      ⟨Array.ofFn fun i : Fin ((8 / 8 : Nat).toUInt64).toNat =>
      (m₀.byte (p.address + i.val.toUInt64)).poison⟩ := by
    congr 1; apply Array.ext
    · simp
    · intro i h1 h2
      have : i = 0 := by simpa using h1
      subst this; simp [hb]
  simp only [Interp.bind_ok, e1, e2]

/-- **A copy on the memory and on its view, source bytes allowed to differ**: as `memcpy_view`
    (as `copyLoop`), but a source byte may lie in a counted header of `C` (where memory and view
    differ) when its destination lies in a counted header of `C'`; bytes need not be clean. -/
theorem copyLoop_viewG {C C' D : List Nat} (hCC : ∀ c ∈ C, c ∈ C') (dst src : Pointer) :
    ∀ (l : List Nat) {m₀ m m' : MemoryState}, CountViewD C' D m₀ m →
      (∀ i ∈ l, (∀ c ∈ C, src.address.toNat + i < c ∨ c + 6 ≤ src.address.toNat + i) →
        m.byte (UInt64.ofNat (src.address.toNat + i)) = m₀.byte (UInt64.ofNat (src.address.toNat + i))) →
      copyLoop dst src l m = .ok m' → l.Nodup →
      (∀ i ∈ l, dst.address.toNat + i < 2 ^ 64 ∧ src.address.toNat + i < 2 ^ 64) →
      (∀ i ∈ l, ∀ j ∈ l, src.address.toNat + i ≠ dst.address.toNat + j) →
      (∀ i ∈ l, LiveHolds m₀ (dst.address.toNat + i) 1 ∧ LiveHolds m₀ (src.address.toNat + i) 1 ∧
        LiveHolds m (src.address.toNat + i) 1 ∧
        dst.address.toNat + i ≠ 0 ∧ src.address.toNat + i ≠ 0) →
      (∀ i ∈ l, (∀ c ∈ C, src.address.toNat + i < c ∨ c + 6 ≤ src.address.toNat + i) ∨
        ¬ (∀ c ∈ C', dst.address.toNat + i < c ∨ c + 6 ≤ dst.address.toNat + i)) →
      ∃ m₀', copyLoop dst src l m₀ = .ok m₀' ∧ CountViewD C' D m₀' m'
  | [], m₀, m, m', hv, _, h, _, _, _, _, _ => by
    simp only [copyLoop, Interp.ok.injEq] at h; subst h
    exact ⟨m₀, rfl, hv⟩
  | i :: is, m₀, m, m', hv, hsrc, h, hnd, hlt, hdisj, hlive, hcase => by
    simp only [copyLoop] at h
    obtain ⟨v, hld, h1⟩ := Interp.bind_eq_ok h
    obtain ⟨m1, hs, h2⟩ := Interp.bind_eq_ok h1
    obtain ⟨hd₀, hs₀, hsm, hd0, hs0⟩ := hlive i (by simp)
    obtain ⟨hi1, hi2⟩ := hlt i (by simp)
    have hsi : src.addBytes i = ptrAt (src.address.toNat + i) := addBytes_eq_ptrAt src i
    have hdi : dst.addBytes i = ptrAt (dst.address.toNat + i) := addBytes_eq_ptrAt dst i
    obtain ⟨b₀, hld₀⟩ := llvmLoad_b8_ok hs₀ hs0
    obtain ⟨vb, rfl⟩ := llvmLoad_b8_shape hld
    -- the view's step
    have hcase' := hcase i (by simp)
    obtain ⟨m₀1, hs₀1⟩ := llvmStore_b8_ok hd₀ hd0 b₀
    rw [hsi] at hld
    rw [hdi] at hs
    have hpd : (ptrAt (dst.address.toNat + i)).address.toNat = dst.address.toNat + i := ptrAt_address hi1
    have hps : (ptrAt (src.address.toNat + i)).address.toNat = src.address.toNat + i := ptrAt_address hi2
    have hsb : ∀ b' : Data.LLVM.Byte 8, storeBytes (.byte 8 b') = 1 := fun _ => rfl
    -- the bytes written agree when the source byte agrees
    have heqv : (∀ c ∈ C, src.address.toNat + i < c ∨ c + 6 ≤ src.address.toNat + i) → vb = b₀ := by
      intro havoid
      have hb := hsrc i (by simp) havoid
      have hcg := llvmLoad_b8_congr (m := m) (m₀ := m₀) (p := ptrAt (src.address.toNat + i))
        (by rw [ptrAt]; exact hb) (hsm.checkAccess (by decide)) (hs₀.checkAccess (by decide))
      rw [hld, hld₀] at hcg
      cases hcg; rfl
    obtain ⟨ho1, hg1, -, -⟩ := MemoryState.llvmStore_objects hs
    obtain ⟨ho₀1, hg₀1, -, -⟩ := MemoryState.llvmStore_objects hs₀1
    have hv1 : CountViewD C' D m₀1 m1 := by
      refine ⟨by rw [ho1, ho₀1, hv.size], fun j hj => ?_, by rw [hg1, hg₀1, hv.globals], fun b hb hC => ?_⟩
      · have hj' : j < m₀.objects.size := by rw [← ho₀1]; exact hj
        have := hv.objects j hj'
        simp only [ho1, ho₀1]
        exact this
      · by_cases hbd : b = dst.address.toNat + i
        · subst hbd
          rcases hcase' with havoid | hin
          · have e1 := llvmStore_b8_byte hs
            have e2 := llvmStore_b8_byte hs₀1
            rw [heqv havoid] at e1
            simp only [ptrAt] at e1 e2
            rw [e1, e2]
          · exact absurd hC hin
        · rw [llvmStore_byte_other hs₀1 hb (by rw [hpd, hsb]; omega) (by rw [hpd, hsb]; omega),
            llvmStore_byte_other hs hb (by rw [hpd, hsb]; omega) (by rw [hpd, hsb]; omega),
            hv.bytes b hb hC]
    have hnd' := List.nodup_cons.mp hnd
    obtain ⟨m₀', hcl₀, hv'⟩ := copyLoop_viewG hCC dst src is hv1
      (fun j hj havoid => by
        have hne := hdisj j (by simp [hj]) i (by simp)
        have hj2 := (hlt j (by simp [hj])).2
        rw [llvmStore_byte_other hs hj2 (by rw [hpd, hsb]; omega) (by rw [hpd, hsb]; omega),
          llvmStore_byte_other hs₀1 hj2 (by rw [hpd, hsb]; omega) (by rw [hpd, hsb]; omega)]
        exact hsrc j (by simp [hj]) havoid)
      h2 hnd'.2 (fun j hj => hlt j (by simp [hj])) (fun a ha b hb => hdisj a (by simp [ha]) b (by simp [hb]))
      (fun j hj => by
        obtain ⟨a1, a2, a3, a4, a5⟩ := hlive j (by simp [hj])
        exact ⟨a1.congr ho₀1, a2.congr ho₀1, a3.congr ho1, a4, a5⟩)
      (fun j hj => hcase j (by simp [hj]))
    refine ⟨m₀', ?_, hv'⟩
    simp only [copyLoop, hsi, hld₀, Interp.bind_ok, hdi, hs₀1]
    exact hcl₀

/-- **The same header store on the memory and on its view** at `P` covers the six bytes where they
    may differ: the view holds again without `P` among the counted headers. -/
theorem CountViewD.restore_hdr {C D : List Nat} {m₀ m m₀' m' : MemoryState} {P : Nat}
    (hv : CountViewD (P :: C) D m₀ m) (hP : P + 8 ≤ 2 ^ 64) {w : BitVec 64}
    (hs : m.llvmStore (PureVeir.Proof.ptrAt P) (.int 64 (.val w)) = .ok m')
    (hs₀ : m₀.llvmStore (PureVeir.Proof.ptrAt P) (.int 64 (.val w)) = .ok m₀') : CountViewD C D m₀' m' := by
  obtain ⟨ho, hg, -, -⟩ := MemoryState.llvmStore_objects hs
  obtain ⟨ho₀, hg₀, -, -⟩ := MemoryState.llvmStore_objects hs₀
  have hpa : (PureVeir.Proof.ptrAt P).address.toNat = P := PureVeir.Proof.ptrAt_address (by omega)
  have hsb : storeBytes (.int 64 (.val w)) = 8 := rfl
  refine ⟨by rw [ho, ho₀, hv.size], fun i hi => ?_, by rw [hg, hg₀, hv.globals], fun b hb hC => ?_⟩
  · have hi' : i < m₀.objects.size := by rw [← ho₀]; exact hi
    have := hv.objects i hi'
    simp only [ho, ho₀]
    exact this
  · by_cases hr : P ≤ b ∧ b < P + 8
    · have e := PureVeir.Proof.ptrAt_add (j := b - P) (show P < 2 ^ 64 by omega)
      have h1 := llvmStore_int_bytes (w := 64) (by simp) hs (i := b - P) (by simp; omega)
      have h2 := llvmStore_int_bytes (w := 64) (by simp) hs₀ (i := b - P) (by simp; omega)
      rw [e, show P + (b - P) = b by omega] at h1 h2
      rw [h1, h2]
    · rw [llvmStore_byte_other hs₀ hb (by rw [hpa, hsb]; omega) (by rw [hpa, hsb]; omega),
        llvmStore_byte_other hs hb (by rw [hpa, hsb]; omega) (by rw [hpa, hsb]; omega)]
      exact hv.bytes b hb fun c hc => by
        rcases List.mem_cons.mp hc with rfl | hc
        · omega
        · exact hC c hc

/-- **The view's header of a new counted object**: the memory holds the counted header word
    `RC.initWord t o s` at `P`; storing the persistent header word `headerWord t o` on the view only
    gives the view with `P` among the counted headers (the converse direction of
    `CountViewD.init`). -/
theorem CountViewD.switch_hdr {C D : List Nat} {m₀ m m₀' : MemoryState} {P t o s : Nat}
    (hv : CountViewD C D m₀ m) (ht : t < 256) (ho : o < 256) (hP : P + 8 ≤ 2 ^ 64)
    (hm : BytesVal m P 8 (RC.initWord t o s))
    (hs₀ : m₀.llvmStore (PureVeir.Proof.ptrAt P) (.int 64 (.val (BitVec.ofNat 64 (headerWord t o))))
      = .ok m₀') : CountViewD (P :: C) D m₀' m := by
  obtain ⟨ho₀, hg₀, -, -⟩ := MemoryState.llvmStore_objects hs₀
  have hpa : (PureVeir.Proof.ptrAt P).address.toNat = P := PureVeir.Proof.ptrAt_address (by omega)
  have hsb : storeBytes (.int 64 (.val (BitVec.ofNat 64 (headerWord t o)))) = 8 := rfl
  have hhw : headerWord t o < 2 ^ 64 := headerWord_lt' ht ho
  refine ⟨by rw [ho₀, hv.size], fun i hi => ?_, by rw [hg₀, hv.globals], fun b hb hC => ?_⟩
  · have hi' : i < m₀.objects.size := by rw [← ho₀]; exact hi
    have := hv.objects i hi'
    simp only [ho₀]
    exact this
  · have hPC := hC P List.mem_cons_self
    by_cases hr : P ≤ b ∧ b < P + 8
    · have h1 := llvmStore_int_bytes' (w := 64) (j := b - P) (by simp) hhw (by omega) hs₀ (by omega)
      have h2 := hm.2 (b - P) (by simp; omega)
      rw [show P + (b - P) = b by omega] at h1 h2
      rw [h1, h2, leBytes_getElem, (initWord_byte ht ho (by omega : b - P < 8)).2.1 (by omega)]
    · rw [llvmStore_byte_other hs₀ hb (by rw [hpa, hsb]; omega) (by rw [hpa, hsb]; omega),
        hv.bytes b hb fun c hc => hC c (List.mem_cons_of_mem _ hc)]

theorem CountViewD.weaken {C C' D : List Nat} {m₀ m : MemoryState} (hv : CountViewD C D m₀ m)
    (hCC : ∀ c ∈ C, c ∈ C') : CountViewD C' D m₀ m :=
  ⟨hv.size, hv.objects, hv.globals, fun b hb hC => hv.bytes b hb fun c hc => hC c (hCC c hc)⟩

/-- **The view through the block `partial`**: the allocation of the new closure (a heap object),
    the copy of the old closure's `8 * nf + 24` bytes (its counted header included, where memory
    and view differ), the counted header word, `nf + 1` and the argument, done on the memory and
    on its view, keep the view (with the old counted headers), the invariant, the extension and the
    symbols; the new object lies past every object of `m`. -/
theorem apPartial_view {C D : List Nat} {m₀ m m1 m2 m3 m4 m5 : MemoryState} (hv : CountViewD C D m₀ m)
    (hinv : HeapInv m₀) (hgl : GlobalsOK m₀) {c nf x : Nat} {P : Pointer}
    (hal : m.alloc (UInt64.ofNat (8 * nf + 32)) none = .ok (m1, P)) (hsz : 8 * nf + 32 < 2 ^ 16)
    (hcp : m1.memcpy P ⟨UInt64.ofNat c⟩ (8 * nf + 24) = .ok m2)
    (hst1 : m2.llvmStore P (.int 64 (.val (BitVec.ofNat 64 (RC.initWord cloTag 0 (8 * nf + 32))))) =
      .ok m3)
    (hst2 : m3.llvmStore (ptrAt (P.address.toNat + 18)) (.int 16 (.val (BitVec.ofNat 16 (nf + 1)))) =
      .ok m4)
    (hst3 : m4.llvmStore (ptrAt (P.address.toNat + (8 * nf + 24))) (.addr (.val ⟨UInt64.ofNat x⟩)) =
      .ok m5)
    (hc0 : c ≠ 0) (hcl : c + 24 + 8 * nf < 2 ^ 64) (hx : x < 2 ^ 64)
    (hsrc₀ : LiveHolds m₀ c (8 * nf + 24)) (hsrcm : LiveHolds m c (8 * nf + 24))
    (hsC : ∀ i < 8 * nf + 24, (∀ c' ∈ C, c + i < c' ∨ c' + 6 ≤ c + i) ∨ i < 6) :
    ∃ m₀5 D5, CountViewD C D5 m₀5 m5 ∧ HeapInv m₀5 ∧ Extends m₀ m₀5 ∧ GlobalsOK m₀5 ∧
      FreshAbove m m5 P.address.toNat ∧
      m5.objects[m.objects.size]? = some { base := P.address, size := 8 * nf + 32, frame := none } ∧
      c + 24 + 8 * nf ≤ P.address.toNat ∧ P.address.toNat + (8 * nf + 32) < 2 ^ 64 ∧
      m₀5.objects[m₀.objects.size]? = some { base := P.address, size := 8 * nf + 32, frame := none } ∧
      (∀ i, 8 ≤ i → i < 8 * nf + 24 → (i < 18 ∨ 20 ≤ i) → ∀ v, m₀.byte (UInt64.ofNat (c + i)) = ⟨v, 0⟩ →
        m₀5.byte (UInt64.ofNat (P.address.toNat + i)) = ⟨v, 0⟩) ∧
      BytesVal m₀5 (P.address.toNat + 18) 2 (nf + 1) ∧
      BytesVal m₀5 (P.address.toNat + (8 * nf + 24)) 8 x := by
  obtain ⟨hm1, hlt, hpast, h16, h64k⟩ := alloc_ok hal
  have hsn : (UInt64.ofNat (8 * nf + 32)).toNat = 8 * nf + 32 :=
    UInt64.toNat_ofNat_of_lt' (show 8 * nf + 32 < UInt64.size by unfold UInt64.size; omega)
  rw [hsn] at hlt
  simp only [hsn] at hm1
  obtain ⟨o, ho_def⟩ : ∃ o : MemoryObject, o = { base := P.address, size := 8 * nf + 32, frame := none } :=
    ⟨_, rfl⟩
  have hm1o : m1.objects = m.objects.push o := by rw [hm1, ho_def]
  have hm1b : ∀ b, m1.byte b = m.byte b := fun b => by rw [hm1]; rfl
  have hm1g : m1.globals = m.globals := by rw [hm1]
  have hpast₀ := hv.objs_past hpast
  obtain ⟨m₀1, hm₀1⟩ : ∃ m₀1 : MemoryState, m₀1 = { m₀ with objects := m₀.objects.push o } := ⟨_, rfl⟩
  have hv1 : CountViewD C (D.filter (· < m₀.objects.size)) m₀1 m1 := by
    have h := hv.push o
    subst hm1 hm₀1 ho_def; exact ⟨h.1, h.2, h.3, h.4⟩
  have hA : P.address.toNat < 2 ^ 64 := by omega
  have hsrcP : c + 24 + 8 * nf ≤ P.address.toNat := by
    obtain ⟨o', ho', -, h1, h2, -⟩ := hsrcm
    have := hpast o' ho'; omega
  have hcP : (⟨UInt64.ofNat c⟩ : Pointer).address.toNat = c :=
    UInt64.toNat_ofNat_of_lt (show c < 2 ^ 64 by omega)
  -- the copy, on the memory and on the view
  have hmem : ∀ i, i ∈ List.range' 0 (8 * nf + 24) ↔ i < 8 * nf + 24 := fun i => by simp [List.mem_range']
  have hov' : ¬(P.address.toNat ≠ (⟨UInt64.ofNat c⟩ : Pointer).address.toNat ∧
      P.address.toNat < (⟨UInt64.ofNat c⟩ : Pointer).address.toNat + (8 * nf + 24) ∧
      (⟨UInt64.ofNat c⟩ : Pointer).address.toNat < P.address.toNat + (8 * nf + 24)) := by rw [hcP]; omega
  have hcp' : copyLoop P ⟨UInt64.ofNat c⟩ (List.range' 0 (8 * nf + 24)) m1 = .ok m2 := by
    rw [memcpy_eq _ _ _ _ hov'] at hcp; exact hcp
  obtain ⟨m₀2, hcp₀, hv2⟩ := copyLoop_viewG (C' := P.address.toNat :: C)
    (fun c' hc' => List.mem_cons_of_mem _ hc') P ⟨UInt64.ofNat c⟩ _
    (hv1.weaken fun c' hc' => List.mem_cons_of_mem _ hc')
    (fun i hi havoid => by
      rw [hcP] at havoid ⊢
      rw [hm1b, hm₀1]
      exact (hv.bytes _ (by have := (hmem i).1 hi; omega) havoid).symm)
    hcp' List.nodup_range'
    (fun i hi => by have := (hmem i).1 hi; rw [hcP]; omega)
    (fun i hi j hj => by have := (hmem i).1 hi; have := (hmem j).1 hj; rw [hcP]; omega)
    (fun i hi => by
      have := (hmem i).1 hi
      rw [hcP]
      refine ⟨⟨o, by rw [hm₀1]; exact Array.mem_push_self, by rw [ho_def], by simp [ho_def],
        by simp [ho_def]; omega, by simp [ho_def]; omega⟩, ?_, ?_, by omega, by omega⟩
      · obtain ⟨o', ho', h1, h2, h3, h4⟩ := hsrc₀
        exact ⟨o', by rw [hm₀1]; exact Array.mem_push_of_mem _ ho', h1, by omega, by omega, h4⟩
      · obtain ⟨o', ho', h1, h2, h3, h4⟩ := hsrcm
        exact ⟨o', by rw [hm1o]; exact Array.mem_push_of_mem _ ho', h1, by omega, by omega, h4⟩)
    (fun i hi => by
      have := (hmem i).1 hi
      rw [hcP]
      rcases hsC i this with h | h
      · exact .inl h
      · exact .inr fun hall => by have := hall _ List.mem_cons_self; omega)
  have hpP : ptrAt P.address.toNat = P := ptrAt_toNat P
  have hltL : ∀ i ∈ List.range' 0 (8 * nf + 24), P.address.toNat + i < 2 ^ 64 ∧
      (⟨UInt64.ofNat c⟩ : Pointer).address.toNat + i < 2 ^ 64 :=
    fun i hi => by have := (hmem i).1 hi; rw [hcP]; omega
  have hdisjL : ∀ i ∈ List.range' 0 (8 * nf + 24), ∀ j ∈ List.range' 0 (8 * nf + 24),
      (⟨UInt64.ofNat c⟩ : Pointer).address.toNat + i ≠ P.address.toNat + j :=
    fun i hi j hj => by have := (hmem i).1 hi; have := (hmem j).1 hj; rw [hcP]; omega
  obtain ⟨ho2, hg2, hb2, -⟩ := copyLoop_spec P ⟨UInt64.ofNat c⟩ _ hcp' List.nodup_range' hltL hdisjL
  obtain ⟨ho₀2, hg₀2, hb₀2, hc₀2⟩ := copyLoop_spec P ⟨UInt64.ofNat c⟩ _ hcp₀ List.nodup_range' hltL hdisjL
  have hoP : ∀ (M : MemoryState), M.objects = m₀1.objects → ∀ a n, P.address.toNat ≤ a →
      a + n ≤ P.address.toNat + (8 * nf + 32) → LiveHolds M a n := fun M hM a n h1 h2 =>
    ⟨o, by rw [hM, hm₀1]; exact Array.mem_push_self, by rw [ho_def], by simp [ho_def]; omega,
      by simp [ho_def]; omega, by simp [ho_def]; omega⟩
  -- the header store, on both: the view holds again with `C`
  obtain ⟨m₀3, hs₀3⟩ := llvmStore_i64_ok (hoP m₀2 ho₀2 P.address.toNat 8 (Nat.le_refl _) (by omega))
    (by omega) (BitVec.ofNat 64 (RC.initWord cloTag 0 (8 * nf + 32)))
  have hst1' : m2.llvmStore (ptrAt P.address.toNat)
      (.int 64 (.val (BitVec.ofNat 64 (RC.initWord cloTag 0 (8 * nf + 32))))) = .ok m3 := by
    rw [hpP]; exact hst1
  have hv3 := hv2.restore_hdr (by omega) hst1' hs₀3
  obtain ⟨ho₀3, hg₀3, -, -⟩ := MemoryState.llvmStore_objects hs₀3
  -- `nf + 1`
  obtain ⟨m₀4, hs₀4⟩ := llvmStore_i16_ok (hoP m₀3 (ho₀3.trans ho₀2) (P.address.toNat + 18) 2 (by omega)
    (by omega)) (by omega) (BitVec.ofNat 16 (nf + 1))
  have hv4 := hv3.store_int (w := 16) (by simp) (by omega) (by omega) hst2 hs₀4
  obtain ⟨ho₀4, hg₀4, -, -⟩ := MemoryState.llvmStore_objects hs₀4
  -- the argument
  obtain ⟨m₀5, hs₀5⟩ := llvmStore_ptr_ok (hoP m₀4 (ho₀4.trans (ho₀3.trans ho₀2))
    (P.address.toNat + (8 * nf + 24)) 8 (by omega) (by omega)) (by omega) ⟨UInt64.ofNat x⟩
  have hv5 := hv4.store_ptr (by omega) (by omega) hst3 hs₀5
  obtain ⟨ho₀5, hg₀5, -, -⟩ := MemoryState.llvmStore_objects hs₀5
  -- the invariant and the extension of the view
  have hobj : ∀ i < m₀.objects.size, m₀1.objects[i]? = m₀.objects[i]? :=
    fun i hi => by rw [hm₀1]; simp only; rw [Array.getElem?_push_lt hi, Array.getElem?_eq_getElem hi]
  have hinv1 : HeapInv m₀1 := by
    refine ⟨fun s i hs => ?_, fun o' ho' => ?_⟩
    · rw [hm₀1] at hs ⊢
      have := hinv.1 s i hs
      simp; omega
    · rw [hm₀1] at ho'
      simp only [Array.mem_push] at ho'
      rcases ho' with ho' | rfl
      · exact hinv.2 o' ho'
      · exact ⟨by rw [ho_def]; simp; omega, fun _ => by rw [ho_def]; simp; omega⟩
  have hinv5 : HeapInv m₀5 := by
    unfold HeapInv GlobalsInRange
    rw [ho₀5, ho₀4, ho₀3, ho₀2, hg₀5, hg₀4, hg₀3, hg₀2]; exact hinv1
  have hga := globalAt?_congr (m' := m₀1) hinv.1 (by rw [hm₀1]) hobj
  have hext1 : Extends m₀ m₀1 := by
    refine ⟨fun i o' hi _ => ?_, fun a _ => by rw [hm₀1]; rfl, fun q s hq => by rw [hga]; exact hq,
      by rw [hm₀1]⟩
    have : i < m₀.objects.size := by
      rcases Nat.lt_or_ge i m₀.objects.size with h | h
      · exact h
      · simp [Array.getElem?_eq_none h] at hi
    rw [hobj i this]; exact hi
  have hext2 : Extends m₀ m₀2 := by
    refine ⟨fun i o' hi hf => by rw [ho₀2]; exact hext1.objects i o' hi hf, fun a ha => ?_,
      fun q s hq => ?_, by rw [hg₀2, hm₀1]⟩
    · have hlt' : a < P.address.toNat := by
        obtain ⟨o', ho', -, -, h1, h2, -⟩ := ha
        have := hpast₀ o' ho'; omega
      rw [hb₀2 a (by omega) (fun i hi => by have := (hmem i).1 hi; omega), hm₀1]
      rfl
    · have : m₀2.globalAt? q = m₀1.globalAt? q := by
        unfold MemoryState.globalAt? MemoryState.pointerToGlobal; rw [ho₀2, hg₀2]
      rw [this]; exact hext1.globalAt q s hq
  have hfr : ∀ a, HeapHolds m₀ a 1 → a < P.address.toNat := fun a ha => by
    obtain ⟨o', ho', -, -, h1, h2, -⟩ := ha
    have := hpast₀ o' ho'; omega
  have hpa1 : (ptrAt P.address.toNat).address.toNat = P.address.toNat := ptrAt_address hA
  have hpa2 : (ptrAt (P.address.toNat + 18)).address.toNat = P.address.toNat + 18 := ptrAt_address (by omega)
  have hpa3 : (ptrAt (P.address.toNat + (8 * nf + 24))).address.toNat = P.address.toNat + (8 * nf + 24) :=
    ptrAt_address (by omega)
  have hext3 : Extends m₀ m₀3 := extends_llvmStore hext2 hs₀3 (by rw [hpa1]; simp [storeBytes]; omega)
    fun a ha => by have := hfr a ha; rw [hpa1]; omega
  have hext4 : Extends m₀ m₀4 := extends_llvmStore hext3 hs₀4 (by rw [hpa2]; simp [storeBytes]; omega)
    fun a ha => by have := hfr a ha; rw [hpa2]; omega
  have hext5 : Extends m₀ m₀5 := extends_llvmStore hext4 hs₀5 (by rw [hpa3]; simp [storeBytes]; omega)
    fun a ha => by have := hfr a ha; rw [hpa3]; omega
  obtain ⟨ho3, -, -, -⟩ := MemoryState.llvmStore_objects hst1
  obtain ⟨ho4, -, -, -⟩ := MemoryState.llvmStore_objects hst2
  obtain ⟨ho5, -, -, -⟩ := MemoryState.llvmStore_objects hst3
  have ho5m : m5.objects = m.objects.push o := by rw [ho5, ho4, ho3, ho2, hm1o]
  have hpa1' : (ptrAt P.address.toNat).address.toNat = P.address.toNat := ptrAt_address hA
  have hv45 : ∀ b, b < 2 ^ 64 → P.address.toNat + 8 ≤ b → (b < P.address.toNat + 18 ∨ P.address.toNat + 20 ≤ b) →
      (b < P.address.toNat + (8 * nf + 24) ∨ P.address.toNat + (8 * nf + 32) ≤ b) →
      m₀5.byte (UInt64.ofNat b) = m₀2.byte (UInt64.ofNat b) := by
    intro b hb h1 h2 h3
    rw [llvmStore_byte_other hs₀5 hb (by rw [hpa3]; simp [storeBytes]; omega)
        (by rw [hpa3]; simp [storeBytes]; omega),
      llvmStore_byte_other hs₀4 hb (by rw [hpa2]; simp [storeBytes]; omega)
        (by rw [hpa2]; simp [storeBytes]; omega),
      llvmStore_byte_other hs₀3 hb (by rw [hpa1']; simp [storeBytes]; omega)
        (by rw [hpa1']; simp [storeBytes]; omega)]
  refine ⟨m₀5, _, hv5, hinv5, hext5, hgl.ext hext5, ⟨hpast, fun j o' hj => ?_, fun j o' hj hle => ?_,
    fun b hb => ?_⟩, by rw [ho5m, ho_def]; simp, hsrcP, by omega, ?_, ?_, ?_, ?_⟩
  · have hjs : j < m.objects.size := (Array.getElem?_eq_some_iff.mp hj).1
    rw [ho5m, Array.getElem?_push_lt hjs, ← Array.getElem?_eq_getElem hjs]; exact hj
  · rw [ho5m] at hj
    simp only [Array.getElem?_push] at hj
    split at hj
    · cases hj; rw [ho_def]; simp
    · have : j < m.objects.size := by
        rcases Nat.lt_or_ge j m.objects.size with h | h
        · exact h
        · simp [Array.getElem?_eq_none (show m.objects.size ≤ j from h)] at hj
      omega
  · have hpd : ∀ (M M' : MemoryState) (a : Nat) (v : RuntimeValue), M.llvmStore (ptrAt a) v = .ok M' →
        a < 2 ^ 64 → a + storeBytes v ≤ 2 ^ 64 → b < a → M'.byte (UInt64.ofNat b) = M.byte (UInt64.ofNat b) :=
      fun M M' a v hs ha1 ha2 hba => llvmStore_byte_other hs (by omega)
        (by rw [ptrAt_address ha1]; exact ha2) (by rw [ptrAt_address ha1]; exact .inl hba)
    rw [hpd m4 m5 _ _ hst3 (by omega) (by simp [storeBytes]; omega) (by omega),
      hpd m3 m4 _ _ hst2 (by omega) (by simp [storeBytes]; omega) (by omega),
      hpd m2 m3 _ _ hst1' (by omega) (by simp [storeBytes]; omega) (by omega),
      hb2 b (by omega) (fun i hi => by have := (hmem i).1 hi; omega), hm1b]
  · rw [ho₀5, ho₀4, ho₀3, ho₀2, hm₀1, ho_def]; simp
  · intro i h8 hi h1820 v hv0
    rw [hv45 _ (by omega) (by omega) (by omega) (by omega)]
    have := hc₀2 i ((hmem i).2 hi) v (by rw [hcP, hm₀1]; exact hv0)
    exact this
  · refine ⟨by simp; omega, fun j hj => ?_⟩
    simp only [leBytes_length] at hj
    rw [llvmStore_byte_other hs₀5 (by omega) (by rw [hpa3]; simp [storeBytes]; omega)
        (by rw [hpa3]; simp [storeBytes]; omega),
      llvmStore_int_bytes' (w := 16) (by simp) (by omega) (by omega) hs₀4 (by omega), leBytes_getElem]
  · refine ⟨by simpa using hx, fun j hj => ?_⟩
    simp only [leBytes_length] at hj
    have e := ptrAt_add (j := j) (show P.address.toNat + (8 * nf + 24) < 2 ^ 64 by omega)
    have hb3 := llvmStore_ptr_bytes hs₀5 hj
    rw [e] at hb3
    have hxP : (⟨UInt64.ofNat x⟩ : Pointer).address.toNat = x := UInt64.toNat_ofNat_of_lt hx
    rw [hb3, leBytes_getElem, hxP]

/-- **The new closure of the block `partial` is a counted closure with count 1** in the memory
    after the block: its captured words are the old closure's `ws` and then the argument `x`. -/
theorem apPartial_cclo {m m1 m2 m3 m4 m5 : MemoryState} {g : CEnt} {n nf x : Nat} {P : Pointer}
    (hg : CClo m g n) (hnf : g.ws.length = nf) (hsz : 8 * nf + 32 < 2 ^ 16) (hx : x < 2 ^ 64)
    (hal : m.alloc (UInt64.ofNat (8 * nf + 32)) none = .ok (m1, P))
    (hcp : m1.memcpy P ⟨UInt64.ofNat g.a⟩ (8 * nf + 24) = .ok m2)
    (hst1 : m2.llvmStore P (.int 64 (.val (BitVec.ofNat 64 (RC.initWord cloTag 0 (8 * nf + 32))))) =
      .ok m3)
    (hst2 : m3.llvmStore (ptrAt (P.address.toNat + 18)) (.int 16 (.val (BitVec.ofNat 16 (nf + 1)))) =
      .ok m4)
    (hst3 : m4.llvmStore (ptrAt (P.address.toNat + (8 * nf + 24))) (.addr (.val ⟨UInt64.ofNat x⟩)) =
      .ok m5) :
    CClo m5 { a := P.address.toNat, ws := g.ws ++ [x], i := m.objects.size, s := 8 * nf + 32 } 1 ∧
      BytesVal m5 P.address.toNat 8 (RC.initWord cloTag 0 (8 * nf + 32)) := by
  obtain ⟨hm1, hlt, hpast, h16, h64k⟩ := alloc_ok hal
  have hsn : (UInt64.ofNat (8 * nf + 32)).toNat = 8 * nf + 32 :=
    UInt64.toNat_ofNat_of_lt' (show 8 * nf + 32 < UInt64.size by unfold UInt64.size; omega)
  rw [hsn] at hlt
  simp only [hsn] at hm1
  have hgs := hg.size
  have hglt := hg.lt
  rw [hnf] at hgs hglt
  obtain ⟨og, hog, hogl, hogf, hogb, hogs, -⟩ := hg.obj
  have hgP : g.a + g.s < P.address.toNat := by have := hpast og (Array.mem_of_getElem? hog); omega
  have hcP : (⟨UInt64.ofNat g.a⟩ : Pointer).address.toNat = g.a := UInt64.toNat_ofNat_of_lt (show g.a < 2 ^ 64 by omega)
  have hmem : ∀ i, i ∈ List.range' 0 (8 * nf + 24) ↔ i < 8 * nf + 24 := fun i => by simp [List.mem_range']
  have hov' : ¬(P.address.toNat ≠ (⟨UInt64.ofNat g.a⟩ : Pointer).address.toNat ∧
      P.address.toNat < (⟨UInt64.ofNat g.a⟩ : Pointer).address.toNat + (8 * nf + 24) ∧
      (⟨UInt64.ofNat g.a⟩ : Pointer).address.toNat < P.address.toNat + (8 * nf + 24)) := by rw [hcP]; omega
  obtain ⟨ho2, -, hb2, hc2⟩ := copyLoop_spec P ⟨UInt64.ofNat g.a⟩ _
    (by rw [memcpy_eq _ _ _ _ hov'] at hcp; exact hcp) List.nodup_range'
    (fun i hi => by have := (hmem i).1 hi; rw [hcP]; omega)
    (fun i hi j hj => by have := (hmem i).1 hi; have := (hmem j).1 hj; rw [hcP]; omega)
  obtain ⟨ho3, -, -, -⟩ := MemoryState.llvmStore_objects hst1
  obtain ⟨ho4, -, -, -⟩ := MemoryState.llvmStore_objects hst2
  obtain ⟨ho5, -, -, -⟩ := MemoryState.llvmStore_objects hst3
  have ho5m : m5.objects = m.objects.push { base := P.address, size := 8 * nf + 32, frame := none } := by
    rw [ho5, ho4, ho3, ho2, hm1]
  have hA : P.address.toNat < 2 ^ 64 := by omega
  have hpP : ptrAt P.address.toNat = P := ptrAt_toNat P
  have hst1' : m2.llvmStore (ptrAt P.address.toNat)
      (.int 64 (.val (BitVec.ofNat 64 (RC.initWord cloTag 0 (8 * nf + 32))))) = .ok m3 := by
    rw [hpP]; exact hst1
  have hpa2 : (ptrAt (P.address.toNat + 18)).address.toNat = P.address.toNat + 18 := ptrAt_address (by omega)
  have hpa3 : (ptrAt (P.address.toNat + (8 * nf + 24))).address.toNat = P.address.toNat + (8 * nf + 24) :=
    ptrAt_address (by omega)
  -- bytes of the last two stores' complements
  have h45 : ∀ b, b < 2 ^ 64 → (b < P.address.toNat + 18 ∨ P.address.toNat + 20 ≤ b) →
      (b < P.address.toNat + (8 * nf + 24) ∨ P.address.toNat + (8 * nf + 32) ≤ b) →
      m5.byte (UInt64.ofNat b) = m3.byte (UInt64.ofNat b) := by
    intro b hb h2 h3
    rw [llvmStore_byte_other hst3 hb (by rw [hpa3]; simp [storeBytes]; omega)
        (by rw [hpa3]; simp [storeBytes]; omega),
      llvmStore_byte_other hst2 hb (by rw [hpa2]; simp [storeBytes]; omega)
        (by rw [hpa2]; simp [storeBytes]; omega)]
  have hiw : RC.initWord cloTag 0 (8 * nf + 32) < 2 ^ 64 := initWord_lt (by decide) (by decide)
  have hhdr : ∀ j < 8, m5.byte (UInt64.ofNat (P.address.toNat + j)) =
      ⟨UInt8.ofNat (RC.initWord cloTag 0 (8 * nf + 32) / 2 ^ (8 * j)), 0⟩ := by
    intro j hj
    rw [h45 _ (by omega) (by omega) (by omega)]
    exact llvmStore_int_bytes' (w := 64) (by simp) hiw hA hst1' (by omega)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨hiw, fun j hj => ?_⟩⟩
  rotate_right
  · simp only [leBytes_length] at hj
    rw [hhdr j (by omega), leBytes_getElem]
  · show P.address.toNat % 2 = 0; omega
  · show P.address.toNat ≠ 0; omega
  · show P.address.toNat + 24 + 8 * (g.ws ++ [x]).length < 2 ^ 64; simp [hnf]; omega
  · show (g.ws ++ [x]).length < 65536; simp [hnf]; omega
  · show 24 + 8 * (g.ws ++ [x]).length ≤ 8 * nf + 32; simp [hnf]; omega
  · refine ⟨{ base := P.address, size := 8 * nf + 32, frame := none }, ?_, rfl, rfl, rfl, rfl, by simp; omega⟩
    rw [ho5m]; simp
  · intro j o hj hb hf hl hs
    rw [ho5m] at hj
    simp only [Array.getElem?_push] at hj
    split at hj
    · assumption
    · have hjs : j < m.objects.size := by
        rcases Nat.lt_or_ge j m.objects.size with h | h
        · exact h
        · simp [Array.getElem?_eq_none (show m.objects.size ≤ j from h)] at hj
      have := hpast o (Array.mem_of_getElem? hj); simp at hb; omega
  · refine ⟨by decide, fun j hj => ?_⟩
    simp only [leBytes_length] at hj
    rw [hhdr j (by omega), leBytes_getElem, (initWord_byte (s := 8 * nf + 32) (by decide) (by decide) (by omega : j < 8)).1 hj]
  · refine ⟨by decide, fun j hj => ?_⟩
    simp only [leBytes_length] at hj
    have hj0 : j = 0 := by omega
    subst hj0
    rw [hhdr 7 (by decide), leBytes_getElem, (initWord_byte (s := 8 * nf + 32) (by decide) (by decide) (by decide : 7 < 8)).2.2.2 rfl]
    rfl
  · show BytesVal m5 (P.address.toNat + cloNumFixedOff) 2 (g.ws ++ [x]).length
    have hl : (g.ws ++ [x]).length = nf + 1 := by simp [hnf]
    rw [hl]
    refine ⟨by simp; omega, fun j hj => ?_⟩
    simp only [leBytes_length] at hj
    unfold cloNumFixedOff
    rw [llvmStore_byte_other hst3 (by omega) (by rw [hpa3]; simp [storeBytes]; omega)
        (by rw [hpa3]; simp [storeBytes]; omega),
      llvmStore_int_bytes' (w := 16) (by simp) (by omega) (by omega) hst2 (by omega), leBytes_getElem]
  · intro k hk
    show BytesVal m5 (P.address.toNat + cloObjOff k) 8 (g.ws ++ [x])[k]
    rw [getElem_append_single hk]
    by_cases hkn : k < g.ws.length
    · simp only [hkn, ↓reduceDIte]
      have hf := hg.fields k hkn
      refine ⟨hf.1, fun j hj => ?_⟩
      simp only [leBytes_length] at hj
      unfold cloObjOff at hf ⊢
      rw [h45 _ (by omega) (by omega) (by omega),
        llvmStore_byte_other hst1' (by omega) (by rw [ptrAt_address hA]; simp [storeBytes]; omega)
          (by rw [ptrAt_address hA]; simp [storeBytes]; omega)]
      have hsrcb := hf.2 j (by simp; omega)
      have hcopy := hc2 (24 + 8 * k + j) ((hmem _).2 (by omega)) _ (by
        rw [hcP, hm1]
        show m.byte _ = _
        rw [show g.a + (24 + 8 * k + j) = g.a + (24 + 8 * k) + j by omega]
        exact hsrcb)
      rw [show P.address.toNat + (24 + 8 * k) + j = P.address.toNat + (24 + 8 * k + j) by omega]
      exact hcopy
    · simp only [hkn, ↓reduceDIte]
      have hk' : k = nf := by simp at hk; omega
      refine ⟨by simpa using hx, fun j hj => ?_⟩
      simp only [leBytes_length] at hj
      unfold cloObjOff
      have e := ptrAt_add (j := j) (show P.address.toNat + (8 * nf + 24) < 2 ^ 64 by omega)
      have hb3 := llvmStore_ptr_bytes hst3 hj
      rw [e] at hb3
      have hxP : (⟨UInt64.ofNat x⟩ : Pointer).address.toNat = x := UInt64.toNat_ofNat_of_lt hx
      rw [show P.address.toNat + (24 + 8 * k) + j = P.address.toNat + (8 * nf + 24) + j by omega, hb3,
        leBytes_getElem, hxP]
  · intro j o hj hne hs
    rw [ho5m] at hj
    simp only [Array.getElem?_push] at hj
    split at hj
    · rename_i h; exact absurd h hne
    · have hjs : j < m.objects.size := by
        rcases Nat.lt_or_ge j m.objects.size with h | h
        · exact h
        · simp [Array.getElem?_eq_none (show m.objects.size ≤ j from h)] at hj
      have := hpast o (Array.mem_of_getElem? hj)
      left; show o.base.toNat + o.size ≤ P.address.toNat; omega

/-- **The new closure in the view**: after `apPartial_view`, storing the persistent header on the
    view only makes the view count `P`, and the new closure realises `pap f (us ++ [vx])` in it
    (code pointer and arity copied from the old closure, `nf + 1` and the argument stored, the
    captured words copied). -/
theorem apPartial_robj {R : RtCtx} {C D : List Nat} {m₀ m₀5 m5 m₀6 : MemoryState} {c nf x : Nat}
    {P : Pointer} {f : Name} {us : List IVal} {vx : IVal}
    (hv5 : CountViewD C D m₀5 m5) (hinv5 : HeapInv m₀5) (hext5 : Extends m₀ m₀5)
    (hgl5 : GlobalsOK m₀5) {iA : Nat}
    (hobj5 : m₀5.objects[iA]? = some { base := P.address, size := 8 * nf + 32, frame := none })
    (hPl : P.address.toNat + (8 * nf + 32) < 2 ^ 64) (hP2 : P.address.toNat % 2 = 0)
    (hfr : ∀ a, HeapHolds m₀ a 1 → a < P.address.toNat)
    (hcp5 : ∀ i, 8 ≤ i → i < 8 * nf + 24 → (i < 18 ∨ 20 ≤ i) → ∀ v,
      m₀.byte (UInt64.ofNat (c + i)) = ⟨v, 0⟩ → m₀5.byte (UInt64.ofNat (P.address.toNat + i)) = ⟨v, 0⟩)
    (hnf5 : BytesVal m₀5 (P.address.toNat + 18) 2 (nf + 1))
    (hx5 : BytesVal m₀5 (P.address.toNat + (8 * nf + 24)) 8 x)
    (hm5 : BytesVal m5 P.address.toNat 8 (RC.initWord cloTag 0 (8 * nf + 32)))
    (hclo : ClosureAt m₀ c (R.cloSym f) (R.arity f) nf) (hfs : RFields R m₀ us (c + cloObjOff 0))
    (hus : us.length = nf) (hrx : RObj R m₀ vx x) (hlt : nf + 1 < R.arity f)
    (hs₀6 : m₀5.llvmStore (ptrAt P.address.toNat) (.int 64 (.val (BitVec.ofNat 64 (headerWord cloTag 0)))) =
      .ok m₀6) :
    CountViewD (P.address.toNat :: C) D m₀6 m5 ∧ HeapInv m₀6 ∧ Extends m₀ m₀6 ∧ GlobalsOK m₀6 ∧
      RObj R m₀6 (.pap f (us ++ [vx])) P.address.toNat := by
  have hA : P.address.toNat < 2 ^ 64 := by omega
  have hpa : (ptrAt P.address.toNat).address.toNat = P.address.toNat := ptrAt_address hA
  have hv6 := hv5.switch_hdr (by decide) (by decide) (by omega) hm5 hs₀6
  have hext6 : Extends m₀ m₀6 := extends_llvmStore hext5 hs₀6 (by rw [hpa]; simp [storeBytes]; omega)
    fun a ha => by have := hfr a ha; rw [hpa]; omega
  have hinv6 := HeapInv.of_llvmStore hs₀6 hinv5
  obtain ⟨ho6, hg6, -, -⟩ := MemoryState.llvmStore_objects hs₀6
  have hhold : ∀ a n, P.address.toNat ≤ a → a + n ≤ P.address.toNat + (8 * nf + 32) → HeapHolds m₀6 a n :=
    fun a n h1 h2 => ⟨_, by rw [ho6]; exact Array.mem_of_getElem? hobj5, rfl, rfl, h1, by simp; omega,
      by simp; omega⟩
  have hkeep : ∀ b, b < 2 ^ 64 → P.address.toNat + 8 ≤ b → m₀6.byte (UInt64.ofNat b) = m₀5.byte (UInt64.ofNat b) :=
    fun b hb h => llvmStore_byte_other hs₀6 hb (by rw [hpa]; simp [storeBytes]; omega)
      (by rw [hpa]; simp [storeBytes]; omega)
  have hhw : headerWord cloTag 0 < 2 ^ 64 := headerWord_lt' (by decide) (by decide)
  -- a clean range of the old closure copied to the new one
  have hcopy : ∀ {o k v : Nat}, 8 ≤ o → o + k ≤ 8 * nf + 24 → (o + k ≤ 18 ∨ 20 ≤ o) →
      ScalarAt m₀ (c + o) k v → ScalarAt m₀6 (P.address.toNat + o) k v := by
    intro o k v h1 h2 h3 hsc
    refine ⟨hsc.1, hhold _ _ (by omega) (by simp at hsc ⊢; have := hsc.2.1; omega), fun j hj => ?_⟩
    have hj' : j < k := by simpa using hj
    rw [show P.address.toNat + o + j = P.address.toNat + (o + j) by omega,
      hkeep _ (by omega) (by omega)]
    exact hcp5 (o + j) (by omega) (by omega) (by omega) _ (by
      rw [show c + (o + j) = c + o + j by omega]; exact hsc.2.2 j hj)
  obtain ⟨-, ⟨fp, hfp, hg⟩, har, -, -⟩ := hclo
  simp only [RObj]
  have hgl6 : GlobalsOK m₀6 := by unfold GlobalsOK; rw [ho6, hg6]; exact hgl5
  refine ⟨hv6, hinv6, hext6, hgl6, ⟨⟨?_, ⟨fp, ?_, hext6.globalAt _ _ hg⟩, ?_, ?_, ?_⟩, ?_, ?_⟩⟩
  · -- the header
    refine ⟨by decide, by decide, ⟨hhw, hhold _ _ (Nat.le_refl _) (by simp <;> omega), fun j hj => ?_⟩, hP2⟩
    have hj' : j < 8 := by simpa using hj
    rw [llvmStore_int_bytes' (w := 64) (by simp) hhw hA hs₀6 (by omega), leBytes_getElem]
  · have := hcopy (o := 8) (k := 8) (by omega) (by omega) (by omega) hfp
    unfold cloFunOff; exact this
  · have := hcopy (o := 16) (k := 2) (by omega) (by omega) (by omega) har
    unfold cloArityOff; exact this
  · show HalfAt m₀6 (P.address.toNat + cloNumFixedOff) (us ++ [vx]).length
    rw [show (us ++ [vx]).length = nf + 1 by simp [hus]]
    unfold cloNumFixedOff
    refine ⟨hnf5.1, hhold _ _ (by omega) (by simp; omega), fun j hj => ?_⟩
    have hj' : j < 2 := by simpa using hj
    rw [hkeep _ (by omega) (by omega)]
    exact hnf5.2 j (by simpa using hj')
  · show HeapHolds m₀6 P.address.toNat (cloObjOff (us ++ [vx]).length)
    rw [show (us ++ [vx]).length = nf + 1 by simp [hus]]
    unfold cloObjOff
    exact hhold _ _ (Nat.le_refl _) (by omega)
  · rw [RFields_iff]
    intro k hk
    rw [getElem_append_single hk]
    by_cases hkn : k < us.length
    · simp only [hkn, ↓reduceDIte]
      obtain ⟨q, hq, hrq⟩ := (RFields_iff us _).1 hfs k hkn
      refine ⟨q, ?_, RObj_mono_ext hext6 _ _ hrq⟩
      unfold cloObjOff at hq ⊢
      have := hcopy (o := 24 + 8 * k) (k := 8) (by omega) (by omega) (by omega)
        (by rw [show c + (24 + 8 * k) = c + (24 + 8 * 0) + 8 * k by omega]; exact hq)
      rwa [show P.address.toNat + (24 + 8 * k) = P.address.toNat + (24 + 8 * 0) + 8 * k by omega] at this
    · simp only [hkn, ↓reduceDIte]
      have hk' : k = nf := by simp at hk; omega
      refine ⟨x, ?_, RObj_mono_ext hext6 _ _ hrx⟩
      unfold cloObjOff
      refine ⟨hx5.1, hhold _ _ (by omega) (by simp <;> omega), fun j hj => ?_⟩
      have hj' : j < 8 := by simpa using hj
      rw [show P.address.toNat + (24 + 8 * 0) + 8 * k + j = P.address.toNat + (8 * nf + 24) + j by omega,
        hkeep _ (by omega) (by omega)]
      exact hx5.2 j (by simpa using hj')
  · simp [hus]; omega

/-- **A counted object added on the same memory**: as `CHeap.allocAny`, for a memory that already
    holds the counted heap and the new object (above every object of `U`), without `NewObj`
    (for a closure built before calls that change only counts and frame liveness, then counted). -/
theorem CHeap.addAny {U G : List CEnt} {m : MemoryState} {Lf Tk : List Nat} {e : CEnt}
    (h : CHeap U m G (Lf ++ Tk)) (hcl : CClosed G (Lf ++ Tk)) (hws : e.ws = Lf) (hc : CAny m e 1)
    (hU : ∀ g ∈ U, g.a + g.s < e.a ∧ g.i ≠ e.i)
    (huo : ∃ o : MemoryObject, m.objects[e.i]? = some o ∧ o.base.toNat = e.a ∧ o.size = e.s) :
    CHeap (e :: U) m (e :: G) (e.a :: Tk) ∧ CClosed (e :: G) (e.a :: Tk) ∧
      total (e :: G) (e.a :: Tk) = total G (Lf ++ Tk) + 1 := by
  have hne : ∀ g ∈ U, g.a ≠ e.a := fun g hg => by have := (hU g hg).1; omega
  have heG : e.a ∉ G.map CEnt.a := fun hm => by
    obtain ⟨g, hg, hga⟩ := List.mem_map.mp hm
    exact hne g (h.sub g hg) hga
  have hcl' : CClosed (e :: G) (e.a :: Tk) := by
    intro p hp
    have hp' : p = e.a ∨ p ∈ (Lf ++ Tk) ++ G.flatMap CEnt.ws := by
      rcases List.mem_append.mp hp with hp | hp
      · rcases List.mem_cons.mp hp with rfl | hp
        · exact .inl rfl
        · exact .inr (List.mem_append_left _ (List.mem_append_right _ hp))
      · rw [List.flatMap_cons] at hp
        rcases List.mem_append.mp hp with hp | hp
        · rw [hws] at hp; exact .inr (List.mem_append_left _ (List.mem_append_left _ hp))
        · exact .inr (List.mem_append_right _ hp)
    rcases hp' with rfl | hp'
    · exact .inr (by simp)
    · rcases hcl p hp' with h1 | h1
      · exact .inl h1
      · exact .inr (by simp [h1])
  have hrefs : ∀ c, c ≠ e.a → refs (e :: G) (e.a :: Tk) c = refs G (Lf ++ Tk) c := by
    intro c hc
    rw [refs_cons_ne hc]
    simp only [refs, List.map_cons, List.sum_cons, List.count_append, hws]
    omega
  have hrefs_e : refs (e :: G) (e.a :: Tk) e.a = 1 := by
    have h0 : refs G (Lf ++ Tk) e.a = 0 := refs_zero fun hm => by
      rcases hcl e.a hm with h1 | h1
      · have := hc.even; omega
      · exact heG h1
    rw [refs_cons_self]
    simp only [refs, List.map_cons, List.sum_cons, List.count_append, hws] at h0 ⊢
    omega
  have hud : UDisj (e :: U) := by
    refine ⟨?_, fun g hg => ?_, fun g hg g' hg' hne' => ?_⟩
    · simp only [List.map_cons, List.nodup_cons]
      exact ⟨fun hm => by obtain ⟨g, hg, hga⟩ := List.mem_map.mp hm; exact hne g hg hga, h.udisj.nodup⟩
    · rcases List.mem_cons.mp hg with rfl | hg
      · have := hc.size; omega
      · exact h.udisj.size g hg
    · rcases List.mem_cons.mp hg with hge | hgU <;> rcases List.mem_cons.mp hg' with hge' | hgU'
      · exact absurd (by rw [hge, hge']) hne'
      · rw [hge]; have := hU g' hgU'; exact ⟨Ne.symm this.2, .inr (by omega)⟩
      · rw [hge']; have := hU g hgU; exact ⟨this.2, .inl (by omega)⟩
      · exact h.udisj.disj g hgU g' hgU' hne'
  refine ⟨⟨hud, fun g hg => ?_, ?_, fun g hg => ?_, fun p hp => ?_, fun g hg => ?_⟩, hcl', ?_⟩
  · rcases List.mem_cons.mp hg with rfl | hg
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (h.sub g hg)
  · simp only [List.map_cons, List.nodup_cons]; exact ⟨heG, h.nodup⟩
  · rcases List.mem_cons.mp hg with rfl | hg
    · rw [hrefs_e]; exact hc
    · rw [hrefs g.a (hne g (h.sub g hg))]; exact h.obj g hg
  · rcases hcl' p hp with h1 | h1
    · exact .inl h1
    · exact .inr (.inl h1)
  · rcases List.mem_cons.mp hg with rfl | hg
    · exact huo
    · exact h.uobj g hg
  · simp only [total, List.length_cons, List.length_append, List.map_cons, List.sum_cons, hws]
    omega

/-- **`pg_dec` at count `k + 2` with its heap facts**: `decCall_decr_frames` together with
    `decCall_spec`'s counted heap and frame for the same result. -/
theorem decCall_decr_full {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    {U G : List CEnt} {Tk : List Nat} {m : MemoryState} {c k : Nat} (h : CHeap U m G (c :: Tk))
    (hc : c < 2 ^ 64) (he : c % 2 = 0) (hc0 : c ≠ 0) (hs : ScalarAt m c 4 (k + 2)) :
    ∃ m', call (sym "pg_dec") #[.addr (.val ⟨UInt64.ofNat c⟩)] m =
        .ok (m', #[.addr (.val ⟨UInt64.ofNat c⟩)]) ∧
      m'.objects = m.objects.map (fun o => if o.frame = some (m.depth + 1) then { o with live := false } else o) ∧
      (∀ b, b < 2 ^ 64 → (b < c ∨ c + 4 ≤ b) → m'.byte (UInt64.ofNat b) = m.byte (UInt64.ofNat b)) ∧
      ∃ G', G'.Sublist G ∧ CHeap U m' G' Tk ∧ DFrame G m m' := by
  obtain ⟨m', hcall, hobjs, -, -, hbytes, -⟩ := decCall_decr_frames hT fi hdec hc he hc0 hs
  have hspec := decCall_spec hT8 hT hT16 hTp fi hdec hfree h hc
  rw [hcall] at hspec
  rcases hspec with ⟨op, hop⟩ | ⟨r, hr, -, G', hsub, hch', hfr⟩
  · cases hop
  cases hr
  exact ⟨m', hcall, hobjs, hbytes, G', hsub, hch', hfr⟩

/-- **The counted heap after the shared release of the partial path**: after the increment loop
    (`DFrame G Mk Mn`), the old closure's reference `c` is at count `k + 2`; `pg_dec` releases it,
    and the new closure `e` (count 1 at `Mk`, above the universe `U`) carries its facts through
    the loop and the call and enters the counted heap with its words `Lf` taken from the
    references. -/
theorem apPartial_heapShared {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    {U G : List CEnt} {Tr Lf Tk : List Nat} {Mk Mn : MemoryState} {c k : Nat} {e : CEnt}
    (hch : CHeap U Mn G (c :: Tr)) (hcl : CClosed G (c :: Tr)) (hp : Tr.Perm (Lf ++ Tk))
    (hc : c < 2 ^ 64) (he : c % 2 = 0) (hc0 : c ≠ 0) (hs : ScalarAt Mn c 4 (k + 2))
    (hfr : DFrame G Mk Mn) (hws : e.ws = Lf) (hcc : CAny Mk e 1)
    (hU : ∀ g ∈ U, g.a + g.s < e.a ∧ g.i ≠ e.i)
    (huo : ∃ o : MemoryObject, Mk.objects[e.i]? = some o ∧ o.base.toNat = e.a ∧ o.size = e.s) :
    ∃ m', call (sym "pg_dec") #[.addr (.val ⟨UInt64.ofNat c⟩)] Mn =
        .ok (m', #[.addr (.val ⟨UInt64.ofNat c⟩)]) ∧
      m'.objects = Mn.objects.map (fun o => if o.frame = some (Mn.depth + 1) then { o with live := false } else o) ∧
      (∀ b, b < 2 ^ 64 → (b < c ∨ c + 4 ≤ b) → m'.byte (UInt64.ofNat b) = Mn.byte (UInt64.ofNat b)) ∧
      ∃ G', G'.Sublist G ∧ CHeap (e :: U) m' (e :: G') (e.a :: Tk) ∧
        CClosed (e :: G') (e.a :: Tk) ∧ total (e :: G') (e.a :: Tk) = total G' (Lf ++ Tk) + 1 ∧
        DFrame G Mk m' := by
  obtain ⟨m', hcall, hobjs, hbytes, G', hsub, hch', hfr'⟩ :=
    decCall_decr_full hT8 hT hT16 hTp fi hdec hfree hch hc he hc0 hs
  have hGU : ∀ g ∈ G, g ∈ U := hch.sub
  have hG8 : ∀ g ∈ G, 4 ≤ g.s := fun g hg => by have := (hch.obj g hg).size; omega
  have hF : DFrame G Mk m' := hfr.trans hfr' (fun _ h => h)
  have hcc' : CAny m' e 1 := hF.cAny hcc (fun g hg => ⟨(hU g (hGU g hg)).2.symm,
    Or.inr (by have := (hU g (hGU g hg)).1; omega)⟩) hG8
  have huo' : ∃ o : MemoryObject, m'.objects[e.i]? = some o ∧ o.base.toNat = e.a ∧
      o.size = e.s := by
    obtain ⟨o, ho, hb, hsz⟩ := huo
    obtain ⟨o', h', b', s', -, -⟩ := hF.kill e.i o ho
    exact ⟨o', h', by rw [b']; exact hb, by rw [s']; exact hsz⟩
  have hcl' : CClosed G' (Lf ++ Tk) := (hcl.after hsub hch' hGU).perm hp
  obtain ⟨h1, h2, h3⟩ := (hch'.perm hp).addAny hcl' hws hcc' hU huo'
  exact ⟨m', hcall, hobjs, hbytes, G', hsub, h1, h2, h3, hF⟩

/-- **The block of the partial path allocates a new object**: `NewObj` from the allocation through
    the copy and the three stores, which write only at or above the new object's base. -/
theorem apPartial_newObj {m m1 m2 m3 m4 m5 : MemoryState} {g : CEnt} {n nf x : Nat} {P : Pointer}
    (hg : CClo m g n) (hnf : g.ws.length = nf) (hsz : 8 * nf + 32 < 2 ^ 16)
    (hal : m.alloc (UInt64.ofNat (8 * nf + 32)) none = .ok (m1, P))
    (hcp : m1.memcpy P ⟨UInt64.ofNat g.a⟩ (8 * nf + 24) = .ok m2)
    (hst1 : m2.llvmStore P (.int 64 (.val (BitVec.ofNat 64 (RC.initWord cloTag 0 (8 * nf + 32))))) =
      .ok m3)
    (hst2 : m3.llvmStore (ptrAt (P.address.toNat + 18)) (.int 16 (.val (BitVec.ofNat 16 (nf + 1)))) =
      .ok m4)
    (hst3 : m4.llvmStore (ptrAt (P.address.toNat + (8 * nf + 24))) (.addr (.val ⟨UInt64.ofNat x⟩)) =
      .ok m5) :
    NewObj m m5 { a := P.address.toNat, ws := g.ws ++ [x], i := m.objects.size, s := 8 * nf + 32 } := by
  obtain ⟨hm1, hlt, hpast, -, -⟩ := alloc_ok hal
  have hsn : (UInt64.ofNat (8 * nf + 32)).toNat = 8 * nf + 32 :=
    UInt64.toNat_ofNat_of_lt' (show 8 * nf + 32 < UInt64.size by unfold UInt64.size; omega)
  rw [hsn] at hlt
  simp only [hsn] at hm1
  have hgs := hg.size
  have hglt := hg.lt
  rw [hnf] at hgs hglt
  obtain ⟨og, hog, -, -, hogb, hogs, -⟩ := hg.obj
  have hgP : g.a + g.s < P.address.toNat := by have := hpast og (Array.mem_of_getElem? hog); omega
  have hcP : (⟨UInt64.ofNat g.a⟩ : Pointer).address.toNat = g.a :=
    UInt64.toNat_ofNat_of_lt (show g.a < 2 ^ 64 by omega)
  have hmem : ∀ i, i ∈ List.range' 0 (8 * nf + 24) ↔ i < 8 * nf + 24 := fun i => by simp [List.mem_range']
  have hov' : ¬(P.address.toNat ≠ (⟨UInt64.ofNat g.a⟩ : Pointer).address.toNat ∧
      P.address.toNat < (⟨UInt64.ofNat g.a⟩ : Pointer).address.toNat + (8 * nf + 24) ∧
      (⟨UInt64.ofNat g.a⟩ : Pointer).address.toNat < P.address.toNat + (8 * nf + 24)) := by rw [hcP]; omega
  obtain ⟨ho2, hg2, hb2, -⟩ := copyLoop_spec P ⟨UInt64.ofNat g.a⟩ _
    (by rw [memcpy_eq _ _ _ _ hov'] at hcp; exact hcp) List.nodup_range'
    (fun i hi => by have := (hmem i).1 hi; rw [hcP]; omega)
    (fun i hi j hj => by have := (hmem i).1 hi; have := (hmem j).1 hj; rw [hcP]; omega)
  obtain ⟨ho3, hg3, -, -⟩ := MemoryState.llvmStore_objects hst1
  obtain ⟨ho4, hg4, -, -⟩ := MemoryState.llvmStore_objects hst2
  obtain ⟨ho5, hg5, -, -⟩ := MemoryState.llvmStore_objects hst3
  have hpa2 : (ptrAt (P.address.toNat + 18)).address.toNat = P.address.toNat + 18 := ptrAt_address (by omega)
  have hpa3 : (ptrAt (P.address.toNat + (8 * nf + 24))).address.toNat = P.address.toNat + (8 * nf + 24) :=
    ptrAt_address (by omega)
  refine ⟨⟨{ base := P.address, size := 8 * nf + 32, frame := none },
    by rw [ho5, ho4, ho3, ho2, hm1], rfl, rfl, rfl, rfl⟩, rfl, hpast, fun b hb hbl => ?_,
    by rw [hg5, hg4, hg3, hg2, hm1]⟩
  have hbl' : b < P.address.toNat := hbl
  rw [llvmStore_byte_other hst3 hb (by rw [hpa3]; simp [storeBytes]; omega) (.inl (by rw [hpa3]; omega)),
    llvmStore_byte_other hst2 hb (by rw [hpa2]; simp [storeBytes]; omega) (.inl (by rw [hpa2]; omega)),
    llvmStore_byte_other hst1 hb (by simp [storeBytes]; omega) (.inl hbl'),
    hb2 b hb (fun i _ => by omega), hm1]
  rfl

/-- **The counted heap after the unique release of the partial path**: the old closure `g` has
    count 1; its words move into the new closure `e` (followed by the words `Lx` taken from the
    references), which enters the counted heap at the memory after the block, and `pg_free`
    kills `g`. -/
theorem apPartial_heapUnique {U s t : List CEnt} {m m5 : MemoryState} {g e : CEnt}
    {Lx Tk : List Nat} (hch : CHeap U m (s ++ g :: t) (g.a :: (Lx ++ Tk)))
    (hcl : CClosed (s ++ g :: t) (g.a :: (Lx ++ Tk)))
    (h1 : refs (s ++ g :: t) (g.a :: (Lx ++ Tk)) g.a = 1)
    (hN : NewObj m m5 e) (hws : e.ws = g.ws ++ Lx) (hc : CAny m5 e 1) :
    pgFreeModel #[.addr (.val ⟨UInt64.ofNat g.a⟩)] m5 =
        .ok ({ m5 with objects := m5.objects.modify g.i fun o => { o with live := false } },
          #[.addr (.val ⟨UInt64.ofNat g.a⟩)]) ∧
      CHeap (e :: U) ({ m5 with objects := m5.objects.modify g.i fun o => { o with live := false } })
        (e :: (s ++ t)) (e.a :: Tk) ∧
      CClosed (e :: (s ++ t)) (e.a :: Tk) ∧
      total (e :: (s ++ t)) (e.a :: Tk) = total (s ++ g :: t) (g.a :: (Lx ++ Tk)) := by
  have hgG : g ∈ s ++ g :: t := by simp
  have hgU : g ∈ U := hch.sub g hgG
  have hcg : CAny m5 g 1 := by have := (hch.obj g hgG).newObj hN; rwa [h1] at this
  have hgs := hcg.size
  have hpf := pgFree_at hcg.obj (by omega) hcg.uniq
  obtain ⟨hchd, hT0, hwsd, hne⟩ := hch.detach h1
  have hcld := hcl.detach hT0 hwsd
  rw [← List.append_assoc] at hchd hcld
  obtain ⟨h2, h3, h4⟩ := hchd.allocAny hcld hN hws hc
  have hge : g.a ≠ e.a := by
    obtain ⟨o, ho, hb, hs⟩ := hch.uobj g hgU
    have := hN.past o (Array.mem_of_getElem? ho); omega
  refine ⟨hpf, h2.frame (DFrame.kill_at g) (by simp [hgU]) ?_, h3, ?_⟩
  · intro e' he' f hf
    rw [List.mem_singleton] at hf
    rw [hf]
    rcases List.mem_cons.mp he' with h | h
    · rw [h]; exact hge.symm
    · exact hne e' h
  · rw [h4]
    simp only [total, List.length_cons, List.length_append, List.map_append, List.map_cons,
      List.sum_append, List.sum_cons]
    omega

/-- **The source side of the partial path**: an application of `pap f us` to one argument that
    leaves the declaration unsaturated is the closure with the argument appended. -/
theorem applyVal_pap_partial {Pg : IProg} {n : Nat} {f : Name} {us : List IVal} {v : IVal} {ar : Nat}
    (hP : Pg.arity? f = some ar) (hlt : us.length + 1 < ar) :
    applyVal Pg (n + 1) (.pap f us) [v] = .ok (.pap f (us ++ [v])) := by
  have hl : (us ++ [v]).length < ar := by simp; omega
  simp only [applyVal, hP, hl, ite_true]

/-- **The memory operations of the block `partial` succeed** after a successful allocation: the
    copy of the old closure's `8 * nf + 24` bytes and the three stores into the new object. -/
theorem apPartial_mem_ok {m m1 : MemoryState} {g : CEnt} {n nf : Nat} {P : Pointer} (q : Pointer)
    (hg : CClo m g n) (hnf : g.ws.length = nf) (hsz : 8 * nf + 32 < 2 ^ 16)
    (hal : m.alloc (UInt64.ofNat (8 * nf + 32)) none = .ok (m1, P)) :
    ∃ m2 m3 m4 m5, m1.memcpy P ⟨UInt64.ofNat g.a⟩ (8 * nf + 24) = .ok m2 ∧
      m2.llvmStore P (.int 64 (.val (BitVec.ofNat 64 (RC.initWord cloTag 0 (8 * nf + 32))))) =
        .ok m3 ∧
      m3.llvmStore (ptrAt (P.address.toNat + 18)) (.int 16 (.val (BitVec.ofNat 16 (nf + 1)))) =
        .ok m4 ∧
      m4.llvmStore (ptrAt (P.address.toNat + (8 * nf + 24))) (.addr (.val q)) = .ok m5 := by
  obtain ⟨hm1, hlt, hpast, -, h64k⟩ := alloc_ok hal
  have hsn : (UInt64.ofNat (8 * nf + 32)).toNat = 8 * nf + 32 :=
    UInt64.toNat_ofNat_of_lt' (show 8 * nf + 32 < UInt64.size by unfold UInt64.size; omega)
  rw [hsn] at hlt
  simp only [hsn] at hm1
  have hgs := hg.size
  have hglt := hg.lt
  have hg0 := hg.ne0
  rw [hnf] at hgs hglt
  obtain ⟨og, hog, hogl, -, hogb, hogs, hoglt⟩ := hg.obj
  have hgP : g.a + g.s < P.address.toNat := by have := hpast og (Array.mem_of_getElem? hog); omega
  have hcP : (⟨UInt64.ofNat g.a⟩ : Pointer).address.toNat = g.a :=
    UInt64.toNat_ofNat_of_lt (show g.a < 2 ^ 64 by omega)
  obtain ⟨oN, hoN⟩ : ∃ oN : MemoryObject,
      oN = { base := P.address, size := 8 * nf + 32, frame := none } := ⟨_, rfl⟩
  have hm1o : m1.objects = m.objects.push oN := by rw [hm1, hoN]
  have hov' : ¬(P.address.toNat ≠ (⟨UInt64.ofNat g.a⟩ : Pointer).address.toNat ∧
      P.address.toNat < (⟨UInt64.ofNat g.a⟩ : Pointer).address.toNat + (8 * nf + 24) ∧
      (⟨UInt64.ofNat g.a⟩ : Pointer).address.toNat < P.address.toNat + (8 * nf + 24)) := by
    rw [hcP]; omega
  have hlive : ∀ M : MemoryState, M.objects = m.objects.push oN → ∀ a k, P.address.toNat ≤ a →
      a + k ≤ P.address.toNat + (8 * nf + 32) → LiveHolds M a k := by
    intro M hM a k h1 h2
    exact ⟨oN, by rw [hM]; exact Array.mem_push_self, by rw [hoN], by simp [hoN]; omega,
      by simp [hoN]; omega, by simp [hoN]; omega⟩
  obtain ⟨m2, hcp⟩ : ∃ m2, m1.memcpy P ⟨UInt64.ofNat g.a⟩ (8 * nf + 24) = .ok m2 := by
    rw [memcpy_eq _ _ _ _ hov']
    apply copyLoop_ok
    intro i hi
    simp [List.mem_range'] at hi
    rw [hcP]
    exact ⟨hlive m1 hm1o _ 1 (by omega) (by omega),
      ⟨og, by rw [hm1o]; exact Array.mem_push_of_mem _ (Array.mem_of_getElem? hog), hogl, by omega,
        by omega, by omega⟩, by omega, by omega⟩
  have ho2 : m2.objects = m1.objects := (copyLoop_spec P ⟨UInt64.ofNat g.a⟩ _
    (by rw [memcpy_eq _ _ _ _ hov'] at hcp; exact hcp) List.nodup_range'
    (fun i hi => by simp [List.mem_range'] at hi; rw [hcP]; omega)
    (fun i hi j hj => by simp [List.mem_range'] at hi hj; rw [hcP]; omega)).1
  obtain ⟨m3, hst1⟩ := llvmStore_i64_ok (hlive m2 (by rw [ho2, hm1o]) P.address.toNat 8 (by omega)
    (by omega)) (by omega) (BitVec.ofNat 64 (RC.initWord cloTag 0 (8 * nf + 32)))
  rw [ptrAt_toNat] at hst1
  obtain ⟨ho3, -, -, -⟩ := MemoryState.llvmStore_objects hst1
  obtain ⟨m4, hst2⟩ := llvmStore_i16_ok (hlive m3 (by rw [ho3, ho2, hm1o]) (P.address.toNat + 18) 2
    (by omega) (by omega)) (by omega) (BitVec.ofNat 16 (nf + 1))
  obtain ⟨ho4, -, -, -⟩ := MemoryState.llvmStore_objects hst2
  obtain ⟨m5, hst3⟩ := llvmStore_ptr_ok (hlive m4 (by rw [ho4, ho3, ho2, hm1o])
    (P.address.toNat + (8 * nf + 24)) 8 (by omega) (by omega)) (by omega) q
  exact ⟨m2, m3, m4, m5, hcp, hst1, hst2, hst3⟩

set_option maxHeartbeats 4000000 in
/-- The block `partial` whose allocation `pg_alloc(8 * nf + 32)` fails: the run fails with the
    same error. -/
theorem apPartial_allocFail (nf : Nat) (m : MemoryState) (f : Nat)
    (regs : Regs) (h9 : regs "c9" = some (.int 64 (.val (BitVec.ofNat 64 8))))
    (h12 : regs "v12" = some (.int 64 (.val (BitVec.ofNat 64 (8 * nf)))))
    {e : Option OperationPtr}
    (hal : call (sym "pg_alloc") #[.int 64 (.val (BitVec.ofNat 64 (8 * nf + 32)))] m = .fail e) :
    runFrom T call applyRCLit.blocks (f + 1) apPartial.ops.toList apPartial.term regs m = .fail e := by
  have hm8 : BitVec.ofNat 64 (8 * nf) + BitVec.ofNat 64 24 = BitVec.ofNat 64 (8 * nf + 24) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add] <;> omega
  have hm32 : BitVec.ofNat 64 (8 * nf + 24) + BitVec.ofNat 64 8 = BitVec.ofNat 64 (8 * nf + 32) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add] <;> omega
  simp (maxSteps := 2000000) [apPartial, applyRCLit, runFrom, execOps, execOp, regs_set_apply,
    Regs.int, binopSem, castSem, blockOf, Id.run, LLVM.Int.add, h9, h12, hm8, hm32, hal]

/-- `apPartial_robj` with the view's header store discharged: the new object is live in the view,
    so the store of `headerWord cloTag 0` succeeds. -/
theorem apPartial_robj' {R : RtCtx} {C D : List Nat} {m₀ m₀5 m5 : MemoryState} {c nf x : Nat}
    {P : Pointer} {f : Name} {us : List IVal} {vx : IVal}
    (hv5 : CountViewD C D m₀5 m5) (hinv5 : HeapInv m₀5) (hext5 : Extends m₀ m₀5)
    (hgl5 : GlobalsOK m₀5) {iA : Nat}
    (hobj5 : m₀5.objects[iA]? = some { base := P.address, size := 8 * nf + 32, frame := none })
    (hPl : P.address.toNat + (8 * nf + 32) < 2 ^ 64) (hP2 : P.address.toNat % 2 = 0)
    (hP0 : P.address.toNat ≠ 0)
    (hfr : ∀ a, HeapHolds m₀ a 1 → a < P.address.toNat)
    (hcp5 : ∀ i, 8 ≤ i → i < 8 * nf + 24 → (i < 18 ∨ 20 ≤ i) → ∀ v,
      m₀.byte (UInt64.ofNat (c + i)) = ⟨v, 0⟩ → m₀5.byte (UInt64.ofNat (P.address.toNat + i)) = ⟨v, 0⟩)
    (hnf5 : BytesVal m₀5 (P.address.toNat + 18) 2 (nf + 1))
    (hx5 : BytesVal m₀5 (P.address.toNat + (8 * nf + 24)) 8 x)
    (hm5 : BytesVal m5 P.address.toNat 8 (RC.initWord cloTag 0 (8 * nf + 32)))
    (hclo : ClosureAt m₀ c (R.cloSym f) (R.arity f) nf) (hfs : RFields R m₀ us (c + cloObjOff 0))
    (hus : us.length = nf) (hrx : RObj R m₀ vx x) (hlt : nf + 1 < R.arity f) :
    ∃ m₀6, CountViewD (P.address.toNat :: C) D m₀6 m5 ∧ HeapInv m₀6 ∧ Extends m₀ m₀6 ∧
      GlobalsOK m₀6 ∧ RObj R m₀6 (.pap f (us ++ [vx])) P.address.toNat := by
  obtain ⟨m₀6, hs⟩ := llvmStore_i64_ok (m := m₀5) (a := P.address.toNat)
    ⟨_, Array.mem_of_getElem? hobj5, rfl, show P.address.toNat ≤ P.address.toNat by omega,
      show P.address.toNat + 8 ≤ P.address.toNat + (8 * nf + 32) by omega,
      show P.address.toNat + (8 * nf + 32) < 2 ^ 64 by omega⟩ hP0 (BitVec.ofNat 64 (headerWord cloTag 0))
  exact ⟨m₀6, apPartial_robj hv5 hinv5 hext5 hgl5 hobj5 hPl hP2 hfr hcp5 hnf5 hx5 hm5 hclo hfs hus
    hrx hlt hs⟩

set_option maxHeartbeats 1000000 in
/-- **The tail of the unique case of the partial path**: from the block `pu` (the old closure `g`
    at count 1; the new closure at `P` built by the block `partial`, with the view through the
    block), `pg_free` on `g` and the return of `P` give `ApplySpecC`'s postcondition after the
    callee's `popFrame`. -/
theorem apPartial_tailU (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    {R : RtCtx} {Pg : IProg} {f : Name} {us : List IVal} {vx : IVal} {ar : Nat}
    (hPar : Pg.arity? f = some ar) (hlt' : us.length + 1 < ar)
    {U s t : List CEnt} {g : CEnt} {x : Nat} {Tx : List Nat} {k nf d : Nat}
    {M m5 m₀ m₀5 : MemoryState} {D5 : List Nat} {P : Pointer}
    (hch : CHeap U M (s ++ g :: t) (g.a :: x :: Tx)) (hcl : CClosed (s ++ g :: t) (g.a :: x :: Tx))
    (h1 : refs (s ++ g :: t) (g.a :: x :: Tx) g.a = 1)
    (hbud : total (s ++ g :: t) (g.a :: x :: Tx) + (nf + k) < 2 ^ 32)
    (hN : NewObj M m5
      { a := P.address.toNat, ws := g.ws ++ [x], i := M.objects.size, s := 8 * nf + 32 })
    (hcc5 : CClo m5
      { a := P.address.toNat, ws := g.ws ++ [x], i := M.objects.size, s := 8 * nf + 32 } 1)
    (hm5 : BytesVal m5 P.address.toNat 8 (RC.initWord cloTag 0 (8 * nf + 32)))
    (hv5 : CountViewD (U.map CEnt.a) D5 m₀5 m5) (hinv5 : HeapInv m₀5) (hext5 : Extends m₀ m₀5)
    (hgl5 : GlobalsOK m₀5) {iA : Nat}
    (hobj5 : m₀5.objects[iA]? = some { base := P.address, size := 8 * nf + 32, frame := none })
    (hPl : P.address.toNat + (8 * nf + 32) < 2 ^ 64) (hP2 : P.address.toNat % 2 = 0)
    (hP0 : P.address.toNat ≠ 0)
    (hfr : ∀ a, HeapHolds m₀ a 1 → a < P.address.toNat)
    (hcp5 : ∀ i, 8 ≤ i → i < 8 * nf + 24 → (i < 18 ∨ 20 ≤ i) → ∀ v,
      m₀.byte (UInt64.ofNat (g.a + i)) = ⟨v, 0⟩ →
        m₀5.byte (UInt64.ofNat (P.address.toNat + i)) = ⟨v, 0⟩)
    (hnf5 : BytesVal m₀5 (P.address.toNat + 18) 2 (nf + 1))
    (hx5 : BytesVal m₀5 (P.address.toNat + (8 * nf + 24)) 8 x)
    (hclo : ClosureAt m₀ g.a (R.cloSym f) (R.arity f) nf)
    (hfs : RFields R m₀ us (g.a + cloObjOff 0))
    (hus : us.length = nf) (hrx : RObj R m₀ vx x) (hlt : nf + 1 < R.arity f)
    (fb : Nat) (regs : Regs)
    (h0 : regs "x0" = some (.addr (.val ⟨UInt64.ofNat g.a⟩)))
    (h20 : regs "o20" = some (.addr (.val P))) :
    OkOrFail (runFrom T call applyRCLit.blocks (fb + 1) apPu.ops.toList apPu.term regs m5)
      (fun a => ∃ w, (∃ n, applyVal Pg n (.pap f us) [vx] = .ok w) ∧ IVal.FirstClass w ∧ ∃ p,
        #[a.1] = #[.addr (.val ⟨UInt64.ofNat p⟩)] ∧ p < 2 ^ 64 ∧
        ∃ (U' : List CEnt) (m₀' : MemoryState) (D' : List Nat) (G' : List CEnt),
          CountViewD (U'.map CEnt.a) D' m₀' (a.2.popFrame d) ∧ HeapInv m₀' ∧ Extends m₀ m₀' ∧
          RObj R m₀' w p ∧ CHeap U' (a.2.popFrame d) G' (p :: Tx) ∧ CClosed G' (p :: Tx) ∧
          total G' (p :: Tx) + k < 2 ^ 32) := by
  have hgG : g ∈ s ++ g :: t := by simp
  have hgU : g ∈ U := hch.sub g hgG
  have hgs : 8 ≤ g.s := (hch.obj g hgG).size
  have hgP : g.a + g.s < P.address.toNat := by
    obtain ⟨o, ho, hb, hs⟩ := hch.uobj g hgU
    have h := hN.past o (Array.mem_of_getElem? ho)
    change o.base.toNat + o.size < P.address.toNat at h
    omega
  obtain ⟨hpf, hchU, hclU, htotU⟩ := apPartial_heapUnique (Lx := [x]) (Tk := Tx) hch hcl h1 hN rfl
    (Or.inr hcc5)
  have hfr' := hpf
  rw [← hfree] at hfr'
  rw [apPu_run fb regs m5 _ h0 h20 hfr']
  refine OkOrFail.ok ?_
  obtain ⟨i6, hv6⟩ := hv5.free hpf
  obtain ⟨D7, hv7⟩ := hv6.ofDFrame (DFrame.popFrame ([] : List CEnt) _ d) (by simp)
  have hm7 : BytesVal (({ m5 with objects := m5.objects.modify g.i fun o => { o with live := false } } :
      MemoryState).popFrame d) P.address.toNat 8 (RC.initWord cloTag 0 (8 * nf + 32)) :=
    ((DFrame.kill_at g).trans (DFrame.popFrame [] _ d) (by simp)).byteVal hm5 (by omega)
      (fun e' he' => by
        rw [List.mem_singleton] at he'
        rw [he']; exact .inr (by omega))
  obtain ⟨m₀6, hv8, hinv6, hext6, -, hrobj⟩ := apPartial_robj' hv7 hinv5 hext5 hgl5 hobj5 hPl hP2 hP0
    hfr hcp5 hnf5 hx5 hm7 hclo hfs hus hrx hlt
  obtain ⟨e, he⟩ : ∃ e : CEnt,
      e = { a := P.address.toNat, ws := g.ws ++ [x], i := M.objects.size, s := 8 * nf + 32 } :=
    ⟨_, rfl⟩
  rw [← he] at hchU hclU htotU
  have hea : e.a = P.address.toNat := by rw [he]
  rw [hea] at hchU hclU htotU
  refine ⟨.pap f (us ++ [vx]), ⟨0 + 1, applyVal_pap_partial hPar hlt'⟩, trivial, P.address.toNat,
    ?_, by omega, e :: U, m₀6, D7, e :: (s ++ t), by rw [List.map_cons, hea]; exact hv8, hinv6,
    hext6, hrobj, hchU.frame (DFrame.popFrame [] _ d) (by simp) (by simp), hclU, ?_⟩
  · show #[RuntimeValue.addr (.val P)] = #[.addr (.val (ptrAt P.address.toNat))]
    rw [ptrAt_toNat]
  · rw [htotU, List.singleton_append]; omega

set_option maxHeartbeats 1000000 in
/-- **The tail of the shared case of the partial path**: from the block `ps` (the old closure `g`
    at count `k' + 2`; the new closure at `P` built by the block `partial`, outside the counted
    heap, with the view through the block), `pg_inc` on the captured words, `pg_dec` on `g` and the
    return of `P` give `ApplySpecC`'s postcondition after the callee's `popFrame`. -/
theorem apPartial_tailS {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hinc : ∀ args m, call (sym "pg_inc") args m = runFuncCFG T call (fi + 4) incFnLit args m)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    {R : RtCtx} {Pg : IProg} {f : Name} {us : List IVal} {vx : IVal} {ar : Nat}
    (hPar : Pg.arity? f = some ar) (hlt' : us.length + 1 < ar)
    {U G : List CEnt} {g : CEnt} (hg : g ∈ G) {x : Nat} {Tx : List Nat} {k k' nf d : Nat}
    {M m5 m₀ m₀5 : MemoryState} {D5 : List Nat} {P : Pointer}
    (hnfw : g.ws.length = nf) (hnf16 : nf < 65536)
    (hch5 : CHeap U m5 G (g.a :: x :: Tx)) (hcl : CClosed G (g.a :: x :: Tx))
    (hk' : refs G (g.a :: x :: Tx) g.a = k' + 2)
    (hbud : total G (g.a :: x :: Tx) + (nf + k) < 2 ^ 32)
    (hU : ∀ e ∈ U, e.a + e.s < P.address.toNat ∧ e.i ≠ M.objects.size)
    (huo : m5.objects[M.objects.size]? =
      some { base := P.address, size := 8 * nf + 32, frame := none })
    (hcc5 : CClo m5
      { a := P.address.toNat, ws := g.ws ++ [x], i := M.objects.size, s := 8 * nf + 32 } 1)
    (htag5 : BytesVal m5 (g.a + 7) 1 245) (hd5 : m5.depth = d + 1)
    (hm5 : BytesVal m5 P.address.toNat 8 (RC.initWord cloTag 0 (8 * nf + 32)))
    (hv5 : CountViewD (U.map CEnt.a) D5 m₀5 m5) (hinv5 : HeapInv m₀5) (hext5 : Extends m₀ m₀5)
    (hgl5 : GlobalsOK m₀5) {iA : Nat}
    (hobj5 : m₀5.objects[iA]? = some { base := P.address, size := 8 * nf + 32, frame := none })
    (hPl : P.address.toNat + (8 * nf + 32) < 2 ^ 64) (hP2 : P.address.toNat % 2 = 0)
    (hP0 : P.address.toNat ≠ 0)
    (hfr : ∀ a, HeapHolds m₀ a 1 → a < P.address.toNat)
    (hcp5 : ∀ i, 8 ≤ i → i < 8 * nf + 24 → (i < 18 ∨ 20 ≤ i) → ∀ v,
      m₀.byte (UInt64.ofNat (g.a + i)) = ⟨v, 0⟩ →
        m₀5.byte (UInt64.ofNat (P.address.toNat + i)) = ⟨v, 0⟩)
    (hnf5 : BytesVal m₀5 (P.address.toNat + 18) 2 (nf + 1))
    (hx5 : BytesVal m₀5 (P.address.toNat + (8 * nf + 24)) 8 x)
    (hclo : ClosureAt m₀ g.a (R.cloSym f) (R.arity f) nf)
    (hfs : RFields R m₀ us (g.a + cloObjOff 0))
    (hus : us.length = nf) (hrx : RObj R m₀ vx x) (hlt : nf + 1 < R.arity f)
    (fb : Nat) (regs : Regs)
    (h0 : regs "x0" = some (.addr (.val ⟨UInt64.ofNat g.a⟩)))
    (h20 : regs "o20" = some (.addr (.val P)))
    (h7 : regs "v7" = some (.int 64 (.val (BitVec.ofNat 64 nf))))
    (h16 : regs "a16" = some (.addr (.val (ptrAt (g.a + 24))))) :
    OkOrFail (runFrom T call applyRCLit.blocks (fb + 2 * nf + 3) apPs.ops.toList apPs.term regs m5)
      (fun a => ∃ w, (∃ n, applyVal Pg n (.pap f us) [vx] = .ok w) ∧ IVal.FirstClass w ∧ ∃ p,
        #[a.1] = #[.addr (.val ⟨UInt64.ofNat p⟩)] ∧ p < 2 ^ 64 ∧
        ∃ (U' : List CEnt) (m₀' : MemoryState) (D' : List Nat) (G' : List CEnt),
          CountViewD (U'.map CEnt.a) D' m₀' (a.2.popFrame d) ∧ HeapInv m₀' ∧ Extends m₀ m₀' ∧
          RObj R m₀' w p ∧ CHeap U' (a.2.popFrame d) G' (p :: Tx) ∧ CClosed G' (p :: Tx) ∧
          total G' (p :: Tx) + k < 2 ^ 32) := by
  have hgA := hch5.obj g hg
  have hgs := hgA.size
  have hglt := hgA.lt
  have heven := hgA.even
  have hc0 := hgA.ne0
  have hUs := hch5.udisj.size
  obtain ⟨regs3, g0, g20, -, g7, g16, gk, hrun3⟩ :=
    apPs_enter (T := T) (call := call) (fb + 2 * nf + 2) regs m5
  rw [hrun3]
  have hchL : CHeap U m5 G ((g.ws.take 0).reverse ++ g.a :: x :: Tx) := by simpa using hch5
  have hclL : CClosed G ((g.ws.take 0).reverse ++ g.a :: x :: Tx) := by simpa using hcl
  have hbL : total G ((g.ws.take 0).reverse ++ g.a :: x :: Tx) + (nf + k) < 2 ^ 32 := by
    simp only [List.take_zero, List.reverse_nil, List.nil_append]; omega
  obtain ⟨regs4, Mn, hrun4, h0', h20', -, ⟨Dn, -⟩, hchn, hcln, hbn, -, -, -, -, hfrn⟩ :=
    apLoopP (B := k) hT hTp fi hinc hg
      (oA := { base := P.address, size := 8 * nf + 32, frame := none }) (iA := M.objects.size)
      (d := d + 1) (by simp) (by omega)
      (fun e he => by have := (hU e he).1; have := hUs e he; show e.a + 4 ≤ P.address.toNat; omega)
      nf 0 regs3 m5 (fb + 1) (by omega) ⟨D5, hv5⟩ hchL hclL hbL htag5 huo hd5 gk
      (by rw [g7, h7, hnfw]) (by rw [g16, h16])
  rw [show fb + 2 * nf + 2 = (fb + 1) + 2 * nf + 1 by omega, hrun4]
  have hcn : refs G (g.ws.reverse ++ g.a :: x :: Tx) g.a =
      refs G (g.a :: x :: Tx) g.a + g.ws.reverse.count g.a := by
    simp only [refs, List.count_append]; omega
  have hcntn : ScalarAt Mn g.a 4 ((k' + g.ws.reverse.count g.a) + 2) := by
    have hcA := hchn.obj g hg
    have := hcA.obj.scalarAt (by omega) (by have := hcA.size; omega) hcA.count
    rw [hcn, hk'] at this
    rwa [show k' + 2 + g.ws.reverse.count g.a = (k' + g.ws.reverse.count g.a) + 2 by omega] at this
  have hpermA : (g.ws.reverse ++ g.a :: x :: Tx).Perm (g.a :: (g.ws.reverse ++ x :: Tx)) :=
    List.perm_middle
  have hp : (g.ws.reverse ++ x :: Tx).Perm ((g.ws ++ [x]) ++ Tx) := by
    rw [List.append_assoc, List.singleton_append]
    exact (List.reverse_perm g.ws).append_right _
  obtain ⟨m', hcall, -, -, G', hsub, hchE, hclE, htotE, hfrE⟩ :=
    apPartial_heapShared hT8 hT hT16 hTp fi hdec hfree (hchn.perm hpermA) (hcln.perm hpermA) hp
      (by omega) heven hc0 hcntn hfrn rfl (Or.inr hcc5) (fun e he => hU e he) ⟨_, huo, rfl, rfl⟩
  rw [apPdone_run fb regs4 Mn m' (by rw [h0', g0]; exact h0) (by rw [h20', g20]; exact h20) hcall]
  refine OkOrFail.ok ?_
  obtain ⟨D6, hv6⟩ := hv5.ofDFrame hfrE (fun e he => List.mem_map.mpr ⟨e, hch5.sub e he, rfl⟩)
  obtain ⟨D7, hv7⟩ := hv6.ofDFrame (DFrame.popFrame ([] : List CEnt) _ d) (by simp)
  have hm7 : BytesVal (m'.popFrame d) P.address.toNat 8 (RC.initWord cloTag 0 (8 * nf + 32)) :=
    (hfrE.trans (DFrame.popFrame [] _ d) (by simp)).byteVal hm5 (by omega)
      (fun e' he' => .inr (by
        have := (hU e' (hch5.sub e' he')).1; have := hUs e' (hch5.sub e' he'); omega))
  obtain ⟨m₀6, hv8, hinv6, hext6, -, hrobj⟩ := apPartial_robj' hv7 hinv5 hext5 hgl5 hobj5 hPl hP2 hP0
    hfr hcp5 hnf5 hx5 hm7 hclo hfs hus hrx hlt
  obtain ⟨e, he⟩ : ∃ e : CEnt,
      e = { a := P.address.toNat, ws := g.ws ++ [x], i := M.objects.size, s := 8 * nf + 32 } :=
    ⟨_, rfl⟩
  rw [← he] at hchE hclE htotE
  have hea : e.a = P.address.toNat := by rw [he]
  rw [hea] at hchE hclE htotE
  refine ⟨.pap f (us ++ [vx]), ⟨0 + 1, applyVal_pap_partial hPar hlt'⟩, trivial, P.address.toNat,
    ?_, by omega, e :: U, m₀6, D7, e :: G', by rw [List.map_cons, hea]; exact hv8, hinv6,
    hext6, hrobj, hchE.frame (DFrame.popFrame [] _ d) (by simp) (by simp), hclE, ?_⟩
  · show #[RuntimeValue.addr (.val P)] = #[.addr (.val (ptrAt P.address.toNat))]
    rw [ptrAt_toNat]
  · rw [htotE]
    have := sum_length_sublist hsub
    simp only [total, List.length_append, List.length_cons, List.length_reverse,
      List.length_nil] at hbn ⊢
    omega

set_option maxHeartbeats 2000000 in
/-- **`pg_apply_1` on a closure that the application leaves unsaturated** (`nf + 1 < arity`):
    the emitted `pg_apply_1` satisfies `ApplySpecC` for the closures `pap f us` with
    `us.length = nf`; the result is the closure `pap f (us ++ [vx])`. The budget `nf` covers the
    captured references that the shared case increments. `pg_alloc` is the allocator. -/
theorem applySpecC_pap {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hinc : ∀ args m, call (sym "pg_inc") args m = runFuncCFG T call (fi + 4) incFnLit args m)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    (halloc : ∀ args m, call (sym "pg_alloc") args m = pgAlloc args m)
    {call' : CallOracle} {F : Nat}
    (happ : ∀ args m, call' (sym "pg_apply_1") args m = runFuncCFG T call F applyRCLit args m)
    {R : RtCtx} {Pg : IProg} {f : Name} {nf ar : Nat} (hsz : 8 * nf + 32 < 2 ^ 16)
    (har : R.arity f = ar) (hPar : Pg.arity? f = some ar) (hlt : nf + 1 < ar) :
    ApplySpecC R Pg call' (fun _ _ => nf) (fun vc _ => ∃ us, vc = .pap f us ∧ us.length = nf) := by
  refine ⟨fun U G c x Tx vc vx k m m₀ D hv hinv hgl hrc hrx hc hx hch hcl hbud hpre => ?_⟩
  obtain ⟨us, rfl, hus⟩ := hpre
  have hrc' := hrc
  simp only [RObj] at hrc'
  obtain ⟨hclo, hfs, -⟩ := hrc'
  obtain ⟨g, hg, rfl, hws, hcc, har', hnf'', hcnt, -, -, -, -⟩ := cloFactsN hv hch hcl hrc
  rw [hus] at hws hnf'' hclo
  rw [har] at har'
  have hlt2 : nf + 1 < R.arity f := by rw [har]; exact hlt
  have hlt' : us.length + 1 < ar := by rw [hus]; exact hlt
  have hgs := hcc.size
  have hglt := hcc.lt
  have hc0 := hcc.ne0
  have hgU := hch.sub g hg
  rw [hws] at hglt hgs
  have hfM : DFrame ([] : List CEnt) m ({ m with depth := m.depth + 1 } : MemoryState) :=
    DFrame.depth [] m _
  have hccM : CClo ({ m with depth := m.depth + 1 } : MemoryState) g (refs G (g.a :: x :: Tx) g.a) :=
    hfM.cClo hcc (by simp) (by simp)
  have hchM : CHeap U ({ m with depth := m.depth + 1 } : MemoryState) G (g.a :: x :: Tx) :=
    hch.frame hfM (by simp) (by simp)
  obtain ⟨DM, hvM⟩ := hv.ofDFrame hfM (by simp)
  have hN1 := refs_cons_self G (x :: Tx) g.a
  rw [happ, applyRCLit_entry]
  refine OkOrFail.bind ?_ (fun a ha => OkOrFail.ok ha)
  refine okOrFail_runFrom (2 * nf + 6) (fun fu => ?_) F
  obtain ⟨r1, e0, e1, -, e7, e9, e10, e12, e16, ⟨b, e15, hb⟩, hrun1⟩ :=
    apEntry_partial (call := call) hT16 hT g.a (by omega) hc0 ({ m with depth := m.depth + 1 })
      (fu + 2 * nf + 5)
      (Regs.set (Regs.set (fun _ => none) "x1" (.addr (.val ⟨UInt64.ofNat x⟩))) "x0"
        (.addr (.val ⟨UInt64.ofNat g.a⟩))) (by simp [Regs.set]) har' hnf'' hcnt (by omega) hlt
  rw [show fu + (2 * nf + 6) = (fu + 2 * nf + 5) + 1 by omega, hrun1]
  rcases alloc_cases ({ m with depth := m.depth + 1 } : MemoryState) (UInt64.ofNat (8 * nf + 32))
      none with hal | ⟨⟨m1, P⟩, hal⟩
  · have hcallA : call (sym "pg_alloc") #[.int 64 (.val (BitVec.ofNat 64 (8 * nf + 32)))]
        ({ m with depth := m.depth + 1 } : MemoryState) = .fail none := by
      rw [halloc, pgAlloc_eq, hal] <;> rfl
    rw [show fu + 2 * nf + 5 = (fu + 2 * nf + 4) + 1 by omega,
      apPartial_allocFail nf _ (fu + 2 * nf + 4) r1 e9 e12 hcallA]
    exact .inl ⟨none, rfl⟩
  have hcallA : call (sym "pg_alloc") #[.int 64 (.val (BitVec.ofNat 64 (8 * nf + 32)))]
      ({ m with depth := m.depth + 1 } : MemoryState) = .ok (m1, #[.addr (.val P)]) := by
    rw [halloc, pgAlloc_eq, hal] <;> rfl
  obtain ⟨hm1, hlt64, hpast, h16P, h64k⟩ := alloc_ok hal
  have hsn : (UInt64.ofNat (8 * nf + 32)).toNat = 8 * nf + 32 :=
    UInt64.toNat_ofNat_of_lt' (show 8 * nf + 32 < UInt64.size by unfold UInt64.size; omega)
  rw [hsn] at hlt64
  obtain ⟨og, hog, hogl, -, hogb, hogs, hoglt⟩ := hcc.obj
  have hgP : g.a + g.s < P.address.toNat := by
    have := hpast og (Array.mem_of_getElem? hog); omega
  obtain ⟨m2, m3, m4, m5, hcp, hst1, hst2, hst3⟩ :=
    apPartial_mem_ok ⟨UInt64.ofNat x⟩ hccM hws hsz hal
  obtain ⟨hcc5, hm5⟩ := apPartial_cclo hccM hws hsz hx hal hcp hst1 hst2 hst3
  have hN := apPartial_newObj hccM hws hsz hal hcp hst1 hst2 hst3
  have hsrcm : LiveHolds ({ m with depth := m.depth + 1 } : MemoryState) g.a (8 * nf + 24) :=
    ⟨og, Array.mem_of_getElem? hog, hogl, by omega, by omega, by omega⟩
  have hsrc₀ : LiveHolds m₀ g.a (8 * nf + 24) := by
    obtain ⟨o, ho, hl, -, h1, h2, h3⟩ := hclo.2.2.2.2
    unfold cloObjOff at h2
    exact ⟨o, ho, hl, h1, by omega, h3⟩
  have hsC : ∀ i < 8 * nf + 24, (∀ c' ∈ U.map CEnt.a, g.a + i < c' ∨ c' + 6 ≤ g.a + i) ∨ i < 6 := by
    intro i hi
    by_cases h6 : i < 6
    · exact .inr h6
    · refine .inl fun c' hc' => ?_
      have := hch.udisj.rcAvoid hgU (b := g.a + i) (k := 1) (by omega) (by omega) c' hc'
      omega
  obtain ⟨m₀5, D5, hv5, hinv5, hext5, hgl5, hF5, hobjm5, -, hPl, hobj₀5, hcp5, hnf5, hx5⟩ :=
    apPartial_view hvM hinv hgl hal hsz hcp hst1 hst2 hst3 hc0 (by omega) hx hsrc₀ hsrcm hsC
  have hfr : ∀ a, HeapHolds m₀ a 1 → a < P.address.toNat := fun a ha => by
    obtain ⟨o', ho', -, -, h1, h2, -⟩ := ha
    have := hv.objs_past hpast o' ho'; omega
  have hst1' : m2.llvmStore P (.int 64 ((LLVM.Int.val 17654110539292344321#64).or
      ((LLVM.Int.val (BitVec.ofNat 64 (8 * nf + 32))).shl (LLVM.Int.val 32#64)))) = .ok m3 := by
    rw [partialHdr_eq (by omega)]; exact hst1
  have hr0 : r1 "x0" = some (.addr (.val ⟨UInt64.ofNat g.a⟩)) := by rw [e0]; simp [Regs.set]
  have hr1 : r1 "x1" = some (.addr (.val ⟨UInt64.ofNat x⟩)) := by rw [e1]; simp [Regs.set]
  have hUP : ∀ e ∈ U, e.a + e.s < P.address.toNat ∧ e.i ≠ m.objects.size := by
    intro e he
    obtain ⟨o, ho, hb', hs'⟩ := hch.uobj e he
    have h := hpast o (Array.mem_of_getElem? ho)
    exact ⟨by omega, by have := (Array.getElem?_eq_some_iff.mp ho).1; omega⟩
  by_cases h1 : refs G (g.a :: x :: Tx) g.a = 1
  · have hb1 : b = 1#1 := hb.mpr h1
    subst hb1
    obtain ⟨r2, f0, f20, -, -, hrun2⟩ := apPartial_runu g.a nf (by omega) _ m1 m2 m3 m4 m5
      (fu + 2 * nf + 4) r1 hr0 hr1 e9 e10 e12 e15 (by omega) hcallA hcp hst1' hst2 hst3
    rw [show fu + 2 * nf + 5 = (fu + 2 * nf + 4) + 1 by omega, hrun2]
    obtain ⟨s, t, rfl⟩ := List.append_of_mem hg
    rw [show fu + 2 * nf + 4 = (fu + 2 * nf + 3) + 1 by omega]
    exact apPartial_tailU hfree hPar hlt' hchM hcl h1 hbud hN hcc5 hm5 hv5 hinv5 hext5 hgl5 hobj₀5
      hPl (by omega) (by omega) hfr hcp5 hnf5 hx5 hclo hfs hus hrx hlt2 _ r2
      (by rw [f0]; exact hr0) f20
  · have hb1 : b ≠ 1#1 := fun h => h1 (hb.mp h)
    obtain ⟨k', hk'⟩ : ∃ k', refs G (g.a :: x :: Tx) g.a = k' + 2 :=
      ⟨refs G (g.a :: x :: Tx) g.a - 2, by omega⟩
    obtain ⟨r2, f0, f20, f7, f16, hrun2⟩ := apPartial_runs g.a nf (by omega) _ m1 m2 m3 m4 m5
      (fu + 2 * nf + 4) r1 hr0 hr1 e9 e10 e12 e15 hb1 (by omega) hcallA hcp hst1' hst2 hst3
    rw [show fu + 2 * nf + 5 = (fu + 2 * nf + 4) + 1 by omega, hrun2]
    have hd5 : m5.depth = m.depth + 1 := by
      obtain ⟨-, -, -, d3⟩ := MemoryState.llvmStore_objects hst1
      obtain ⟨-, -, -, d4⟩ := MemoryState.llvmStore_objects hst2
      obtain ⟨-, -, -, d5⟩ := MemoryState.llvmStore_objects hst3
      have hcP : (⟨UInt64.ofNat g.a⟩ : Pointer).address.toNat = g.a :=
        UInt64.toNat_ofNat_of_lt (show g.a < 2 ^ 64 by omega)
      have d2 := copyLoop_depth P ⟨UInt64.ofNat g.a⟩ _
        (by rw [memcpy_eq _ _ _ _ (by rw [hcP]; omega)] at hcp; exact hcp)
      rw [d5, d4, d3, d2, hm1]
    rw [show fu + 2 * nf + 4 = (fu + 1) + 2 * nf + 3 by omega]
    exact apPartial_tailS hT8 hT hT16 hTp fi hinc hdec hfree hPar hlt' hg hws (by omega)
      (hchM.fresh hF5) hcl hk' hbud hUP hobjm5 hcc5 (hF5.byteVal hccM.tag (by omega)) hd5 hm5 hv5
      hinv5 hext5 hgl5 hobj₀5 hPl (by omega) (by omega) hfr hcp5 hnf5 hx5 hclo hfs hus hrx hlt2
      (fu + 1) r2 (by rw [f0]; exact hr0) f20 (by rw [f7, e7]) (by rw [f16, e16])

/-- `applySpecC_pap` at every level of a knot whose `pg_apply_1` is `applyRCLit`. -/
theorem applySpecC_knot_pap [OvfRt] {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) {fi : Nat}
    {fns : List (ByteArray × Nat × MFunc)} {s : ByteArray} {F : Nat}
    (hfns : fns.find? (fun q => q.1 == sym "pg_apply_1") = some (s, F, applyRCLit))
    {R : RtCtx} {Pg : IProg} {f : Name} {nf ar : Nat} (hsz : 8 * nf + 32 < 2 ^ 16)
    (har : R.arity f = ar) (hPar : Pg.arity? f = some ar) (hlt : nf + 1 < ar) :
    ∀ n, ApplySpecC R Pg (knotRC T fi fns n) (fun _ _ => nf)
      (fun vc _ => ∃ us, vc = .pap f us ∧ us.length = nf) := by
  have hs1 : sym "pg_apply_1" ≠ sym "pg_inc" := sym_ne (by decide)
  have hs2 : sym "pg_apply_1" ≠ sym "pg_dec" := sym_ne (by decide)
  have hs3 : sym "pg_apply_1" ≠ sym "pg_free" := sym_ne (by decide)
  have hs4 : sym "pg_apply_1" ≠ sym "pg_alloc" := sym_ne (by decide)
  intro n
  cases n with
  | zero => exact applySpecC_of_fail fun a m => ⟨none, knotRC_zero_fn hs1 hs2 hs3 hs4 a m⟩
  | succ n =>
    obtain ⟨hi, hde, hfr, hal⟩ := knotRC_rt T fi fns n
    refine applySpecC_pap hT8 hT hT16 hTp fi hi hde hfr hal (F := F) (fun a m => ?_) hsz har hPar hlt
    show rcLim T fi [] _ (sym "pg_apply_1") a m = _
    rw [rcLim_other hs1 hs2 hs3 hs4]
    simp only [hfns]

end PureVeir.Proof
