module

public import PureVeir.Proof.Mpn.DivMod
public import PureVeir.Proof.Mpn.Pow
public import PureVeir.Proof.RcBig.RtView
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation
import all Veir.Data.LLVM.Int.Basic
import all Veir.Data.LLVM.Ptr.Basic

/-!
# The runtime functions only add objects: common rules

The specifications of `Proof/Mpn` say of the memory after a call that the live objects are unchanged
(`RtAlloc`), and of the result that it is a number. The counted heap needs more: the freed objects are
unchanged too, new objects lie past the old ones (`Grow`), and a returned number object is new
(`NumNew`) or an argument.

This namespace has `RtAlloc`, `FreshIn`, `NatSpec`, `RetNum`, … under the names of `Proof/Mpn` with these
facts added, so that the proofs of `Proof/Mpn` carry over with small changes. The specifications of the
functions that only write (`LenSpec`, `LimbsSpec`, the kernels, …) are those of `Proof/Mpn`.
-/

@[expose] public section

namespace PureVeir.Proof.RcBig.MpnG

open PureVeir.Proof.Mpn
open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof

export PureVeir.Proof.Mpn (WordsAt)

variable {T : MTy → TypeAttr} {call : CallOracle}

/-! ## The memory relation -/

/-- `RtAlloc` with `Grow`. -/
structure RtAlloc (m m' : MemoryState) : Prop where
  rt : PureVeir.Proof.RtAlloc m m'
  grow : Grow m m'

section
variable {m m' m₁ m₂ : MemoryState}

theorem RtAlloc.ext (h : RtAlloc m m') : Extends m m' := h.rt.ext
theorem RtAlloc.heap (h : RtAlloc m m') : HeapInv m' := h.rt.heap

theorem RtAlloc.refl (h : HeapInv m) : RtAlloc m m := ⟨.refl h, .refl m⟩

theorem RtAlloc.trans (h₁ : RtAlloc m m₁) (h₂ : RtAlloc m₁ m₂) : RtAlloc m m₂ :=
  ⟨h₁.rt.trans h₂.rt, h₁.grow.trans h₂.grow⟩

/-- The bytes `[a, a + n)` are disjoint from every object of `m`, live or freed. -/
def FreshIn (m : MemoryState) (a n : Nat) : Prop :=
  ∀ o ∈ m.objects, o.base.toNat + o.size ≤ a ∨ a + n ≤ o.base.toNat

theorem FreshIn.live {a n : Nat} (h : FreshIn m a n) : Mpn.FreshIn m a n := fun o ho _ => h o ho

theorem FreshIn.sub {a n b k : Nat} (h : FreshIn m a n) (h1 : a ≤ b) (h2 : b + k ≤ a + n) :
    FreshIn m b k := fun o ho => by have := h o ho; omega

theorem FreshIn.apart {a n b k : Nat} (h : FreshIn m a n) (hl : LiveHolds m b k) : Apart a n b k :=
  h.live.apart hl

theorem RtAlloc.writes {a len : Nat} (h : RtAlloc m m₁) (hw : Writes m₁ m₂ a len)
    (hf : FreshIn m a len) (hinv : HeapInv m) : RtAlloc m m₂ := by
  refine ⟨h.rt.writes hw hf.live hinv, fun j o hj => by rw [hw.objects]; exact h.grow.objs j o hj,
    fun j o' hj hle i o hij hi => ?_, fun b hb ho => ?_, hw.globals.trans h.grow.globals⟩
  · rw [hw.objects] at hj hi; exact h.grow.ord j o' hj hle i o hij hi
  · obtain ⟨o, ho', h1, h2⟩ := id ho
    have := hf o ho'
    rw [hw.bytes b hb (by omega), h.grow.bytes b hb ho]

/-- The return from a call. -/
theorem grow_return (hn : NLA m) (h : Grow (enter m) m') : Grow m (m'.popFrame m.depth) := by
  have hget : ∀ (i : Nat) (o : MemoryObject), (m'.popFrame m.depth).objects[i]? = some o →
      ∃ o₁, m'.objects[i]? = some o₁ ∧ o.base = o₁.base ∧ o.size = o₁.size := by
    intro i o hi
    simp only [MemoryState.popFrame, Array.getElem?_map, Option.map_eq_some_iff] at hi
    obtain ⟨o₁, h1, h2⟩ := hi
    refine ⟨o₁, h1, ?_⟩
    split at h2 <;> subst h2 <;> exact ⟨rfl, rfl⟩
  refine ⟨fun i o hi => ?_, fun j o' hj hle i o hij hi => ?_, h.bytes, h.globals⟩
  · have h1 := h.objs i o hi
    by_cases hf : o.frame = some (m.depth + 1)
    · have hl := hn o (Array.mem_of_getElem? hi) _ hf (Nat.lt_succ_self _)
      simp only [MemoryState.popFrame, Array.getElem?_map, h1, Option.map_some, hf, ite_true]
      cases o; simp_all
    · simp only [MemoryState.popFrame, Array.getElem?_map, h1, Option.map_some, hf, ite_false]
  · obtain ⟨o₁, h1, b1, s1⟩ := hget j o' hj
    obtain ⟨o₂, h2, b2, s2⟩ := hget i o hi
    rw [b1, b2, s2]
    exact h.ord j o₁ h1 hle i o₂ hij h2

theorem rtAlloc_return (hn : NLA m) (h : RtAlloc (enter m) m') : RtAlloc m (m'.popFrame m.depth) :=
  ⟨Mpn.rtAlloc_return hn h.rt, grow_return hn h.grow⟩

/-- `RtAlloc.alloc` with `Grow`; the new object is past all others. -/
theorem RtAlloc.alloc {n : UInt64} {p : Pointer} (h : RtAlloc m m₁)
    (ha : m₁.alloc n none = .ok (m₂, p)) :
    RtAlloc m m₂ ∧ FreshIn m p.address.toNat n.toNat ∧
      ObjAt m₂ m₁.objects.size p.address.toNat n.toNat := by
  have hA := allocAt_of_alloc ha
  obtain ⟨h1, h2, h3, -, -⟩ := alloc_ok ha
  obtain ⟨g1, -⟩ := h.rt.alloc hA
  have hsz := h.grow.size
  subst h1
  refine ⟨⟨g1, h.grow.trans ⟨fun j o hj => ?_, fun j o' hj hle i o hij hi => ?_, fun _ _ _ => rfl, rfl⟩⟩,
    fun o ho => ?_, ⟨{ base := p.address, size := n.toNat, frame := none }, by simp, rfl, rfl, rfl, rfl, h2⟩⟩
  · have := (Array.getElem?_eq_some_iff.mp hj).1
    simp only [Array.getElem?_push]; rw [ite_eq_right (by omega)]; exact hj
  · simp only [Array.getElem?_push] at hj hi
    split at hj
    · rw [ite_eq_right (by omega)] at hi
      cases hj; exact h3 o (Array.mem_of_getElem? hi)
    · have := (Array.getElem?_eq_some_iff.mp hj).1; omega
  · obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem ho
    have := h3 _ (Array.mem_of_getElem? (h.grow.objs i _ (Array.getElem?_eq_getElem hi)))
    exact .inl (by omega)

end

/-- **An array of `n` words** (`Mpn.alloc_rule`); it is the last object. -/
theorem alloc_ruleO {m₀ m : MemoryState} (hr : RtAlloc m₀ m) (hn : NLA m) {n : Nat}
    (h : n < 2 ^ 64) :
    OkOrFail (pgAlloc #[argWord n] m) fun r => ObjAt r.1 m.objects.size
        (match r.2.toList with | [.addr (.val p)] => p.address.toNat | _ => 0) n ∧
      RtAlloc m₀ r.1 ∧ NLA r.1 ∧ RtAlloc m r.1 ∧
      ∃ a, r.2 = #[argPtr a] ∧ a % 8 = 0 ∧ 65536 ≤ a ∧ a + n < 2 ^ 64 ∧
        HeapHolds r.1 a n ∧ FreshIn m a n ∧ FreshIn m₀ a n := by
  have hw : (⟨BitVec.ofNat 64 n⟩ : UInt64).toNat = n := word_toNat h
  have e : pgAlloc #[argWord n] m = (m.alloc ⟨BitVec.ofNat 64 n⟩ none >>= fun r =>
      .ok (r.1, #[RuntimeValue.addr (.val r.2)])) := rfl
  rw [e]
  cases ha : m.alloc ⟨BitVec.ofNat 64 n⟩ none with
  | ub e => exact absurd ha (alloc_ne_ub _ _ _ _)
  | fail e => exact .inl ⟨e, rfl⟩
  | ok r =>
    obtain ⟨m', p⟩ := r
    have hA := allocAt_of_alloc ha
    obtain ⟨h1, h2, ho⟩ := hr.alloc ha
    obtain ⟨h3, h4, -⟩ := (RtAlloc.refl hr.heap).alloc ha
    rw [hw] at hA h2 h4 ho
    exact .inr ⟨_, rfl, ho, h1, (allocNone_nla hn ha).1, h3, p.address.toNat, by
      simp [argPtr, ptrAt_self], hA.2.2.2.1, hA.2.2.2.2, hA.2.1, allocAt_heapHolds hA, h4, h2⟩

theorem alloc_rule {m₀ m : MemoryState} (hr : RtAlloc m₀ m) (hn : NLA m) {n : Nat}
    (h : n < 2 ^ 64) :
    OkOrFail (pgAlloc #[argWord n] m) fun r => RtAlloc m₀ r.1 ∧ NLA r.1 ∧ RtAlloc m r.1 ∧
      ∃ a, r.2 = #[argPtr a] ∧ a % 8 = 0 ∧ 65536 ≤ a ∧ a + n < 2 ^ 64 ∧
        HeapHolds r.1 a n ∧ FreshIn m a n ∧ FreshIn m₀ a n :=
  (alloc_ruleO hr hn h).mono fun _ h => h.2

/-! ## The result -/

/-- The number `p` of `m'` is a box, or its header is a new object of 32 bytes and its limbs are at most
    `k` words at `d`. -/
def NatRes (m : MemoryState) (d k : Nat) (m' : MemoryState) (p : Nat) : Prop :=
  p % 2 = 1 ∨ ∃ i l, m.objects.size ≤ i ∧ ObjAt m' i p 32 ∧ BytesVal m' (p + 16) 8 l ∧
    BytesVal m' (p + 24) 8 d ∧ 0 < l ∧ l ≤ k

/-- `pg_limbs_nat` (`Mpn.NatSpec`). -/
def NatSpec (f : Ext) : Prop :=
  ∀ (m : MemoryState) (d : Nat) (ls : List Nat), HeapInv m → NLA m → LimbsAt m d ls → 65536 ≤ d →
    OkOrFail (f #[argPtr d, argWord ls.length] m) fun r =>
      RtAlloc m r.1 ∧ ∃ p, p < 2 ^ 64 ∧ r.2 = #[argPtr p] ∧ NatObj limbRep r.1 p (lval ls) ∧
        NatRes m d ls.length r.1 p

/-- What a function returns: the number `n`, as a box, a new object, or a number of `A`. -/
def RetNumA (A : Nat → Prop) (m : MemoryState) (n : Nat) (r : MemoryState × Array RuntimeValue) :
    Prop :=
  RtAlloc m r.1 ∧ ∃ p, p < 2 ^ 64 ∧ r.2 = #[argPtr p] ∧ NatObj limbRep r.1 p n ∧
    (p % 2 = 1 ∨ A p ∨ NumNew m r.1 p)

/-- What a function returns: the number `n`, as a box or a new object. -/
abbrev RetNum (m : MemoryState) (n : Nat) (r : MemoryState × Array RuntimeValue) : Prop :=
  RetNumA (fun _ => False) m n r

section
variable {A : Nat → Prop} {m m₁ m₂ : MemoryState}

theorem objAt_popFrame {k i a s : Nat} (h : ObjAt m i a s) : ObjAt (m.popFrame k) i a s := by
  obtain ⟨o, hoi, hl, hf, hr⟩ := h
  refine ⟨o, ?_, hl, hf, hr⟩
  simp only [MemoryState.popFrame, Array.getElem?_map, hoi, Option.map_some, hf, reduceCtorEq, ite_false]

theorem _root_.PureVeir.Proof.RcBig.NumNew.popFrame {k p : Nat} (h : NumNew m m₁ p) :
    NumNew m (m₁.popFrame k) p := by
  obtain ⟨i, j, b, s, sd, d, l, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨i, j, b, s, sd, d, l, h1, h2, h3, objAt_popFrame h4, h5, objAt_popFrame h6, h7, h8, h9⟩

theorem _root_.PureVeir.Proof.RcBig.NumNew.left {p : Nat} (h : NumNew m₁ m₂ p) (hg : Grow m m₁) :
    NumNew m m₂ p := by
  obtain ⟨i, j, b, s, sd, d, l, h1, h2, h3⟩ := h
  have := hg.size
  exact ⟨i, j, b, s, sd, d, l, by omega, by omega, h3⟩

/-- The limbs of the result are in a new object. -/
theorem NatRes.new {d k p : Nat} (h : NatRes m₁ d k m₂ p) (hr : RtAlloc m m₁) (h2 : RtAlloc m₁ m₂)
    (hh : HeapHolds m₁ d (8 * k)) (hf : FreshIn m d (8 * k)) : p % 2 = 1 ∨ NumNew m m₂ p := by
  refine h.imp id fun ⟨i, l, hi, ho, h16, h24, hl0, hl⟩ => ?_
  obtain ⟨o, hom, hlo, hfo, g1, g2, g3⟩ := hh
  obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem hom
  have hsz := hr.grow.size
  have hjm : m.objects.size ≤ j := by
    rcases Nat.lt_or_ge j m.objects.size with hlt | hge
    · have h1 := hr.grow.objs j _ (Array.getElem?_eq_getElem hlt)
      rw [Array.getElem?_eq_getElem hj] at h1
      have h1 := Option.some.inj h1
      have := hf _ (Array.getElem_mem hlt)
      rw [← h1] at this; omega
    · exact hge
  exact ⟨i, j, m₁.objects[j].base.toNat, 32, m₁.objects[j].size, d, l, by omega, hjm, by omega, ho,
    Nat.le_refl _, ⟨_, h2.grow.objs j _ (Array.getElem?_eq_getElem hj), hlo, hfo, rfl, rfl, g3⟩, h16, h24,
    g1, by omega⟩

/-- The return of the number that `pg_limbs_nat` gives (`Mpn.ret_num`): its limbs are in a new array. -/
theorem ret_num (hnla : NLA m) (h1 : RtAlloc (enter m) m₁) (h2 : RtAlloc m₁ m₂) {p n d k : Nat}
    (hp : p < 2 ^ 64) (h : NatObj limbRep m₂ p n ∧ NatRes m₁ d k m₂ p)
    (hh : HeapHolds m₁ d (8 * k)) (hf : FreshIn (enter m) d (8 * k)) :
    RetNumA A m n (m₂.popFrame m.depth, #[argPtr p]) :=
  ⟨rtAlloc_return hnla (h1.trans h2), p, hp, rfl, h.1.mono (extends_popFrame _ _),
    (h.2.new h1 h2 hh hf).imp id fun h => .inr (NumNew.popFrame (m := m) h)⟩

/-- The return of a box. -/
theorem ret_box (hnla : NLA m) (h1 : RtAlloc (enter m) m₁) {n c : Nat} (hc : c < 2 ^ 63) (h : n = c) :
    RetNumA A m n (m₁.popFrame m.depth, #[argPtr (boxWord c)]) :=
  ⟨rtAlloc_return hnla h1, boxWord c, boxWord_lt hc, rfl, .inl ⟨by omega, by rw [h]⟩,
    .inl (by simp only [boxWord]; omega)⟩

/-- The result of a callee (`Mpn.ret_call`). -/
theorem ret_call (hnla : NLA m) (h1 : RtAlloc (enter m) m₁) {n : Nat}
    {r : MemoryState × Array RuntimeValue} (h : RetNum m₁ n r) :
    ∃ v, r.2 = #[v] ∧ RetNumA A m n (r.1.popFrame m.depth, #[v]) := by
  obtain ⟨h2, p, hp, h3, h4, h5⟩ := h
  exact ⟨_, h3, rtAlloc_return hnla (h1.trans h2), p, hp, rfl, h4.mono (extends_popFrame _ _),
    h5.imp id (.imp (fun h => h.elim) fun h =>
      NumNew.popFrame (m := m) (NumNew.left (m := enter m) h h1.grow))⟩

end

/-! ## The rules for operands -/

theorem limbs_rule {f : Ext} (hf : LimbsSpec f) {m₀ m : MemoryState} (hinv : HeapInv m₀)
    (hr : RtAlloc m₀ m) (hn : NLA m) {rp N a : Nat} {as : List Nat} (hN : 8 ≤ N)
    (hh : HeapHolds m rp N) (hfr : FreshIn m₀ rp N) (ha : a < 2 ^ 64) (hv : View m₀ a as) :
    OkOrFail (f #[argPtr a, argPtr rp] m) fun r => ∃ p, r.2 = #[argPtr p] ∧ RtAlloc m₀ r.1 ∧
      NLA r.1 ∧ HeapHolds r.1 rp N ∧ Writes m r.1 rp 8 ∧ Source r.1 rp N p as ∧
      ((a % 2 = 0 ∧ r.1 = m ∧ Apart rp N p (8 * as.length)) ∨ a % 2 = 1) :=
  (Mpn.limbs_rule hf hinv hr.rt hn hN hh hfr.live ha hv).mono fun _ ⟨p, h1, _, h3, h4, h5, h6⟩ =>
    ⟨p, h1, hr.writes h5 (hfr.sub (Nat.le_refl _) (by omega)) hinv, h3, h4, h5, h6⟩

theorem limbs_in {f : Ext} (hf : LimbsSpec f) {m₀ m : MemoryState} (hinv : HeapInv m₀)
    (hr : RtAlloc m₀ m) (hn : NLA m) {rp N off a : Nat} {as : List Nat} (hN : off + 8 ≤ N)
    (hh : HeapHolds m rp N) (hfr : FreshIn m₀ rp N) (ha : a < 2 ^ 64) (hv : View m₀ a as) :
    OkOrFail (f #[argPtr a, argPtr (rp + off)] m) fun r => ∃ p, r.2 = #[argPtr p] ∧
      RtAlloc m₀ r.1 ∧ NLA r.1 ∧ Writes m r.1 (rp + off) 8 ∧ WordsAt r.1 p as ∧
      ((p = rp + off ∧ as.length = 1) ∨ Apart rp N p (8 * as.length)) :=
  (Mpn.limbs_in hf hinv hr.rt hn hN hh hfr.live ha hv).mono fun _ ⟨p, h1, _, h3, h4, h5⟩ =>
    ⟨p, h1, hr.writes h4 (hfr.sub (by omega) (by omega)) hinv, h3, h4, h5⟩

theorem store_first {m₀ m : MemoryState} {rp n : Nat} (hinv : HeapInv m₀) (hr : RtAlloc m₀ m)
    (hh : HeapHolds m rp n) (hn : 8 ≤ n) (hfr : FreshIn m₀ rp n) :
    ∃ m', m.llvmStore (ptrAt rp) (argWord 0) = .ok m' ∧ RtAlloc m₀ m' ∧ Writes m m' rp 8 ∧
      WordsAt m' rp [0] := by
  obtain ⟨m', h1, -, h3, h4⟩ := Mpn.store_first hinv hr.rt hh hn hfr.live
  exact ⟨m', h1, hr.writes h3 (hfr.sub (Nat.le_refl _) (by omega)) hinv, h3, h4⟩

/-! ## `pg_limbs_nat` -/

/-- The words of a number object, as bytes. -/
theorem _root_.PureVeir.Proof.Mpn.LimbObj.vals {m : MemoryState} {a d : Nat} {ls : List Nat}
    (h : LimbObj m a d ls) : BytesVal m (a + 16) 8 ls.length ∧ BytesVal m (a + 24) 8 d :=
  ⟨BytesVal.of_scalarAt h.size, BytesVal.of_scalarAt h.digits⟩

/-- **Normalisation, for every number of limbs** (`Mpn.natFn_spec`). -/
theorem natFn_spec {sg : IntegerType.Signedness} (hT : (T (.i 64)).val = .integerType ⟨64, sg⟩)
    (hal : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m) (F : Nat) :
    NatSpec (runFuncCFG T call F natFn) := by
  intro m d ls hinv hnla hl hlow
  have hdl := hl.1.lt
  have hinv' : HeapInv (enter m) := heapInv_depth hinv _
  have hl' : LimbsAt (enter m) d ls := hl
  refine Safe.func (b := Mpn.natEntry)
    (rest := [natHead, natTest, hopBlock "next" "head" [("j", .i 64)], natTop, natSmall, natBox,
      natZero, natObjB]) rfl rfl
    (P := fun r => RtAlloc m r.1 ∧ ∃ p, p < 2 ^ 64 ∧ r.2 = #[argPtr p] ∧
      NatObj limbRep r.1 p (lval ls) ∧ NatRes m d ls.length r.1 p) ?_ F
  have b1 : blockOf natFn.blocks "head" = some natHead := rfl
  have b2 : blockOf natFn.blocks "test" = some natTest := rfl
  have b3 : blockOf natFn.blocks "top" = some natTop := rfl
  have b4 : blockOf natFn.blocks "small" = some natSmall := rfl
  have b5 : blockOf natFn.blocks "box" = some natBox := rfl
  have b6 : blockOf natFn.blocks "zero" = some natZero := rfl
  have b7 : blockOf natFn.blocks "obj" = some natObjB := rfl
  -- a box as the result
  have hbox : ∀ v, v < 2 ^ 63 → lval ls = v → RtAlloc m ((enter m).popFrame m.depth) ∧
      ∃ p, p < 2 ^ 64 ∧ #[argPtr (boxWord v)] = #[argPtr p] ∧
        NatObj limbRep ((enter m).popFrame m.depth) p (lval ls) ∧
        NatRes m d ls.length ((enter m).popFrame m.depth) p := fun v hv he =>
    ⟨rtAlloc_return hnla (RtAlloc.refl hinv'), _, boxWord_lt hv, rfl, .inl ⟨by omega, by rw [he]⟩,
      .inl (by simp only [boxWord]; omega)⟩
  -- an object as the result
  have hobj : ∀ (regs : Regs) (k : Nat), regs "d" = some (argPtr d) → regs "k" = some (argWord k) →
      0 < k → k ≤ ls.length → Norm (ls.take k) → lval (ls.take k) = lval ls → 2 ^ 63 ≤ lval ls →
      Enters T call natFn.blocks (fun r => RtAlloc m (r.2.popFrame m.depth) ∧
        ∃ p, p < 2 ^ 64 ∧ #[r.1] = #[argPtr p] ∧ NatObj limbRep (r.2.popFrame m.depth) p (lval ls) ∧
          NatRes m d ls.length (r.2.popFrame m.depth) p)
        regs (enter m) "obj" [] := by
    intro regs k r1 r2 hk0 hk hN hv h63
    simp only [Enters, b7, natObjB]
    run_ops []
    refine Safe.step ?_
    run_ops []
    refine okOrFail_call [argWord mpzBytes] (by run_ops []) (by
      rw [hal]; exact alloc_ruleO (RtAlloc.refl hinv') hnla.depth_succ (by decide)) ?_
    rintro m1 rs ⟨hob, hr1, hn1, hr2, P, rfl, hP8, hP64, hPlt, hh, hf1, hf2⟩
    refine ⟨_, rfl, ?_⟩
    have hPa : (ptrAt P).address.toNat = P := ptrAt_address (by omega)
    simp only [argPtr, hPa] at hob
    have hlk := hl'.take k
    have hlen : (ls.take k).length = k := by rw [List.length_take, Nat.min_eq_left hk]
    have hsep : P + 32 ≤ d ∨ d + 8 * (ls.take k).length ≤ P := by
      obtain ⟨o, ho, hlo, -, g1, g2, -⟩ := hlk.1
      have := hf1 o ho; simp only [mpzBytes] at this; omega
    obtain ⟨m2, m3, m4, m5, s1, s2, s3, s4, -, hw5, ho⟩ := header_rule hinv' hr1.rt hh hf2.live hP8 hP64
      (hlk.mono hr2.ext) hlow hsep
    have hr5 := hr1.writes hw5 hf2 hinv'
    have hob5 : ObjAt m5 (enter m).objects.size P 32 := by
      obtain ⟨o, h1, h2⟩ := hob
      exact ⟨o, by rw [hw5.objects]; exact h1, h2⟩
    obtain ⟨v1, v2⟩ := ho.vals
    rw [hlen] at s3 v1
    simp only [argWord, argPtr] at s1 s2 s3 s4
    simp only [mpzBytes] at hPlt
    have hP' : P < 2 ^ 64 := by omega
    run_ops [r1, r2, s1, s2, s3, s4, gep_ptr P signOff hP', gep_ptr P sizeOff hP',
      gep_ptr P digitsOff hP']
    refine .ok ⟨argPtr P, by run_ops [], rtAlloc_return hnla hr5, P, hP', rfl, .inr ⟨h63, ?_⟩,
      .inr ⟨_, k, Nat.le_refl _, objAt_popFrame hob5, v1, v2, hk0, hk⟩⟩
    exact limbRep.mono (extends_popFrame _ _) ⟨h63, d, _, ho, hN, hv⟩
  have hloop := Safe.loop (T := T) (call := call) (bs := natFn.blocks)
    (Q := fun r => RtAlloc m (r.2.popFrame m.depth) ∧
        ∃ p, p < 2 ^ 64 ∧ #[r.1] = #[argPtr p] ∧ NatObj limbRep (r.2.popFrame m.depth) p (lval ls) ∧
          NatRes m d ls.length (r.2.popFrame m.depth) p)
    (ops := natHead.ops.toList) (term := natHead.term)
    (I := fun k regs m' => m' = enter m ∧ regs "d" = some (argPtr d) ∧
      regs "k" = some (argWord k) ∧ k ≤ ls.length ∧ norm (ls.take k) = norm ls) ?_ ?_
  · refine Safe.step ?_
    simp only [Mpn.natEntry]
    run_ops []
    refine .ok ?_
    simp only [Exits, Enters, b1, natHead]
    run_ops [Option.map_some]
    refine hloop ls.length _ _ ⟨rfl, ?_, ?_, Nat.le_refl _, by rw [List.take_length]⟩
    · run_ops []
    · run_ops []
  · -- no limb is left
    rintro regs m' ⟨rfl, r1, r2, -, hN⟩
    have h0 : lval ls = 0 := by
      rw [List.take_zero] at hN; rw [← lval_norm ls, ← hN]; rfl
    refine Safe.step ?_
    simp only [natHead]
    run_ops [r2, word_eq (show 0 < 2 ^ 64 by decide) (show 0 < 2 ^ 64 by decide)]
    refine .ok ⟨True, inferInstance, by run_ops [argBit], fun _ => ?_, fun h => absurd trivial h⟩
    simp only [Enters, b6, natZero]
    run_ops []
    refine Safe.step ?_
    run_ops []
    exact .ok ⟨argPtr (boxWord 0), by run_ops [boxWord], hbox 0 (by decide) h0⟩
  · -- the limb `k`
    rintro k ih regs m' ⟨rfl, r1, r2, hk, hN⟩
    have hkl : k < ls.length := by omega
    have hv := hl.2.1 _ (List.getElem_mem hkl)
    have htk : ls.take (k + 1) = ls.take k ++ [ls[k]] := List.take_succ_eq_append_getElem hkl
    refine Safe.step ?_
    simp only [natHead]
    run_ops [r2, word_eq (show k + 1 < 2 ^ 64 by omega) (show 0 < 2 ^ 64 by decide)]
    refine .ok ⟨k + 1 = 0, inferInstance, by run_ops [argBit], fun h => absurd h (by omega),
      fun _ => ?_⟩
    simp only [Enters, b2, natTest]
    run_ops []
    refine Safe.step ?_
    have hld := load_limb hT hinv' hl'.words hkl
    simp only [argWord] at hld
    run_ops [r1, r2, word_sub (show 1 ≤ k + 1 by omega), Nat.add_sub_cancel, hld,
      word_eq hv (show 0 < 2 ^ 64 by decide)]
    refine .ok ⟨ls[k] = 0, inferInstance, by run_ops [argBit], fun h => ?_, fun h => ?_⟩
    · refine Enters.hop (t := "head") (args := [("j", .i 64)]) rfl ?_
      simp only [Enters, b1, natHead]
      run_ops [Option.map_some]
      refine ih _ _ ⟨rfl, by run_ops [r1], by run_ops [], by omega, ?_⟩
      rw [← hN, htk, h, norm_snoc_zero (hl.2.1.take k)]
    · have hNk : Norm (ls.take (k + 1)) := by
        rw [htk]; exact norm_snoc (by rw [← htk]; exact hl.2.1.take _) h
      have hval : lval (ls.take (k + 1)) = lval ls := by
        rw [← lval_norm ls, ← hN, lval_norm]
      have hib := isBox_iff hNk
      rw [hval] at hib
      simp only [Enters, b3, natTop]
      run_ops []
      refine Safe.step ?_
      run_ops [word_eq (show k < 2 ^ 64 by omega) (show 0 < 2 ^ 64 by decide)]
      refine .ok ⟨k = 0, inferInstance, by run_ops [argBit], fun h => ?_, fun h => ?_⟩
      · subst h
        rw [htk, List.take_zero, List.nil_append] at hib hval
        rw [lval_singleton] at hval
        simp only [Enters, b4, natSmall]
        run_ops []
        refine Safe.step ?_
        run_ops [word_ult hv (show 2 ^ 63 < 2 ^ 64 by decide)]
        refine .ok ⟨ls[0] < 2 ^ 63, inferInstance, by run_ops [argBit], fun h => ?_, fun h => ?_⟩
        · simp only [Enters, b5, natBox]
          run_ops []
          refine Safe.step ?_
          run_ops []
          refine .ok ⟨argPtr (boxWord ls[0]), ?_, hbox _ h hval.symm⟩
          run_ops [boxWord, Nat.two_mul]
        · refine hobj _ 1 ?_ ?_ (by omega) (by omega) hNk ?_ (by omega)
          · run_ops [r1]
          · run_ops [r2]
          · rw [htk]; simp only [List.take_zero, List.nil_append, lval_singleton]; exact hval
      · refine hobj _ (k + 1) ?_ ?_ (by omega) hk hNk hval ?_
        · run_ops [r1]
        · run_ops [r2]
        · rcases Nat.lt_or_ge (lval ls) (2 ^ 63) with h' | h'
          · have := hib.mpr h'
            rw [htk] at this
            cases k with
            | zero => exact absurd rfl h
            | succ k =>
              have hlen : (ls.take (k + 1) ++ [ls[k + 1]]).length = k + 2 := by
                rw [← htk, List.length_take]; omega
              match hq : ls.take (k + 1) ++ [ls[k + 1]], this, hlen with
              | [], _, h1 => simp at h1
              | [_], _, h1 => simp at h1
              | _ :: _ :: _, h2, _ => simp [isBox] at h2
          · exact h'

/-! ## The callees -/

/-- `Mpn.LimbCalls` with the stronger `NatSpec`. -/
structure LimbCalls (call : CallOracle) : Prop where
  old : Mpn.LimbCalls call
  nat : NatSpec (call (sym "pg_limbs_nat"))

theorem LimbCalls.alloc (h : LimbCalls call) : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m :=
  h.old.alloc
theorem LimbCalls.len (h : LimbCalls call) : LenSpec (call (sym "pg_nat_len")) := h.old.len
theorem LimbCalls.limbs (h : LimbCalls call) : LimbsSpec (call (sym "pg_nat_limbs")) := h.old.limbs
theorem LimbCalls.add (h : LimbCalls call) : LinRun kAdd (call (sym addName)) := h.old.add
theorem LimbCalls.sub (h : LimbCalls call) : LinRun kSub (call (sym subName)) := h.old.sub
theorem LimbCalls.incr (h : LimbCalls call) :
    ScanSpec incrStep (· ≤ 1) (call (sym "pg_limbs_incr")) := h.old.incr
theorem LimbCalls.decr (h : LimbCalls call) :
    ScanSpec decrStep (· ≤ 1) (call (sym "pg_limbs_decr")) := h.old.decr

/-- `Mpn.MulCalls` with the stronger `NatSpec`. -/
structure MulCalls (call : CallOracle) : Prop where
  old : Mpn.MulCalls call
  nat : NatSpec (call (sym "pg_limbs_nat"))

theorem MulCalls.limb (h : MulCalls call) : LimbCalls call := ⟨h.old.limb, h.nat⟩
theorem MulCalls.zero (h : MulCalls call) : ZeroSpec (call (sym "pg_limbs_zero")) := h.old.zero
theorem MulCalls.low (h : MulCalls call) : LowSpec (call (sym "pg_nat_low")) := h.old.low
theorem MulCalls.mul (h : MulCalls call) : MulRun (call (sym mulName)) := h.old.mul
theorem MulCalls.shift (h : MulCalls call) : ShiftRun (call (sym shiftName)) := h.old.shift

/-! ## Specifications of the entry points -/

/-- The argument values of a binary entry point: the addresses of two numbers. -/
def GoodFn2 (f : Ext) (P : Nat → Nat → Prop) (op : Nat → Nat → Nat) : Prop :=
  ∀ (m : MemoryState) (x y a b : Nat), HeapInv m → NLA m → x < 2 ^ 64 → y < 2 ^ 64 →
    NatObj limbRep m x a → NatObj limbRep m y b → P a b →
    OkOrFail (f #[argPtr x, argPtr y] m) (RetNumA (fun p => p = x ∨ p = y) m (op a b))

/-- Not both numbers are boxes. -/
abbrev Big2 (a b : Nat) : Prop := 2 ^ 63 ≤ a ∨ 2 ^ 63 ≤ b

theorem RetNumA.weaken {A B : Nat → Prop} {m : MemoryState} {n : Nat}
    {r : MemoryState × Array RuntimeValue} (h : RetNumA A m n r) (hAB : ∀ p, A p → B p) :
    RetNumA B m n r := by
  obtain ⟨h1, p, h2, h3, h4, h5⟩ := h
  exact ⟨h1, p, h2, h3, h4, h5.imp id (.imp (hAB p) id)⟩

/-- `Mpn.natFn2_of_views`. -/
theorem goodFn2_of_views {f : Ext} {op : Nat → Nat → Nat}
    (h : ∀ (m : MemoryState) (x y : Nat) (as bs : List Nat), HeapInv m → NLA m → x < 2 ^ 64 →
      y < 2 ^ 64 → View m x as → View m y bs → (x % 2 = 0 ∨ y % 2 = 0) →
      OkOrFail (f #[argPtr x, argPtr y] m) (RetNum m (op (lval as) (lval bs)))) :
    GoodFn2 f Big2 op := by
  intro m x y a b hinv hnla hx hy ha hb hab
  have ex := natObj_box_iff ha
  have ey := natObj_box_iff hb
  obtain ⟨as, va, rfl⟩ := ha.view
  obtain ⟨bs, vb, rfl⟩ := hb.view
  exact (h m _ _ as bs hinv hnla hx hy va vb (by omega)).mono fun r h => h.weaken fun _ h => h.elim

/-- `Mpn.natFnAll_of_views`; the result may be the first argument. -/
theorem goodFnAll_of_views {f : Ext} {op : Nat → Nat → Nat}
    (h : ∀ (m : MemoryState) (x y : Nat) (as bs : List Nat), HeapInv m → NLA m → x < 2 ^ 64 →
      y < 2 ^ 64 → View m x as → View m y bs →
      OkOrFail (f #[argPtr x, argPtr y] m) (RetNumA (· = x) m (op (lval as) (lval bs)))) :
    GoodFn2 f (fun _ _ => True) op := by
  intro m x y a b hinv hnla hx hy ha hb _
  obtain ⟨as, va, rfl⟩ := ha.view
  obtain ⟨bs, vb, rfl⟩ := hb.view
  exact (h m _ _ as bs hinv hnla hx hy va vb).mono fun r h => h.weaken fun _ h => .inl h

/-- A binary entry point on all numbers, whose result is a box or a new object. -/
def NewFn2 (f : Ext) (op : Nat → Nat → Nat) : Prop :=
  ∀ (m : MemoryState) (x y a b : Nat), HeapInv m → NLA m → x < 2 ^ 64 → y < 2 ^ 64 →
    NatObj limbRep m x a → NatObj limbRep m y b →
    OkOrFail (f #[argPtr x, argPtr y] m) (RetNum m (op a b))

theorem NewFn2.good {f : Ext} {op : Nat → Nat → Nat} (h : NewFn2 f op) (P : Nat → Nat → Prop) :
    GoodFn2 f P op := fun m x y a b h1 h2 h3 h4 h5 h6 _ =>
  (h m x y a b h1 h2 h3 h4 h5 h6).mono fun _ h => h.weaken fun _ h => h.elim

theorem newFn2_of_views {f : Ext} {op : Nat → Nat → Nat}
    (h : ∀ (m : MemoryState) (x y : Nat) (as bs : List Nat), HeapInv m → NLA m → x < 2 ^ 64 →
      y < 2 ^ 64 → View m x as → View m y bs →
      OkOrFail (f #[argPtr x, argPtr y] m) (RetNum m (op (lval as) (lval bs)))) : NewFn2 f op := by
  intro m x y a b hinv hnla hx hy ha hb
  obtain ⟨as, va, rfl⟩ := ha.view
  obtain ⟨bs, vb, rfl⟩ := hb.view
  exact h m _ _ as bs hinv hnla hx hy va vb

/-- The block that returns the box 0 (`Mpn.zero_enters`). -/
theorem zero_enters {A : Nat → Prop} {bs : List MBlock} (hb : blockOf bs "zero" = some natZero)
    {m m1 : MemoryState} (hnla : NLA m) (hr : RtAlloc (enter m) m1) {n : Nat} (h0 : n = 0) {regs : Regs} :
    Enters T call bs (fun r => RetNumA A m n (r.2.popFrame m.depth, #[r.1])) regs m1 "zero" [] := by
  simp only [Enters, hb, natZero]
  run_ops [bindInto]
  refine Safe.step ?_
  run_ops []
  exact .ok ⟨argPtr (boxWord 0), by run_ops [boxWord], ret_box hnla hr (by decide) h0⟩

/-- `pg_limbs_nat` as the last operation (`Mpn.nat_ret`). -/
theorem nat_ret {A : Nat → Prop} (hN : NatSpec (call (sym "pg_limbs_nat"))) {m m1 : MemoryState}
    (hnla : NLA m) (hr : RtAlloc (enter m) m1) (hn : NLA m1) {d n v : Nat} {ls : List Nat}
    (hl : LimbsAt m1 d ls) (hlen : ls.length = n) (hd : 65536 ≤ d) (hv : lval ls = v)
    (hf : FreshIn (enter m) d (8 * n)) {bs : List MBlock} {regs : Regs}
    {rd rn res : String} (r1 : regs rd = some (argPtr d)) (r2 : regs rn = some (argWord n)) :
    OkOrFail (execOps T call [.call res .ptr "pg_limbs_nat" [(rd, .ptr), (rn, .i 64)]] (regs, m1))
      fun s => Exits T call bs (fun r => RetNumA A m v (r.2.popFrame m.depth, #[r.1])) s.1 s.2
        (.ret (res, .ptr)) := by
  subst hlen hv
  refine okOrFail_call [argPtr d, argWord ls.length] (by simp [r1, r2])
    (hN m1 d ls hr.heap hn hl hd) ?_
  rintro m2 rs ⟨hr2, p, hp, rfl, hO⟩
  refine ⟨_, rfl, ?_⟩
  rw [execOps_nil]
  exact .ok ⟨argPtr p, by simp [Regs.set], ret_num hnla hr hr2 hp hO hl.1 hf⟩

end PureVeir.Proof.RcBig.MpnG
