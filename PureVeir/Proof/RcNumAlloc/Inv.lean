module

public import PureVeir.Proof.RcNumAlloc.Defs
public import PureVeir.Proof.SimCfgCases.CompleteGlobals
import all Veir.Interpreter.Memory

/-!
# The invariant of a run with two allocators

`RInv m₀ m`: `m` is a memory of a run that started at `m₀`: `HeapInv`, `NLA`, the objects of `m₀` have their
places, every new object lies behind all of them, and a new object without a frame is dead. The allocator of
the arena makes no object; the multiplication leaves dead ones only (`OvfRes`); a stack object has a frame.

`RefU x y`: `x` has undefined behaviour, or `x` and `y` are equal. `runFuncCFG_refU`: if this holds of two
oracles on the memories with `RInv m₀`, and the first keeps `RInv m₀`, then it holds of the runs, and the run
over the first keeps `RInv m₀`.
-/

@[expose] public section

namespace PureVeir.Proof.NumAlloc

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof.Arena PureVeir.Proof.Ren
open PureVeir.Proof.RcMain

structure RInv (m₀ m : MemoryState) : Prop where
  heap : HeapInv m
  nla : NLA m
  old : ∀ (i : Nat) (o : MemoryObject), m₀.objects[i]? = some o →
    ∃ o', m.objects[i]? = some o' ∧ o'.base = o.base ∧ o'.size = o.size
  new : ∀ (j : Nat) (o : MemoryObject), m.objects[j]? = some o → m₀.objects.size ≤ j →
    (∀ o₀ ∈ m₀.objects, o₀.base.toNat + o₀.size < o.base.toNat) ∧ (o.frame = none → o.live = false)

theorem RInv.refl {m : MemoryState} (h : HeapInv m) (hn : NLA m) : RInv m m :=
  ⟨h, hn, fun _ o ho => ⟨o, ho, rfl, rfl⟩, fun j o hj hs => by
    have := (Array.getElem?_eq_some_iff.mp hj).1; omega⟩

theorem RInv.freed {m₀ m : MemoryState} (h : RInv m₀ m) : NumFreed m₀ m := fun j o hj hs => h.new j o hj hs

/-- Every object behind all objects of `m` lies behind all objects of `m₀`. -/
theorem RInv.behind {m₀ m : MemoryState} (h : RInv m₀ m) {b : Nat}
    (hb : ∀ o ∈ m.objects, o.base.toNat + o.size < b) :
    ∀ o₀ ∈ m₀.objects, o₀.base.toNat + o₀.size < b := by
  intro o₀ ho₀
  obtain ⟨i, hi⟩ := Array.mem_iff_getElem?.mp ho₀
  obtain ⟨o', h1, h2, h3⟩ := h.old i o₀ hi
  rw [← h2, ← h3]
  exact hb o' (Array.mem_of_getElem? h1)

theorem RInv.of_objects {m₀ m m' : MemoryState} (h : RInv m₀ m) (ho : m'.objects = m.objects)
    (hg : m'.globals = m.globals) (hd : m'.depth = m.depth) : RInv m₀ m' := by
  refine ⟨⟨fun s i hi => ?_, fun o hoo => h.heap.2 o (ho ▸ hoo)⟩, h.nla.of_objects ho hd, fun i o hi => ?_,
    fun j o hj hs => h.new j o (ho ▸ hj) hs⟩
  · rw [ho]; exact h.heap.1 s i (hg ▸ hi)
  · rw [ho]; exact h.old i o hi

theorem RInv.depth_succ {m₀ m : MemoryState} (h : RInv m₀ m) :
    RInv m₀ ({ m with depth := m.depth + 1 } : MemoryState) :=
  ⟨h.heap, h.nla.depth_succ, h.old, h.new⟩

theorem RInv.popFrame {m₀ m : MemoryState} {d : Nat} (h : RInv m₀ m) (hd : m.depth = d + 1) :
    RInv m₀ (m.popFrame d) := by
  have key : ∀ (i : Nat) (o' : MemoryObject), (m.popFrame d).objects[i]? = some o' →
      ∃ o, m.objects[i]? = some o ∧ o'.base = o.base ∧ o'.size = o.size ∧ o'.frame = o.frame ∧
        (o.live = false → o'.live = false) := by
    intro i o' h'
    simp only [MemoryState.popFrame, Array.getElem?_map, Option.map_eq_some_iff] at h'
    obtain ⟨o, ho, rfl⟩ := h'
    exact ⟨o, ho, by split <;> simp⟩
  refine ⟨heapInv_popFrame h.heap d, popFrame_nla h.nla hd, fun i o hi => ?_, fun j o' hj hs => ?_⟩
  · obtain ⟨o', h1, h2, h3⟩ := h.old i o hi
    refine ⟨if o'.frame = some (d + 1) then { o' with live := false } else o', ?_, ?_, ?_⟩
    · simp only [MemoryState.popFrame, Array.getElem?_map, h1, Option.map_some]
    · split <;> exact h2
    · split <;> exact h3
  · obtain ⟨o, h1, h2, h3, h4, h5⟩ := key j o' hj
    obtain ⟨h6, h7⟩ := h.new j o h1 hs
    exact ⟨by rw [h2]; exact h6, fun hf => h5 (h7 (h4 ▸ hf))⟩

theorem RInv.size_le {m₀ m : MemoryState} (h : RInv m₀ m) : m₀.objects.size ≤ m.objects.size := by
  rcases Nat.lt_or_ge m.objects.size m₀.objects.size with hlt | hge
  · obtain ⟨o', h1, -⟩ := h.old _ _ (Array.getElem?_eq_getElem hlt)
    rw [Array.getElem?_eq_none (Nat.le_refl _)] at h1; cases h1
  · exact hge

/-- A stack object. -/
theorem RInv.alloc {m₀ m m' : MemoryState} {n : UInt64} {p : Pointer} (h : RInv m₀ m)
    (ha : m.alloc n (some m.depth) = .ok (m', p)) : RInv m₀ m' ∧ m'.depth = m.depth := by
  obtain ⟨hn, hd⟩ := alloc_nla h.nla ha
  obtain ⟨rfl, hlt, hb, -, hp⟩ := alloc_ok ha
  refine ⟨⟨⟨fun s i hi => ?_, fun o ho => ?_⟩, hn, fun i o hi => ?_, fun j o hj hs => ?_⟩, hd⟩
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
  · simp only [Array.getElem?_push] at hj
    split at hj
    · cases hj
      exact ⟨h.behind hb, fun hf => by cases hf⟩
    · exact h.new j o hj hs

/-- The multiplication. -/
theorem RInv.ovf {m₀ m : MemoryState} {a : Array RuntimeValue} {r : MemoryState × Array RuntimeValue}
    (h : RInv m₀ m) (hr : OvfRes a m r) : RInv m₀ r.1 ∧ r.1.depth = m.depth := by
  refine ⟨⟨hr.mem.heap h.heap, hr.nla h.nla, fun i o hi => ?_, fun j o hj hs => ?_⟩, hr.depth⟩
  · obtain ⟨o', h1, h2⟩ := h.old i o hi
    exact ⟨o', hr.mem.grow.objs i o' h1, h2⟩
  · rcases Nat.lt_or_ge j m.objects.size with hlt | hge
    · have h1 := hr.mem.grow.objs j _ (Array.getElem?_eq_getElem hlt)
      rw [hj] at h1; cases h1
      exact h.new j _ (Array.getElem?_eq_getElem hlt) hs
    · refine ⟨h.behind fun o' ho' => ?_, hr.mem.dead j o hj hge⟩
      obtain ⟨i, hi⟩ := Array.mem_iff_getElem?.mp ho'
      have := (Array.getElem?_eq_some_iff.mp hi).1
      exact hr.mem.grow.ord j o hj hge i o' (by omega) (hr.mem.grow.objs i o' hi)

/-! ## The arena's functions make no object -/

/-- The same objects, symbols and depth. -/
def SameO (m m' : MemoryState) : Prop :=
  m'.objects = m.objects ∧ m'.globals = m.globals ∧ m'.depth = m.depth

theorem SameO.trans {a b c : MemoryState} (h : SameO a b) (h' : SameO b c) : SameO a c :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.trans h.2.2⟩

theorem store_same {m m' : MemoryState} {p : Pointer} {v : RuntimeValue} (h : m.llvmStore p v = .ok m') :
    SameO m m' := by
  obtain ⟨ho, -, -, hd⟩ := MemoryState.llvmStore_objects h
  exact ⟨ho, (gpres_store h).1, hd⟩

theorem memcpy_same {m m' : MemoryState} {d s : Pointer} {n : Nat} (h : m.memcpy d s n = .ok m') :
    SameO m m' := by
  obtain ⟨ho, hd⟩ := memcpy_objects h
  exact ⟨ho, (gpres_memcpy h).1, hd⟩

variable {T : MTy → TypeAttr}

theorem raFree_same {a : Array RuntimeValue} {m : MemoryState} {r : MemoryState × Array RuntimeValue}
    (h : raFree T a m = .ok r) : SameO m r.1 := by
  unfold raFree at h
  split at h
  · obtain ⟨s, -, h⟩ := Interp.bind_eq_ok h
    split at h
    · split at h
      · cases h; exact ⟨rfl, rfl, rfl⟩
      · obtain ⟨h1, -, h⟩ := Interp.bind_eq_ok h
        obtain ⟨m1, h2, h⟩ := Interp.bind_eq_ok h
        obtain ⟨m2, h3, h⟩ := Interp.bind_eq_ok h
        cases h
        exact (store_same h2).trans (store_same h3)
    · cases h
    · cases h
  · cases h
  · cases h

theorem raPop_same {hp : LLVM.Ptr} {fq : Pointer} {m : MemoryState} {r : MemoryState × Array RuntimeValue}
    (h : raPop T hp fq m = .ok r) : SameO m r.1 := by
  unfold raPop at h
  split at h
  · cases h
  · obtain ⟨v, -, h⟩ := Interp.bind_eq_ok h
    obtain ⟨m1, h1, h⟩ := Interp.bind_eq_ok h
    cases h
    exact store_same h1

theorem raBump_same {n : Nat} {a : Array RuntimeValue} {m : MemoryState} {r : MemoryState × Array RuntimeValue}
    (h : raBump T slowFail n a m = .ok r) : SameO m r.1 := by
  unfold raBump at h
  split at h
  · cases h
  obtain ⟨p, -, h⟩ := Interp.bind_eq_ok h
  split at h
  · cases h
  obtain ⟨e, -, h⟩ := Interp.bind_eq_ok h
  split at h
  · dsimp only at h
    split at h
    · cases h
    split at h
    · obtain ⟨m1, h1, h⟩ := Interp.bind_eq_ok h
      cases h
      exact store_same h1
    · cases h
  · cases h

theorem raAlloc_same {a : Array RuntimeValue} {m : MemoryState} {r : MemoryState × Array RuntimeValue}
    (h : raAlloc T slowFail a m = .ok r) : SameO m r.1 := by
  unfold raAlloc at h
  split at h
  · split at h
    · unfold raFast at h
      split at h
      · cases h
      · obtain ⟨v, -, h⟩ := Interp.bind_eq_ok h
        split at h
        · split at h
          · cases h
          · split at h
            · exact raBump_same h
            · exact raPop_same h
        · cases h
    · cases h
  · cases h

theorem RInv.same {m₀ m m' : MemoryState} (h : RInv m₀ m) (hs : SameO m m') :
    RInv m₀ m' ∧ m'.depth = m.depth := ⟨h.of_objects hs.1 hs.2.1 hs.2.2, hs.2.2⟩

/-! ## Runs keep the invariant -/

/-- A call from a memory with `RInv m₀` keeps the depth and `RInv m₀`. -/
def OracleR (m₀ : MemoryState) (c : CallOracle) : Prop :=
  ∀ s a m r, c s a m = .ok r → RInv m₀ m → RInv m₀ r.1 ∧ r.1.depth = m.depth

variable {m₀ : MemoryState}

theorem execOp_r {call : CallOracle} (hc : OracleR m₀ call) (o : MOp)
    {regs regs' : Regs} {m m' : MemoryState} (h : execOp T call o (regs, m) = .ok (regs', m'))
    (hm : RInv m₀ m) : RInv m₀ m' ∧ m'.depth = m.depth := by
  have same : ∀ (r : Regs), Interp.ok (r, m) = (Interp.ok (regs', m') : Interp (Regs × MemoryState)) →
      RInv m₀ m' ∧ m'.depth = m.depth := by
    intro r he; cases he; exact ⟨hm, rfl⟩
  cases o with
  | const r ty v => cases ty <;> simp only [execOp] at h <;> first | exact same _ h | cases h
  | binop r op ty a b =>
    cases ty with
    | i w =>
      simp only [execOp] at h
      split at h
      · split at h
        · exact same _ h
        · exact absurd h binopFail_ne_ok
      · cases h
    | ptr => cases h
  | icmp r pred ty a b =>
    cases ty with
    | i w =>
      simp only [execOp] at h
      split at h
      · exact same _ h
      · cases h
    | ptr => cases h
  | cast r op src dst a =>
    simp only [execOp] at h
    split at h
    · split at h
      · exact same _ h
      · cases h
    · cases h
  | gep r b off =>
    simp only [execOp] at h
    split at h
    · exact same _ h
    · cases h
  | gepDyn r b i =>
    simp only [execOp] at h
    split at h
    · exact same _ h
    · exact same _ h
    · exact same _ h
    · cases h
  | load r ty p =>
    simp only [execOp] at h
    split at h
    · obtain ⟨v, -, h2⟩ := Interp.bind_eq_ok h
      exact same _ h2
    · cases h
    · cases h
  | store v ty p =>
    simp only [execOp] at h
    split at h
    · obtain ⟨m1, h1, h2⟩ := Interp.bind_eq_ok h
      cases h2
      exact hm.same (store_same h1)
    · cases h
    · cases h
  | call r ty f args =>
    simp only [execOp] at h
    split at h
    · obtain ⟨⟨m1, rs⟩, h1, h2⟩ := Interp.bind_eq_ok h
      have hn := hc _ _ _ _ h1 hm
      simp only at h2
      split at h2
      · cases h2; exact hn
      · cases h2
    · cases h
  | callInd r ty fp args =>
    simp only [execOp] at h
    split at h
    · split at h
      · obtain ⟨⟨m1, rs⟩, h1, h2⟩ := Interp.bind_eq_ok h
        have hn := hc _ _ _ _ h1 hm
        simp only at h2
        split at h2
        · cases h2; exact hn
        · cases h2
      · cases h
    all_goals cases h
  | addressof r s =>
    simp only [execOp] at h
    split at h
    · exact same _ h
    · cases h
  | alloca r n =>
    simp only [execOp] at h
    split at h
    · obtain ⟨⟨m1, a⟩, h1, h2⟩ := Interp.bind_eq_ok h
      cases h2
      exact hm.alloc h1
    · split at h
      · obtain ⟨⟨m1, a⟩, h1, h2⟩ := Interp.bind_eq_ok h
        cases h2
        exact hm.alloc h1
      · cases h
    · cases h
  | memcpy d s n =>
    simp only [execOp] at h
    split at h
    · split at h
      · exact same _ h
      · obtain ⟨m1, h1, h2⟩ := Interp.bind_eq_ok h
        cases h2
        exact hm.same (memcpy_same h1)
    · split at h
      · exact same _ h
      · split at h
        · obtain ⟨m1, h1, h2⟩ := Interp.bind_eq_ok h
          cases h2
          exact hm.same (memcpy_same h1)
        · cases h
    · cases h
    · cases h

/-! ## Equal runs, up to undefined behaviour of the first -/

/-- `x` has undefined behaviour, or `x` and `y` are equal. -/
def RefU {α : Type} (x y : Interp α) : Prop := (∃ e, x = .ub e) ∨ x = y

theorem RefU.refl {α : Type} (x : Interp α) : RefU x x := .inr rfl

theorem RefU.bind {α β : Type} {x y : Interp α} {f g : α → Interp β} (h : RefU x y)
    (hf : ∀ a, x = .ok a → RefU (f a) (g a)) : RefU (x >>= f) (y >>= g) := by
  rcases h with ⟨e, rfl⟩ | rfl
  · exact .inl ⟨e, rfl⟩
  · cases x with
    | ok a => exact hf a rfl
    | fail e => exact .inr rfl
    | ub e => exact .inr rfl

/-- `c'` has undefined behaviour or is `c`, on the memories with `RInv m₀`. -/
def OracleU (m₀ : MemoryState) (c' c : CallOracle) : Prop := ∀ s a m, RInv m₀ m → RefU (c' s a m) (c s a m)

theorem execOp_refU {c' c : CallOracle} (h : OracleU m₀ c' c) (o : MOp) (regs : Regs)
    {m : MemoryState} (hm : RInv m₀ m) : RefU (execOp T c' o (regs, m)) (execOp T c o (regs, m)) := by
  cases o with
  | call r t f args =>
    simp only [execOp]
    split
    · exact RefU.bind (h _ _ _ hm) fun a _ => .refl _
    · exact .refl _
  | callInd r t fp args =>
    simp only [execOp]
    split
    · split
      · exact RefU.bind (h _ _ _ hm) fun a _ => .refl _
      · exact .refl _
    all_goals exact .refl _
  | const _ ty _ => cases ty <;> exact .refl _
  | binop _ _ ty _ _ => cases ty <;> exact .refl _
  | icmp _ _ ty _ _ => cases ty <;> exact .refl _
  | _ => exact .refl _

theorem execOps_r {c : CallOracle} (hc : OracleR m₀ c) :
    ∀ (os : List MOp) {regs regs' : Regs} {m m' : MemoryState},
      execOps T c os (regs, m) = .ok (regs', m') → RInv m₀ m → RInv m₀ m' ∧ m'.depth = m.depth
  | [], _, _, _, _, h, hm => by cases h; exact ⟨hm, rfl⟩
  | o :: os, regs, regs', m, m', h, hm => by
    rw [execOps_cons] at h
    obtain ⟨⟨r1, m1⟩, h1, h2⟩ := Interp.bind_eq_ok h
    obtain ⟨hn1, hd1⟩ := execOp_r hc o h1 hm
    obtain ⟨hn2, hd2⟩ := execOps_r hc os h2 hn1
    exact ⟨hn2, hd2.trans hd1⟩

theorem execOps_refU {c' c : CallOracle} (h : OracleU m₀ c' c) (hc : OracleR m₀ c') :
    ∀ (os : List MOp) (regs : Regs) {m : MemoryState}, RInv m₀ m →
      RefU (execOps T c' os (regs, m)) (execOps T c os (regs, m))
  | [], regs, m, _ => .refl _
  | o :: os, regs, m, hm => by
    rw [execOps_cons, execOps_cons]
    refine RefU.bind (execOp_refU h o regs hm) fun a ha => ?_
    obtain ⟨r1, m1⟩ := a
    exact execOps_refU h hc os r1 (execOp_r hc o ha hm).1

theorem runFrom_r {c : CallOracle} (hc : OracleR m₀ c) (bs : List MBlock) :
    ∀ (fuel : Nat) (ops : List MOp) (term : MTerm) (regs : Regs) (m : MemoryState)
      (r : RuntimeValue × MemoryState), runFrom T c bs fuel ops term regs m = .ok r → RInv m₀ m →
      RInv m₀ r.2 ∧ r.2.depth = m.depth
  | 0, _, _, _, _, _, h, _ => by cases h
  | fuel + 1, ops, term, regs, m, r, h, hm => by
    rw [runFrom_succ] at h
    obtain ⟨⟨regs', m'⟩, h1, h2⟩ := Interp.bind_eq_ok h
    have hn1 := execOps_r hc ops h1 hm
    obtain ⟨e, h3, h4⟩ := Interp.bind_eq_ok h2
    cases e with
    | inl rv => cases h4; exact hn1
    | inr la =>
      obtain ⟨l, as⟩ := la
      simp only at h4
      split at h4
      · split at h4
        · obtain ⟨h5, h6⟩ := runFrom_r hc bs fuel _ _ _ _ r h4 hn1.1
          exact ⟨h5, h6.trans hn1.2⟩
        · cases h4
      · cases h4

/-- **A run keeps the invariant.** -/
theorem runFuncCFG_r {c : CallOracle} (hc : OracleR m₀ c) {fuel : Nat} {fn : MFunc}
    {a : Array RuntimeValue} {m : MemoryState} {r : MemoryState × Array RuntimeValue}
    (h : runFuncCFG T c fuel fn a m = .ok r) (hm : RInv m₀ m) : RInv m₀ r.1 ∧ r.1.depth = m.depth := by
  unfold runFuncCFG at h
  split at h
  · split at h
    · obtain ⟨⟨rv, m'⟩, h1, h2⟩ := Interp.bind_eq_ok h
      cases h2
      obtain ⟨h3, h4⟩ := runFrom_r hc _ _ _ _ _ _ _ h1 hm.depth_succ
      exact ⟨h3.popFrame h4, rfl⟩
    · cases h
  · cases h

theorem runFrom_refU {c' c : CallOracle} (h : OracleU m₀ c' c) (hc : OracleR m₀ c') (bs : List MBlock) :
    ∀ (fuel : Nat) (ops : List MOp) (term : MTerm) (regs : Regs) {m : MemoryState}, RInv m₀ m →
      RefU (runFrom T c' bs fuel ops term regs m) (runFrom T c bs fuel ops term regs m)
  | 0, _, _, _, _, _ => .refl _
  | fuel + 1, ops, term, regs, m, hm => by
    rw [runFrom_succ, runFrom_succ]
    refine RefU.bind (execOps_refU h hc ops regs hm) fun a ha => ?_
    have hn := (execOps_r hc ops (regs' := a.1) (m' := a.2) ha hm).1
    refine RefU.bind (.refl _) fun e _ => ?_
    cases e with
    | inl rv => exact .refl _
    | inr la =>
      obtain ⟨l, as⟩ := la
      dsimp only
      cases blockOf bs l with
      | none => exact .refl _
      | some b =>
        cases as.mapM (fun x => a.1 x.1) with
        | none => exact .refl _
        | some vs =>
          try dsimp only
          cases bindInto a.1 b.args vs with
          | none => exact .refl _
          | some regs' => exact runFrom_refU h hc bs fuel _ _ _ hn

/-- **Runs over two oracles that are equal up to undefined behaviour of the first.** -/
theorem runFuncCFG_refU {c' c : CallOracle} (h : OracleU m₀ c' c) (hc : OracleR m₀ c') (fuel : Nat)
    (fn : MFunc) (args : Array RuntimeValue) {m : MemoryState} (hm : RInv m₀ m) :
    RefU (runFuncCFG T c' fuel fn args m) (runFuncCFG T c fuel fn args m) := by
  unfold runFuncCFG
  split
  · split
    · exact RefU.bind (runFrom_refU h hc _ fuel _ _ _ hm.depth_succ) fun a _ => .refl _
    · exact .refl _
  · exact .refl _

/-! ## The knot -/

variable {fi : Nat} {mu mu' : AllocFn}

theorem rcGN_r {E c : CallOracle} (hE : OracleR m₀ E) (hc : OracleR m₀ c) :
    OracleR m₀ (rcGN (raAlloc T slowFail) (raFree T) T fi E c) := by
  intro s a m r h hm
  unfold rcGN rcG at h
  split at h
  · exact runFuncCFG_r hc h hm
  split at h
  · exact runFuncCFG_r hc h hm
  split at h
  · exact hm.same (raFree_same h)
  split at h
  · exact hm.same (raAlloc_same h)
  · exact hE _ _ _ _ h hm

theorem chainGN_r {E : CallOracle} (hE : OracleR m₀ E) :
    ∀ k, OracleR m₀ (chainF (rcGN (raAlloc T slowFail) (raFree T) T fi E) k)
  | 0 => fun _ _ _ _ h => by cases h
  | k + 1 => rcGN_r hE (chainGN_r hE k)

theorem limGN_r {E : CallOracle} (hE : OracleR m₀ E) :
    OracleR m₀ (limF (rcGN (raAlloc T slowFail) (raFree T) T fi E)) := by
  intro s a m r h hm
  unfold limF at h
  split at h
  · exact chainGN_r hE _ s a m r h hm
  · cases h

theorem tabE_r (hmu : ∀ a m r, mu a m = .ok r → RInv m₀ m → RInv m₀ r.1 ∧ r.1.depth = m.depth)
    {fns : List (ByteArray × Nat × MFunc)} {c : CallOracle} (hc : OracleR m₀ c) :
    OracleR m₀ (tabE T mu (fun _ g => g) fns c) := by
  intro s a m r h hm
  unfold tabE at h
  split at h
  · exact runFuncCFG_r hc h hm
  · split at h
    · exact hmu _ _ _ h hm
    · cases h

/-- **Every level of the knot keeps the invariant**, if the multiplication does. -/
theorem knotM_r (hmu : ∀ a m r, mu a m = .ok r → RInv m₀ m → RInv m₀ r.1 ∧ r.1.depth = m.depth)
    (fns : List (ByteArray × Nat × MFunc)) : ∀ n, OracleR m₀ (knotM mu T fi fns n)
  | 0 => limGN_r fun _ _ _ _ h => by cases h
  | n + 1 => limGN_r (tabE_r hmu (knotM_r hmu fns n))

theorem chainGN_refU {E' E : CallOracle} (hE : OracleU m₀ E' E) (hR : OracleR m₀ E') :
    ∀ k, OracleU m₀ (chainF (rcGN (raAlloc T slowFail) (raFree T) T fi E') k)
      (chainF (rcGN (raAlloc T slowFail) (raFree T) T fi E) k)
  | 0 => fun _ _ _ _ => .refl _
  | k + 1 => fun s a m hm => by
    have ih := chainGN_refU hE hR k
    have hk := chainGN_r (T := T) (fi := fi) hR k
    show RefU (rcGN _ _ T fi E' (chainF (rcGN (raAlloc T slowFail) (raFree T) T fi E') k) s a m)
      (rcGN _ _ T fi E (chainF (rcGN (raAlloc T slowFail) (raFree T) T fi E) k) s a m)
    unfold rcGN rcG
    split
    · exact runFuncCFG_refU ih hk _ _ a hm
    split
    · exact runFuncCFG_refU ih hk _ _ a hm
    split
    · exact .refl _
    split
    · exact .refl _
    · exact hE s a m hm

theorem limGN_refU {E' E : CallOracle} (hE : OracleU m₀ E' E) (hR : OracleR m₀ E') :
    OracleU m₀ (limF (rcGN (raAlloc T slowFail) (raFree T) T fi E'))
      (limF (rcGN (raAlloc T slowFail) (raFree T) T fi E)) := by
  intro s a m hm
  have hc := fun n => chainGN_refU (T := T) (fi := fi) hE hR n s a m hm
  by_cases hex : ∃ n, chainF (rcGN (raAlloc T slowFail) (raFree T) T fi E') n s a m ≠ .fail none
  · obtain ⟨n, hn⟩ := hex
    rw [limF_eq rcGN_mono hn]
    rcases hc n with h | h
    · exact .inl h
    · rw [limF_eq rcGN_mono (n := n) (by rw [← h]; exact hn)]; exact .inr h
  · have hex' : ¬ ∃ n, chainF (rcGN (raAlloc T slowFail) (raFree T) T fi E) n s a m ≠ .fail none := by
      rintro ⟨n, hn⟩
      rcases hc n with ⟨e, h⟩ | h
      · exact hex ⟨n, by rw [h]; intro h; cases h⟩
      · exact hex ⟨n, by rw [h]; exact hn⟩
    refine .inr ?_
    unfold limF; rw [dite_eq_right hex, dite_eq_right hex']

/-- **The knots over two multiplications** that are equal up to undefined behaviour of the first, on the
    memories with `RInv m₀`. -/
theorem knotM_refU (hmu : ∀ a m r, mu a m = .ok r → RInv m₀ m → RInv m₀ r.1 ∧ r.1.depth = m.depth)
    (hu : ∀ a m, RInv m₀ m → RefU (mu a m) (mu' a m)) (fns : List (ByteArray × Nat × MFunc)) :
    ∀ n, OracleU m₀ (knotM mu T fi fns n) (knotM mu' T fi fns n)
  | 0 => fun _ _ _ _ => .refl _
  | n + 1 => by
    refine limGN_refU (fun s a m hm => ?_) (tabE_r hmu (knotM_r hmu fns n))
    unfold tabE
    split
    · exact runFuncCFG_refU (knotM_refU hmu hu fns n) (knotM_r hmu fns n) _ _ a hm
    · split
      · exact hu a m hm
      · exact .refl _

end PureVeir.Proof.NumAlloc
