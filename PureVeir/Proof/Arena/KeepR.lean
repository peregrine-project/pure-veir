module

public import PureVeir.Proof.Arena.KnotR
public import PureVeir.Proof.RcNumAlloc.Inv
import all Veir.Interpreter.Memory

/-!
# Runs of the knot over a runtime keep an invariant

The texts of `RcNumAlloc/Inv.lean` for any invariant `I` of the memory with `Keeps I`, and for the knot `knotR`. There
the invariant said that every new heap object is dead. That is false for live number objects.

* `knotR_keep`: every level of the arena's knot over `rt` keeps `I`, if `rt` does.
* `knotR_refU`: the knots over `rt'` and `rt` are equal up to undefined behaviour of the first on the memories with
  `I`, if the runtimes are.
-/

@[expose] public section

namespace PureVeir.Proof.Arena

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof.Ren PureVeir.Proof.RcMain
open PureVeir.Proof.NumAlloc (SameO store_same memcpy_same raFree_same raAlloc_same RefU RefU.refl RefU.bind)

/-- The invariant `I` is kept by what is no call. -/
structure Keeps (I : MemoryState → Prop) : Prop where
  same : ∀ m m', I m → SameO m m' → I m'
  succ : ∀ m, I m → I { m with depth := m.depth + 1 }
  pop : ∀ m d, I m → m.depth = d + 1 → I (m.popFrame d)
  alloc : ∀ (m m' : MemoryState) (n : UInt64) (p : Pointer), I m → m.alloc n (some m.depth) = .ok (m', p) →
    I m' ∧ m'.depth = m.depth

/-- A call from a memory with `I` keeps the depth and `I`. -/
def KeepO (I : MemoryState → Prop) (c : CallOracle) : Prop :=
  ∀ s a m r, c s a m = .ok r → I m → I r.1 ∧ r.1.depth = m.depth

/-- `c'` has undefined behaviour or is `c`, on the memories with `I`. -/
def RefO (I : MemoryState → Prop) (c' c : CallOracle) : Prop := ∀ s a m, I m → RefU (c' s a m) (c s a m)

variable {T : MTy → TypeAttr} {I : MemoryState → Prop} (K : Keeps I)
include K

theorem execOp_keep {call : CallOracle} (hc : KeepO I call) (o : MOp) {regs regs' : Regs} {m m' : MemoryState}
    (h : execOp T call o (regs, m) = .ok (regs', m')) (hm : I m) : I m' ∧ m'.depth = m.depth := by
  have same : ∀ (r : Regs), Interp.ok (r, m) = (Interp.ok (regs', m') : Interp (Regs × MemoryState)) →
      I m' ∧ m'.depth = m.depth := by
    intro r he; cases he; exact ⟨hm, rfl⟩
  have hsame : ∀ {m₁}, SameO m m₁ → I m₁ ∧ m₁.depth = m.depth := fun hs => ⟨K.same _ _ hm hs, hs.2.2⟩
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
      exact hsame (store_same h1)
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
      exact K.alloc _ _ _ _ hm h1
    · split at h
      · obtain ⟨⟨m1, a⟩, h1, h2⟩ := Interp.bind_eq_ok h
        cases h2
        exact K.alloc _ _ _ _ hm h1
      · cases h
    · cases h
  | memcpy d s n =>
    simp only [execOp] at h
    split at h
    · split at h
      · exact same _ h
      · obtain ⟨m1, h1, h2⟩ := Interp.bind_eq_ok h
        cases h2
        exact hsame (memcpy_same h1)
    · split at h
      · exact same _ h
      · split at h
        · obtain ⟨m1, h1, h2⟩ := Interp.bind_eq_ok h
          cases h2
          exact hsame (memcpy_same h1)
        · cases h
    · cases h
    · cases h

omit K in
theorem execOp_ref {c' c : CallOracle} (h : RefO I c' c) (o : MOp) (regs : Regs) {m : MemoryState} (hm : I m) :
    RefU (execOp T c' o (regs, m)) (execOp T c o (regs, m)) := by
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

theorem execOps_keep {c : CallOracle} (hc : KeepO I c) :
    ∀ (os : List MOp) {regs regs' : Regs} {m m' : MemoryState},
      execOps T c os (regs, m) = .ok (regs', m') → I m → I m' ∧ m'.depth = m.depth
  | [], _, _, _, _, h, hm => by cases h; exact ⟨hm, rfl⟩
  | o :: os, regs, regs', m, m', h, hm => by
    rw [execOps_cons] at h
    obtain ⟨⟨r1, m1⟩, h1, h2⟩ := Interp.bind_eq_ok h
    obtain ⟨hn1, hd1⟩ := execOp_keep K hc o h1 hm
    obtain ⟨hn2, hd2⟩ := execOps_keep hc os h2 hn1
    exact ⟨hn2, hd2.trans hd1⟩

theorem execOps_ref {c' c : CallOracle} (h : RefO I c' c) (hc : KeepO I c') :
    ∀ (os : List MOp) (regs : Regs) {m : MemoryState}, I m →
      RefU (execOps T c' os (regs, m)) (execOps T c os (regs, m))
  | [], regs, m, _ => .refl _
  | o :: os, regs, m, hm => by
    rw [execOps_cons, execOps_cons]
    refine RefU.bind (execOp_ref h o regs hm) fun a ha => ?_
    obtain ⟨r1, m1⟩ := a
    exact execOps_ref h hc os r1 (execOp_keep K hc o ha hm).1

theorem runFrom_keep {c : CallOracle} (hc : KeepO I c) (bs : List MBlock) :
    ∀ (fuel : Nat) (ops : List MOp) (term : MTerm) (regs : Regs) (m : MemoryState)
      (r : RuntimeValue × MemoryState), runFrom T c bs fuel ops term regs m = .ok r → I m →
      I r.2 ∧ r.2.depth = m.depth
  | 0, _, _, _, _, _, h, _ => by cases h
  | fuel + 1, ops, term, regs, m, r, h, hm => by
    rw [runFrom_succ] at h
    obtain ⟨⟨regs', m'⟩, h1, h2⟩ := Interp.bind_eq_ok h
    have hn1 := execOps_keep K hc ops h1 hm
    obtain ⟨e, h3, h4⟩ := Interp.bind_eq_ok h2
    cases e with
    | inl rv => cases h4; exact hn1
    | inr la =>
      obtain ⟨l, as⟩ := la
      simp only at h4
      split at h4
      · split at h4
        · obtain ⟨h5, h6⟩ := runFrom_keep hc bs fuel _ _ _ _ r h4 hn1.1
          exact ⟨h5, h6.trans hn1.2⟩
        · cases h4
      · cases h4

/-- **A run keeps the invariant.** -/
theorem runFuncCFG_keep {c : CallOracle} (hc : KeepO I c) {fuel : Nat} {fn : MFunc} {a : Array RuntimeValue}
    {m : MemoryState} {r : MemoryState × Array RuntimeValue} (h : runFuncCFG T c fuel fn a m = .ok r) (hm : I m) :
    I r.1 ∧ r.1.depth = m.depth := by
  unfold runFuncCFG at h
  split at h
  · split at h
    · obtain ⟨⟨rv, m'⟩, h1, h2⟩ := Interp.bind_eq_ok h
      cases h2
      obtain ⟨h3, h4⟩ := runFrom_keep K hc _ _ _ _ _ _ _ h1 (K.succ _ hm)
      exact ⟨K.pop _ _ h3 h4, rfl⟩
    · cases h
  · cases h

theorem runFrom_ref {c' c : CallOracle} (h : RefO I c' c) (hc : KeepO I c') (bs : List MBlock) :
    ∀ (fuel : Nat) (ops : List MOp) (term : MTerm) (regs : Regs) {m : MemoryState}, I m →
      RefU (runFrom T c' bs fuel ops term regs m) (runFrom T c bs fuel ops term regs m)
  | 0, _, _, _, _, _ => .refl _
  | fuel + 1, ops, term, regs, m, hm => by
    rw [runFrom_succ, runFrom_succ]
    refine RefU.bind (execOps_ref K h hc ops regs hm) fun a ha => ?_
    have hn := (execOps_keep K hc ops (regs' := a.1) (m' := a.2) ha hm).1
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
          | some regs' => exact runFrom_ref h hc bs fuel _ _ _ hn

/-- **Runs over two oracles that are equal up to undefined behaviour of the first.** -/
theorem runFuncCFG_ref {c' c : CallOracle} (h : RefO I c' c) (hc : KeepO I c') (fuel : Nat)
    (fn : MFunc) (args : Array RuntimeValue) {m : MemoryState} (hm : I m) :
    RefU (runFuncCFG T c' fuel fn args m) (runFuncCFG T c fuel fn args m) := by
  unfold runFuncCFG
  split
  · split
    · exact RefU.bind (runFrom_ref K h hc _ fuel _ _ _ (K.succ _ hm)) fun a _ => .refl _
    · exact .refl _
  · exact .refl _

/-! ## The knot -/

variable {fi : Nat} {rt rt' : CallOracle}

theorem rcGR_keep {E c : CallOracle} (hE : KeepO I E) (hc : KeepO I c) :
    KeepO I (rcGR (raAlloc T slowFail) (raFree T) T fi E c) := by
  intro s a m r h hm
  have hsame : SameO m r.1 → I r.1 ∧ r.1.depth = m.depth := fun hs => ⟨K.same _ _ hm hs, hs.2.2⟩
  unfold rcGR at h
  split at h
  · exact runFuncCFG_keep K hc h hm
  split at h
  · exact runFuncCFG_keep K hc h hm
  split at h
  · exact hsame (raFree_same h)
  split at h
  · exact hsame (raAlloc_same h)
  · exact hE _ _ _ _ h hm

theorem chainGR_keep {E : CallOracle} (hE : KeepO I E) :
    ∀ k, KeepO I (chainF (rcGR (raAlloc T slowFail) (raFree T) T fi E) k)
  | 0 => fun _ _ _ _ h => by cases h
  | k + 1 => rcGR_keep K hE (chainGR_keep hE k)

theorem limGR_keep {E : CallOracle} (hE : KeepO I E) :
    KeepO I (limF (rcGR (raAlloc T slowFail) (raFree T) T fi E)) := by
  intro s a m r h hm
  unfold limF at h
  split at h
  · exact chainGR_keep K hE _ s a m r h hm
  · cases h

theorem tabR_keep (hr : KeepO I rt) {fns : List (ByteArray × Nat × MFunc)} {c : CallOracle} (hc : KeepO I c) :
    KeepO I (tabR T rt (fun _ g => g) fns c) := by
  intro s a m r h hm
  unfold tabR at h
  split at h
  · exact runFuncCFG_keep K hc h hm
  · exact hr _ _ _ _ h hm

/-- **Every level of the arena's knot keeps the invariant**, if the runtime does. -/
theorem knotR_keep (hr : KeepO I rt) (fns : List (ByteArray × Nat × MFunc)) :
    ∀ n, KeepO I (knotR (raAlloc T slowFail) (raFree T) rt (fun _ g => g) T fi fns n)
  | 0 => limGR_keep K fun _ _ _ _ h => by cases h
  | n + 1 => limGR_keep K (tabR_keep K hr (knotR_keep hr fns n))

theorem chainGR_ref {E' E : CallOracle} (hE : RefO I E' E) (hR : KeepO I E') :
    ∀ k, RefO I (chainF (rcGR (raAlloc T slowFail) (raFree T) T fi E') k)
      (chainF (rcGR (raAlloc T slowFail) (raFree T) T fi E) k)
  | 0 => fun _ _ _ _ => .refl _
  | k + 1 => fun s a m hm => by
    have ih := chainGR_ref hE hR k
    have hk := chainGR_keep (T := T) (fi := fi) K hR k
    show RefU (rcGR _ _ T fi E' (chainF (rcGR (raAlloc T slowFail) (raFree T) T fi E') k) s a m)
      (rcGR _ _ T fi E (chainF (rcGR (raAlloc T slowFail) (raFree T) T fi E) k) s a m)
    unfold rcGR
    split
    · exact runFuncCFG_ref K ih hk _ _ a hm
    split
    · exact runFuncCFG_ref K ih hk _ _ a hm
    split
    · exact .refl _
    split
    · exact .refl _
    · exact hE s a m hm

theorem limGR_ref {E' E : CallOracle} (hE : RefO I E' E) (hR : KeepO I E') :
    RefO I (limF (rcGR (raAlloc T slowFail) (raFree T) T fi E'))
      (limF (rcGR (raAlloc T slowFail) (raFree T) T fi E)) := by
  intro s a m hm
  have hc := fun n => chainGR_ref (T := T) (fi := fi) K hE hR n s a m hm
  by_cases hex : ∃ n, chainF (rcGR (raAlloc T slowFail) (raFree T) T fi E') n s a m ≠ .fail none
  · obtain ⟨n, hn⟩ := hex
    rw [limF_eq rcGR_mono hn]
    rcases hc n with h | h
    · exact .inl h
    · rw [limF_eq rcGR_mono (n := n) (by rw [← h]; exact hn)]; exact .inr h
  · have hex' : ¬ ∃ n, chainF (rcGR (raAlloc T slowFail) (raFree T) T fi E) n s a m ≠ .fail none := by
      rintro ⟨n, hn⟩
      rcases hc n with ⟨e, h⟩ | h
      · exact hex ⟨n, by rw [h]; intro h; cases h⟩
      · exact hex ⟨n, by rw [h]; exact hn⟩
    refine .inr ?_
    unfold limF; rw [dite_eq_right hex, dite_eq_right hex']

/-- **The knots over two runtimes** that are equal up to undefined behaviour of the first, on the memories with
    `I`. -/
theorem knotR_refU (hr : KeepO I rt) (hu : RefO I rt rt') (fns : List (ByteArray × Nat × MFunc)) :
    ∀ n, RefO I (knotR (raAlloc T slowFail) (raFree T) rt (fun _ g => g) T fi fns n)
      (knotR (raAlloc T slowFail) (raFree T) rt' (fun _ g => g) T fi fns n)
  | 0 => fun _ _ _ _ => .refl _
  | n + 1 => by
    refine limGR_ref K (fun s a m hm => ?_) (tabR_keep K hr (knotR_keep K hr fns n))
    unfold tabR
    split
    · exact runFuncCFG_ref K (knotR_refU hr hu fns n) (knotR_keep K hr fns n) _ _ a hm
    · exact hu s a m hm

end PureVeir.Proof.Arena
