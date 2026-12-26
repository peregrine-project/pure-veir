module

public import PureVeir.Proof.Arena.NumArg
public import PureVeir.Proof.RcNumRt.Mul
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation

/-!
# The operations on number objects in the arena simulation

`mRun w R`: the model runtime's entry point for the relation `R args m n` (the arguments `args` in `m` give the
number `n`). It has undefined behaviour at other arguments. `mCmp R`: the same for a comparison.

`mRun_fun`, `mCmp_fun`: with the runtime's code in the arena run (its contract `RetN` from `Proof/RcNumRt`) the
relation is kept (`FunR`). The instances: `op2_fun` for sum, difference, product, power and shift, `cmp2_fun` for
the three comparisons, `word_fun`, `ovf_fun`.
-/

@[expose] public section

namespace PureVeir.Proof.Arena

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure
open PureVeir.Proof.Mpn (argPtr)
open PureVeir.Proof.Mpn.Cnt (Own RetN)
open PureVeir.Proof.RcMain.Free (cntRep)

/-! ## The model -/

/-- What the arguments of an entry point stand for. -/
abbrev ArgN := Array RuntimeValue → MemoryState → Nat → Prop

open Classical in
/-- **An entry point of the model runtime with a number result.** -/
noncomputable def mRun (w : W) (R : ArgN) : AllocFn := fun args m =>
  if h : ∃ n, R args m n then mRes w (Classical.choose h) m else .ub none

open Classical in
/-- **A comparison of the model runtime.** -/
noncomputable def mCmp (R : ArgN) : AllocFn := fun args m =>
  if h : ∃ n, R args m n then .ok (m, #[.int 8 (.val (BitVec.ofNat 8 (Classical.choose h)))]) else .ub none

/-- Two numbers. -/
def Is2 (P : Nat → Nat → Prop) (op : Nat → Nat → Nat) : ArgN := fun args m n =>
  ∃ (p q : Pointer) (a b : Nat), args = #[.addr (.val p), .addr (.val q)] ∧ MArg m p.address.toNat a ∧
    MArg m q.address.toNat b ∧ P a b ∧ n = op a b

/-- One number. -/
def Is1 (op : Nat → Nat) : ArgN := fun args m n =>
  ∃ (p : Pointer) (a : Nat), args = #[.addr (.val p)] ∧ MArg m p.address.toNat a ∧ n = op a

/-- One word. -/
def IsW : ArgN := fun args _ n => ∃ x : BitVec 64, args = #[.int 64 (.val x)] ∧ n = x.toNat

/-- The product of two words. -/
def IsWW : ArgN := fun args _ n =>
  ∃ x y : BitVec 64, args = #[.int 64 (.val x), .int 64 (.val y)] ∧ n = x.toNat * y.toNat

/-- The result of a comparison as a number. -/
def bN (rel : Nat → Nat → Bool) (a b : Nat) : Nat := if rel a b then 1 else 0

/-! ## The simulation -/

variable [NumB] {lo hi : Nat} {Comp : ByteArray → Bool}

/-- `R` gives the same number in all worlds, and `K` holds of it in the arena. -/
def ArgSame (lo hi : Nat) (Comp : ByteArray → Bool) (ps : List MTy) (R : ArgN)
    (K : List RuntimeValue → MemoryState → Nat → Prop) : Prop :=
  ∀ H L M m, MS lo hi Comp H L M m → ∀ vs us, ArgsR H ps vs us → ∀ a : W → Nat, (∀ w, R (vs w).toArray (M w) (a w)) →
    ∃ n, (∀ w, a w = n) ∧ K us m n

open Classical in
/-- **An entry point with a number result keeps the relation.** -/
theorem mRun_fun (hk : NumB.k ≠ none) {ps : List MTy} {R : ArgN} {G : AllocFn}
    (h : ArgSame lo hi Comp ps R fun us m n => OkOrFail (G us.toArray m) (RetN m n)) :
    FunR lo hi Comp ps .ptr (fun w => mRun w R) G := by
  intro H L M m hm vs us hv
  by_cases hR : ∀ w, ∃ n, R (vs w).toArray (M w) n
  · obtain ⟨n, h1, h2⟩ := h H L M m hm vs us hv (fun w => Classical.choose (hR w))
      (fun w => Classical.choose_spec (hR w))
    rcases h2 with ⟨e, h2⟩ | ⟨r, h2, h3⟩
    · exact .inl ⟨e, h2⟩
    · exact (mRes_rel hk hm h3).congr (fun w => by simp only [mRun, hR w, dite_true]; rw [h1 w]) h2
  · obtain ⟨w, hw⟩ := Classical.not_forall.1 hR
    exact .inr (.inr (.inl ⟨w, none, by simp only [mRun, hw, dite_false]⟩))

open Classical in
/-- **A comparison keeps the relation.** -/
theorem mCmp_fun {ps : List MTy} {R : ArgN} {G : AllocFn}
    (h : ArgSame lo hi Comp ps R fun us m n =>
      OkOrFail (G us.toArray m) fun r => r.1 = m ∧ r.2 = #[.int 8 (.val (BitVec.ofNat 8 n))]) :
    FunR lo hi Comp ps (.i 8) (fun _ => mCmp R) G := by
  intro H L M m hm vs us hv
  by_cases hR : ∀ w, ∃ n, R (vs w).toArray (M w) n
  · obtain ⟨n, h1, h2⟩ := h H L M m hm vs us hv (fun w => Classical.choose (hR w))
      (fun w => Classical.choose_spec (hR w))
    rcases h2 with ⟨e, h2⟩ | ⟨⟨m', rs⟩, h2, h3, h4⟩
    · exact .inl ⟨e, h2⟩
    · simp only at h3 h4; subst h3 h4
      refine .inr (.inr (.inr ⟨fun w => (M w, #[.int 8 (.val (BitVec.ofNat 8 n))]), _, fun w => ?_, h2, H, L, M, m',
        _, _, fun _ h => h, hm, .refl _, rfl, fun _ => rfl, rfl, ⟨_, _, fun _ => rfl, rfl, .inr rfl⟩⟩))
      simp only [mCmp, hR w, dite_true]; rw [h1 w]
  · obtain ⟨w, hw⟩ := Classical.not_forall.1 hR
    exact .inr (.inr (.inl ⟨w, none, by simp only [mCmp, hw, dite_false]⟩))

/-! ## The arguments -/

omit [NumB] in
theorem two_args {R : MTy} {S : MTy} {H : List Cell} {vs : W → List RuntimeValue} {us : List RuntimeValue}
    (h : ArgsR H [R, S] vs us) : ∃ v v' u u', TyR H R v u ∧ TyR H S v' u' ∧ (∀ w, vs w = [v w, v' w]) ∧
      us = [u, u'] := by
  cases h with
  | cons h1 h =>
    cases h with
    | cons h2 h => cases h; exact ⟨_, _, _, _, h1, h2, fun _ => rfl, rfl⟩

/-- **Two numbers** are the same in all worlds and in the arena. -/
theorem is2_same {P : Nat → Nat → Prop} {op : Nat → Nat → Nat} {K : List RuntimeValue → MemoryState → Nat → Prop}
    (hK : ∀ (m : MemoryState) (p q : Pointer) (a b : Nat), NatObj cntRep m p.address.toNat a →
      NatObj cntRep m q.address.toNat b → P a b → K [.addr (.val p), .addr (.val q)] m (op a b)) :
    ArgSame lo hi Comp [.ptr, .ptr] (Is2 P op) K := by
  intro H L M m hm vs us hv n hn
  obtain ⟨v, v', u, u', h1, h2, hvs, rfl⟩ := two_args hv
  have hn : ∀ w, ∃ x : Pointer × Pointer × Nat × Nat, (v w = .addr (.val x.1) ∧ v' w = .addr (.val x.2.1)) ∧
      MArg (M w) x.1.address.toNat x.2.2.1 ∧ MArg (M w) x.2.1.address.toNat x.2.2.2 ∧ P x.2.2.1 x.2.2.2 ∧
        n w = op x.2.2.1 x.2.2.2 := fun w => by
    obtain ⟨p, q, a, b, h3, h4⟩ := hn w
    rw [hvs w] at h3
    exact ⟨(p, q, a, b), by simpa using h3, h4⟩
  obtain ⟨x, hs⟩ : ∃ x : W → Pointer × Pointer × Nat × Nat, ∀ w, (v w = .addr (.val (x w).1) ∧ v' w = .addr (.val (x w).2.1)) ∧
      MArg (M w) (x w).1.address.toNat (x w).2.2.1 ∧ MArg (M w) (x w).2.1.address.toNat (x w).2.2.2 ∧
        P (x w).2.2.1 (x w).2.2.2 ∧ n w = op (x w).2.2.1 (x w).2.2.2 :=
    ⟨fun w => Classical.choose (hn w), fun w => Classical.choose_spec (hn w)⟩
  obtain ⟨a, p, rfl, ha, ha', -⟩ := arg_rel hm.mr h1 (fun w => (hs w).1.1) (fun w => (hs w).2.1)
  obtain ⟨b, q, rfl, hb, hb', -⟩ := arg_rel hm.mr h2 (fun w => (hs w).1.2) (fun w => (hs w).2.2.1)
  refine ⟨op a b, fun w => by rw [(hs w).2.2.2.2, ha w, hb w], hK m p q a b ha' hb' ?_⟩
  have := (hs none).2.2.2.1; rwa [ha, hb] at this

/-- **One number** is the same in all worlds and in the arena. -/
theorem is1_same {op : Nat → Nat} {K : List RuntimeValue → MemoryState → Nat → Prop}
    (hK : ∀ (m : MemoryState) (p : Pointer) (a : Nat), NatObj cntRep m p.address.toNat a →
      K [.addr (.val p)] m (op a)) :
    ArgSame lo hi Comp [.ptr] (Is1 op) K := by
  intro H L M m hm vs us hv n hn
  cases hv with
  | cons h1 hv =>
  cases hv
  rename_i v u
  have hn : ∀ w, ∃ x : Pointer × Nat, v w = .addr (.val x.1) ∧ MArg (M w) x.1.address.toNat x.2 ∧ n w = op x.2 :=
    fun w => by
      obtain ⟨p, a, h3, h4⟩ := hn w
      exact ⟨(p, a), by simpa using h3, h4⟩
  obtain ⟨x, hs⟩ : ∃ x : W → Pointer × Nat, ∀ w, v w = .addr (.val (x w).1) ∧
      MArg (M w) (x w).1.address.toNat (x w).2 ∧ n w = op (x w).2 :=
    ⟨fun w => Classical.choose (hn w), fun w => Classical.choose_spec (hn w)⟩
  obtain ⟨a, p, rfl, ha, ha', -⟩ := arg_rel hm.mr h1 (fun w => (hs w).1) (fun w => (hs w).2.1)
  exact ⟨op a, fun w => by rw [(hs w).2.2, ha w], hK m p a ha'⟩

omit [NumB] in
/-- An integer argument that is no poison. -/
theorem ci_val {k : Nat} {v : W → RuntimeValue} {u : RuntimeValue} (h : CI k v u) {x : W → BitVec k}
    (hx : ∀ w, v w = .int k (.val (x w))) : ∃ y, u = .int k (.val y) ∧ ∀ w, x w = y := by
  obtain ⟨a, b, h1, rfl, h2⟩ := h
  have h3 : ∀ w, a = .val (x w) := fun w => by have := (h1 w).symm.trans (hx w); simpa using this
  refine ⟨x none, ?_, fun w => by have := (h3 w).symm.trans (h3 none); simpa using this⟩
  rcases h2 with h2 | h2
  · rw [h2] at h3; cases h3 none
  · rw [h2, h3 none]

theorem isWW_same {K : List RuntimeValue → MemoryState → Nat → Prop}
    (hK : ∀ (m : MemoryState) (x y : BitVec 64), K [.int 64 (.val x), .int 64 (.val y)] m (x.toNat * y.toNat)) :
    ArgSame lo hi Comp [.i 64, .i 64] IsWW K := by
  intro H L M m hm vs us hv n hn
  obtain ⟨v, v', u, u', h1, h2, hvs, rfl⟩ := two_args hv
  have hn : ∀ w, ∃ x : BitVec 64 × BitVec 64, (v w = .int 64 (.val x.1) ∧ v' w = .int 64 (.val x.2)) ∧
      n w = x.1.toNat * x.2.toNat := fun w => by
    obtain ⟨p, q, h3, h4⟩ := hn w
    rw [hvs w] at h3
    exact ⟨(p, q), by simpa using h3, h4⟩
  have hs := fun w => Classical.choose_spec (hn w)
  obtain ⟨x, rfl, hx⟩ := ci_val h1 (fun w => (hs w).1.1)
  obtain ⟨y, rfl, hy⟩ := ci_val h2 (fun w => (hs w).1.2)
  exact ⟨_, fun w => by rw [(hs w).2, hx w, hy w], hK m x y⟩

theorem isW_same {K : List RuntimeValue → MemoryState → Nat → Prop}
    (hK : ∀ (m : MemoryState) (x : BitVec 64), K [.int 64 (.val x)] m x.toNat) :
    ArgSame lo hi Comp [.i 64] IsW K := by
  intro H L M m hm vs us hv n hn
  cases hv with
  | cons h1 hv =>
  cases hv
  rename_i v u
  have hn : ∀ w, ∃ x : BitVec 64, v w = .int 64 (.val x) ∧ n w = x.toNat := fun w => by
    obtain ⟨p, h3, h4⟩ := hn w
    exact ⟨p, by simpa using h3, h4⟩
  have hs := fun w => Classical.choose_spec (hn w)
  obtain ⟨x, rfl, hx⟩ := ci_val h1 (fun w => (hs w).1)
  exact ⟨_, fun w => by rw [(hs w).2, hx w], hK m x⟩

/-! ## The entry points -/

/-- `RtOp2 G P op`: the contract of the runtime's function `G` in the arena run; `FnC2` without its premises on the
    memory, for a `G` that fails when they do not hold. -/
def RtOp2 (G : AllocFn) (P : Nat → Nat → Prop) (op : Nat → Nat → Nat) : Prop :=
  ∀ (m : MemoryState) (p q : Pointer) (a b : Nat), NatObj cntRep m p.address.toNat a →
    NatObj cntRep m q.address.toNat b → P a b → OkOrFail (G #[.addr (.val p), .addr (.val q)] m) (RetN m (op a b))

/-- The contract of a comparison. -/
def RtCmp2 (G : AllocFn) (rel : Nat → Nat → Bool) (P : Nat → Nat → Prop) : Prop :=
  ∀ (m : MemoryState) (p q : Pointer) (a b : Nat), NatObj cntRep m p.address.toNat a →
    NatObj cntRep m q.address.toNat b → P a b → OkOrFail (G #[.addr (.val p), .addr (.val q)] m) fun r =>
      r.1 = m ∧ r.2 = #[.int 8 (.val (BitVec.ofNat 8 (bN rel a b)))]

/-- **An operation on two numbers whose result is a new number** keeps the relation: sum, difference, product,
    power, shift. -/
theorem op2_fun (hk : NumB.k ≠ none) {G : AllocFn} {P : Nat → Nat → Prop} {op : Nat → Nat → Nat} (h : RtOp2 G P op) :
    FunR lo hi Comp [.ptr, .ptr] .ptr (fun w => mRun w (Is2 P op)) G := mRun_fun hk (is2_same h)

/-- As `RtOp2`, for a function of one number. -/
def RtOp1 (G : AllocFn) (op : Nat → Nat) : Prop :=
  ∀ (m : MemoryState) (p : Pointer) (a : Nat), NatObj cntRep m p.address.toNat a →
    OkOrFail (G #[.addr (.val p)] m) (RetN m (op a))

/-- **An operation on one number** keeps the relation: the logarithm. -/
theorem op1_fun (hk : NumB.k ≠ none) {G : AllocFn} {op : Nat → Nat} (h : RtOp1 G op) :
    FunR lo hi Comp [.ptr] .ptr (fun w => mRun w (Is1 op)) G := mRun_fun hk (is1_same h)

/-- **The comparisons** keep the relation. -/
theorem cmp2_fun {G : AllocFn} {P : Nat → Nat → Prop} {rel : Nat → Nat → Bool} (h : RtCmp2 G rel P) :
    FunR lo hi Comp [.ptr, .ptr] (.i 8) (fun _ => mCmp (Is2 P (bN rel))) G := mCmp_fun (is2_same h)

/-- **A machine word as a number** keeps the relation. -/
theorem word_fun (hk : NumB.k ≠ none) {G : AllocFn}
    (h : ∀ (m : MemoryState) (x : BitVec 64), OkOrFail (G #[.int 64 (.val x)] m) (RetN m x.toNat)) :
    FunR lo hi Comp [.i 64] .ptr (fun w => mRun w IsW) G := mRun_fun hk (isW_same h)

/-- **The product of two machine words** keeps the relation, also from `2^63` on. -/
theorem ovf_fun (hk : NumB.k ≠ none) {G : AllocFn}
    (h : ∀ (m : MemoryState) (x y : BitVec 64),
      OkOrFail (G #[.int 64 (.val x), .int 64 (.val y)] m) (RetN m (x.toNat * y.toNat))) :
    FunR lo hi Comp [.i 64, .i 64] .ptr (fun w => mRun w IsWW) G := mRun_fun hk (isWW_same h)

end PureVeir.Proof.Arena
