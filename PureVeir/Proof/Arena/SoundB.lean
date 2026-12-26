module

public import PureVeir.Proof.Arena.SoundA
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation
import all Veir.Data.LLVM.Int.Basic
import all Veir.Data.LLVM.Ptr.Basic

/-!
# Soundness of the check: operations without memory

`OpS X s' x y`: the outcomes `x` of an operation in the worlds and `y` in the arena run are related, with a
context in which the abstract state `s'` holds.
-/

@[expose] public section

namespace PureVeir.Proof.Arena

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure

/-- The symbols have the same addresses. -/
def SameG (m m' : MemoryState) : Prop :=
  (∀ s, m'.pointerToGlobal s = m.pointerToGlobal s) ∧ ∀ p, m'.globalAt? p = m.globalAt? p

theorem SameG.refl (m : MemoryState) : SameG m m := ⟨fun _ => rfl, fun _ => rfl⟩

theorem SameG.trans {a b c : MemoryState} (h : SameG a b) (h' : SameG b c) : SameG a c :=
  ⟨fun s => (h'.1 s).trans (h.1 s), fun s => (h'.2 s).trans (h.2 s)⟩

theorem SameG.gp {a b : MemoryState} (h : SameG a b) (hg : GP a) : GP b := fun s q hq => by
  rw [h.1] at hq; rw [h.2]; exact hg s q hq

/-- The context `X'` comes after `X`. -/
structure Step (X X' : Ctx) : Prop where
  lo : X'.lo = X.lo
  hi : X'.hi = X.hi
  comp : X'.Comp = X.Comp
  sub : ∀ c ∈ X.H, c ∈ X'.H
  sg : SameG X.m X'.m
  dep : X'.m.depth = X.m.depth
  ap : X'.ap = X.ap

theorem Step.refl (X : Ctx) : Step X X := ⟨rfl, rfl, rfl, fun _ h => h, .refl _, rfl, rfl⟩

theorem Step.trans {X Y Z : Ctx} (h : Step X Y) (h' : Step Y Z) : Step X Z :=
  ⟨h'.lo.trans h.lo, h'.hi.trans h.hi, h'.comp.trans h.comp, fun c hc => h'.sub c (h.sub c hc),
    h.sg.trans h'.sg, h'.dep.trans h.dep, h'.ap.trans h.ap⟩

variable [NumB]

/-- The result of an operation. -/
def OpS (X : Ctx) (s' : ASt) (x : W → Interp (Regs × MemoryState)) (y : Interp (Regs × MemoryState)) : Prop :=
  SimO x y fun a b => ∃ X', Step X X' ∧ Sim X' s' ∧ (∀ i, a i = (X'.R i, X'.M i)) ∧ b = (X'.ρ, X'.m)

variable {X : Ctx} {s s' : ASt} {T : MTy → TypeAttr} {cM : W → CallOracle} {cA : CallOracle}

theorem OpS.setR (h : Sim X s) {r : String} {a : AV} (hs : s.set r a = some s') {v : W → RuntimeValue}
    {u : RuntimeValue} (hv : AVC X a v u) {x : W → Interp (Regs × MemoryState)}
    {y : Interp (Regs × MemoryState)} (hx : ∀ i, x i = .ok ((X.R i).set r (v i), X.M i))
    (hy : y = .ok (X.ρ.set r u, X.m)) : OpS X s' x y :=
  .inr (.inr (.inr ⟨_, _, hx, hy, X.setR r v u, ⟨rfl, rfl, rfl, fun _ h => h, .refl _, rfl, rfl⟩,
    h.set hs hv, fun _ => rfl, rfl⟩))

theorem OpS.failA {x : W → Interp (Regs × MemoryState)} {y : Interp (Regs × MemoryState)}
    (h : ∃ e, y = .fail e) : OpS X s' x y := .inl h

theorem OpS.ub {x : W → Interp (Regs × MemoryState)} {y : Interp (Regs × MemoryState)}
    (h : ∃ i e, x i = .ub e) : OpS X s' x y := .inr (.inr (.inl h))

/-! ## Constants -/

theorem const_sound (h : Sim X s) {r : String} {t : MTy} {v : Int} {sig : Sig}
    (hs : stOp sig X.Comp s (.const r t v) = some s') :
    OpS X s' (fun i => execOp T (cM i) (.const r t v) (X.R i, X.M i))
      (execOp T cA (.const r t v) (X.ρ, X.m)) := by
  cases t with
  | ptr => cases hs
  | i w =>
    simp only [stOp] at hs
    refine OpS.setR h hs (v := fun _ => .int w (.val (BitVec.ofInt w v)))
      (u := .int w (.val (BitVec.ofInt w v))) ?_ (fun _ => rfl) rfl
    split
    · rename_i h64; subst h64
      refine ⟨_, _, fun _ => rfl, rfl, .inr ⟨rfl, _, rfl, Nat.le_refl _, Nat.le_refl _, ?_⟩⟩
      intro h1; exact beq_iff_eq.1 h1
    · exact CI.val _

/-! ## Binary operations -/

/-- The integer in a register of the equal kind. -/
theorem int_cl {r : String} {v : W → RuntimeValue} {u : RuntimeValue} (hr : X.RV r v u)
    (hc : (∃ w, CI w v u) ∨ CA v u) (w : Nat) : X.ρ.int r w = none ∨
      ∃ x y : LLVM.Int w, (∀ i, v i = .int w x) ∧ u = .int w y ∧ (∀ i, (X.R i).int r w = some x) ∧
        X.ρ.int r w = some y ∧ (x = .poison ∨ y = x) := by
  rcases hc with ⟨w', x, y, h1, h2, h3⟩ | ⟨x, y, h1, h2, h3⟩
  · by_cases hw : w' = w
    · subst hw
      exact .inr ⟨x, y, h1, h2, fun i => Regs.int_of (by rw [hr.1, h1]), Regs.int_of (by rw [hr.2, h2]), h3⟩
    · left; unfold Regs.int; rw [hr.2, h2]; simp [hw]
  · left; unfold Regs.int; rw [hr.2, h2]

theorem binopSem_mono (op : String) {w : Nat} {x x' y y' : LLVM.Int w} (hx : x = .poison ∨ x' = x)
    (hy : y = .poison ∨ y' = y) :
    (∃ z z', binopSem op x y = some z ∧ binopSem op x' y' = some z' ∧ (z = .poison ∨ z' = z)) ∨
      (binopSem op x y = none ∧ ∃ e, (binopFail op y : Interp (Regs × MemoryState)) = .ub e) ∨
      (binopSem op x' y' = none ∧ ∃ e, (binopFail op y' : Interp (Regs × MemoryState)) = .fail e) := by
  have key : ∀ f : LLVM.Int w → LLVM.Int w → LLVM.Int w, (∀ a, f .poison a = .poison) →
      (∀ a, f a .poison = .poison) → f x y = .poison ∨ f x' y' = f x y := by
    intro f h1 h2
    rcases hx with rfl | rfl
    · exact .inl (h1 _)
    · rcases hy with rfl | rfl
      · exact .inl (h2 _)
      · exact .inr rfl
  have hdiv : ∀ f : LLVM.Int w → LLVM.Int w → LLVM.Int w, (∀ a, f .poison a = .poison) →
      (∀ a, f a .poison = .poison) → (op = "udiv" ∨ op = "urem") →
      (∀ a b, binopSem op a b = if b.isUnsignedDivisionUB then none else some (f a b)) →
      (∃ z z', binopSem op x y = some z ∧ binopSem op x' y' = some z' ∧ (z = .poison ∨ z' = z)) ∨
      (binopSem op x y = none ∧ ∃ e, (binopFail op y : Interp (Regs × MemoryState)) = .ub e) := by
    intro f h1 h2 ho hf
    by_cases hu : y.isUnsignedDivisionUB = true
    · right
      exact ⟨by rw [hf, if_pos hu], none, by unfold binopFail; rw [if_pos ⟨ho, hu⟩]⟩
    · left
      have hyp : y ≠ .poison := by rintro rfl; exact hu (by simp [LLVM.Int.isUnsignedDivisionUB])
      obtain rfl := hy.resolve_left hyp
      exact ⟨_, _, by rw [hf, if_neg hu], by rw [hf, if_neg hu], key f h1 h2⟩
  have p1 : ∀ f : LLVM.Int w → LLVM.Int w → LLVM.Int w, (∀ a, f .poison a = .poison) →
      (∀ a, f a .poison = .poison) → (∀ a b, binopSem op a b = some (f a b)) →
      ∃ z z', binopSem op x y = some z ∧ binopSem op x' y' = some z' ∧ (z = .poison ∨ z' = z) :=
    fun f h1 h2 hf => ⟨_, _, hf _ _, hf _ _, key f h1 h2⟩
  by_cases h1 : op = "add"
  · subst h1; exact .inl (p1 (fun a b => LLVM.Int.add a b) (fun _ => rfl) (fun a => by cases a <;> rfl) fun _ _ => rfl)
  by_cases h2 : op = "sub"
  · subst h2; exact .inl (p1 (fun a b => LLVM.Int.sub a b) (fun _ => rfl) (fun a => by cases a <;> rfl) fun _ _ => rfl)
  by_cases h3 : op = "mul"
  · subst h3; exact .inl (p1 (fun a b => LLVM.Int.mul a b) (fun _ => rfl) (fun a => by cases a <;> rfl) fun _ _ => rfl)
  by_cases h4 : op = "and"
  · subst h4; exact .inl (p1 (fun a b => LLVM.Int.and a b) (fun _ => rfl) (fun a => by cases a <;> rfl) fun _ _ => rfl)
  by_cases h5 : op = "or"
  · subst h5; exact .inl (p1 (fun a b => LLVM.Int.or a b) (fun _ => rfl) (fun a => by cases a <;> rfl) fun _ _ => rfl)
  by_cases h6 : op = "xor"
  · subst h6; exact .inl (p1 (fun a b => LLVM.Int.xor a b) (fun _ => rfl) (fun a => by cases a <;> rfl) fun _ _ => rfl)
  by_cases h7 : op = "shl"
  · subst h7; exact .inl (p1 (fun a b => LLVM.Int.shl a b) (fun _ => rfl) (fun a => by cases a <;> rfl) fun _ _ => rfl)
  by_cases h8 : op = "lshr"
  · subst h8; exact .inl (p1 (fun a b => LLVM.Int.lshr a b) (fun _ => rfl) (fun a => by cases a <;> rfl) fun _ _ => rfl)
  by_cases h9 : op = "udiv"
  · subst h9
    exact (hdiv (fun a b => LLVM.Int.udiv a b) (fun _ => rfl) (fun a => by cases a <;> rfl) (.inl rfl)
      fun _ _ => rfl).imp id .inl
  by_cases h10 : op = "urem"
  · subst h10
    exact (hdiv (fun a b => LLVM.Int.urem a b) (fun _ => rfl) (fun a => by cases a <;> rfl) (.inr rfl)
      fun _ _ => rfl).imp id .inl
  · right; right
    refine ⟨?_, none, ?_⟩
    · unfold binopSem; split <;> simp_all
    · unfold binopFail; rw [if_neg]; simp [h9, h10]

/-- A binary operation on values of the equal kind: a failure, or a value of the equal kind, for which the
    abstract value `a'` is to be shown. -/
theorem binop_cl (h : Sim X s) {r op a b : String} {w : Nat} {a' : AV} (hs : s.set r a' = some s')
    {va vb : W → RuntimeValue} {ua ub : RuntimeValue} (ha : X.RV a va ua) (hb : X.RV b vb ub)
    (hca : (∃ w, CI w va ua) ∨ CA va ua) (hcb : (∃ w, CI w vb ub) ∨ CA vb ub)
    (hv : ∀ x x' y y' z z' : LLVM.Int w, (∀ i, va i = .int w x) → ua = .int w x' → (∀ i, vb i = .int w y) →
      ub = .int w y' → binopSem op x y = some z → binopSem op x' y' = some z' → (z = .poison ∨ z' = z) →
      AVC X a' (fun _ => .int w z) (.int w z')) :
    OpS X s' (fun i => execOp T (cM i) (.binop r op (.i w) a b) (X.R i, X.M i))
      (execOp T cA (.binop r op (.i w) a b) (X.ρ, X.m)) := by
  rcases int_cl ha hca w with h1 | ⟨x, x', e1, e2, h1, h2, h3⟩
  · exact .failA ⟨none, by simp only [execOp, h1]⟩
  rcases int_cl hb hcb w with h4 | ⟨y, y', e3, e4, h4, h5, h6⟩
  · exact .failA ⟨none, by simp only [execOp, h2, h4]⟩
  rcases binopSem_mono op h3 h6 with ⟨z, z', h7, h8, h9⟩ | ⟨h7, e, h8⟩ | ⟨h7, e, h8⟩
  · exact .setR h hs (hv x x' y y' z z' e1 e2 e3 e4 h7 h8 h9)
      (fun i => by simp only [execOp, h1, h4, h7]) (by simp only [execOp, h2, h5, h8])
  · exact .ub ⟨none, e, by simp only [execOp, h1, h4, h7]; exact h8⟩
  · exact .failA ⟨e, by simp only [execOp, h2, h5, h7]; exact h8⟩

/-- The low bits of an address. -/
theorem AVC.lows (h : Sim X s) {a : AV} {Ls : List String} (ha : a.lows = some Ls) {v : W → RuntimeValue}
    {u : RuntimeValue} (hv : AVC X a v u) : AVC X (.andp Ls) v u := by
  cases a with
  | andp L => cases ha; exact hv
  | pint r =>
    cases ha
    obtain ⟨v', u', h1, h2, h3, rfl⟩ := hv
    rcases h2 with h2 | ⟨c, hc, -, h4, rfl⟩
    · obtain ⟨x, y, e1, rfl, h5⟩ := id h2
      refine ⟨fun _ => x.toInt, y.toInt, lowb x.toInt, fun i => by rw [h3, e1]; rfl, rfl, fun _ => rfl, ?_, ?_⟩
      · rcases h5 with rfl | rfl
        · exact .inl rfl
        · exact .inr rfl
      · intro _ r' hr'
        rw [List.mem_singleton.1 hr']
        exact ⟨v', _, h1, h2⟩
    · have hb := fun i => Cell.base_mod h.mr.st.geo hc i
      have hl := fun i => Cell.base_lt h.mr.st.geo hc i
      have hal := h.mr.st.geo.al c hc
      refine ⟨fun i => (LLVM.Ptr.val (ptrAt (c.base i))).toInt, (LLVM.Ptr.val (ptrAt c.y)).toInt, some false,
        fun i => by rw [h3, h4]; rfl, rfl, fun i => ?_, .inr ?_, fun h => by cases h⟩
      · simp only [LLVM.Ptr.toInt, lowb, ptrAt]
        have := hb i; have := hl i
        simp only [UInt64.toBitVec_ofNat', BitVec.toNat_ofNat, Option.some.injEq, beq_eq_false_iff_ne]
        omega
      · simp only [LLVM.Ptr.toInt, lowb, ptrAt]
        simp only [UInt64.toBitVec_ofNat', BitVec.toNat_ofNat, Option.some.injEq, beq_eq_false_iff_ne]
        omega
  | _ => cases ha

/-- The conjunction of two low bits. -/
def andO : Option Bool → Option Bool → Option Bool
  | some a, some b => some (a && b)
  | _, _ => none

/-- The integer of a low bit. -/
def bitV : Option Bool → LLVM.Int 64
  | some true => .val 1
  | some false => .val 0
  | none => .poison

theorem lowb_and (x y : LLVM.Int 64) : lowb (LLVM.Int.and x y) = andO (lowb x) (lowb y) := by
  cases x with
  | poison => rfl
  | val x => cases y with
    | poison => rfl
    | val y =>
      show some (((x &&& y).toNat % 2 == 1)) = some ((x.toNat % 2 == 1) && (y.toNat % 2 == 1))
      rw [BitVec.toNat_and]
      have := Nat.and_mod_two_pow (a := x.toNat) (b := y.toNat) (n := 1)
      simp only [Nat.pow_one] at this
      rw [this]
      rcases Nat.mod_two_eq_zero_or_one x.toNat with h | h <;>
        rcases Nat.mod_two_eq_zero_or_one y.toNat with h' | h' <;> rw [h, h'] <;> rfl

theorem and_one (x : LLVM.Int 64) : LLVM.Int.and x (.val 1) = bitV (lowb x) := by
  cases x with
  | poison => rfl
  | val x =>
    show LLVM.Int.val (x &&& 1) = _
    simp only [lowb]
    have h1 : (x &&& 1).toNat = x.toNat % 2 := by
      rw [BitVec.toNat_and]; simp [Nat.and_one_is_mod]
    rcases Nat.mod_two_eq_zero_or_one x.toNat with h | h
    · rw [h]; show LLVM.Int.val _ = .val 0
      congr 1; apply BitVec.eq_of_toNat_eq; rw [h1, h]; rfl
    · rw [h]; show LLVM.Int.val _ = .val 1
      congr 1; apply BitVec.eq_of_toNat_eq; rw [h1, h]; rfl

theorem num_eq {v : W → RuntimeValue} {u : RuntimeValue} {k : Nat} {al : Bool} (h : AVC X (.num k k al) v u) :
    (∀ i, v i = .int 64 (.val (BitVec.ofNat 64 k))) ∧ u = .int 64 (.val (BitVec.ofNat 64 k)) := by
  obtain ⟨x, y, h1, h2, ⟨-, h3⟩ | ⟨h4, b, h5, h6, h7, -⟩⟩ := h
  · exact absurd h3 (Nat.lt_irrefl _)
  have : x = .val (BitVec.ofNat 64 k) := by
    rw [h5]; congr 1; apply BitVec.eq_of_toNat_eq
    have := b.isLt
    rw [BitVec.toNat_ofNat]; omega
  exact ⟨fun i => by rw [h1, this], by rw [h2, h4, this]⟩

theorem and_bit (h : Sim X s) {r a b : String} {L : List String} {al : Bool}
    (hs : s.set r (.bit L) = some s') {va vb : W → RuntimeValue} {ua ub : RuntimeValue} (ha : X.RV a va ua)
    (hb : X.RV b vb ub) (hl : AVC X (.andp L) va ua) (h1 : AVC X (.num 1 1 al) vb ub) :
    OpS X s' (fun i => execOp T (cM i) (.binop r "and" (.i 64) a b) (X.R i, X.M i))
      (execOp T cA (.binop r "and" (.i 64) a b) (X.ρ, X.m)) := by
  obtain ⟨x, y, bb, e1, rfl, h2, h3, h4⟩ := hl
  obtain ⟨e2, rfl⟩ := num_eq h1
  have i1 : ∀ i, (X.R i).int a 64 = some (x i) := fun i => Regs.int_of (by rw [ha.1, e1])
  have i2 : X.ρ.int a 64 = some y := Regs.int_of ha.2
  have i3 : ∀ i, (X.R i).int b 64 = some (.val (BitVec.ofNat 64 1)) := fun i => Regs.int_of (by rw [hb.1, e2])
  have i4 : X.ρ.int b 64 = some (.val (BitVec.ofNat 64 1)) := Regs.int_of hb.2
  · refine .setR h hs (v := fun _ => .int 64 (bitV bb))
      (u := .int 64 (LLVM.Int.and y (.val 1))) ⟨⟨_, _, fun _ => rfl, rfl, ?_⟩, ?_⟩ (fun i => ?_)
      (by simp only [execOp, i2, i4]; rfl)
    · rcases h3 with rfl | h3
      · exact .inl rfl
      · right; rw [and_one, h3]
    · intro h6
      have := h6 none
      rcases bb with _ | _ | _
      · cases this
      · simp only [bitV, RuntimeValue.int.injEq, heq_eq_eq, true_and, LLVM.Int.val.injEq] at this
        exact absurd this (by decide)
      · exact h4 rfl
    · simp only [execOp, i1, i3]
      show Interp.ok ((X.R i).set r (.int 64 (LLVM.Int.and (x i) (.val 1))), X.M i) = _
      rw [and_one, h2 i]

theorem and_andp (h : Sim X s) {r a b : String} {L L' : List String}
    (hs : s.set r (.andp (L ++ L')) = some s') {va vb : W → RuntimeValue} {ua ub : RuntimeValue}
    (ha : X.RV a va ua) (hb : X.RV b vb ub) (hl : AVC X (.andp L) va ua) (hl' : AVC X (.andp L') vb ub) :
    OpS X s' (fun i => execOp T (cM i) (.binop r "and" (.i 64) a b) (X.R i, X.M i))
      (execOp T cA (.binop r "and" (.i 64) a b) (X.ρ, X.m)) := by
  obtain ⟨x, y, b1, e1, rfl, h2, h3, h4⟩ := hl
  obtain ⟨x1, y1, b2, e2, rfl, h5, h6, h7⟩ := hl'
  refine .setR h hs (v := fun i => .int 64 (LLVM.Int.and (x i) (x1 i))) (u := .int 64 (LLVM.Int.and y y1))
    ⟨_, _, andO b1 b2, fun _ => rfl, rfl,
      fun i => ?_, ?_, ?_⟩ (fun i => ?_) ?_
  · rw [lowb_and, h2, h5]
  · rcases h3 with rfl | h3
    · exact .inl rfl
    · rcases h6 with rfl | h6
      · left; cases b1 <;> rfl
      · right; rw [lowb_and, h3, h6]
  · intro hb q hq
    rcases b1 with _ | b1
    · cases hb
    rcases b2 with _ | b2
    · cases hb
    simp only [andO, Option.some.injEq, Bool.and_eq_true] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact (List.mem_append.1 hq).elim (h4 rfl q) (h7 rfl q)
  · simp only [execOp, Regs.int_of ((ha.1 i).trans (congrArg some (e1 i))),
      Regs.int_of ((hb.1 i).trans (congrArg some (e2 i)))]; rfl
  · simp only [execOp, Regs.int_of ha.2, Regs.int_of hb.2]; rfl

theorem ci_of {w : Nat} {z z' : LLVM.Int w} (h : z = .poison ∨ z' = z) :
    CI w (fun _ => .int w z) (.int w z') := ⟨z, z', fun _ => rfl, rfl, h⟩

/-- The value of a `num`, when the worlds have a value. -/
theorem num_val {v : W → RuntimeValue} {u : RuntimeValue} {lo hi : Nat} {al : Bool}
    (h : AVC X (.num lo hi al) v u) {x y : LLVM.Int 64} (hx : ∀ i, v i = .int 64 x) (hy : u = .int 64 y) :
    x = .poison ∧ lo < hi ∨ y = x ∧ ∃ b : BitVec 64, x = .val b ∧ lo ≤ b.toNat ∧ b.toNat ≤ hi ∧ (al = true → b.toNat % 8 = 0) := by
  obtain ⟨x', y', h1, h2, h3⟩ := h
  have e1 := (hx none).symm.trans (h1 none)
  have e2 := hy.symm.trans h2
  simp only [RuntimeValue.int.injEq, heq_eq_eq, true_and] at e1 e2
  subst e1 e2; exact h3

theorem mul8_val {b k : BitVec 64} (hk : k.toNat = 8) :
    (b * k).toNat = 8 * b.toNat % 2 ^ 64 := by
  rw [BitVec.toNat_mul, hk, Nat.mul_comm]

theorem binop_sound (h : Sim X s) {r op a b : String} {t : MTy} {sig : Sig}
    (hs : stOp sig X.Comp s (.binop r op t a b) = some s') :
    OpS X s' (fun i => execOp T (cM i) (.binop r op t a b) (X.R i, X.M i))
      (execOp T cA (.binop r op t a b) (X.ρ, X.m)) := by
  cases t with
  | ptr => cases hs
  | i w =>
    simp only [stOp, Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
    obtain ⟨x, hx, y, hy, a', ha', hs⟩ := hs
    obtain ⟨va, ua, ra, ca⟩ := h.get hx
    obtain ⟨vb, ub, rb, cb⟩ := h.get hy
    have gen : s.isCl x = true → s.isCl y = true → ∀ a'', s.set r a'' = some s' →
        (∀ x1 x' y1 y' z z' : LLVM.Int w, (∀ i, va i = .int w x1) → ua = .int w x' → (∀ i, vb i = .int w y1) →
          ub = .int w y' → binopSem op x1 y1 = some z → binopSem op x' y' = some z' → (z = .poison ∨ z' = z) →
          AVC X a'' (fun _ => .int w z) (.int w z')) →
        OpS X s' (fun i => execOp T (cM i) (.binop r op (.i w) a b) (X.R i, X.M i))
          (execOp T cA (.binop r op (.i w) a b) (X.ρ, X.m)) :=
      fun h1 h2 a'' h3 h4 => binop_cl h h3 ra rb (h.isCl h1 ca) (h.isCl h2 cb) h4
    unfold avBin at ha'
    split at ha'
    · rename_i hl
      cases ha'
      exact and_bit h hs ra rb (ca.lows h hl) cb
    · rename_i hl _
      split at ha'
      · rename_i L' hl'
        cases ha'
        exact and_andp h hs ra rb (ca.lows h hl) (cb.lows h hl')
      · split at ha'
        · rename_i hc
          rw [Bool.and_eq_true] at hc
          cases ha'
          exact gen hc.1 hc.2 _ hs fun _ _ _ _ z z' _ _ _ _ _ _ hz => ci_of hz
        · cases ha'
    · split at ha'
      case isFalse => cases ha'
      rename_i hc
      rw [Bool.and_eq_true] at hc
      split at ha'
      · -- mul of a number in a range
        rename_i lo hi al al'
        split at ha'
        · rename_i h8
          cases ha'
          refine gen hc.1 hc.2 _ hs fun x1 x' y1 y' z z' e1 e2 e3 e4 h1 h2 hz => ⟨z, z', fun _ => rfl, rfl, ?_⟩
          cases h1; cases h2
          rcases num_val cb e3 e4 with ⟨-, h0⟩ | ⟨rfl, b2, rfl, h6, h7, -⟩
          · exact absurd h0 (Nat.lt_irrefl _)
          rcases num_val ca e1 e2 with ⟨rfl, h0⟩ | ⟨rfl, b1, rfl, h3, h4, h5⟩
          · exact .inl ⟨rfl, by omega⟩
          have hm := mul8_val (b := b1) (k := b2) (by omega)
          refine .inr ⟨rfl, b1 * b2, rfl, ?_, ?_, fun _ => ?_⟩ <;> rw [hm] <;> omega
        · cases ha'
          refine gen hc.1 hc.2 _ hs fun x1 x' y1 y' z z' e1 e2 e3 e4 h1 h2 hz => ⟨z, z', fun _ => rfl, rfl, ?_⟩
          cases h1; cases h2
          rcases num_val cb e3 e4 with ⟨-, h0⟩ | ⟨rfl, b2, rfl, h6, h7, -⟩
          · exact absurd h0 (Nat.lt_irrefl _)
          rcases num_val ca e1 e2 with ⟨rfl, h0⟩ | ⟨rfl, b1, rfl, h3, h4, h5⟩
          · exact .inl ⟨rfl, by omega⟩
          have hm := mul8_val (b := b1) (k := b2) (by omega)
          refine .inr ⟨rfl, b1 * b2, rfl, ?_, ?_, fun _ => ?_⟩ <;> rw [hm] <;> omega
      · -- mul of any integer
        cases ha'
        refine gen hc.1 hc.2 _ hs fun x1 x' y1 y' z z' e1 e2 e3 e4 h1 h2 hz => ⟨z, z', fun _ => rfl, rfl, ?_⟩
        rcases hz with hz | rfl
        · exact .inl ⟨hz, by omega⟩
        cases h1
        rcases num_val cb e3 e4 with ⟨-, h0⟩ | ⟨rfl, b2, rfl, h6, h7, -⟩
        · exact absurd h0 (Nat.lt_irrefl _)
        cases x1 with
        | poison => exact .inl ⟨rfl, by omega⟩
        | val b1 =>
          have hm := mul8_val (b := b1) (k := b2) (by omega)
          refine .inr ⟨rfl, b1 * b2, rfl, ?_, ?_, fun _ => ?_⟩ <;> rw [hm] <;> omega
      · -- add
        rename_i lo hi al lo' hi' al'
        split at ha'
        · rename_i h8
          cases ha'
          refine gen hc.1 hc.2 _ hs fun x1 x' y1 y' z z' e1 e2 e3 e4 h1 h2 hz => ⟨z, z', fun _ => rfl, rfl, ?_⟩
          cases h1; cases h2
          rcases num_val ca e1 e2 with ⟨rfl, h0⟩ | ⟨rfl, b1, rfl, h3, h4, h5⟩
          · refine .inl ⟨rfl, ?_⟩
            rcases num_val cb e3 e4 with ⟨-, h0'⟩ | ⟨-, b2, -, h6, h7, -⟩ <;> omega
          rcases num_val cb e3 e4 with ⟨rfl, h0⟩ | ⟨rfl, b2, rfl, h6, h7, h9⟩
          · exact .inl ⟨rfl, by omega⟩
          have hm : (b1 + b2).toNat = b1.toNat + b2.toNat := by
            rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
          refine .inr ⟨rfl, b1 + b2, rfl, ?_, ?_, fun hal => ?_⟩ <;> rw [hm]
          · omega
          · omega
          · rw [Bool.and_eq_true] at hal
            have := h5 hal.1; have := h9 hal.2; omega
        · cases ha'
          exact gen hc.1 hc.2 _ hs fun _ _ _ _ z z' _ _ _ _ _ _ hz => ci_of hz
      · -- shl
        cases ha'
        refine gen hc.1 hc.2 _ hs fun x1 x' y1 y' z z' e1 e2 e3 e4 h1 h2 hz => ?_
        cases h1; cases h2
        obtain ⟨h3, h4⟩ := num_eq cb
        have e5 := (e3 none).symm.trans (h3 none)
        have e6 := e4.symm.trans h4
        simp only [RuntimeValue.int.injEq, heq_eq_eq, true_and] at e5 e6
        subst e5 e6
        refine ⟨ci_of hz, x1, x', ⟨fun i => ?_, ?_⟩, fun _ => rfl, rfl⟩
        · rw [ra.1, e1]
        · rw [ra.2, e2]
      · -- or
        split at ha'
        · rename_i hk _ hhk
          cases ha'
          subst hhk
          refine gen hc.1 hc.2 _ hs fun x1 x' y1 y' z z' e1 e2 e3 e4 h1 h2 hz => ?_
          cases h1; cases h2
          obtain ⟨h3, h4⟩ := num_eq ca
          have e5 := (e1 none).symm.trans (h3 none)
          have e6 := e2.symm.trans h4
          simp only [RuntimeValue.int.injEq, heq_eq_eq, true_and] at e5 e6
          subst e5 e6
          obtain ⟨-, x2, y2, h5, h6, h7⟩ := cb
          have e7 := (e3 none).symm.trans (h6 none)
          have e8 := e4.symm.trans h7
          simp only [RuntimeValue.int.injEq, heq_eq_eq, true_and] at e7 e8
          subst e7 e8
          exact ⟨ci_of hz, x2, y2, h5, fun _ => rfl, rfl⟩
        · cases ha'
          exact gen hc.1 hc.2 _ hs fun _ _ _ _ z z' _ _ _ _ _ _ hz => ci_of hz
      · cases ha'
        exact gen hc.1 hc.2 _ hs fun _ _ _ _ z z' _ _ _ _ _ _ hz => ci_of hz

/-! ## Comparisons -/

theorem icmp_cl (h : Sim X s) {r a b : String} {pred w : Nat} {a' : AV} (hs : s.set r a' = some s')
    {va vb : W → RuntimeValue} {ua ub : RuntimeValue} (ha : X.RV a va ua) (hb : X.RV b vb ub)
    (hca : (∃ w, CI w va ua) ∨ CA va ua) (hcb : (∃ w, CI w vb ub) ∨ CA vb ub)
    (hv : ∀ (x y : LLVM.Int w) (z' : LLVM.Int 1) (p : LLVM.IntPred), (∀ i, va i = .int w x) → (∀ i, vb i = .int w y) →
      LLVM.IntPred.fromNat pred = some p → (LLVM.Int.icmp x y p = .poison ∨ z' = LLVM.Int.icmp x y p) →
      AVC X a' (fun _ => .int 1 (LLVM.Int.icmp x y p)) (.int 1 z')) :
    OpS X s' (fun i => execOp T (cM i) (.icmp r pred (.i w) a b) (X.R i, X.M i))
      (execOp T cA (.icmp r pred (.i w) a b) (X.ρ, X.m)) := by
  rcases int_cl ha hca w with h1 | ⟨x, x', e1, e2, h1, h2, h3⟩
  · exact .failA ⟨none, by simp only [execOp, h1]⟩
  rcases int_cl hb hcb w with h4 | ⟨y, y', e3, e4, h4, h5, h6⟩
  · exact .failA ⟨none, by simp only [execOp, h2, h4]⟩
  cases hp : LLVM.IntPred.fromNat pred with
  | none => exact .failA ⟨none, by simp only [execOp, h2, h5, hp]⟩
  | some p =>
    refine .setR h hs (v := fun _ => .int 1 (LLVM.Int.icmp x y p)) (u := .int 1 (LLVM.Int.icmp x' y' p))
      (hv x y _ p e1 e3 hp ?_) (fun i => by simp only [execOp, h1, h4, hp]) (by simp only [execOp, h2, h5, hp])
    rcases h3 with rfl | rfl
    · exact .inl rfl
    · rcases h6 with rfl | rfl
      · left; cases x' <;> rfl
      · exact .inr rfl

theorem icmp_eq_one {w : Nat} {x : LLVM.Int w} {k : BitVec w} {p : LLVM.IntPred}
    (hp : LLVM.IntPred.fromNat 0 = some p) (h : LLVM.Int.icmp x (.val k) p = .val 1) : x = .val k := by
  cases hp
  cases x with
  | poison => cases h
  | val x =>
    have h1 : BitVec.ofBool (x == k) = 1 := LLVM.Int.val.inj h
    by_cases hx : x = k
    · rw [hx]
    · rw [beq_eq_false_iff_ne.2 hx] at h1; exact absurd h1 (by decide)

theorem icmp_sound (h : Sim X s) {r a b : String} {pred : Nat} {t : MTy} {sig : Sig}
    (hs : stOp sig X.Comp s (.icmp r pred t a b) = some s') :
    OpS X s' (fun i => execOp T (cM i) (.icmp r pred t a b) (X.R i, X.M i))
      (execOp T cA (.icmp r pred t a b) (X.ρ, X.m)) := by
  cases t with
  | ptr => cases hs
  | i w =>
    simp only [stOp, Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
    obtain ⟨x, hx, y, hy, a', ha', hs⟩ := hs
    obtain ⟨va, ua, ra, ca⟩ := h.get hx
    obtain ⟨vb, ub, rb, cb⟩ := h.get hy
    unfold avIcmp at ha'
    split at ha'
    · cases ha'
      refine icmp_cl h hs ra rb (ca.clA rfl) (cb.clA rfl) fun x1 y1 z' p e1 e2 hp hz => ⟨ci_of hz, fun h1 => ?_⟩
      obtain ⟨h3, -⟩ := num_eq cb
      have e5 := (e2 none).symm.trans (h3 none)
      have e6 := h1 none
      simp only [RuntimeValue.int.injEq, heq_eq_eq, true_and] at e5 e6
      subst e5
      obtain rfl := icmp_eq_one hp e6
      exact ca.2 e1
    · cases ha'
      refine icmp_cl h hs ra rb (ca.clA rfl) (cb.clA rfl) fun x1 y1 z' p e1 e2 hp hz => ⟨ci_of hz, fun h1 => ?_⟩
      obtain ⟨h3, -⟩ := num_eq cb
      have e5 := (e2 none).symm.trans (h3 none)
      have e6 := h1 none
      simp only [RuntimeValue.int.injEq, heq_eq_eq, true_and] at e5 e6
      subst e5
      obtain rfl := icmp_eq_one hp e6
      exact ca.2 _ e1 rfl
    · split at ha'
      · rename_i hc
        rw [Bool.and_eq_true] at hc
        cases ha'
        exact icmp_cl h hs ra rb (h.isCl hc.1 ca) (h.isCl hc.2 cb) fun _ _ _ _ _ _ _ hz => ci_of hz
      · cases ha'

/-! ## Casts -/

/-- `zext` and `trunc` of a value of the equal kind. -/
theorem ext_cl (h : Sim X s) {r op a : String} {wa wb : Nat} {a' : AV} (hs : s.set r a' = some s')
    {va : W → RuntimeValue} {ua : RuntimeValue} (ha : X.RV a va ua) (hca : (∃ w, CI w va ua) ∨ CA va ua)
    (hop : op = "zext" ∨ op = "trunc")
    (hv : ∀ (x : LLVM.Int wa) (z z' : LLVM.Int wb), (∀ i, va i = .int wa x) →
      (∀ m, castSem m op (.i wa) (.i wb) (.int wa x) = some (.int wb z)) → (z = .poison ∨ z' = z) →
      AVC X a' (fun _ => .int wb z) (.int wb z')) :
    OpS X s' (fun i => execOp T (cM i) (.cast r op (.i wa) (.i wb) a) (X.R i, X.M i))
      (execOp T cA (.cast r op (.i wa) (.i wb) a) (X.ρ, X.m)) := by
  have hf : ∀ v, (∀ x : LLVM.Int wa, v ≠ .int wa x) → castSem X.m op (.i wa) (.i wb) v = none := by
    intro v hv
    cases v with
    | int w' x =>
      have hne : w' ≠ wa := by rintro rfl; exact hv x rfl
      rcases hop with rfl | rfl <;> simp [castSem, hne]
    | _ => rcases hop with rfl | rfl <;> simp [castSem]
  rcases hca with ⟨w', x, y, h1, h2, h3⟩ | ⟨x, y, h1, h2, h3⟩
  case inr =>
    have := hf (.addr y) (fun x h => by cases h)
    exact .failA ⟨none, by simp only [execOp, ha.2, h2, this]⟩
  by_cases hw : w' = wa
  case neg =>
    refine .failA ⟨none, ?_⟩
    simp only [execOp, ha.2, h2]
    rw [hf _ (fun x h => by cases h; exact hw rfl)]
  subst hw
  have key : (∀ m x, castSem m op (.i w') (.i wb) (.int w' x) = none) ∨
      ∃ f : LLVM.Int w' → LLVM.Int wb, f .poison = .poison ∧
        ∀ m x, castSem m op (.i w') (.i wb) (.int w' x) = some (.int wb (f x)) := by
    rcases hop with rfl | rfl
    · by_cases hab : w' < wb
      · exact .inr ⟨fun x => LLVM.Int.zext x wb false hab, rfl, fun m x => by simp [castSem, hab]⟩
      · exact .inl fun m x => by simp [castSem, hab]
    · by_cases hab : wb < w'
      · exact .inr ⟨fun x => LLVM.Int.trunc x wb false false hab, rfl, fun m x => by simp [castSem, hab]⟩
      · exact .inl fun m x => by simp [castSem, hab]
  rcases key with hk | ⟨f, hf0, hk⟩
  · exact .failA ⟨none, by simp only [execOp, ha.2, h2, hk]⟩
  · refine .setR h hs (v := fun _ => .int wb (f x)) (u := .int wb (f y)) (hv x _ _ h1 (fun m => hk m x) ?_)
      (fun i => by simp only [execOp, ha.1, h1, hk]) (by simp only [execOp, ha.2, h2, hk])
    rcases h3 with rfl | rfl
    · exact .inl hf0
    · exact .inr rfl

theorem cast_sound (h : Sim X s) {r op a : String} {src dst : MTy} {sig : Sig}
    (hs : stOp sig X.Comp s (.cast r op src dst a) = some s') :
    OpS X s' (fun i => execOp T (cM i) (.cast r op src dst a) (X.R i, X.M i))
      (execOp T cA (.cast r op src dst a) (X.ρ, X.m)) := by
  simp only [stOp, Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
  obtain ⟨x, hx, a', ha', hs⟩ := hs
  obtain ⟨va, ua, ra, ca⟩ := h.get hx
  unfold avCast at ha'
  split at ha'
  · -- ptrtoint
    split at ha'
    case isFalse => cases ha'
    rename_i hc
    cases ha'
    have hh := ca.isAd hc
    have hp : ∃ (p : W → LLVM.Ptr) (q : LLVM.Ptr), (∀ i, va i = .addr (p i)) ∧ ua = .addr q := by
      rcases hh with ⟨x, y, h1, h2, -⟩ | ⟨c, -, -, h1, h2⟩
      · exact ⟨fun _ => x, y, h1, h2⟩
      · exact ⟨_, _, h1, h2⟩
    obtain ⟨p, q, h1, h2⟩ := hp
    refine .setR h hs (v := fun i => toI (va i)) (u := toI ua) ⟨va, ua, ra, hh, fun _ => rfl, rfl⟩
      (fun i => ?_) ?_
    · simp only [execOp, ra.1, h1, castSem]; rfl
    · simp only [execOp, ra.2, h2, castSem]; rfl
  · -- inttoptr
    split at ha'
    case isFalse => cases ha'
    rename_i hc
    cases ha'
    rcases h.isCl hc ca with ⟨w', x1, y1, h1, h2, h3⟩ | ⟨x1, y1, h1, h2, h3⟩
    case inr => exact .failA ⟨none, by simp [execOp, ra.2, h2, castSem]⟩
    by_cases hw : w' = 64
    case neg => exact .failA ⟨none, by simp [execOp, ra.2, h2, castSem, hw]⟩
    subst hw
    have hm : ∀ (m m' : MemoryState) (x : LLVM.Int 64), m.ptrFromInt x = m'.ptrFromInt x := by
      intro m m' x; cases x <;> rfl
    refine .setR h hs (v := fun _ => .addr (X.m.ptrFromInt x1)) (u := .addr (X.m.ptrFromInt y1))
      ⟨_, _, fun _ => rfl, rfl, ?_⟩ (fun i => ?_) ?_
    · rcases h3 with rfl | rfl
      · exact .inl rfl
      · exact .inr rfl
    · simp only [execOp, ra.1, h1, castSem, dite_true]
      rw [hm (X.M i) X.m]
    · simp only [execOp, ra.2, h2, castSem, dite_true]
  · -- zext of an i16
    split at ha'
    case isFalse => cases ha'
    rename_i hc
    cases ha'
    refine ext_cl h hs ra (h.isCl hc ca) (.inl rfl) fun x1 z z' h1 h2 hz => ⟨z, z', fun _ => rfl, rfl, ?_⟩
    rcases hz with rfl | rfl
    · exact .inl ⟨rfl, by omega⟩
    have h3 := h2 X.m
    simp only [castSem, Nat.reduceLT, and_self, dite_true, Option.some.injEq, RuntimeValue.int.injEq, heq_eq_eq,
      true_and] at h3
    subst h3
    cases x1 with
    | poison => exact .inl ⟨rfl, by omega⟩
    | val b =>
      refine .inr ⟨rfl, b.setWidth 64, rfl, Nat.zero_le _, ?_, fun h => by cases h⟩
      have := b.isLt
      rw [BitVec.toNat_setWidth]; omega
  · -- zext of an i8
    split at ha'
    · rename_i q
      cases ha'
      refine ext_cl h hs ra (.inl ⟨_, ca.1⟩) (.inl rfl) fun x1 z z' h1 h2 hz => ⟨ci_of hz, fun b hb hb' => ?_⟩
      have h3 := h2 X.m
      simp only [castSem, Nat.reduceLT, and_self, dite_true, Option.some.injEq, RuntimeValue.int.injEq, heq_eq_eq,
        true_and] at h3
      have h4 := hb none
      simp only [RuntimeValue.int.injEq, heq_eq_eq, true_and] at h4
      cases x1 with
      | poison => rw [← h3] at h4; cases h4
      | val c =>
        refine ca.2 c h1 ?_
        have h5 : c.setWidth 64 = b := by rw [← h3] at h4; exact LLVM.Int.val.inj h4
        rw [← h5, BitVec.toNat_setWidth] at hb'
        have := c.isLt; omega
    · split at ha'
      case isFalse => cases ha'
      rename_i hc
      cases ha'
      exact ext_cl h hs ra (h.isCl hc ca) (.inl rfl) fun _ _ _ _ _ hz => ci_of hz
  · split at ha'
    case isFalse => cases ha'
    rename_i hc
    cases ha'
    exact ext_cl h hs ra (h.isCl hc ca) (.inl rfl) fun _ _ _ _ _ hz => ci_of hz
  · split at ha'
    case isFalse => cases ha'
    rename_i hc
    cases ha'
    exact ext_cl h hs ra (h.isCl hc ca) (.inr rfl) fun _ _ _ _ _ hz => ci_of hz
  · cases ha'

/-! ## Address arithmetic -/

theorem ptrAt_mod (a : Nat) : ptrAt (a % 2 ^ 64) = ptrAt a := by
  simp only [ptrAt]; congr 1; apply UInt64.toNat_inj.1; simp

theorem gepV_gepV (v : RuntimeValue) (a b : Nat) : gepV (gepV v a) b = gepV v (a + b) := by
  cases v with
  | addr p => cases p with
    | poison => rfl
    | val q =>
      simp only [gepV, gepSem_nat]
      congr 2
      rw [← ptrAt_mod, ← ptrAt_mod (q.address.toNat + (a + b))]
      congr 1
      simp only [ptrAt, UInt64.toNat_ofNat']
      omega
  | _ => rfl

theorem CA.gepV {v : W → RuntimeValue} {u : RuntimeValue} (h : CA v u) (o : Nat) :
    CA (fun i => Arena.gepV (v i) o) (Arena.gepV u o) := by
  obtain ⟨x, y, h1, h2, h3⟩ := h
  refine ⟨gepSem x o, gepSem y o, fun i => by show Arena.gepV (v i) o = _; rw [h1]; rfl, by rw [h2]; rfl, ?_⟩
  rcases h3 with rfl | rfl
  · exact .inl rfl
  · exact .inr rfl

theorem HV.ad {H : List Cell} {v : W → RuntimeValue} {u : RuntimeValue} (h : HV H v u) : AD v u := by
  rcases h with h | ⟨c, -, -, h1, h2⟩
  · exact h.ad
  · exact ⟨_, _, h1, h2⟩

theorem AD.gepV {v : W → RuntimeValue} {u : RuntimeValue} (h : AD v u) (o : Nat) :
    AD (fun i => Arena.gepV (v i) o) (Arena.gepV u o) := by
  obtain ⟨p, q, h1, h2⟩ := h
  exact ⟨fun i => gepSem (p i) o, gepSem q o, fun i => by show Arena.gepV (v i) o = _; rw [h1]; rfl, by rw [h2]; rfl⟩

/-- The base of a new address is an address. -/
theorem avGep_addr {b : String} {x : AV} {lo hi : Nat} {al : Bool} {a' : AV} (ha : avGep b x lo hi al = some a')
    {v : W → RuntimeValue} {u : RuntimeValue} (hv : AVC X x v u) : AD v u := by
  unfold avGep at ha
  split at ha
  · exact HV.ad hv
  · obtain ⟨c, -, -, h1, h2⟩ := hv; exact ⟨_, _, h1, h2⟩
  · rcases hv with hv | ⟨o', h4, h5, h6, v', u', h7, h8, h9, rfl⟩
    · exact hv.ad
    · obtain rfl : v = fun i => gepV (v' i) o' := funext h9
      exact h8.gepV o'
  · cases ha

/-- The new address. -/
theorem avGep_val {b : String} {x : AV} {lo hi : Nat} {al : Bool} {a' : AV} (ha : avGep b x lo hi al = some a')
    {v : W → RuntimeValue} {u : RuntimeValue} (hr : X.RV b v u) (hv : AVC X x v u) {o : Nat} (h1 : lo ≤ o) (h2 : o ≤ hi)
    (h3 : al = true → o % 8 = 0) : AVC X a' (fun i => gepV (v i) o) (gepV u o) := by
  have had := avGep_addr ha hv
  unfold avGep at ha
  split at ha
  · cases ha; exact .inr ⟨o, h1, h2, h3, v, u, hr, had, fun _ => rfl, rfl⟩
  · cases ha; exact .inr ⟨o, h1, h2, h3, v, u, hr, had, fun _ => rfl, rfl⟩
  · cases ha
    rcases hv with hv | ⟨o', h4, h5, h6, v', u', h7, h7', h8, rfl⟩
    · exact .inl (hv.gepV o)
    · refine .inr ⟨o' + o, by omega, by omega, fun h => ?_, v', u', h7, h7', fun i => ?_, gepV_gepV _ _ _⟩
      · rw [Bool.and_eq_true] at h
        have := h6 h.1; have := h3 h.2; omega
      · show gepV (v i) o = _
        rw [h8, gepV_gepV]
  · cases ha

theorem gep_sound (h : Sim X s) {r b : String} {off : Int} {sig : Sig}
    (hs : stOp sig X.Comp s (.gep r b off) = some s') :
    OpS X s' (fun i => execOp T (cM i) (.gep r b off) (X.R i, X.M i))
      (execOp T cA (.gep r b off) (X.ρ, X.m)) := by
  simp only [stOp] at hs
  split at hs
  · cases hs
  rename_i hoff
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
  obtain ⟨x, hx, a', ha', hs⟩ := hs
  obtain ⟨v, u, rv, cv⟩ := h.get hx
  have hval := avGep_val ha' rv cv (Nat.le_refl _) (Nat.le_refl _) (fun h => by simpa using h)
  obtain ⟨p, q, h1, h2⟩ := avGep_addr ha' cv
  have ho : off = (off.toNat : Int) := by omega
  refine .setR h hs hval (fun i => ?_) ?_
  · simp only [execOp, rv.1, h1, gepV]; rw [← ho]
  · simp only [execOp, rv.2, h2, gepV]; rw [← ho]

theorem gepDyn_val (p : Pointer) (v : BitVec 64) :
    (⟨UInt64.ofInt ((p.address.toNat : Int) + v.toInt)⟩ : Pointer) = ptrAt (p.address.toNat + v.toNat) := by
  simp only [ptrAt]
  congr 1
  apply UInt64.toBitVec_inj.1
  apply BitVec.eq_of_toInt_eq
  have h1 : (UInt64.ofInt ((p.address.toNat : Int) + v.toInt)).toBitVec =
      BitVec.ofInt 64 ((p.address.toNat : Int) + v.toInt) := by
    generalize (p.address.toNat : Int) + v.toInt = x
    apply BitVec.eq_of_toNat_eq
    show (UInt64.ofInt x).toNat = _
    unfold UInt64.ofInt
    rw [UInt64.toNat_ofNat', BitVec.toNat_ofInt]
    have : ((2 ^ 64 : Nat) : Int) = 2 ^ 64 := rfl
    rw [this]; omega
  have h2 : (UInt64.ofNat (p.address.toNat + v.toNat)).toBitVec = BitVec.ofNat 64 (p.address.toNat + v.toNat) := rfl
  rw [h1, h2, BitVec.toInt_ofInt, BitVec.toInt_ofNat', BitVec.toInt_eq_toNat_bmod]
  push_cast
  rw [Int.add_bmod_bmod]

theorem gepDyn_exec {c : CallOracle} {r b i : String} {ρ : Regs} {m : MemoryState} {q : LLVM.Ptr} {k : BitVec 64}
    (hb : ρ b = some (.addr q)) (hi : ρ i = some (.int 64 (.val k))) :
    execOp T c (.gepDyn r b i) (ρ, m) = .ok (ρ.set r (gepV (.addr q) k.toNat), m) := by
  cases q with
  | poison => simp only [execOp, hb, hi]; rfl
  | val p =>
    simp only [execOp, hb, hi, gepV, gepSem_nat]
    rw [gepDyn_val]

theorem gepDyn_sound (h : Sim X s) {r b j : String} {sig : Sig}
    (hs : stOp sig X.Comp s (.gepDyn r b j) = some s') :
    OpS X s' (fun i => execOp T (cM i) (.gepDyn r b j) (X.R i, X.M i))
      (execOp T cA (.gepDyn r b j) (X.ρ, X.m)) := by
  simp only [stOp, Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
  obtain ⟨y, hy, hs⟩ := hs
  split at hs
  case h_2 => cases hs
  rename_i lo hi al
  simp only [Option.bind_eq_some_iff] at hs
  obtain ⟨x, hx, a', ha', hs⟩ := hs
  obtain ⟨v, u, rv, cv⟩ := h.get hx
  obtain ⟨vj, uj, rj, k, k', h1, rfl, h3⟩ := h.get hy
  obtain ⟨p, q, h4, h5⟩ := avGep_addr ha' cv
  subst h5
  have rv1 := fun i => (rv.1 i).trans (congrArg some (h4 i))
  have rj1 := fun i => (rj.1 i).trans (congrArg some (h1 i))
  rcases h3 with ⟨rfl, -⟩ | ⟨rfl, n, rfl, h6, h7, h8⟩
  · -- a poison index
    have hu : ∃ y, execOp T cA (.gepDyn r b j) (X.ρ, X.m) = .ok (X.ρ.set r (.addr y), X.m) := by
      cases k' with
      | val k => exact ⟨_, gepDyn_exec rv.2 rj.2⟩
      | poison =>
        refine ⟨.poison, ?_⟩
        simp only [execOp, rv.2, rj.2]
    obtain ⟨y, hu⟩ := hu
    have hca : CA (fun _ : W => .addr .poison) (.addr y) := ⟨.poison, y, fun _ => rfl, rfl, .inl rfl⟩
    refine .setR h hs (v := fun _ => .addr .poison) (u := .addr y) ?_ (fun i => ?_) hu
    · unfold avGep at ha'
      split at ha' <;> first | (cases ha'; exact .inl hca) | cases ha'
    · simp only [execOp, rv1, rj1]
      split
      · rename_i e1 e2; cases e2
      · rename_i e1 e2; cases e2
      · rfl
      · rename_i e1 e2 e3; exact absurd rfl (e3 _ _ _ rfl)
  · refine .setR h hs (avGep_val ha' rv cv h6 h7 h8) (fun i => ?_) (gepDyn_exec rv.2 rj.2)
    rw [gepDyn_exec (rv1 i) (rj1 i), h4]

theorem addressof_sound (h : Sim X s) {r g : String} {sig : Sig}
    (hs : stOp sig X.Comp s (.addressof r g) = some s') :
    OpS X s' (fun i => execOp T (cM i) (.addressof r g) (X.R i, X.M i))
      (execOp T cA (.addressof r g) (X.ρ, X.m)) := by
  simp only [stOp] at hs
  cases hp : X.m.pointerToGlobal (sym g) with
  | none => exact .failA ⟨none, by simp only [execOp, hp]⟩
  | some q =>
    have hca : CA (fun _ : W => .addr (.val q)) (.addr (.val q)) := ⟨_, _, fun _ => rfl, rfl, .inr rfl⟩
    refine .setR h hs (v := fun _ => .addr (.val q)) (u := .addr (.val q)) ?_ (fun i => ?_) ?_
    · split
      · rename_i hc
        refine ⟨hca, fun q' hq => ⟨sym g, hc, ?_⟩⟩
        have := hq none
        simp only [RuntimeValue.addr.injEq, LLVM.Ptr.val.injEq] at this
        rw [hp, this]
      · exact hca
    · simp only [execOp, h.mr.ptrG i, hp]
    · simp only [execOp, hp]

end PureVeir.Proof.Arena
