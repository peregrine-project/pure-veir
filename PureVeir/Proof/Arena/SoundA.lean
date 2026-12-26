module

public import PureVeir.Proof.Arena.CheckN
public import PureVeir.Proof.Arena.Free
public import PureVeir.Proof.Arena.Stores
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation
import all Veir.Data.LLVM.Int.Basic
import all Veir.Data.LLVM.Ptr.Basic

/-!
# The meaning of the abstract values

`AVC X a v u`: the values `v` of a register in the worlds and its value `u` in the arena run satisfy the
abstract value `a`, in the context `X` (the cells, the memories, the registers). `Sim X s`: the abstract
state `s` holds.
-/

@[expose] public section

namespace PureVeir.Proof.Arena

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure

/-! ## Values -/

/-- An integer of width `w`, of the equal kind. -/
def CI (w : Nat) (v : W → RuntimeValue) (u : RuntimeValue) : Prop :=
  ∃ x y : LLVM.Int w, (∀ i, v i = .int w x) ∧ u = .int w y ∧ (x = .poison ∨ y = x)

/-- An address of the equal kind. -/
def CA (v : W → RuntimeValue) (u : RuntimeValue) : Prop :=
  ∃ x y : LLVM.Ptr, (∀ i, v i = .addr x) ∧ u = .addr y ∧ (x = .poison ∨ y = x)

/-- Addresses. -/
def AD (v : W → RuntimeValue) (u : RuntimeValue) : Prop :=
  ∃ (p : W → LLVM.Ptr) (q : LLVM.Ptr), (∀ i, v i = .addr (p i)) ∧ u = .addr q

theorem CA.ad {v : W → RuntimeValue} {u : RuntimeValue} (h : CA v u) : AD v u := by
  obtain ⟨x, y, h1, h2, -⟩ := h; exact ⟨fun _ => x, y, h1, h2⟩

/-- An address of the equal kind, or the base of a heap cell. -/
def HV(H : List Cell) (v : W → RuntimeValue) (u : RuntimeValue) : Prop := CA v u ∨ VHeap H v u

theorem CI.clean {w : Nat} {v : W → RuntimeValue} {u : RuntimeValue} (h : CI w v u) : VClean v u := by
  obtain ⟨x, y, h1, h2, h3⟩ := h
  refine ⟨_, h1, ?_⟩
  rcases h3 with rfl | rfl
  · exact .inr (.inl ⟨w, y, rfl, h2⟩)
  · exact .inl h2.symm

theorem CA.clean {v : W → RuntimeValue} {u : RuntimeValue} (h : CA v u) : VClean v u := by
  obtain ⟨x, y, h1, h2, h3⟩ := h
  refine ⟨_, h1, ?_⟩
  rcases h3 with rfl | rfl
  · exact .inr (.inr ⟨y, rfl, h2⟩)
  · exact .inl h2.symm

theorem CI.val {w : Nat} (x : LLVM.Int w) : CI w (fun _ => .int w x) (.int w x) :=
  ⟨x, x, fun _ => rfl, rfl, .inr rfl⟩

theorem CI.map1 {w w' : Nat} {v : W → RuntimeValue} {u : RuntimeValue} (h : CI w v u)
    (f : LLVM.Int w → LLVM.Int w') (hf : f .poison = .poison) :
    ∃ x y, (∀ i, v i = .int w x) ∧ u = .int w y ∧ CI w' (fun _ => .int w' (f x)) (.int w' (f y)) := by
  obtain ⟨x, y, h1, h2, h3⟩ := h
  refine ⟨x, y, h1, h2, f x, f y, fun _ => rfl, rfl, ?_⟩
  rcases h3 with rfl | rfl
  · exact .inl hf
  · exact .inr rfl

/-! ## The context -/

/-- The memories and the registers. -/
structure Ctx where
  lo : Nat
  hi : Nat
  Comp : ByteArray → Bool
  H : List Cell
  L : List Cell
  M : W → MemoryState
  m : MemoryState
  pd : Option Cell
  R : W → Regs
  ρ : Regs
  /-- The mode of the second check (`CheckN.lean`). With `true` a fact about the cell of a register comes from its
      allocation or from the entry of `pg_apply_1`, and that cell is no number cell. -/
  ap : Bool := true

variable (X : Ctx)

/-- The values of the register `r`. -/
def Ctx.RV (r : String) (v : W → RuntimeValue) (u : RuntimeValue) : Prop :=
  (∀ i, X.R i r = some (v i)) ∧ X.ρ r = some u

/-- The register `r` holds an address of the equal kind. -/
def Ctx.CAr (r : String) : Prop := ∃ v u, X.RV r v u ∧ CA v u

/-- The register `r` holds the base of the cell `c` in every world. -/
def Ctx.IsB (r : String) (c : Cell) : Prop := ∀ i, X.R i r = some (.addr (.val (ptrAt (c.base i))))

/-- The tag of the cell is 245 in every world. -/
def Tag245 (M : W → MemoryState) (c : Cell) : Prop :=
  ∀ i, (M i).byte (UInt64.ofNat (c.base i + 7)) = ⟨245, 0⟩

/-- The tag of the cell of `r` is 245, if the cell is live. -/
def Ctx.TagAt (r : String) : Prop := ∀ c ∈ X.L, c.fr = none → X.IsB r c → Tag245 X.M c

/-- The cell of `r`, if live, has the words of a closure. In the mode `ap` it is no number cell. -/
def Ctx.Clo (r : String) : Prop :=
  ∀ c ∈ X.L, c.fr = none → X.IsB r c →
    (X.ap = true → c.num = false) ∧ CloW (fun s => X.Comp s = true) X.M X.m c

/-- The tag of the cell of `r`, if live, is not 245. In the mode `ap` it is no number cell. -/
def Ctx.Ctr (r : String) : Prop :=
  ∀ c ∈ X.L, c.fr = none → X.IsB r c → (X.ap = true → c.num = false) ∧ ¬ Tag245 X.M c

/-- `p + o` on runtime values. -/
def gepV (v : RuntimeValue) (o : Nat) : RuntimeValue :=
  match v with
  | .addr p => .addr (gepSem p (o : Int))
  | v => v

/-- `ptrtoint` on runtime values. -/
def toI (v : RuntimeValue) : RuntimeValue :=
  match v with
  | .addr p => .int 64 p.toInt
  | v => v

/-- The low bit. -/
def lowb : LLVM.Int 64 → Option Bool
  | .val x => some (x.toNat % 2 == 1)
  | .poison => none

/-- **The meaning of an abstract value.** -/
def AVC : AV → (W → RuntimeValue) → RuntimeValue → Prop
  | .ci w, v, u => CI w v u
  | .num lo hi al, v, u => ∃ x y : LLVM.Int 64, (∀ i, v i = .int 64 x) ∧ u = .int 64 y ∧
      (x = .poison ∧ lo < hi ∨ y = x ∧ ∃ b : BitVec 64, x = .val b ∧ lo ≤ b.toNat ∧ b.toNat ≤ hi ∧ (al = true → b.toNat % 8 = 0))
  | .ca, v, u => CA v u
  | .fn, v, u => CA v u ∧ ∀ q, (∀ i, v i = .addr (.val q)) →
      ∃ s, X.Comp s = true ∧ X.m.pointerToGlobal s = some q
  | .hv, v, u => HV X.H v u
  | .sp, v, u => ∃ c ∈ X.H, c.fr ≠ none ∧ (∀ i, v i = .addr (.val (ptrAt (c.base i)))) ∧ u = .addr (.val (ptrAt c.y))
  | .gp r lo hi al, v, u => CA v u ∨ ∃ o, lo ≤ o ∧ o ≤ hi ∧ (al = true → o % 8 = 0) ∧
      ∃ v' u', X.RV r v' u' ∧ AD v' u' ∧ (∀ i, v i = gepV (v' i) o) ∧ u = gepV u' o
  | .pint r, v, u => ∃ v' u', X.RV r v' u' ∧ HV X.H v' u' ∧ (∀ i, v i = toI (v' i)) ∧ u = toI u'
  | .andp Ls, v, u => ∃ (x : W → LLVM.Int 64) (y : LLVM.Int 64) (b : Option Bool), (∀ i, v i = .int 64 (x i)) ∧
      u = .int 64 y ∧ (∀ i, lowb (x i) = b) ∧ (b = none ∨ lowb y = b) ∧ (b = some true → ∀ r ∈ Ls, X.CAr r)
  | .bit Ls, v, u => CI 64 v u ∧ ((∀ i, v i = .int 64 (.val 1)) → ∀ r ∈ Ls, X.CAr r)
  | .tst Ls, v, u => CI 1 v u ∧ ((∀ i, v i = .int 1 (.val 1)) → ∀ r ∈ Ls, X.CAr r)
  | .tag w r, v, u => CI w v u ∧ ∀ b : BitVec w, (∀ i, v i = .int w (.val b)) → b.toNat = 245 → X.TagAt r
  | .istag r, v, u => CI 1 v u ∧ ((∀ i, v i = .int 1 (.val 1)) → X.TagAt r)
  | .shz r, v, u => CI 64 v u ∧ ∃ x y : LLVM.Int 64, X.RV r (fun _ => .int 64 x) (.int 64 y) ∧
      (∀ i, v i = .int 64 (LLVM.Int.shl x (.val 32))) ∧ u = .int 64 (LLVM.Int.shl y (.val 32))
  | .hdrd h r, v, u => CI 64 v u ∧ ∃ x y : LLVM.Int 64, X.RV r (fun _ => .int 64 x) (.int 64 y) ∧
      (∀ i, v i = .int 64 (LLVM.Int.or (.val (BitVec.ofNat 64 h)) (LLVM.Int.shl x (.val 32)))) ∧
      u = .int 64 (LLVM.Int.or (.val (BitVec.ofNat 64 h)) (LLVM.Int.shl y (.val 32)))

/-- The size field of the cell is `s`. -/
def SizeIs (M : W → MemoryState) (c : Cell) (s : Nat) : Prop :=
  ∀ i, i < 2 → ∀ w, (M w).byte (UInt64.ofNat (c.base w + (4 + i))) = ⟨UInt8.ofNat (s / 2 ^ (8 * i)), 0⟩

/-- The cell that is being initialised. -/
def PdC : Option (String × PK) → Prop
  | none => X.pd = none
  | some (r, k) => ∃ c ∈ X.L, X.pd = some c ∧ c.fr = none ∧ X.IsB r c ∧
      X.ρ r = some (.addr (.val (ptrAt c.y))) ∧ match k with
      | .raw n => ∃ b : BitVec 64, X.RV n (fun _ => .int 64 (.val b)) (.int 64 (.val b)) ∧ b.toNat = c.n ∧
          c.num = false
      | .inpl s => 0 < s ∧ s < 65536 ∧ SizeIs X.M c s ∧ ¬ Tag245 X.M c

/-- The companions' addresses name them. -/
def GP (m : MemoryState) : Prop := ∀ s q, m.pointerToGlobal s = some q → m.globalAt? q = some s

variable [NumB]

/-- A condition that only the heaps with number objects need. -/
def NOpt (b : Bool) : Prop := NumB.k = none ∨ b = true

/-- **The state holds.** -/
structure Sim (s : ASt) : Prop where
  mr : MR X.lo X.hi (fun s => X.Comp s = true) X.H X.L X.M X.m X.pd
  gp : GP X.m
  env : ∀ e ∈ s.env, ∃ v u, X.RV e.1 v u ∧ AVC X e.2 v u
  facts : ∀ f ∈ s.facts, if f.2 then X.Clo f.1 else X.Ctr f.1
  pend : PdC X s.pend
  armed : s.armed = true → Armed X.H X.M
  hp : ∀ r ∈ s.hp, ∃ v u, X.RV r v u ∧ VHeap X.H v u

variable {X}

theorem Sim.get {s : ASt} (h : Sim X s) {r : String} {a : AV} (hr : s.get r = some a) :
    ∃ v u, X.RV r v u ∧ AVC X a v u := by
  unfold ASt.get at hr
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 hr
  have h1 := List.find?_some he
  have h2 := h.env e (List.mem_of_find?_eq_some he)
  rw [beq_iff_eq.1 h1] at h2
  exact h2

theorem Ctx.RV.uniq {r : String} {v v' : W → RuntimeValue} {u u' : RuntimeValue} (h : X.RV r v u)
    (h' : X.RV r v' u') : v = v' ∧ u = u' := by
  refine ⟨funext fun i => ?_, ?_⟩
  · have := h.1 i; rw [h'.1 i] at this; exact (Option.some.inj this).symm
  · have := h.2; rw [h'.2] at this; exact (Option.some.inj this).symm

/-- A value of the equal kind (first look). -/
theorem AVC.clA {a : AV} (ha : a.clA = true) {v : W → RuntimeValue} {u : RuntimeValue} (h : AVC X a v u) :
    (∃ w, CI w v u) ∨ CA v u := by
  cases a with
  | ci w => exact .inl ⟨w, h⟩
  | num lo hi al =>
    obtain ⟨x, y, h1, h2, h3⟩ := h
    exact .inl ⟨64, x, y, h1, h2, h3.imp (fun h => h.1) fun h => h.1⟩
  | ca => exact .inr h
  | fn => exact .inr h.1
  | bit Ls => exact .inl ⟨_, h.1⟩
  | tst Ls => exact .inl ⟨_, h.1⟩
  | tag w r => exact .inl ⟨_, h.1⟩
  | istag r => exact .inl ⟨_, h.1⟩
  | shz r => exact .inl ⟨_, h.1⟩
  | hdrd x r => exact .inl ⟨_, h.1⟩
  | hv => cases ha
  | sp => cases ha
  | gp _ _ _ _ => cases ha
  | pint _ => cases ha
  | andp _ => cases ha

theorem CA.not_ci {v : W → RuntimeValue} {u : RuntimeValue} {w : Nat} (h : CA v u) (h' : CI w v u) : False := by
  obtain ⟨x, y, h1, -⟩ := h
  obtain ⟨x', y', h2, -⟩ := h'
  have := (h1 none).symm.trans (h2 none); cases this

theorem CA.toI {v : W → RuntimeValue} {u : RuntimeValue} (h : CA v u) :
    CI 64 (fun i => Arena.toI (v i)) (Arena.toI u) := by
  obtain ⟨x, y, h1, h2, h3⟩ := h
  refine ⟨x.toInt, y.toInt, fun i => by show Arena.toI (v i) = _; rw [h1]; rfl, by rw [h2]; rfl, ?_⟩
  rcases h3 with rfl | rfl
  · exact .inl rfl
  · exact .inr rfl

theorem HV.ne_ci {H : List Cell} {v : W → RuntimeValue} {u : RuntimeValue} {w : Nat} (h : HV H v u)
    (h' : CI w v u) : False := by
  rcases h with h | ⟨c, -, -, h, -⟩
  · exact h.not_ci h'
  · obtain ⟨x, y, h2, -⟩ := h'
    have := (h none).symm.trans (h2 none); cases this

/-- **A value of the equal kind.** -/
theorem Sim.isCl {s : ASt} (h : Sim X s) {a : AV} (ha : s.isCl a = true) {v : W → RuntimeValue}
    {u : RuntimeValue} (hv : AVC X a v u) : (∃ w, CI w v u) ∨ CA v u := by
  unfold ASt.isCl at ha
  rw [Bool.or_eq_true] at ha
  rcases ha with ha | ha
  · exact hv.clA ha
  · cases a with
    | pint r =>
      change (s.get r).any AV.clA = true at ha
      cases hr : s.get r with
      | none => rw [hr] at ha; cases ha
      | some a' =>
        rw [hr] at ha
        obtain ⟨v', u', h1, h2⟩ := h.get hr
        obtain ⟨v'', u'', h3, h4, h5, rfl⟩ := hv
        obtain ⟨rfl, rfl⟩ := h1.uniq h3
        obtain rfl : v = fun i => toI (v' i) := funext h5
        rcases h2.clA ha with ⟨w, h6⟩ | h6
        · exact (h4.ne_ci h6).elim
        · exact .inl ⟨64, h6.toI⟩
    | _ => cases ha

/-- An address that may be stored. -/
theorem AVC.isAd {a : AV} (ha : a.isAd = true) {v : W → RuntimeValue} {u : RuntimeValue} (h : AVC X a v u) :
    HV X.H v u := by
  cases a with
  | ca => exact .inl h
  | fn => exact .inl h.1
  | hv => exact h
  | _ => cases ha

/-! ## Setting a register -/

/-- The context after the registers change. -/
def Ctx.setR (X : Ctx) (r : String) (v : W → RuntimeValue) (u : RuntimeValue) : Ctx :=
  { X with R := fun i => (X.R i).set r (v i), ρ := X.ρ.set r u }

theorem Ctx.RV.setR_ne {r r' : String} (hne : r' ≠ r) (v : W → RuntimeValue) (u : RuntimeValue)
    {v' : W → RuntimeValue} {u' : RuntimeValue} (h : X.RV r' v' u') : (X.setR r v u).RV r' v' u' :=
  ⟨fun i => by simp only [Ctx.setR]; rw [Regs.set_other _ _ hne]; exact h.1 i,
    by simp only [Ctx.setR]; rw [Regs.set_other _ _ hne]; exact h.2⟩

theorem Ctx.RV.setR_same (r : String) (v : W → RuntimeValue) (u : RuntimeValue) :
    (X.setR r v u).RV r v u :=
  ⟨fun i => by simp only [Ctx.setR]; rw [Regs.set_same], by simp only [Ctx.setR]; rw [Regs.set_same]⟩

theorem Ctx.CAr.setR_ne {r r' : String} (hne : r' ≠ r) (v : W → RuntimeValue) (u : RuntimeValue)
    (h : X.CAr r') : (X.setR r v u).CAr r' := by
  obtain ⟨v', u', h1, h2⟩ := h; exact ⟨v', u', h1.setR_ne hne v u, h2⟩

theorem Ctx.IsB.setR_ne {r r' : String} (hne : r' ≠ r) {v : W → RuntimeValue} {u : RuntimeValue} {c : Cell} :
    (X.setR r v u).IsB r' c ↔ X.IsB r' c := by
  unfold Ctx.IsB
  simp only [Ctx.setR]
  constructor <;> intro h i <;> have := h i
  · rwa [Regs.set_other _ _ hne] at this
  · rwa [Regs.set_other _ _ hne]

theorem Ctx.TagAt.setR_ne {r r' : String} (hne : r' ≠ r) (v : W → RuntimeValue) (u : RuntimeValue)
    (h : X.TagAt r') : (X.setR r v u).TagAt r' :=
  fun c hc hf hb => h c hc hf ((Ctx.IsB.setR_ne hne).1 hb)

theorem AVC.setR {a : AV} {r : String} (hr : r ∉ a.refs) (v : W → RuntimeValue) (u : RuntimeValue)
    {v' : W → RuntimeValue} {u' : RuntimeValue} (h : AVC X a v' u') : AVC (X.setR r v u) a v' u' := by
  cases a with
  | gp q lo hi al =>
    have hq : q ≠ r := fun e => hr (by simp [AV.refs, e])
    refine h.imp id ?_
    rintro ⟨o, h1, h2, h3, v1, u1, h4, h5⟩
    exact ⟨o, h1, h2, h3, v1, u1, h4.setR_ne hq v u, h5⟩
  | pint q =>
    have hq : q ≠ r := fun e => hr (by simp [AV.refs, e])
    obtain ⟨v1, u1, h4, h5⟩ := h
    exact ⟨v1, u1, h4.setR_ne hq v u, h5⟩
  | andp Ls =>
    obtain ⟨x, y, b, h1, h2, h3, h4, h5⟩ := h
    exact ⟨x, y, b, h1, h2, h3, h4, fun hb q hq => (h5 hb q hq).setR_ne (by rintro rfl; exact hr hq) v u⟩
  | bit Ls => exact ⟨h.1, fun hb q hq => (h.2 hb q hq).setR_ne (by rintro rfl; exact hr hq) v u⟩
  | tst Ls => exact ⟨h.1, fun hb q hq => (h.2 hb q hq).setR_ne (by rintro rfl; exact hr hq) v u⟩
  | tag w q =>
    have hq : q ≠ r := fun e => hr (by simp [AV.refs, e])
    exact ⟨h.1, fun b hb hb' => (h.2 b hb hb').setR_ne hq v u⟩
  | istag q =>
    have hq : q ≠ r := fun e => hr (by simp [AV.refs, e])
    exact ⟨h.1, fun hb => (h.2 hb).setR_ne hq v u⟩
  | shz q =>
    have hq : q ≠ r := fun e => hr (by simp [AV.refs, e])
    obtain ⟨h0, x, y, h1, h2⟩ := h
    exact ⟨h0, x, y, h1.setR_ne hq v u, h2⟩
  | hdrd k q =>
    have hq : q ≠ r := fun e => hr (by simp [AV.refs, e])
    obtain ⟨h0, x, y, h1, h2⟩ := h
    exact ⟨h0, x, y, h1.setR_ne hq v u, h2⟩
  | _ => exact h

/-- **The rule for a register.** -/
theorem Sim.set {s s' : ASt} (h : Sim X s) {r : String} {a : AV} (hs : s.set r a = some s')
    {v : W → RuntimeValue} {u : RuntimeValue} (hv : AVC X a v u) : Sim (X.setR r v u) s' := by
  unfold ASt.set at hs
  split at hs
  · cases hs
  rename_i hra
  have hra' : r ∉ a.refs := by simpa using hra
  have key : ∀ t, t = ASt.set.go r a s → (∀ r' k, s.pend = some (r', k) → r' ≠ r ∧ ∀ n, k = .raw n → n ≠ r) →
      Sim (X.setR r v u) t := by
    rintro _ rfl hp
    refine ⟨h.mr, h.gp, ?_, ?_, ?_, h.armed, fun q hq => ?hq⟩
    case hq =>
      simp only [ASt.set.go, List.mem_filter, bne_iff_ne] at hq
      obtain ⟨v1, u1, h3, h4⟩ := h.hp q hq.1
      exact ⟨v1, u1, h3.setR_ne hq.2 v u, h4⟩
    · intro e he
      simp only [ASt.set.go, List.mem_cons, List.mem_filter, Bool.and_eq_true, bne_iff_ne,
        Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at he
      rcases he with rfl | ⟨he, h1, h2⟩
      · exact ⟨v, u, Ctx.RV.setR_same r v u, hv.setR hra' v u⟩
      · obtain ⟨v1, u1, h3, h4⟩ := h.env e he
        exact ⟨v1, u1, h3.setR_ne h1 v u, h4.setR h2 v u⟩
    · intro f hf
      simp only [ASt.set.go, List.mem_filter, bne_iff_ne] at hf
      have := h.facts f hf.1
      cases hb : f.2 <;> simp only [hb, ite_true, ite_false, Bool.false_eq_true] at this ⊢ <;>
        exact fun c hc hf' hB => this c hc hf' ((Ctx.IsB.setR_ne hf.2).1 hB)
    · have h1 := h.pend
      show PdC _ s.pend
      cases hpd : s.pend with
      | none => rw [hpd] at h1; exact h1
      | some p =>
        obtain ⟨r', k⟩ := p
        rw [hpd] at h1
        obtain ⟨h2, h3⟩ := hp r' k hpd
        obtain ⟨c, hc, h4, h5, h6, h7, h8⟩ := h1
        refine ⟨c, hc, h4, h5, (Ctx.IsB.setR_ne h2).2 h6, ?_, ?_⟩
        · simp only [Ctx.setR]; rw [Regs.set_other _ _ h2]; exact h7
        · cases k with
          | raw n =>
            obtain ⟨b, h9, h10⟩ := h8
            exact ⟨b, h9.setR_ne (h3 n rfl) v u, h10⟩
          | inpl z => exact h8
  split at hs
  · rename_i r' n hp
    split at hs
    · cases hs
    · rename_i hne
      obtain ⟨h1, h2⟩ := not_or.1 hne
      refine key s' (Option.some.inj hs).symm fun r1 k1 h3 => ?_
      rw [hp] at h3; cases h3
      exact ⟨h1, fun n' hn => by cases hn; exact h2⟩
  · rename_i r' z hp
    split at hs
    · cases hs
    · rename_i hne
      refine key s' (Option.some.inj hs).symm fun r1 k1 h3 => ?_
      rw [hp] at h3; cases h3
      exact ⟨hne, fun n' hn => by cases hn⟩
  · rename_i hp
    exact key s' (Option.some.inj hs).symm fun r1 k1 h3 => by rw [hp] at h3; cases h3

end PureVeir.Proof.Arena
