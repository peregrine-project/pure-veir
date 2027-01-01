module

public import PureVeir.Proof.SimCfgCases.CompleteGlobals
public import Veir.Interpreter.Calls
import all Veir.Interpreter.Basic
import all Veir.Interpreter.Memory
import all Veir.Interpreter.VariableState
import all Veir.Dialects.LLVM.OpInfo

/-!
# One operation in two modules

VeIR's interpreter reads of an operation only its opcode, properties, result types and successors, and the values of its
operands. So two operations of two contexts that agree in these have the same outcome, up to the pointer of the operation
that a failure names, and up to the successor block (`interp_same`). No operation of the LLVM dialect that `keepOp` accepts
changes the table of the global symbols.

* `Same`: two outcomes with the same constructor.
* `OLe f`: the outcome `x` is undefined behaviour without a blamed operation (the least element, a run without end), or `y`
  has the constructor of `x`; with `f = false` this is asked only of an `x` that returns.
-/

@[expose] public section

namespace PureVeir.Proof.Used

open Veir Veir.Data PureVeir.Proof

/-! ## Relations of outcomes -/

/-- The same constructor, the same blame, related results. -/
def Same {α β : Type} (R : α → β → Prop) : Interp α → Interp β → Prop
  | .ok a, .ok b => R a b
  | .fail o, .fail o' => o = o'
  | .ub o, .ub o' => o = o'
  | _, _ => False

/-- `y` has the outcome of `x` up to the blamed operation, unless `x` is the least element. With `f = false` only a run `x`
    that returns says something of `y`. -/
def OLe {α β : Type} (f : Bool) (R : α → β → Prop) : Interp α → Interp β → Prop
  | .ok a, y => ∃ b, y = .ok b ∧ R a b
  | .fail _, y => f = true → ∃ o, y = .fail o
  | .ub none, _ => True
  | .ub (some _), y => f = true → ∃ o, y = .ub (some o)

theorem Same.bind {α β γ δ : Type} {R : α → β → Prop} {S : γ → δ → Prop} {x : Interp α} {y : Interp β}
    {g : α → Interp γ} {g' : β → Interp δ} (h : Same R x y) (hg : ∀ a b, R a b → Same S (g a) (g' b)) :
    Same S (x >>= g) (y >>= g') := by
  cases x <;> cases y <;> first | exact h.elim | exact hg _ _ h | exact h

theorem Same.rfl' {α : Type} {R : α → α → Prop} {x : Interp α} (h : ∀ a, x = .ok a → R a a) : Same R x x := by
  cases x <;> simp_all [Same]

/-- Outcomes with the same constructor are in `OLe`, also with a blame for each side. -/
theorem Same.ole {α β : Type} {R : α → β → Prop} {x : Interp α} {y : Interp β} (h : Same R x y) (f : Bool)
    (o o' : OperationPtr) : OLe f R (x.withBlame o) (y.withBlame o') := by
  cases x <;> cases y <;> try exact h.elim
  · obtain rfl : _ = _ := h
    rename_i e; cases e <;> exact fun _ => ⟨_, rfl⟩
  · obtain rfl : _ = _ := h
    rename_i e; cases e <;> exact fun _ => ⟨_, rfl⟩
  · exact ⟨_, rfl, h⟩

theorem OLe.bind {α β γ δ : Type} {f : Bool} {R : α → β → Prop} {S : γ → δ → Prop} {x : Interp α} {y : Interp β}
    {g : α → Interp γ} {g' : β → Interp δ} (h : OLe f R x y) (hg : ∀ a b, R a b → OLe f S (g a) (g' b)) :
    OLe f S (x >>= g) (y >>= g') := by
  cases x with
  | ok a => obtain ⟨b, rfl, hb⟩ := h; exact hg a b hb
  | fail e => exact fun hf => by obtain ⟨o, rfl⟩ := h hf; exact ⟨o, rfl⟩
  | ub e =>
    cases e with
    | none => trivial
    | some e => exact fun hf => by obtain ⟨o, rfl⟩ := h hf; exact ⟨o, rfl⟩

theorem OLe.ok {α β : Type} {f : Bool} {R : α → β → Prop} {a : α} {b : β} (h : R a b) : OLe f R (.ok a) (.ok b) :=
  ⟨b, rfl, h⟩

theorem OLe.mono {α β : Type} {f : Bool} {R S : α → β → Prop} {x : Interp α} {y : Interp β} (h : OLe f R x y)
    (hi : ∀ a b, R a b → S a b) : OLe f S x y := by
  cases x with
  | ok a => obtain ⟨b, h1, h2⟩ := h; exact ⟨b, h1, hi a b h2⟩
  | fail e => exact h
  | ub e => cases e <;> exact h

/-! ## The operations of the LLVM dialect -/

/-- The actions of two operations whose successors are paired by `B`. -/
def ActRel (B : BlockPtr → BlockPtr → Prop) : Option ControlFlowAction → Option ControlFlowAction → Prop
  | none, none => True
  | some (.return a), some (.return b) => a = b
  | some (.branch a β), some (.branch b β') => a = b ∧ B β β'
  | _, _ => False

/-- The results of an operation that started in the memory `m`. -/
def ResRel (B : BlockPtr → BlockPtr → Prop) (m : MemoryState)
    (r r' : Array RuntimeValue × MemoryState × Option ControlFlowAction) : Prop :=
  r.1 = r'.1 ∧ r.2.1 = r'.2.1 ∧ r.2.1.globals = m.globals ∧ ActRel B r.2.2 r'.2.2

/-- The operations for which `interp_same` is proved: all of the LLVM dialect but `memset` and `memmove`, which the
    emitter does not use. -/
def keepOp : OpCode → Bool
  | .llvm .intr__memset | .llvm .intr__memmove => false
  | .llvm _ => true
  | _ => false

/-- Related steps of a loop. -/
def StepRel {β γ : Type} (R : β → γ → Prop) : ForInStep β → ForInStep γ → Prop
  | .done b, .done c => R b c
  | .yield b, .yield c => R b c
  | _, _ => False

theorem forIn_same {α β γ : Type} {R : β → γ → Prop} (f : α → β → Interp (ForInStep β)) (g : α → γ → Interp (ForInStep γ))
    (h : ∀ a b c, R b c → Same (StepRel R) (f a b) (g a c)) :
    ∀ (l : List α) (b : β) (c : γ), R b c → Same R (forIn l b f) (forIn l c g)
  | [], b, c, hr => by rw [List.forIn_nil, List.forIn_nil]; exact hr
  | a :: l, b, c, hr => by
    rw [List.forIn_cons, List.forIn_cons]
    refine (h a b c hr).bind fun x y hxy => ?_
    cases x <;> cases y <;> try exact hxy.elim
    · exact hxy
    · exact forIn_same f g h l _ _ hxy

/-- Paired successors. -/
def SuccRel (B : BlockPtr → BlockPtr → Prop) (bs bs' : Array BlockPtr) : Prop :=
  bs.size = bs'.size ∧ ∀ (i : Nat) (β β' : BlockPtr), bs[i]? = some β → bs'[i]? = some β' → B β β'

theorem SuccRel.get {B : BlockPtr → BlockPtr → Prop} {bs bs' : Array BlockPtr} (h : SuccRel B bs bs') (i : Nat) :
    (bs[i]? = none ∧ bs'[i]? = none) ∨ ∃ β β', bs[i]? = some β ∧ bs'[i]? = some β' ∧ B β β' := by
  obtain ⟨h1, h2⟩ := h
  by_cases hi : i < bs.size
  · exact .inr ⟨bs[i], bs'[i]'(h1 ▸ hi), by simp [hi], by simp [h1 ▸ hi],
      h2 i _ _ (by simp [hi]) (by simp [h1 ▸ hi])⟩
  · exact .inl ⟨by simp; omega, by simp; omega⟩

/-- `x` ends without a successor, and keeps the symbols. -/
theorem same_plain {B : BlockPtr → BlockPtr → Prop} {m : MemoryState}
    {x : Interp (Array RuntimeValue × MemoryState × Option ControlFlowAction)}
    (h : ∀ r, x = .ok r → r.2.1.globals = m.globals ∧ ∀ a β, r.2.2 ≠ some (.branch a β)) : Same (ResRel B m) x x :=
  Same.rfl' fun r hr => ⟨rfl, rfl, (h r hr).1, by
    have := (h r hr).2
    rcases hx : r.2.2 with _ | (a | ⟨a, β⟩)
    · trivial
    · rfl
    · exact absurd hx (this a β)⟩

theorem br_same {B : BlockPtr → BlockPtr → Prop} {bs bs' : Array BlockPtr} (h : SuccRel B bs bs')
    (p : propertiesOf (Llvm.br)) (rt : Array TypeAttr) (ops : Array RuntimeValue) (m : MemoryState) (lay : DataLayout) :
    Same (ResRel B m) (Llvm.interpretOp' .br p rt ops bs m lay) (Llvm.interpretOp' .br p rt ops bs' m lay) := by
  obtain ⟨l⟩ := bs
  obtain ⟨l'⟩ := bs'
  obtain ⟨h1, h2⟩ := h
  match l, l', h1 with
  | [], [], _ => rfl
  | [b], [b'], _ => exact ⟨rfl, rfl, rfl, rfl, h2 0 b b' rfl rfl⟩
  | _ :: _ :: _, _ :: _ :: _, _ => rfl

theorem condBr_same {B : BlockPtr → BlockPtr → Prop} {bs bs' : Array BlockPtr} (h : SuccRel B bs bs')
    (p : propertiesOf (Llvm.cond_br)) (rt : Array TypeAttr) (ops : Array RuntimeValue) (m : MemoryState) (lay : DataLayout) :
    Same (ResRel B m) (Llvm.interpretOp' .cond_br p rt ops bs m lay) (Llvm.interpretOp' .cond_br p rt ops bs' m lay) := by
  obtain ⟨l⟩ := bs
  obtain ⟨l'⟩ := bs'
  obtain ⟨h1, h2⟩ := h
  match l, l', h1 with
  | [], [], _ => rfl
  | [_], [_], _ => rfl
  | _ :: _ :: _ :: _, _ :: _ :: _ :: _, _ => rfl
  | [b, c], [b', c'], _ =>
    simp only [Llvm.interpretOp']
    repeat' split
    all_goals first
      | exact rfl
      | exact ⟨rfl, rfl, rfl, rfl, h2 0 b b' rfl rfl⟩
      | exact ⟨rfl, rfl, rfl, rfl, h2 1 c c' rfl rfl⟩

/-- The state of the loop of `llvm.switch`. -/
def SwRel (B : BlockPtr → BlockPtr → Prop) (m : MemoryState)
    (s s' : Option (Array RuntimeValue × MemoryState × Option ControlFlowAction) × Nat) : Prop :=
  s.2 = s'.2 ∧ match s.1, s'.1 with
    | none, none => True
    | some r, some r' => ResRel B m r r'
    | _, _ => False

theorem switch_same {B : BlockPtr → BlockPtr → Prop} {bs bs' : Array BlockPtr} (h : SuccRel B bs bs')
    (p : propertiesOf (Llvm.switch)) (rt : Array TypeAttr) (ops : Array RuntimeValue) (m : MemoryState) (lay : DataLayout) :
    Same (ResRel B m) (Llvm.interpretOp' .switch p rt ops bs m lay) (Llvm.interpretOp' .switch p rt ops bs' m lay) := by
  simp only [Llvm.interpretOp']
  rcases h.get 0 with ⟨e, e'⟩ | ⟨β, β', e, e', hB⟩
  · rw [e, e']; rfl
  rw [e, e']
  dsimp only
  repeat' split
  all_goals try exact rfl
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  refine Same.bind (R := SwRel B m) (forIn_same _ _ (fun i s s' hs => ?_) _ _ _ ⟨rfl, trivial⟩) fun s s' hs => ?_
  · obtain ⟨hb, -⟩ := hs
    rw [hb]
    split
    · split
      · rcases h.get (i + 1) with ⟨e1, e1'⟩ | ⟨γ, γ', e1, e1', hB'⟩
        · rw [e1, e1']; exact rfl
        · rw [e1, e1']; exact ⟨rfl, rfl, rfl, rfl, rfl, hB'⟩
      · exact ⟨rfl, trivial⟩
    · exact rfl
  · obtain ⟨s1, s2⟩ := s
    obtain ⟨s1', s2'⟩ := s'
    obtain ⟨-, h2⟩ := hs
    cases s1 <;> cases s1' <;> try exact h2.elim
    · exact ⟨rfl, rfl, rfl, rfl, hB⟩
    · exact h2

/-- The operations with one memory effect or none. -/
theorem plain_ok (o : Llvm) (h1 : o ≠ .br) (h2 : o ≠ .cond_br) (h3 : o ≠ .switch) (hk : keepOp (.llvm o) = true)
    (p : propertiesOf o) (rt : Array TypeAttr) (ops : Array RuntimeValue) (bs : Array BlockPtr) (m : MemoryState)
    (lay : DataLayout) (r) (h : Llvm.interpretOp' o p rt ops bs m lay = .ok r) :
    r.2.1.globals = m.globals ∧ ∀ a β, r.2.2 ≠ some (.branch a β) := by
  cases o
  case br => exact absurd rfl h1
  case cond_br => exact absurd rfl h2
  case switch => exact absurd rfl h3
  case intr__memset => cases hk
  case intr__memmove => cases hk
  case alloca =>
    simp only [Llvm.interpretOp'] at h
    split at h
    · obtain ⟨s, -, h⟩ := Interp.bind_eq_ok h
      obtain ⟨n, -, h⟩ := Interp.bind_eq_ok h
      obtain ⟨⟨m1, a⟩, ha, h⟩ := Interp.bind_eq_ok h
      cases h
      exact ⟨(gpres_alloc ha).1, fun _ _ h => by cases h⟩
    · cases h
  case store =>
    simp only [Llvm.interpretOp'] at h
    split at h
    · split at h
      · split at h
        · obtain ⟨u, -, h⟩ := Interp.bind_eq_ok h
          obtain ⟨m1, ha, h⟩ := Interp.bind_eq_ok h
          cases h
          exact ⟨(gpres_store ha).1, fun _ _ h => by cases h⟩
        · obtain ⟨m1, ha, h⟩ := Interp.bind_eq_ok h
          cases h
          exact ⟨(gpres_store ha).1, fun _ _ h => by cases h⟩
      · cases h
    · cases h
  case load =>
    simp only [Llvm.interpretOp'] at h
    split at h
    · split at h
      · split at h
        · obtain ⟨u, -, h⟩ := Interp.bind_eq_ok h
          obtain ⟨v, -, h⟩ := Interp.bind_eq_ok h
          cases h
          exact ⟨rfl, fun _ _ h => by cases h⟩
        · cases h
      · cases h
    · cases h
  case intr__memcpy =>
    simp only [Llvm.interpretOp'] at h
    repeat' split at h
    all_goals first
      | cases h; done
      | (cases h; exact ⟨rfl, fun _ _ h => by cases h⟩)
      | (obtain ⟨m1, ha, h⟩ := Interp.bind_eq_ok h
         cases h
         exact ⟨(gpres_memcpy ha).1, fun _ _ h => by cases h⟩)
      | contradiction
  case getelementptr =>
    simp only [Llvm.interpretOp'] at h
    split at h
    · obtain ⟨u, -, h⟩ := Interp.bind_eq_ok h
      repeat' split at h
      all_goals first
        | (cases h; done)
        | (cases h; exact ⟨rfl, fun _ _ h => by cases h⟩)
    · cases h
  case bitcast =>
    simp only [Llvm.interpretOp'] at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (obtain ⟨u, -, h⟩ := Interp.bind_eq_ok h
         cases h; exact ⟨rfl, fun _ _ h => by cases h⟩)
  all_goals
    simp only [Llvm.interpretOp'] at h
    first
      | (cases h; done)
      | (cases h; exact ⟨rfl, fun _ _ h => by cases h⟩)
      | (repeat' split at h
         all_goals first
           | (cases h; done)
           | (cases h; exact ⟨rfl, fun _ _ h => by cases h⟩)
           | (obtain ⟨u, hu, h⟩ := Interp.bind_eq_ok h
              cases hu))

/-- **Two operations with the same opcode, properties, result types and operand values, and paired successors, have the same
    outcome**, and the symbols of the memory are kept. -/
theorem interp_same {B : BlockPtr → BlockPtr → Prop} {bs bs' : Array BlockPtr} (h : SuccRel B bs bs') (o : OpCode)
    (hk : keepOp o = true) (p : propertiesOf o) (rt : Array TypeAttr) (ops : Array RuntimeValue) (m : MemoryState)
    (lay : DataLayout) : Same (ResRel B m) (interpretOp' o p rt ops bs m lay) (interpretOp' o p rt ops bs' m lay) := by
  match o, hk with
  | .llvm o, hk =>
    show Same (ResRel B m) (Llvm.interpretOp' o p rt ops bs m lay) (Llvm.interpretOp' o p rt ops bs' m lay)
    by_cases h1 : o = .br
    · subst h1; exact br_same h p rt ops m lay
    by_cases h2 : o = .cond_br
    · subst h2; exact condBr_same h p rt ops m lay
    by_cases h3 : o = .switch
    · subst h3; exact switch_same h p rt ops m lay
    have e : Llvm.interpretOp' o p rt ops bs' m lay = Llvm.interpretOp' o p rt ops bs m lay := by
      cases o <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3
    rw [e]
    exact same_plain (plain_ok o h1 h2 h3 hk p rt ops bs m lay)

end PureVeir.Proof.Used
