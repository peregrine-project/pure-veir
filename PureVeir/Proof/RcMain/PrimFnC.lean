module

public import PureVeir.Proof.KnotPrim
public import PureVeir.Proof.PrimTable
public import PureVeir.Proof.RcMain.KnotP
import all Veir.Interpreter.Memory
import all Veir.Data.LLVM.Int.Basic
import all PureVeir.Compiler.Mlir
import all Lean.Compiler.LCNF.Basic

/-!
# The specification of an emitted builtin under the counted heap, every number a box

`PrimFnC` and the lemmas that do not depend on a list of builtins. `PrimKnot.lean` proves it for the builtins of `natPrimsC`,
`Word/Comp.lean` for the operations on machine words.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

/-- The oracle at the runtime entry points: `lean_nat_overflow_mul` fails or has a good result
    (`OvfRes`), the others fail. -/
def RtBox (E : CallOracle) : Prop :=
  (∀ s ∈ rtNames, s ≠ "lean_nat_overflow_mul" → ∀ a m, ∃ e, E (sym s) a m = .fail e) ∧
    ∀ a m, OkOrFail (E (sym "lean_nat_overflow_mul") a m) (OvfRes a m)

/-- The specification of an emitted builtin function under the counted heap. -/
def PrimFnC (R : RtCtx) (T : MTy → TypeAttr) (f : Name) (ps : List RTy) (rt : RTy) (fn : MFunc) :
    Prop :=
  ∀ (call : CallOracle), RtBox call → ∀ (k : Nat) (m m₀ : MemoryState) (vs : List IVal)
    (args : List RuntimeValue) (w : IVal), RvListT R m₀ ps vs args → primRes f vs = some w →
    OkOrFail (runFuncCFG T call k fn args.toArray m)
      fun r => (∃ m', r.1 = m'.popFrame m.depth ∧ DeadOnly (enterM m) m') ∧
        ∃ rv, r.2 = #[rv] ∧ ImmRv R m₀ rt w rv

/-- A builtin that only enters and leaves a frame. -/
theorem deadOnly_frame {m m₁ : MemoryState}
    (h : m₁ = ({ m with depth := m.depth + 1 } : MemoryState).popFrame m.depth) :
    ∃ m', m₁ = m'.popFrame m.depth ∧ DeadOnly (enterM m) m' :=
  ⟨_, h, .refl _⟩

/-- Two related numbers are two boxes when every number is a box. -/
theorem two_box {R : RtCtx} (hnat : R.nat = NatRep.none) {m : MemoryState} {a b : Nat}
    {args : List RuntimeValue} (h : RvListT R m [.obj, .obj] [.num a, .num b] args) :
    ∃ p q : Pointer, args = [.addr (.val p), .addr (.val q)] ∧
      p.address.toNat = 2 * a + 1 ∧ q.address.toNat = 2 * b + 1 ∧ a < 2 ^ 63 ∧ b < 2 ^ 63 := by
  obtain ⟨p, q, rfl, hp, hq⟩ := rvList_num2 h
  rw [hnat] at hp hq
  rcases hp with ⟨ha, hp⟩ | ⟨-, hp⟩
  · rcases hq with ⟨hb, hq⟩ | ⟨-, hq⟩
    · exact ⟨p, q, rfl, hp, hq, ha, hb⟩
    · exact hq.elim
  · exact hp.elim

/-- A pointer to an odd address is the box of its number. -/
theorem immRv_box {R : RtCtx} {m₀ : MemoryState} {p : Pointer} {c : Nat}
    (hp : p.address.toNat = 2 * c + 1) : ImmRv R m₀ .obj (.num c) (.addr (.val p)) := by
  have h64 := p.address.toNat_lt
  refine ⟨c, by omega, rfl, ?_⟩
  obtain ⟨a⟩ := p
  have : a = UInt64.ofNat (boxWord c) := by
    rw [show boxWord c = a.toNat from hp.symm, UInt64.ofNat_toNat]
  rw [this]; rfl

/-- A failed call fails the run that continues with its result. -/
theorem bind_fail {Q : MemoryState × Array RuntimeValue → Prop} {call : CallOracle} {s : ByteArray}
    {a : Array RuntimeValue} {m : MemoryState}
    {g : MemoryState × Array RuntimeValue → Interp (MemoryState × Array RuntimeValue)}
    (h : ∃ e, call s a m = .fail e) : OkOrFail (call s a m >>= g) Q := by
  obtain ⟨e, h⟩ := h; rw [h]; exact .inl ⟨e, rfl⟩

end PureVeir.Proof.RcMain
