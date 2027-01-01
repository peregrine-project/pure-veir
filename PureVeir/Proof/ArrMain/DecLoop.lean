module

public import PureVeir.Proof.ArrMain.Write
public import PureVeir.Proof.RcLink.Typed
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory

/-!
# The contracts of `pg_inc` and `pg_dec` for the array functions

`pg_arr_excl` and the entries call `pg_inc` and `pg_dec` while the heap has an exception: the new array of a copy is
live, but it is no object of the heap until all its slots are filled. So the contracts are for every list `X` of
exceptions, and they say that the memory changes only in count words and liveness of the objects of the heap
(`DFrame G m m'`): the new array stays as it is.

* `IncOK`, `DecOK`: the contracts;
* **`incOK_emitted`, `decOK_emitted`**: the emitted `pg_inc` and the `pg_dec` of the mode, with arrays, meet them. These
  are `Reu.incCall_spec` and `Reu.decCall_spec` of the main route.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Free.Arr

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF
open PureVeir.Proof.RcMain.Free.Reu (rankAny)

attribute [local instance] rankAny

variable [NumM] [LiveB] {T : MTy → TypeAttr} {E : CallOracle}

/-- **`pg_inc`** on a reference of the heap adds a held reference, beside any exceptions `X`; it fails for a reference
    with `2 ^ 32 - 1` references. -/
def IncOK (call : CallOracle) : Prop :=
  ∀ (K : List CEnt) (X : List Nat) (U G : List CEnt) (Tk : List Nat) (p : Nat) (m : MemoryState),
    Reu.CHeapX K X U m G Tk → CClosed G Tk → (p % 2 = 1 ∨ p ∈ Tk ++ G.flatMap CEnt.ws) → p < 2 ^ 64 →
    OkOrFail (call (sym "pg_inc") #[wptr p] m) fun r =>
      r.2 = #[wptr p] ∧ Reu.CHeapX K X U r.1 G (p :: Tk) ∧ DFrame G m r.1

/-- **`pg_dec`** releases a held reference, beside any exceptions `X`. -/
def DecOK (call : CallOracle) : Prop :=
  ∀ (K : List CEnt) (X : List Nat) (U G : List CEnt) (Tk : List Nat) (p : Nat) (m : MemoryState),
    Reu.CHeapX K X U m G (p :: Tk) → p < 2 ^ 64 →
    OkOrFail (call (sym "pg_dec") #[wptr p] m) fun r =>
      r.2 = #[wptr p] ∧ ∃ G', G'.Sublist G ∧ Reu.CHeapX K X U r.1 G' Tk ∧ DFrame G m r.1

/-- **The emitted `pg_inc` meets its contract**, in every mode. -/
theorem incOK_emitted (hT : RcLink.TOK T) (hmx : MaxFails E) (fi : Nat)
    (hinc : ∀ a m, E (sym "pg_inc") a m = runFuncCFG T E (fi + 4) incFnLit a m) : IncOK E := by
  obtain ⟨sg, h32⟩ := hT.int 32
  exact fun K X U G Tk p m h hcl hp hlt => Reu.incCall_spec h32 hmx fi hinc h hcl hp hlt

/-- **The emitted `pg_dec` of the mode meets its contract**: with arrays it is `decFnNALit`. -/
theorem decOK_emitted (hT : RcLink.TOK T) (hF : FreeOK E) (fi : Nat)
    (hdec : ∀ a m, E (sym "pg_dec") a m = runFuncCFG T E (fi + 6) decM a m) : DecOK E := by
  obtain ⟨sg8, h8⟩ := hT.int 8
  obtain ⟨sg16, h16⟩ := hT.int 16
  obtain ⟨sg, h32⟩ := hT.int 32
  obtain ⟨pa, hp⟩ := hT.ptr
  exact fun K X U G Tk p m h hlt => Reu.decCall_spec h8 h32 h16 hp fi hdec hF h hlt

/-! ## On the memory and its view -/

variable {K U G : List CEnt} {D Tk : List Nat} {m₀ m : MemoryState} {p : Nat}

/-- `pg_inc` on a state: the view does not change. -/
theorem StA.inc (hI : IncOK E) (h : StA K U D m₀ m G Tk) (hp : p % 2 = 1 ∨ p ∈ Tk ++ G.flatMap CEnt.ws)
    (hlt : p < 2 ^ 64) :
    OkOrFail (E (sym "pg_inc") #[wptr p] m) fun r => r.2 = #[wptr p] ∧ ∃ D', StA K U D' m₀ r.1 G (p :: Tk) := by
  refine (hI K [] U G Tk p m h.heap h.closed hp hlt).mono ?_
  rintro r ⟨hr, hch, hf⟩
  obtain ⟨D', hv⟩ := hf.view h.view h.heap.sub
  refine ⟨hr, D', hv, h.inv, hch, fun q hq => ?_⟩
  rcases List.mem_append.mp hq with hq | hq
  · rcases List.mem_cons.mp hq with rfl | hq
    · exact hp.elim .inl fun hp => h.closed q hp
    · exact h.closed q (List.mem_append_left _ hq)
  · exact h.closed q (List.mem_append_right _ hq)

/-- `pg_dec` on a state: the view does not change, so all values stay related on it. -/
theorem StA.dec (hD : DecOK E) (h : StA K U D m₀ m G (p :: Tk)) (hlt : p < 2 ^ 64) :
    OkOrFail (E (sym "pg_dec") #[wptr p] m) fun r => r.2 = #[wptr p] ∧
      ∃ D' G', G'.Sublist G ∧ StA K U D' m₀ r.1 G' Tk := by
  refine (hD K [] U G Tk p m h.heap hlt).mono ?_
  rintro r ⟨hr, G', hs, hch, hf⟩
  obtain ⟨D', hv⟩ := hf.view h.view h.heap.sub
  exact ⟨hr, D', G', hs, hv, h.inv, hch, Reu.CClosed.after h.closed hs hch h.heap.sub⟩

end PureVeir.Proof.RcMain.Free.Arr
