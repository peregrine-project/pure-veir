module

public import PureVeir.Proof.SimCfg
public import Veir.Dialects.LLVM.Module
import all Veir.Interpreter.Memory

/-!
# `PapMem` from the globals of the start memory

`PapMem R Pg m₀` quantifies over every extension of `m₀`. It follows from `GlobalsOK m₀`, a
property of `m₀` alone: every global symbol names an object of the memory, global objects belong
to no frame (so `Extends` keeps them), and distinct global symbols have objects with distinct
bases (so `globalAt?` of the start of a global's object is that symbol).
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

/-- The global objects of `m`: present, permanent, and with distinct bases. -/
def GlobalsOK (m : MemoryState) : Prop :=
  (∀ (s : ByteArray) (i : Nat), m.globals[s]? = some i → ∃ o : MemoryObject, m.objects[i]? = some o ∧ o.frame = none) ∧
  ∀ (s : ByteArray) (i : Nat) (o : MemoryObject) (s' : ByteArray) (i' : Nat) (o' : MemoryObject), m.globals[s]? = some i → m.objects[i]? = some o →
    m.globals[s']? = some i' → m.objects[i']? = some o' → o.base = o'.base → s = s'

theorem globalAt_of_globalsOK {m : MemoryState} (h : GlobalsOK m) {s : ByteArray} {fp : Pointer}
    (hp : m.pointerToGlobal s = some fp) : m.globalAt? fp = some s := by
  unfold MemoryState.pointerToGlobal at hp
  cases hi : m.globals[s]? with
  | none => rw [hi] at hp; cases hp
  | some i =>
    cases ho : m.objects[i]? with
    | none => simp [hi, ho] at hp
    | some o =>
      simp [hi, ho] at hp
      subst hp
      exact MemoryState.globalAt?_eq_some
        (fun s s' i i' o o' hs hs' ho ho' => h.2 s i o s' i' o' hs ho hs' ho') hi ho

theorem papMem_of_globalsOK {R : RtCtx} {Pg : IProg} {m₀ : MemoryState} (h : GlobalsOK m₀) :
    PapMem R Pg m₀ := by
  intro f d _ m hext fp hp
  have hg : m.globals = m₀.globals := hext.globals
  unfold MemoryState.pointerToGlobal at hp
  rw [hg] at hp
  cases hi : m₀.globals[R.cloSym f]? with
  | none => rw [hi] at hp; cases hp
  | some i =>
    obtain ⟨o, ho, hfr⟩ := h.1 _ i hi
    have ho' : m.objects[i]? = some o := hext.objects i o ho hfr
    simp [hi, ho'] at hp
    have hp0 : m₀.pointerToGlobal (R.cloSym f) = some fp := by
      unfold MemoryState.pointerToGlobal; simp [hi, ho, hp]
    exact hext.globalAt _ _ (globalAt_of_globalsOK h hp0)

end PureVeir.Proof
