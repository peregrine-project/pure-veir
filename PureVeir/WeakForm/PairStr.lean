module

public import PureVeir.WeakForm.Persist
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation

/-!
# Values with their memory as elements: the value relation is no applicative morphism

`pairStr call`: the elements are pairs of a memory and a pointer, and `(m, c)` applied to `(m, x)` returns `(m', p)` when the
call of `pg_apply_1` succeeds with it. This is an application structure in the sense of `AppStr`. There are applicative morphisms
from λpure to it, for example the empty relation. The theorems exclude those that are of use:

* `pairMor_same_memory`: each morphism relates a function and an argument only to pairs with the same memory.
* `pairMor_shared_arg`: so no morphism relates both `f` and `a` to something if `f a = g` and `g a = r` in the source, and no call
  returns the memory that it got. This holds for each choice of representations. The premise on the calls is not proved for `knotCall2`.
* `pairStr_no_mor`: no morphism relates each value to all its representations. There is no run on a closure in one memory and an
  argument in another one, so one application in the source refutes the morphism.
* `apply_no_room`: with one memory for both, the run can still fail: for each closure and argument there is a later memory
  without room, in which the partial application fails. `compat` asks for a result.
-/

@[expose] public section

namespace PureVeir.WeakForm

open Veir Veir.Data Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof

/-- Pairs of a memory and a pointer; application is a call of `pg_apply_1` that succeeds. -/
abbrev pairStr (call : CallOracle) : AppStr.{0} where
  V := MemoryState × Pointer
  app f a r := f.1 = a.1 ∧ call (sym "pg_apply_1") #[.addr (.val f.2), .addr (.val a.2)] f.1 = .ok (r.1, #[.addr (.val r.2)])

variable {R : RtCtx} {P : IProg} {call : CallOracle}

/-- A function and an argument with an application in the source are related to pairs with the same memory. -/
theorem pairMor_same_memory (M : AppMor (pureStr P) (pairStr call)) {f a r : IVal} {f' a' : MemoryState × Pointer}
    (hf : M.γ f f') (ha : M.γ a a') (h : (pureStr P).app f a r) : f'.1 = a'.1 :=
  let ⟨_, h1, _⟩ := M.compat hf ha h
  h1.1

/-- **No applicative morphism relates both a function and an argument that is used twice**, whatever representations it
    chooses, if no call returns the memory that it got. -/
theorem pairMor_shared_arg (M : AppMor (pureStr P) (pairStr call)) {f a g r : IVal} {f' a' : MemoryState × Pointer}
    (hf : M.γ f f') (ha : M.γ a a') (h1 : (pureStr P).app f a g) (h2 : (pureStr P).app g a r)
    (hmem : ∀ args m res, call (sym "pg_apply_1") args m = .ok res → res.1 ≠ m) : False := by
  obtain ⟨g', ⟨-, hrun⟩, hg⟩ := M.compat hf ha h1
  exact hmem _ _ _ hrun ((pairMor_same_memory M hg ha h2).trans (pairMor_same_memory M hf ha h1).symm)

/-- **No applicative morphism relates each value to all its representations**, if one application in the source has a
    result and its closure and argument have a representation. -/
theorem pairStr_no_mor {m : MemoryState} (hm : HeapInv m) {f a r : IVal} {c x : Pointer} (h : (pureStr P).app f a r)
    (hc : RObj R m f c.address.toNat) (hx : RObj R m a x.address.toNat) (M : AppMor (pureStr P) (pairStr call))
    (hM : ∀ m v (p : Pointer), HeapInv m → RObj R m v p.address.toNat → M.γ v (m, p)) : False := by
  have h1 := hM _ a x (heapInv_depth hm (m.depth + 1)) (RObj_mono_ext (extends_depth m (m.depth + 1)) _ _ hx)
  obtain ⟨-, ⟨he, -⟩, -⟩ := M.compat (hM _ f c hm hc) h1 h
  have := congrArg MemoryState.depth he
  simp at this

theorem extends_heapLimit (m : MemoryState) (l : Nat) : Extends m { m with heapLimit := l } :=
  ⟨fun _ _ h _ => h, fun _ _ => rfl, fun _ _ h => h, rfl⟩

/-- **A later memory without room**: the application of a closure that lacks two or more arguments fails there, for each
    oracle. The source has a result (`applyVal_pap_partial`). -/
theorem apply_no_room {ty16 tyPtr : TypeAttr} {sg : IntegerType.Signedness} (h16 : ty16.val = .integerType ⟨16, sg⟩)
    {m : MemoryState} {f : Name} {us : List IVal} {c : Pointer} (x : Pointer) (hc : RObj R m (.pap f us) c.address.toNat)
    (hlt : us.length + 1 < R.arity f) (har : R.arity f < 2 ^ 16) :
    ∃ m', Extends m m' ∧ applyOneFn call ty16 tyPtr #[.addr (.val c), .addr (.val x)] m' = .fail none := by
  refine ⟨{ m with heapLimit := 0 }, extends_heapLimit m 0, ?_⟩
  have hcd := RObj_mono_ext ((extends_heapLimit m 0).trans (extends_depth _ (m.depth + 1))) _ _ hc
  rw [RObj] at hcd
  obtain ⟨⟨-, -, hari, hnfi, -⟩, -, -⟩ := hcd
  have hart : (BitVec.ofNat 16 (R.arity f)).toNat = R.arity f := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt har
  have hnft : (BitVec.ofNat 16 us.length).toNat = us.length := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  simp only [applyOneFn, applyOneBody]
  rw [llvmLoad_i16_of_halfAt hari (by simp [cloArityOff]) h16,
    llvmLoad_i16_of_halfAt hnfi (by simp [cloNumFixedOff]) h16]
  simp only [Interp.bind_ok, hart, hnft, hlt, ite_true]
  have hal : ∀ n fr, ({ m with heapLimit := 0, depth := m.depth + 1 } : MemoryState).alloc n fr = .fail none := by
    intro n fr
    simp only [MemoryState.alloc]
    split
    · rfl
    · rename_i h
      exfalso
      simp [MemoryState.nextBase] at h
  rw [hal]; rfl

end PureVeir.WeakForm
