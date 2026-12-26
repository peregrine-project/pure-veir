module

public import PureVeir.Proof.RcLink.MainLink
public import PureVeir.Proof.RcBig.KnotLink
public import PureVeir.Proof.RcBig.PrimBig
import all Veir.Interpreter.Memory

/-!
# The result of a run with number objects

The definitions of the run theorems: `rtN` (the runtime context with a representation of the numbers of
`2^63` or more), `NumOK` (the representation fits the mode), `RunNumN` (the result). `knotRC_nullary`: a
symbol without arguments at which the knot returns has no parameters.
-/

@[expose] public section

namespace PureVeir.Proof.RcBig.RcMain

open PureVeir.Proof.RcMain
open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler Veir Veir.Data

/-- The runtime context of a program with the representation `N` of the numbers of `2^63` or more. -/
def rtN (N : NatRep) (ds : List (Decl .impure)) : RtCtx := { rtC ds with nat := N }

instance (N : NatRep) (ds : List (Decl .impure)) : NoKinds (rtN N ds) := ⟨rfl, rfl⟩

variable [NumMode]

/-- The representation of the numbers: boxes only, or the persistent limb objects of the mode. -/
def NumOK (R : RtCtx) : Prop :=
  R.nat = NatRep.none ∨ (R.nat = Mpn.limbRep ∧ NumMode.nat = Mpn.limbRep ∧ NumMode.z)

/-- The result of a counted run of `root` that returns the number `k`, in the representation `N`. -/
def RunNumN (N : NatRep) (k : Nat) (r : MemoryState × Array RuntimeValue) : Prop :=
  ∃ p, p < 2 ^ 64 ∧ r.2 = #[.addr (.val ⟨UInt64.ofNat p⟩)] ∧ NatObj N r.1 p k ∧ HeapInv r.1 ∧
    ∃ U G, CHeap U r.1 G [p] ∧ CClosed U r.1 G [p]

/-- A number below `2^63` is a box. -/
theorem RunNumN.box {N : NatRep} {k : Nat} {r : MemoryState × Array RuntimeValue} (h : RunNumN N k r)
    (hk : k < 2 ^ 63) : r.2 = #[.addr (.val ⟨UInt64.ofNat (2 * k + 1)⟩)] := by
  obtain ⟨p, -, hr, hn, -⟩ := h
  rcases hn with ⟨-, h⟩ | ⟨h, -⟩
  · rw [hr, h]; rfl
  · omega

end PureVeir.Proof.RcBig.RcMain

namespace PureVeir.Proof.RcBig.RcLink

open PureVeir.Proof.RcLink
open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler Veir Veir.Data PureVeir.Proof
open PureVeir.Proof.RcMain PureVeir.Proof.RcBig.RcMain

variable [NumMode]

/-- A symbol without arguments at which the knot returns has no parameters. -/
theorem knotRC_nullary {T : MTy → TypeAttr} {fns : List (ByteArray × Nat × MFunc)}
    (hty : typedRC fns = true) {fi n : Nat} {s : ByteArray} (hs : sgRt s = none)
    {q : ByteArray × Nat × MFunc} (hq : fns.find? (fun q => q.1 == s) = some q) {m : MemoryState}
    {r : MemoryState × Array RuntimeValue} (h : knotRC T fi fns n s #[] m = .ok r) :
    ∃ rt, sgRC fns s = some ([], rt) := by
  obtain ⟨h1, h2, h3, h4⟩ := sgRt_none hs
  cases n with
  | zero => rw [knotRC_zero_fn h1 h2 h3 h4] at h; cases h
  | succ n =>
    rw [knotRC_succ_fn h1 h2 h3 h4 hq] at h
    have ht := List.all_eq_true.1 hty q (find?_some_mem hq).1
    simp only [Bool.and_eq_true] at ht
    have hsz := runFuncCFG_size ht.1.1 h
    have hnil : q.2.2.params = [] := List.eq_nil_of_length_eq_zero (by simpa using hsz.symm)
    exact ⟨q.2.2.ret, by simp only [sgRC, hs, hq, hnil]⟩

end PureVeir.Proof.RcBig.RcLink
