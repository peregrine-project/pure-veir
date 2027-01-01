module

public import PureVeir.Proof.Prim.StubSat
public import PureVeir.Proof.Prim.Program

/-!
# The contract of a kernel can be met, for every signature

`contract_sat` and the lemmas before it are now in `PureVeir/Proof/Prim/StubSat.lean`. Here: a domain that no program
fits, and the entry of the chain.
-/

@[expose] public section

namespace PureVeirTest.Prim.StubContract

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof PureVeir.Proof.Prim
export PureVeir.Proof.Prim.Sat (contract_sat kernelPre_unique)

variable {S : StubSig}

/-! ## A domain that the bounds do not imply -/

/-- **An entry whose Lean definition returns once outside of the domain fits no program**, also not one that
    never makes this call: `TableFits.calls` speaks of all arguments. -/
theorem calls_outside_false {g : Lean.Name} {k : String} {dom : StubArgs S.args → Prop}
    {f : StubArgs S.args → S.res.repr.α} {tbl : List Entry} {R : RtCtx} {Pg : IProg} {fns : List MFunc}
    (he : stubEntry g S k dom f ∈ tbl) {x : StubArgs S.args} (hx : ¬ dom (clampArgs S.args x)) {n : Nat} {w : IVal}
    (hr : callDecl Pg n g (Args.vals (S.args.map WTy.repr) x) = .ok w) : ¬ TableFits tbl R Pg fns := by
  intro h
  obtain ⟨y, h1, h2, -⟩ := domSem_eq_some.mp (h.calls _ he n _ w hr)
  have h3 := congrArg (Args.dec (S.args.map WTy.repr)) h1
  rw [Args.dec_vals, Args.dec_vals, Option.some.injEq] at h3
  exact hx (h3 ▸ h2)

/-! ## The chain on a node: the domain is met by the bound -/

/-- The node `(x, t, d)`: `x` is updated in place, the count `t` is at most 3, `d` is read. -/
def Chain : StubSig :=
  { args := [.arr `X 4, .count 3, .arr `D 2], res := .arr `X 4, mode := .inPlace 0 }

/-- The domain of the kernel: at most three steps. -/
def chainDom (x : StubArgs Chain.args) : Prop := UInt64.toNat x.2.1 ≤ 3

/-- **The entry of the chain**: for every `f`, the stub is an entry with the domain `chainDom` in its contract,
    the kernel may assume that its inputs do not overlap, and the meaning of the entry is a total function: no
    premise for the calling program. For `t ≤ 3` it is `f` itself. -/
theorem chain_entry (R : RtCtx) [NoKinds R] (g : Lean.Name) (k : String)
    (f : StubArgs Chain.args → Chain.res.repr.α) (hw : Chain.Widths R) :
    EntryOK R (stubEntry g Chain k chainDom f) ∧ Chain.apart = true ∧
    domSem Chain chainDom f = semOf (Chain.args.map WTy.repr) Chain.res.repr (fun x => f (clampArgs Chain.args x)) ∧
    ∀ x, chainDom x → clampArgs Chain.args x = x :=
  ⟨stubEntry_ok R g (by decide) rfl hw, by decide, domSem_total fun x => clamp_count_le 3 x.2.1,
    fun x h => Prod.ext rfl (Prod.ext (clamp_count_eq h) rfl)⟩

end PureVeirTest.Prim.StubContract
