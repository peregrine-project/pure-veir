module

public import PureVeir.Proof.SimInit
public import PureVeir.Proof.ScalarStore
import all Veir.Interpreter.Memory

/-!
# `uset` in an initialisation chain

`sim_uset_init`: the store of a `u64` into the `usize` slot `j` (`size ≤ j < size + usize`) of the
fresh object of an initialisation chain keeps the chain's state (`ChainSt`), as the straight-line simulation
`sim_sset_init` does for the scalar bytes.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {ctx : FnCtx} {T : MTy → TypeAttr} {call : CallOracle}

theorem sim_uset_init {R : RtCtx} {env : Compiler.Env} {n₀ : Nat} {regs₀ : Regs}
    {mb : MemoryState} {r : String} {P : Pointer} {i : CtorInfo} {vs : List IVal}
    {sc : List (Nat × Nat)} {x y : FVarId} {j mv : Nat} {sy : String}
    (hx : env.vars[x]? = some (r, .obj)) (hy : env.vars[y]? = some (sy, .u 64))
    (hsz : i.size ≤ j) (hj : j < ctorWords i)
    (hdisj : ∀ k' v', (sc.find? (·.1 == k')).map (·.2) = some v' → k' ≠ j →
      scalarOff i k' + scalarWidth R i k' ≤ scalarOff i j ∨ scalarOff i j + 8 ≤ scalarOff i k') :
    Triple ctx T call (usetGen env x j y)
      (fun n' regs m => ChainSt R n₀ regs₀ mb r P i vs sc n' regs m ∧
        (OldName n₀ sy ∧ regs₀ sy = some (.int 64 (.val (BitVec.ofNat 64 mv))) ∧ mv < 2 ^ 64))
      (fun _ => ChainSt R n₀ regs₀ mb r P i vs ((j, mv) :: sc)) := by
  unfold usetGen
  refine Triple.bind_var fun st hst => ?_
  rw [hx] at hst; cases hst
  refine Triple.bind_var fun st' hst' => ?_
  rw [hy] at hst'; cases hst'
  simp only [coerce, beq_self_eq_true, ite_true, pure_bind]
  refine Triple.conseq (storeAt_spec (by unfold ctorScalarOff; omega) _) ?_ (fun _ _ _ _ h => h)
  rintro n' regs m ⟨⟨hn0, hr, hag, hrP, hI⟩, hsy, hsyv, hmv⟩
  have hI' := hI
  obtain ⟨hpl, -, -, hrel, -, -⟩ := hI'
  have hrel2 := hrel
  rw [RObj_ctor (hpl _ _)] at hrel2
  rcases hrel2 with ⟨h0, hu0, hs0, -, -, -, -⟩ | ⟨-, hhold, -, -, -⟩
  · exfalso; unfold ctorWords at hj; omega
  have hlt := hhold.lt
  have hcb : ctorBytes i.size i.usize i.ssize = 8 + 8 * i.size + 8 * i.usize + i.ssize := rfl
  unfold ctorWords at hj
  have hoff : P.address.toNat + ctorScalarOff j 0 + 8 ≤ P.address.toNat +
      ctorBytes i.size i.usize i.ssize := by unfold ctorScalarOff; omega
  have hsyn : sy ≠ nm "a" n' := (hsy.mono hn0).ne digitFree_a (Nat.le_refl _)
  refine ⟨P, hrP, .int 64 (.val (BitVec.ofNat 64 mv)), ?_, ?_⟩
  · rw [Regs.set_other _ _ hsyn, hag sy hsy]; exact hsyv
  rw [gepPtr_eq (by omega)]
  have hlk : LiveHolds m (P.address.toNat + ctorScalarOff j 0) (64 / 8) :=
    LiveHolds.of_heapHolds (hhold.sub (by unfold ctorScalarOff; omega) hoff)
  obtain ⟨m', hm'⟩ := llvmStore_int_ok (by simp) hlk (by unfold ctorScalarOff; omega)
    (BitVec.ofNat 64 mv)
  rw [hm']
  have hsoff : scalarOff i j = ctorScalarOff j 0 := by
    simp only [scalarOff, ctorWords, show j < i.size + i.usize by omega, ite_true]
  have hwid : scalarWidth R i j = 8 := by
    simp only [scalarWidth, ctorWords, show j < i.size + i.usize by omega, ite_true]
  refine OkOrFail.ok ⟨by omega, hr.mono (by omega), hag.trans (AgreeBelow.set digitFree_a
    (by omega) _), by rw [Regs.set_other _ _ (hr.ne digitFree_a (Nat.le_refl _))]; exact hrP,
    init_store (k := 8) hI (by decide) hmv hwid hsz (by rw [hsoff]; unfold ctorScalarOff; omega)
      hdisj (by rw [hsoff]; exact hm')⟩

end PureVeir.Proof
