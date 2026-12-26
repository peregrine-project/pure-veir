module

public import PureVeir.Proof.RCBorrowFrag
public import PureVeir.Proof.RCJoin
import all Veir.Interpreter.Memory
import all Lean.Compiler.LCNF.Basic

/-!
# Borrowed parameters kept through `dec` and calls: the invariant

In `RCFragB` a borrowed parameter is an accessible variable of the owned-only invariant: the rules that
may free objects (`dec`, calls) keep only the accessible variables that are owned, so a
derivation reads a borrowed parameter only before the first `dec` or call. A borrowed parameter's
address is, however, a box or a reference that the caller keeps (`Tx`), which no `dec` and no call
of the callee releases.

`CntPreY R M U env ρ O V Yv Tx B`: the owned-only `CntPre` with the accessible variables `Yv ++ V`, where
each borrowed variable of `Yv` is at an address that is a box or among the callers' references
`Tx` (`YOK`). The rules (`PureVeir.Proof.RCBorrowYRules*`) are the owned-only with `YOK` carried through
(the registers of `Yv` do not change); `dec` and calls keep `Yv`.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

/-- **The borrowed variables `Yv`**: each is at an address that is a box or a reference that the
    callers keep (among `Tx`). -/
def YOK (env : Compiler.Env) (regs : Regs) (Yv : List FVarId) (Tx : List Nat) : Prop :=
  ∀ y ∈ Yv, ∃ a, VarAddr env regs y a ∧ (a % 2 = 1 ∨ a ∈ Tx)

/-- The invariant with borrowed variables `Yv`: the owned-only with `Yv` accessible, and `YOK`. -/
def CntPreY (R : RtCtx) (M : MemoryState) (U : List CEnt) (env : Compiler.Env) (ρ : IEnv)
    (O V Yv : List FVarId) (Tx : List Nat) (B : Nat) :
    List MBlock → Nat → Regs → MemoryState → Prop :=
  fun bs n regs m => CntPre R M U env ρ O (Yv ++ V) Tx B bs n regs m ∧ YOK env regs Yv Tx

/-- `CntPreY` with the universe of counted objects existential. -/
def CntPreYE (R : RtCtx) (M : MemoryState) (env : Compiler.Env) (ρ : IEnv) (O V Yv : List FVarId)
    (Tx : List Nat) (B : Nat) : List MBlock → Nat → Regs → MemoryState → Prop :=
  fun bs n regs m => ∃ U, CntPreY R M U env ρ O V Yv Tx B bs n regs m

theorem YOK.mono {env : Compiler.Env} {regs regs' : Regs} {Yv : List FVarId} {Tx : List Nat} {n : Nat}
    (h : YOK env regs Yv Tx) (hn : NamesBelow env n) (ha : AgreeBelow n regs regs') :
    YOK env regs' Yv Tx := fun y hy => by
  obtain ⟨a, ha', hin⟩ := h y hy
  exact ⟨a, ha'.mono hn ha, hin⟩

/-- After `let y := …` with `y` not a borrowed variable. -/
theorem YOK.let {env : Compiler.Env} {regs regs' : Regs} {Yv : List FVarId} {Tx : List Nat} {n : Nat}
    {y : FVarId} {r : String} {bt : RTy} (h : YOK env regs Yv Tx) (hy : y ∉ Yv)
    (hn : NamesBelow env n) (ha : AgreeBelow n regs regs') :
    YOK { env with vars := env.vars.insert y (r, bt) } regs' Yv Tx := fun z hz => by
  obtain ⟨a, ha', hin⟩ := h z hz
  exact ⟨a, ha'.let (fun e => hy (e ▸ hz)) hn ha, hin⟩

/-- The addresses of `Yv` as a list. -/
theorem YOK.listRel {env : Compiler.Env} {regs : Regs} {Tx : List Nat} :
    ∀ {Yv : List FVarId}, YOK env regs Yv Tx →
      ∃ Ya, ListRel (VarAddr env regs) Yv Ya ∧ ∀ a ∈ Ya, a % 2 = 1 ∨ a ∈ Tx
  | [], _ => ⟨[], .nil, fun _ h => by cases h⟩
  | y :: Yv, h => by
    obtain ⟨a, ha, hin⟩ := h y List.mem_cons_self
    obtain ⟨Ya, hr, hYa⟩ := YOK.listRel (Yv := Yv) fun z hz => h z (List.mem_cons_of_mem _ hz)
    refine ⟨a :: Ya, .cons ha hr, fun b hb => ?_⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hin
    · exact hYa b hb

/-- Permutations of the accessible variables. -/
theorem CntInv.permV {R : RtCtx} {M : MemoryState} {U : List CEnt} {env : Compiler.Env} {ρ : IEnv}
    {O V V' : List FVarId} {Tx : List Nat} {B : Nat} {regs : Regs} {m : MemoryState}
    (h : CntInv R M U env ρ O V Tx B regs m) (hp : V.Perm V') : CntInv R M U env ρ O V' Tx B regs m := by
  obtain ⟨L, Bw, hO, hV, m₀, D, G, hv, hinv, hvs, hch, hcl, hb, hBw⟩ := h
  obtain ⟨Bw', hV', hL⟩ := listRel_perm hV hp
  exact ⟨L, Bw', hO, hV', m₀, D, G, hv, hinv, hvs, hch, hcl, hb, fun p hq => hBw p (hL.mem_iff.mpr hq)⟩

/-- **Restoring the borrowed variables**: a memory invariant without accessible variables, the
    owned variables `O`, accessible variables `V'` among them, and `YOK` give the invariant with
    `Yv` and `V'` accessible. -/
theorem CntInv.ofY {R : RtCtx} {M : MemoryState} {U : List CEnt} {env : Compiler.Env} {ρ : IEnv}
    {O V' Yv : List FVarId} {Tx : List Nat} {B : Nat} {regs : Regs}
    {m : MemoryState} {L Bw' : List Nat}
    (hO : ListRel (VarAddr env regs) O L) (hV' : ListRel (VarAddr env regs) V' Bw')
    (hBw' : ∀ q ∈ Bw', q ∈ L) (hY : YOK env regs Yv Tx)
    (hmem : CMem U (VS R M env ρ regs) (L ++ Tx) [] B m) :
    CntInv R M U env ρ O (Yv ++ V') Tx B regs m := by
  obtain ⟨m₀, D, G, hv, hinv, hvs, hch, hcl, hb, -⟩ := hmem
  obtain ⟨Ya, hYa, hYin⟩ := hY.listRel
  refine ⟨L, Ya ++ Bw', hO, listRel_append hYa hV', m₀, D, G, hv, hinv, hvs, hch, hcl,
    hb, fun p hp => ?_⟩
  rcases List.mem_append.mp hp with hp | hp
  · rcases hYin p hp with h | h
    · exact .inl h
    · exact .inr (List.mem_append_left _ (List.mem_append_right _ h))
  · exact .inr (List.mem_append_left _ (List.mem_append_left _ (hBw' p hp)))

end PureVeir.Proof
