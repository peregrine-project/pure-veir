module

public import PureVeir.Proof.Arena.FrontAR
public import PureVeir.Proof.Arena.HmFast
public import PureVeir.Proof.Arena.StartMod

/-!
# The program theorems with the arena, from computed checks only

`rcFrontB_arena` and `rcFrontS_arena` from the start memory that the parsed module has with an arena of `n`
bytes (`arStart_module`), with the premise `hm` replaced by the evaluation `evalM` (`hm_of_eval`). `evalM` has
no closures; for a program with closures use `rcFrontB_arena` with `hm_of_run`.

The start memory `m` is the memory of the module with the two objects of `withArena`, outside of the
allocator's state (`SameOutside`), and its heap limit is `l`. A stack object of a run lies above `arNext`
(behind `2^45`), so `l` should be higher. This matters for a program that applies a closure, with
`rcFrontB_arena` and `arStart_module`: with a lower limit its run fails (the second alternative).
-/

@[expose] public section

namespace PureVeir.Proof.Arena

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler Veir Veir.Data PureVeir.Proof
open PureVeir.Proof.RcMain PureVeir.Proof.RcMain.Live.Bor PureVeir.Proof.RcMain.Live.Reu
open PureVeir.Proof.Ren PureVeir.Proof.RcLink PureVeir.Proof.ArenaHm
open PureVeir.Proof.RcFront PureVeir.Proof.RcBlink PureVeir.Proof.RcTag PureVeir.Proof.RcRlink

variable {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {T : MTy → TypeAttr} {alc on : Bool} {e : FVarId}
  {root : Name} {ds : List (Decl .impure)} {projB : Bool} {K : Kd} {X : Cnt} {fc fs : Nat} {A : Tab}

/-- **The borrowing emitter with the arena, from the start of the module.** -/
theorem rcFrontB_arena_start (hT : TOK T) (hM : ArHandlers M T) (h : rcCheckBB e root ds projB = true)
    {C : Compiled} (hC : emitRCB0 e root ds projB = .ok C) (hO : rcOutBA alc on e root ds projB = true)
    (hP : rcParsedBA M T alc on e root ds projB (arMod alc on C) = true)
    (hA : rcArBB e root ds projB = true)
    {n₀ k : Nat} (hrun : callDecl (progFull ds) n₀ root [] = .ok (.num k))
    (hcost : runCost e root ds < 2 ^ 32) {l n : Nat} (hn : 2 ^ 20 + n ≤ 2 ^ 45)
    (hb : (MemoryState.ofModule M l).nextBase ≤ 2 ^ 20) {F n₁ : Nat}
    (hev : (evalM F (tableGB e root ds projB) n₁ (mangle (nameStr root)) [] (startK arNext)).isSome = true) :
    ∃ m, SameOutside (withArena n (MemoryState.ofModule M l)) m allocState stLen ∧
      m.heapLimit = l ∧ ArStart (2 ^ 20) (2 ^ 20 + n) m ∧
      ((∃ r, interpretSym M (sym (mangle (nameStr root))) #[] m = .ok r ∧ RunArena (2 ^ 20) (2 ^ 20 + n) k r) ∨
        ∀ fi fuel n, ∃ op, @knotAN (ovfOf M) T fi (fueled fuel (tableAT alc on e root ds projB)) n
          (sym (mangle (nameStr root))) #[] m = .fail op) := by
  obtain ⟨m, h1, h2, h3, h4⟩ := arStart_module M l n hn hb
  exact ⟨m, h1, h2, h4, rcFrontB_arena hT hM h hC hO hP hA hrun hcost h4
    (hm_of_eval (j := 0) hT h4.inv (by rw [h3]; exact hev))⟩

/-- **The emitter with reset and reuse with the arena, from the start of the module.** -/
theorem rcFrontS_arena_start (hT : TOK T) (hM : ArHandlers M T) (hX : cntOf e root ds K = X)
    (h : rcCheckT fc fs A e root ds X = true) {C : Compiled} (hC : emitR e root ds K = .ok C)
    (hO : rcOutRA alc on root X = true) (hP : rcParsedRA M T alc on root X (arMod alc on C) = true)
    (hA : rcArR root X = true) {n₀ k : Nat}
    (hrun : callDecl (progFull ds) n₀ root [] = .ok (.num k)) (hcost : BudgetS e root ds)
    {l n : Nat} (hn : 2 ^ 20 + n ≤ 2 ^ 45) (hb : (MemoryState.ofModule M l).nextBase ≤ 2 ^ 20) {F n₁ : Nat}
    (hev : (evalM (F + 4) (tableGR root X) n₁ (mangle (nameStr root)) [] (startK arNext)).isSome = true) :
    ∃ m, SameOutside (withArena n (MemoryState.ofModule M l)) m allocState stLen ∧
      m.heapLimit = l ∧ ArStart (2 ^ 20) (2 ^ 20 + n) m ∧
      ((∃ r, interpretSym M (sym (mangle (nameStr root))) #[] m = .ok r ∧ RunArena (2 ^ 20) (2 ^ 20 + n) k r) ∨
        ∀ fi fuel n, ∃ op, @knotAN (ovfOf M) T fi (fueled (fuel + 4) (tableRT alc on root X)) n
          (sym (mangle (nameStr root))) #[] m = .fail op) := by
  obtain ⟨m, h1, h2, h3, h4⟩ := arStart_module M l n hn hb
  exact ⟨m, h1, h2, h4, rcFrontS_arena hT hM hX h hC hO hP hA hrun hcost h4
    (hm_of_eval (j := 4) hT h4.inv (by rw [h3]; exact hev))⟩

end PureVeir.Proof.Arena
