module

public import PureVeir.Proof.RcRlink.FrontR
public import PureVeir.Proof.RcRlink.Flow

/-!
# The program theorem with the size check in the gate

`rcFrontS_start`: `rcFrontR_start` without the hypothesis on the evaluator with sizes. The gate
`rcCheckT` has the computed check `flowB` of a table in addition, which gives that every run of the
source is a run of the evaluator with sizes (`rcCheckS`: with the table that `solve` finds). What remains is the run of the λpure program and the bound `budgetS` of its
references, as in `rcFrontB_start`.
-/

@[expose] public section

namespace PureVeir.Proof.RcRlink

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler Veir Veir.Data PureVeir.Proof
open PureVeir.Proof.RcMain PureVeir.Proof.RcMain.Live.Bor PureVeir.Proof.RcMain.Live.Reu
open PureVeir.Proof.Ren PureVeir.Proof.RcLink PureVeir.Proof.RcFront PureVeir.Proof.RcBlink

/-- **The gate with the size check**, for a table `A`. `fc`, `fs`: fuel. -/
def rcCheckT (fc fs : Nat) (A : Tab) (e : FVarId) (root : Name) (ds : List (Decl .impure)) (X : Cnt) :
    Bool :=
  rcCheckR fc e root ds X && flowB A fs (srcD e root ds)

/-- The gate with the table that `solve` finds in at most `rs` rounds. -/
def rcCheckS (fc fs rs : Nat) (e : FVarId) (root : Name) (ds : List (Decl .impure)) (X : Cnt) : Bool :=
  rcCheckT fc fs (tabM (solve (progC (srcD e root ds)) fs (srcD e root ds) rs {})) e root ds X

/-- The budget of the evaluator with sizes is below `2^32` in every run. -/
def BudgetS (e : FVarId) (root : Name) (ds : List (Decl .impure)) : Prop :=
  ∀ n r, callDeclS (progC (srcD e root ds)) n root [] = .ok r → r.2 < 2 ^ 32

/-- More fuel does not change a result of the evaluator with sizes. -/
theorem evalS_mono (P : IProg) : ∀ n m, n ≤ m →
    (∀ ρ c r, evalCodeS P n ρ c = .ok r → evalCodeS P m ρ c = .ok r) ∧
    (∀ ρ v r, evalLetS P n ρ v = .ok r → evalLetS P m ρ v = .ok r) ∧
    (∀ f vs r, callDeclS P n f vs = .ok r → callDeclS P m f vs = .ok r) ∧
    (∀ v vs r, applyValS P n v vs = .ok r → applyValS P m v vs = .ok r) := by
  intro n
  induction n with
  | zero =>
    intro m _
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro _ _ _ h <;> simp [evalCodeS, evalLetS, callDeclS, applyValS] at h
  | succ n ih =>
    intro m hm
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    obtain ⟨iC, iL, iD, iA⟩ := ih m (by omega)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro ρ c r h
      cases c with
      | «let» d k =>
        simp only [evalCodeS] at h ⊢
        obtain ⟨a, h1, h⟩ := bind_ok_inv h
        obtain ⟨b, h2, h⟩ := bind_ok_inv h
        simp only [iL _ _ _ h1, bind, Res.bind, iC _ _ _ h2]; exact h
      | jp d k => simp only [evalCodeS] at h ⊢; exact iC _ _ _ h
      | jmp j args =>
        simp only [evalCodeS] at h ⊢
        obtain ⟨vs, h1, h⟩ := bind_ok_inv h
        simp only [h1, bind, Res.bind]
        split at h
        · rename_i ρ' ps body hj
          split at h
          · rename_i hl
            obtain ⟨b, h2, h⟩ := bind_ok_inv h
            simp only [hl, ite_true, iC _ _ _ h2]; exact h
          · cases h
        · cases h
      | cases cs =>
        simp only [evalCodeS] at h ⊢
        split at h
        · rename_i v hv
          split at h
          · rename_i a ha
            split at h
            · rename_i hs
              obtain ⟨b, h2, h⟩ := bind_ok_inv h
              simp only [hs, ite_true, iC _ _ _ h2, bind, Res.bind]; exact h
            · cases h
          · cases h
        · cases h
      | «return» x => simp only [evalCodeS] at h ⊢; exact h
      | _ => simp [evalCodeS] at h
    · intro ρ v r h
      cases v with
      | fap f args =>
        simp only [evalLetS] at h ⊢
        obtain ⟨vs, h1, h⟩ := bind_ok_inv h
        obtain ⟨b, h2, h⟩ := bind_ok_inv h
        simp only [h1, bind, Res.bind, iD _ _ _ h2]; exact h
      | fvar f args =>
        simp only [evalLetS] at h ⊢
        obtain ⟨vs, h1, h⟩ := bind_ok_inv h
        simp only [h1, bind, Res.bind]
        split at h
        · rename_i v hv
          obtain ⟨b, h2, h⟩ := bind_ok_inv h
          simp only [iA _ _ _ h2]; exact h
        · cases h
      | lit l => simp only [evalLetS] at h ⊢; exact h
      | erased => simp only [evalLetS] at h ⊢; exact h
      | ctor i args => simp only [evalLetS] at h ⊢; exact h
      | oproj i x => simp only [evalLetS] at h ⊢; exact h
      | pap f args => simp only [evalLetS] at h ⊢; exact h
      | _ => simp [evalLetS] at h
    · intro f vs r h
      simp only [callDeclS] at h ⊢
      split at h
      · rename_i d hd
        split at h
        · rename_i b hb
          split at h
          · rename_i hl; simp only [hl, ite_true]; exact iC _ _ _ h
          · cases h
        · cases h
      · exact h
    · intro v vs r h
      cases vs with
      | nil => simp only [applyValS] at h ⊢; exact h
      | cons u us =>
        cases v with
        | pap f ps =>
          simp only [applyValS] at h ⊢
          split at h
          · rename_i ar har
            split at h
            · rename_i hl; simp only [hl, ite_true]; exact h
            · rename_i hl
              obtain ⟨a, h1, h⟩ := bind_ok_inv h
              obtain ⟨b, h2, h⟩ := bind_ok_inv h
              simp only [hl, ite_false, bind, Res.bind, iD _ _ _ h1, iA _ _ _ h2]; exact h
          · cases h
        | _ => simp [applyValS] at h

/-- The budget, computed: the evaluator with sizes returns within the fuel `n` and costs less than
    `2^32`. -/
def budgetB (n : Nat) (e : FVarId) (root : Name) (ds : List (Decl .impure)) : Bool :=
  match callDeclS (progC (srcD e root ds)) n root [] with
  | .ok r => decide (r.2 < 2 ^ 32)
  | _ => false

theorem budgetB_sound {n : Nat} {e : FVarId} {root : Name} {ds : List (Decl .impure)}
    (h : budgetB n e root ds = true) : BudgetS e root ds := by
  intro m r hr
  unfold budgetB at h
  split at h
  · rename_i r' hr'
    have h1 := (evalS_mono (progC (srcD e root ds)) n (max n m) (Nat.le_max_left n m)).2.2.1 _ _ _ hr'
    have h2 := (evalS_mono (progC (srcD e root ds)) m (max n m) (Nat.le_max_right n m)).2.2.1 _ _ _ hr
    rw [h1] at h2; cases h2
    simpa using h
  · cases h

variable {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {T : MTy → TypeAttr} {e : FVarId}
  {root : Name} {ds : List (Decl .impure)} {K : Kd} {X : Cnt} {fc fs : Nat} {A : Tab}

/-- **The program theorem of the emitter with reset and reuse, with one gate.** `ds` is a λpure program,
    `root` its main function, `X` the counted program of the passes, `C` the emitter's output, `M` the
    parsed module. If the checks hold and `root` returns the number `k` in λpure (with the full table of
    builtins), then VeIR's run of `root` returns the box of `k` and every heap object that it allocated
    is freed, or the model fails at every fuel and level (`rcFrontR_interp` states when it fails at
    `lean_nat_overflow_mul`).

    `hcost` bounds the references of the run (the counters are 32-bit words). -/
theorem rcFrontS_interp (hT : TOK T) (hM : RcHandlers M) (hX : cntOf e root ds K = X)
    (h : rcCheckT fc fs A e root ds X = true) {C : Compiled} (hC : emitR e root ds K = .ok C)
    (hO : rcOutR root X = true) (hP : rcParsedR M T root X C = true) {n₀ k : Nat}
    (hrun : callDecl (progFull ds) n₀ root [] = .ok (.num k)) (hcost : BudgetS e root ds)
    {m : MemoryState} (hinv : HeapInv m) (hgl : GlobalsOK m) (hnla : NLA m) :
    (∃ r, interpretSym M (sym (mangle (nameStr root))) #[] m = .ok r ∧ RunFreed k m r) ∨
    ∀ fi fuel n, ∃ op, @knotRCN (ovfOf M) T fi (fueled (fuel + 4) (tableIR root X)) n
      (sym (mangle (nameStr root))) #[] m = .fail op := by
  simp only [rcCheckT, Bool.and_eq_true] at h
  have h1 := h.1
  simp only [rcCheckR, Bool.and_eq_true] at h1
  obtain ⟨b, hb⟩ := sizes_of_flow h.2 (srcB_sound h1.1.1).2.2.2.1 (callDecl_srcD h1.1.1 hrun)
  exact rcFrontR_interp hT hM hX h.1 hC hO hP hrun hb (hcost _ _ hb) hinv hgl hnla

/-- **`rcFrontS_interp` from VeIR's start memory**, with the run in the form that a front gives. -/
theorem rcFrontS_start (hT : TOK T) (hM : RcHandlers M) (hX : cntOf e root ds K = X)
    (h : rcCheckT fc fs A e root ds X = true) {C : Compiled} (hC : emitR e root ds K = .ok C)
    (hO : rcOutR root X = true) (hP : rcParsedR M T root X C = true) {n₀ k : Nat}
    (hrun : evalDecl (IProg.ofDeclsP ds) n₀ root = .ok (.num k)) (hcost : BudgetS e root ds)
    (l : Nat) (hb : (MemoryState.ofModule M l).nextBase < 2 ^ 64) :
    (∃ r, interpretSym M (sym (mangle (nameStr root))) #[] (MemoryState.ofModule M l) = .ok r ∧
      RunFreed k (MemoryState.ofModule M l) r) ∨
    ∀ fi fuel n, ∃ op, @knotRCN (ovfOf M) T fi (fueled (fuel + 4) (tableIR root X)) n
      (sym (mangle (nameStr root))) #[] (MemoryState.ofModule M l) = .fail op := by
  have h1 := h
  simp only [rcCheckT, rcCheckR, Bool.and_eq_true] at h1
  exact rcFrontS_interp hT hM hX h hC hO hP (callDecl_of_evalR h1.1.1.1 hrun) hcost
    (ofModule_ok M l hb).1 (ofModule_ok M l hb).2 (nla_ofModule M l)

end PureVeir.Proof.RcRlink
