module

public import PureVeir.Proof.RcNumR.Front
public import PureVeir.Proof.RcNumR.Jump
public import PureVeir.Proof.RcFrontRT.FwdNeed
import all Veir.Interpreter.Memory
import all Lean.Compiler.LCNF.Basic

/-!
# Runs with numbers of any size return

The returning corollary of `rcFrontP_big`.

* `rcFrontP_returns`: with kernels that return (`EvalKernels M B`) and a memory that has the bytes of the run below `B`,
  VeIR's run returns the number `k` and leaves only the result, or the run is past the limit of the counts (`CountLimit`).
  The bytes of a run do not bound its counts: a reference that a variable of a caller holds costs no byte.
* `rcFrontP_returns_start`: the same from the memory of the module.
* `rcFrontP_returns_or`: without a premise on the bytes: the run returns, or one of the named causes holds (`Cause`). A named
  cause does not say that the run fails.

The proof: the emitted functions with calls return over the ideal runtime, which fails when an address passes `B`
(`ideal_returns`, from `rcMainR_total` and the bound `need_of_source` of the bytes); so do those with jumps, the inline path
and tagged words over the module's own number functions (`final_returns`); and `rcFrontP_big` leaves only the first
alternative for a model that returns.

The bytes are `RcRet.needF` of the λpure program: the bytes of addresses that the run allocates, as an upper bound, where
freed memory counts, because VeIR's memory gives no address twice.

**Limits.** `needF` is `none` for a run that makes or applies a closure, so the theorem says nothing of such a run
(`Stop.closure`). Direct calls of closures (`d := true`) are left out for the same reason; the command does not use them.
-/

@[expose] public section

namespace PureVeir.Proof.RcNumR

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler Veir Veir.Data PureVeir.Proof
open PureVeir.Proof.Arena PureVeir.Proof.RcMain PureVeir.Proof.Ren PureVeir.Proof.NumAlloc PureVeir.Proof.Loop
open PureVeir.Proof.RcLink PureVeir.Proof.RcFront PureVeir.Proof.RcBlink PureVeir.Proof.RcTag PureVeir.Proof.RcRlink
open PureVeir.Proof.Mpn.Cnt (cntStart)
open PureVeir.Proof.RcMain.Free (cntMode RunFreed)
open PureVeir.Proof.RcMain.Free.Reu (tagsRB)
open PureVeir.Proof.RcEval (EvalKernels)
open PureVeir.Proof.RcRet (needN needF needF_some primB)
open PureVeir.Proof.RcRet.Tok (rcMainR_total)
open PureVeir.Proof.RcMain.Live.Reu (namesR tableR_fst rcFragR_sound skOK progR)

attribute [local instance] cntStart cntMode

/-! ## The causes of a failure that are not lack of memory -/

/-- What stops a run, or what `needF` does not count. -/
inductive Stop where
  /-- `a ^ e` with `2 ≤ a` and `2 ^ 64 ≤ e`. -/
  | pow (a e : Nat)
  /-- `a <<< s` with `a ≠ 0` and `2 ^ 64 ≤ s`. -/
  | shift (a s : Nat)
  /-- One call of the builtin `f` counts `2 ^ 64` bytes or more. So does a call on a number of `2 ^ 57` words or more, at which
      some number functions stop. The count is an upper bound with the temporary numbers, so the numbers may be smaller. -/
  | big (f : Name) (vs : List IVal)
  /-- A closure is made or applied. This does not stop a run; the theorem says nothing of such runs. -/
  | closure

/-- A call that counts more bytes than any memory has. -/
def bigStop (f : Name) (vs : List IVal) : List Stop := if 2 ^ 64 ≤ primB f vs then [.big f vs] else []

/-- The stops of a builtin. For the bases 0 and 1 and for the number 0 there is none: Lean returns there, and so do we. -/
def primStop (f : Name) : List IVal → List Stop
  | [.num a, .num b] =>
    if f = ``Nat.pow ∧ 2 ≤ a ∧ 2 ^ 64 ≤ b then [.pow a b]
    else if f = ``Nat.shiftLeft ∧ a ≠ 0 ∧ 2 ^ 64 ≤ b then [.shift a b] else bigStop f [.num a, .num b]
  | vs => bigStop f vs

mutual
  /-- The stops along the evaluation of a code (as `RcRet.needCode`). -/
  def stopCode (P : IProg) : Nat → IEnv → Code .impure → List Stop
    | 0, _, _ => []
    | n + 1, ρ, .let d k => stopLet P n ρ d.value ++
      match evalLet P n ρ d.value with
      | .ok v => stopCode P n ((d.fvarId, v) :: ρ) k
      | _ => []
    | n + 1, ρ, .jp d k => stopCode P n ((d.fvarId, .jp ρ (jpParams d) d.value) :: ρ) k
    | n + 1, ρ, .jmp j args =>
      match argVals ρ args, ρ.find? j with
      | .ok vs, some (.jp ρ' ps body) =>
        if ps.length == vs.length then stopCode P n (bindParams ρ' ps vs) body else []
      | _, _ => []
    | n + 1, ρ, .cases c =>
      match (ρ.find? c.discr).bind tagOf with
      | some t =>
        match altForTag c.alts.toList t with
        | some code => stopCode P n ρ code
        | none => []
      | none => []
    | _ + 1, _, _ => []

  /-- The stops of the value of a `let`. -/
  def stopLet (P : IProg) : Nat → IEnv → LetValue .impure → List Stop
    | 0, _, _ => []
    | _ + 1, _, .pap .. => [.closure]
    | _ + 1, _, .fvar .. => [.closure]
    | n + 1, ρ, .fap f args _ =>
      match argVals ρ args with
      | .ok vs => stopCall P n f vs
      | _ => []
    | _ + 1, _, _ => []

  /-- The stops of a call. -/
  def stopCall (P : IProg) : Nat → Name → List IVal → List Stop
    | 0, _, _ => []
    | n + 1, f, vs =>
      match P.decl? f with
      | some d =>
        match d.value with
        | .code body =>
          if d.params.size == vs.length then stopCode P n (bindParams [] (declParams d) vs) body else []
        | .extern _ => []
      | none => primStop f vs
end

/-- What a stop says of its numbers. -/
def Stop.Real : Stop → Prop
  | .pow a e => 2 ≤ a ∧ 2 ^ 64 ≤ e
  | .shift a s => a ≠ 0 ∧ 2 ^ 64 ≤ s
  | .big f vs => 2 ^ 64 ≤ primB f vs
  | .closure => True

theorem bigStop_real (f : Name) (vs : List IVal) : ∀ s ∈ bigStop f vs, s.Real := by
  intro s hs
  unfold bigStop at hs
  split at hs
  · rename_i h; simp only [List.mem_singleton] at hs; subst hs; exact h
  · cases hs

theorem primStop_real (f : Name) (vs : List IVal) : ∀ s ∈ primStop f vs, s.Real := by
  intro s hs
  unfold primStop at hs
  split at hs
  · split at hs
    · rename_i h; simp only [List.mem_singleton] at hs; subst hs; exact h.2
    · split at hs
      · rename_i h; simp only [List.mem_singleton] at hs; subst hs; exact h.2
      · exact bigStop_real _ _ _ hs
  · exact bigStop_real _ _ _ hs

theorem stop_real (P : IProg) : ∀ n, (∀ ρ c, ∀ s ∈ stopCode P n ρ c, s.Real) ∧ (∀ ρ v, ∀ s ∈ stopLet P n ρ v, s.Real) ∧
    ∀ f vs, ∀ s ∈ stopCall P n f vs, s.Real := by
  intro n
  induction n with
  | zero => refine ⟨?_, ?_, ?_⟩ <;> intro _ _ s hs <;> simp [stopCode, stopLet, stopCall] at hs
  | succ n ih =>
    obtain ⟨iC, iL, iD⟩ := ih
    refine ⟨fun ρ c s hs => ?_, fun ρ v s hs => ?_, fun f vs s hs => ?_⟩
    · cases c <;> simp only [stopCode, List.mem_append, List.not_mem_nil] at hs
      · rcases hs with hs | hs
        · exact iL _ _ _ hs
        · split at hs
          · exact iC _ _ _ hs
          · cases hs
      · exact iC _ _ _ hs
      · split at hs
        · split at hs
          · exact iC _ _ _ hs
          · cases hs
        · cases hs
      · split at hs
        · split at hs
          · exact iC _ _ _ hs
          · cases hs
        · cases hs
    · cases v <;> simp only [stopLet, List.mem_singleton, List.not_mem_nil] at hs
      all_goals first
        | (subst hs; trivial)
        | (split at hs
           · exact iD _ _ _ hs
           · cases hs)
    · simp only [stopCall] at hs
      split at hs
      · split at hs
        · split at hs
          · exact iC _ _ _ hs
          · cases hs
        · cases hs
      · exact primStop_real _ _ _ hs

variable {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {T : MTy → TypeAttr} {on lp : Bool}
  {e : FVarId} {root : Name} {ds : List (Decl .impure)} {K : Kd} {X : Cnt} {fc : Nat}

/-- **The causes of a failure**, for the λpure program `P` started at `root` in the memory `m`, with kernels that return
    below `B`. A cause says why `rcFrontP_returns` does not apply; the run may return all the same. -/
inductive Cause (X : Cnt) (P : IProg) (root : Name) (B : Nat) (m : MemoryState) : Prop where
  /-- The memory `m`, or the part of it in which the kernels return, is smaller than the `a` bytes of the run. -/
  | memory (a : Nat) : needF P root [] = some a → min B (min (2 ^ 64) m.heapLimit) < m.nextBase + a → Cause X P root B m
  /-- The run counts `2 ^ 64` bytes or more, more than any memory has, and no single call of a builtin counts that much. -/
  | bytes : needF P root [] = none → (∀ n, stopCall P n root [] = []) → Cause X P root B m
  /-- One call of a builtin counts `2 ^ 64` bytes or more, as a call on numbers of `2 ^ 57` words or more (`Stop.big`). -/
  | big (n : Nat) (f : Name) (vs : List IVal) : 2 ^ 64 ≤ primB f vs → Stop.big f vs ∈ stopCall P n root [] → Cause X P root B m
  /-- A power with an exponent of `2 ^ 64` or more, of a base of 2 or more. -/
  | pow (n a e : Nat) : 2 ≤ a → 2 ^ 64 ≤ e → Stop.pow a e ∈ stopCall P n root [] → Cause X P root B m
  /-- A left shift by `2 ^ 64` or more, of a number that is not 0. -/
  | shift (n a s : Nat) : a ≠ 0 → 2 ^ 64 ≤ s → Stop.shift a s ∈ stopCall P n root [] → Cause X P root B m
  /-- Not a cause of a failure: the run makes or applies a closure, and the theorem does not cover it. This case also covers
      a run with a closure that lacks memory. -/
  | closure (n : Nat) : Stop.closure ∈ stopCall P n root [] → Cause X P root B m
  /-- Not shown to be a failure: the run of the counted program `X` counts `2 ^ 32` or more (`CountLimit`), and the theorem
      does not cover it. -/
  | count : CountLimit X root → Cause X P root B m

/-! ## The functions with calls over the ideal runtime -/

/-- What the check of the counted program says of the functions of reset and reuse. -/
theorem skGood_of_gate (h : cntGate root X = true) : SkGood X.dr X.ss := fun s hs => by
  obtain ⟨h1, h2⟩ := (rcFragR_sound (cntGate_sound h).frag).sem s hs
  refine ⟨h1, fun t n hsn => ?_⟩
  rcases hsn with rfl | rfl <;> simp only [skOK, Bool.and_eq_true, decide_eq_true_eq] at h2
  · exact h2.2
  · exact h2.1.2

/-- **The bytes suffice for the emitted functions with calls** over the ideal runtime, which fails when an address passes
    `B`. No premise on the kernels. -/
theorem ideal_returns (hT : TOK T) (hX : cntOf e root ds K = X) (h : rcCheckR fc e root ds X = true) {C : Compiled}
    (hC : emitR e root ds K = .ok C) (hG : tagsRB X.dr = true) {n₀ k : Nat}
    (hrun : callDecl (progFull ds) n₀ root [] = .ok (.num k)) (hcost : costF (progR X.dr X.ss) root [] < 2 ^ 32) {B : Nat}
    {m : MemoryState} (hinv : HeapInv m) (hgl : GlobalsOK m) (hnla : NLA m) {a : Nat}
    (hneed : needF (progC (srcD e root ds)) root [] = some a) (hroom : m.nextBase + a ≤ min B (min (2 ^ 64) m.heapLimit)) :
    ∃ r, limI T B (tableGR root X) (sym (mangle (nameStr root))) #[] m = .ok r := by
  have h1 := h
  simp only [rcCheckR, Bool.and_eq_true] at h1
  have hroot := (srcB_sound h1.1.1).2.2.2.1
  obtain ⟨b, hb⟩ := budget_of_check h (callDecl_srcD h1.1.1 hrun)
  obtain ⟨⟨m₁, hrun'⟩, -⟩ := counted_run h hrun hb
  have G := cntGate_sound h1.1.2
  have hbig : "pg_free_big" ∉ namesR X.dr X.ss (X.Cs root) (X.Bs root) := fun hm => G.aux _ hm List.mem_cons_self
  obtain ⟨rfl, ha⟩ := needF_some hneed
  exact rcMainR_total hT G.frag (emit_linkR hX h1.1.2 hC).1 hG hbig (tableR_fst _ _ _ _)
    (fun d hd => List.mem_append_left _ (List.mem_map.2 ⟨d, hd, rfl⟩))
    (fun f hf => List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_of_mem _
      (List.mem_append_left _ (List.mem_map.2 ⟨f, hf, rfl⟩)))))
    (fun s hs => List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_of_mem _
      (List.mem_append_right _ (List.mem_map.2 ⟨s, hs, rfl⟩)))))
    G.root_decl G.root_ar hrun' hcost hinv hgl hnla
    (need_of_source (fwdB_sound h1.2) (skGood_of_gate h1.1.2) hroot hb) ha hroom

/-! ## The statements -/

/-- **Runs with numbers of any size return.** The premises of `rcFrontP_big` with `EvalKernels M B` for `KernelRuns`: the
    kernels return in memories with `nextBase ≤ B`. `a` is the number of bytes that the λpure run needs (`needF`, computed by
    `needF_of`); the memory has them, below `B`.

    VeIR's run of the parsed module returns the number `k`, of any size. Of the heap objects of the run only the result is
    left, no stack object is left, and the frame depth is that of the caller.

    Or the run is past the limit of the counts (`CountLimit`), of which nothing is said. `BudgetS` excludes this
    (`not_countLimit_of_budget`). -/
theorem rcFrontP_returns (hT : TOK T) (hM : RcHandlers M) (hN : NumHandlers M) (hR : ownShapesB M T = true) {B : Nat}
    (hK : EvalKernels M B) (hX : cntOf e root ds K = X)
    (h : rcCheckR fc e root ds X = true) {C : Compiled} (hC : emitR e root ds K = .ok C)
    {P : IProg} {ap : MFunc} (hap : applyFnRC P = .ok ap)
    (hJ : loopChk lp (tableSD false C root X) = true) (hO : rcOutL false on lp (tableSD false C root X) = true)
    (hP : rcParsedL M T false on lp (tableSD false C root X)
      (arMod false on (loopMod lp (dirMod false ap inlineDec C))) = true)
    (hG : tagsRB X.dr = true) {n₀ k : Nat}
    (hrun : callDecl (progFull ds) n₀ root [] = .ok (.num k))
    {m : MemoryState} (hinv : HeapInv m) (hgl : GlobalsOK m) (hnla : NLA m) {a : Nat}
    (hneed : needF (progC (srcD e root ds)) root [] = some a)
    (hroom : m.nextBase + a ≤ min B (min (2 ^ 64) m.heapLimit)) :
    (∃ r, interpretSym M (sym (mangle (nameStr root))) #[] m = .ok r ∧ RunFreed m.objects.size k r ∧
      NLA r.1 ∧ r.1.depth = m.depth) ∨ CountLimit X root := by
  by_cases hc : CountLimit X root
  · exact .inr hc
  have hcost : costF (progR X.dr X.ss) root [] < 2 ^ 32 := Nat.lt_of_not_le hc
  refine .inl ?_
  rcases rcFrontP_big hT hM hN hR hK.runs hX h hC hap hJ hO hP hG hrun hinv hgl hnla with h1 | h1
  · exact h1
  · obtain ⟨r, hr⟩ := ideal_returns hT hX h hC hG hrun hcost hinv hgl hnla hneed hroom
    obtain ⟨F, fi, fuel, n, r, hr⟩ := final_returns hT hK (t := tableSD false C root X) (loopChk_sound hJ).1 hO hnla hr
    obtain ⟨op, h2⟩ := h1 F fi fuel n
    rw [hr] at h2; cases h2

/-- **`rcFrontP_returns` from the memory of the module**, whose heap has `l` bytes of addresses. -/
theorem rcFrontP_returns_start (hT : TOK T) (hM : RcHandlers M) (hN : NumHandlers M) (hR : ownShapesB M T = true) {B : Nat}
    (hK : EvalKernels M B) (hX : cntOf e root ds K = X)
    (h : rcCheckR fc e root ds X = true) {C : Compiled} (hC : emitR e root ds K = .ok C)
    {P : IProg} {ap : MFunc} (hap : applyFnRC P = .ok ap)
    (hJ : loopChk lp (tableSD false C root X) = true) (hO : rcOutL false on lp (tableSD false C root X) = true)
    (hP : rcParsedL M T false on lp (tableSD false C root X)
      (arMod false on (loopMod lp (dirMod false ap inlineDec C))) = true)
    (hG : tagsRB X.dr = true) {n₀ k : Nat}
    (hrun : callDecl (progFull ds) n₀ root [] = .ok (.num k))
    (l : Nat) (hb : (MemoryState.ofModule M l).nextBase < 2 ^ 64) {a : Nat}
    (hneed : needF (progC (srcD e root ds)) root [] = some a)
    (hroom : (MemoryState.ofModule M l).nextBase + a ≤ min B (min (2 ^ 64) l)) :
    (∃ r, interpretSym M (sym (mangle (nameStr root))) #[] (MemoryState.ofModule M l) = .ok r ∧
      RunFreed (MemoryState.ofModule M l).objects.size k r ∧ NLA r.1 ∧ r.1.depth = (MemoryState.ofModule M l).depth) ∨
    CountLimit X root :=
  rcFrontP_returns hT hM hN hR hK hX h hC hap hJ hO hP hG hrun (ofModule_ok M l hb).1 (ofModule_ok M l hb).2
    (nla_ofModule M l) hneed (by rw [ofModule_limit]; exact hroom)

/-- **`rcFrontP_returns_start` for a program within its budget** (`BudgetS`, computed by `budgetB`): no alternative is left. -/
theorem rcFrontP_returns_start_of_budget (hT : TOK T) (hM : RcHandlers M) (hN : NumHandlers M)
    (hR : ownShapesB M T = true) {B : Nat} (hK : EvalKernels M B) (hX : cntOf e root ds K = X)
    (h : rcCheckR fc e root ds X = true) {C : Compiled} (hC : emitR e root ds K = .ok C)
    {P : IProg} {ap : MFunc} (hap : applyFnRC P = .ok ap)
    (hJ : loopChk lp (tableSD false C root X) = true) (hO : rcOutL false on lp (tableSD false C root X) = true)
    (hP : rcParsedL M T false on lp (tableSD false C root X)
      (arMod false on (loopMod lp (dirMod false ap inlineDec C))) = true)
    (hG : tagsRB X.dr = true) {n₀ k : Nat}
    (hrun : callDecl (progFull ds) n₀ root [] = .ok (.num k)) (hcost : BudgetS e root ds)
    (l : Nat) (hb : (MemoryState.ofModule M l).nextBase < 2 ^ 64) {a : Nat}
    (hneed : needF (progC (srcD e root ds)) root [] = some a)
    (hroom : (MemoryState.ofModule M l).nextBase + a ≤ min B (min (2 ^ 64) l)) :
    ∃ r, interpretSym M (sym (mangle (nameStr root))) #[] (MemoryState.ofModule M l) = .ok r ∧
      RunFreed (MemoryState.ofModule M l).objects.size k r ∧ NLA r.1 ∧ r.1.depth = (MemoryState.ofModule M l).depth :=
  (rcFrontP_returns_start hT hM hN hR hK hX h hC hap hJ hO hP hG hrun l hb hneed hroom).resolve_right
    (not_countLimit_of_budget h hrun hcost)

/-- **A run fails only for a named cause**: no premise on the bytes of the run. The converse is not said: with a named cause the
    run may return. -/
theorem rcFrontP_returns_or (hT : TOK T) (hM : RcHandlers M) (hN : NumHandlers M) (hR : ownShapesB M T = true) {B : Nat}
    (hK : EvalKernels M B) (hX : cntOf e root ds K = X)
    (h : rcCheckR fc e root ds X = true) {C : Compiled} (hC : emitR e root ds K = .ok C)
    {P : IProg} {ap : MFunc} (hap : applyFnRC P = .ok ap)
    (hJ : loopChk lp (tableSD false C root X) = true) (hO : rcOutL false on lp (tableSD false C root X) = true)
    (hP : rcParsedL M T false on lp (tableSD false C root X)
      (arMod false on (loopMod lp (dirMod false ap inlineDec C))) = true)
    (hG : tagsRB X.dr = true) {n₀ k : Nat}
    (hrun : callDecl (progFull ds) n₀ root [] = .ok (.num k))
    {m : MemoryState} (hinv : HeapInv m) (hgl : GlobalsOK m) (hnla : NLA m) :
    (∃ r, interpretSym M (sym (mangle (nameStr root))) #[] m = .ok r ∧ RunFreed m.objects.size k r ∧
      NLA r.1 ∧ r.1.depth = m.depth) ∨ Cause X (progC (srcD e root ds)) root B m := by
  by_cases hc : CountLimit X root
  · exact .inr (.count hc)
  by_cases hroom : ∃ a, needF (progC (srcD e root ds)) root [] = some a ∧
      m.nextBase + a ≤ min B (min (2 ^ 64) m.heapLimit)
  · obtain ⟨a, h1, h2⟩ := hroom
    exact .inl ((rcFrontP_returns hT hM hN hR hK hX h hC hap hJ hO hP hG hrun hinv hgl hnla h1 h2).resolve_right hc)
  · refine .inr ?_
    cases ha : needF (progC (srcD e root ds)) root [] with
    | some a => exact .memory a ha (Nat.lt_of_not_le fun hle => hroom ⟨a, ha, hle⟩)
    | none =>
    by_cases hs : ∀ n, stopCall (progC (srcD e root ds)) n root [] = []
    · exact .bytes ha hs
    · obtain ⟨n, hn⟩ := Classical.not_forall.1 hs
      obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil _ hn
      cases s with
      | pow a e => obtain ⟨h1, h2⟩ := (stop_real _ n).2.2 _ _ _ hs; exact .pow n a e h1 h2 hs
      | shift a s => obtain ⟨h1, h2⟩ := (stop_real _ n).2.2 _ _ _ hs; exact .shift n a s h1 h2 hs
      | big f vs => exact .big n f vs ((stop_real _ n).2.2 _ _ _ hs) hs
      | closure => exact .closure n hs

end PureVeir.Proof.RcNumR
