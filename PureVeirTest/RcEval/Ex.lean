import PureVeirTest.RcEval.Lits

/-!
# `2^64` and a loop return in VeIR's interpreter

`two64_returns`, `drop20_returns`: the theorems `two64_veir` and `drop200_veir` (here with 20 rounds) without the
second alternative, "the model fails". The kernel runs the evaluator on the emitted code and the number runtime.
`fact25_returns` is in `Fact.lean`.

Hypotheses on the environment, evaluated by the `#guard`s of `Checks.lean`: the literals are what the emitter gives
(`hlit`); the emitted module has these functions (`hm`), and they have their shapes in the parsed module (`hs`); the
handlers and the kernels are external (`hx`); the start memory has the stated `nextBase` and enough room (`hb`, `hl`).
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain
open PureVeir.Proof.RcLink Veir Veir.Data PureVeirTest.VeirCheck PureVeirTest.SimNonVacuity
open PureVeirTest.RcMain PureVeirTest.RcLink PureVeirTest.RcBig PureVeirTest.RcNumRt PureVeir.Proof.Mpn
open PureVeir.Proof.RcMain.Free (RunFreed)
open PureVeir.Proof.RcMain.Free.CntLink PureVeir.Proof.RcEval

namespace PureVeirTest.RcEval

attribute [local instance] Cnt.cntStart

section
variable {ctx : WfIRContext OpCode} {mop : OperationPtr}

/-- The kernels of `envBig` return in every memory. -/
theorem envBig_eval (hx : (("pg_alloc" :: "pg_free" :: kernelNames).all fun n =>
    ((envBig ctx mop).functions[sym n]?).isNone) = true) (B : Nat) : EvalKernels (envBig ctx mop) B := by
  have h := kernelOracle_models
  have e := fun n hn => envBig_kernel hx (n := n) hn
  refine ⟨envBig_runs hx, ?_, ?_, ?_, ?_, fun o => ?_⟩
  · rw [e _ (by simp [kernelNames])]
    intro m rp ap bp as bs n _ hp
    obtain ⟨m', rs, cy, h1, -⟩ := h.add m rp ap bp as bs n hp
    exact ⟨_, h1⟩
  · rw [e _ (by simp [kernelNames])]
    intro m rp ap bp as bs n _ hp
    obtain ⟨m', rs, cy, h1, -⟩ := h.sub m rp ap bp as bs n hp
    exact ⟨_, h1⟩
  · rw [e _ (by simp [kernelNames])]
    intro m rp up vp us vs _ hp
    obtain ⟨m', ps, rv, h1, -⟩ := h.mul m rp up vp us vs hp
    have hr := h1
    rw [kernelOracle_eqs.2.2.1] at hr
    unfold mulK at hr
    split at hr
    · unfold storeRet at hr
      obtain ⟨m1, -, h2⟩ := Interp.bind_eq_ok hr
      cases h2
      exact ⟨_, _, h1⟩
    · cases hr
  · rw [e _ (by simp [kernelNames])]
    intro m rp up us sh lo _ hp
    obtain ⟨m', rs, rv, h1, -⟩ := h.shift m rp up us sh lo hp
    have hr := h1
    rw [kernelOracle_eqs.2.2.2.2.2.2.2] at hr
    unfold shiftK at hr
    split at hr
    · unfold storeRet at hr
      obtain ⟨m1, -, h2⟩ := Interp.bind_eq_ok hr
      cases h2
      exact ⟨_, _, h1⟩
    · cases hr
  · rw [e _ (by cases o <;> simp [kernelNames, BitOp.kern])]
    intro m rp ap bp as bs n _ hp
    -- a kernel of the family `bitK` that returns, returns one word
    have key : ∀ g : Nat → Nat → Nat, (∃ m' rv, linearK (bitK g) (args3 rp ap bp n) m = .ok (m', #[rv])) →
        ∃ m' x, linearK (bitK g) (args3 rp ap bp n) m = .ok (m', #[.int 64 x]) := by
      rintro g ⟨m', rv, h1⟩
      have hr := h1
      unfold linearK at hr
      split at hr
      · unfold storeRet at hr
        obtain ⟨m1, -, h2⟩ := Interp.bind_eq_ok hr
        cases h2
        exact ⟨_, _, h1⟩
      · cases hr
    obtain ⟨-, -, -, -, e1, e2, e3, -⟩ := kernelOracle_eqs
    cases o
    · obtain ⟨m', rv, h1, -⟩ := h.and m rp ap bp as bs n hp
      simp only [BitOp.kern]; rw [e1] at h1 ⊢; exact key _ ⟨_, _, h1⟩
    · obtain ⟨m', rv, h1, -⟩ := h.ior m rp ap bp as bs n hp
      simp only [BitOp.kern]; rw [e2] at h1 ⊢; exact key _ ⟨_, _, h1⟩
    · obtain ⟨m', rv, h1, -⟩ := h.xor m rp ap bp as bs n hp
      simp only [BitOp.kern]; rw [e3] at h1 ⊢; exact key _ ⟨_, _, h1⟩

/-- `rcCnt_returns` in the environment `envBig` from its start memory. -/
theorem envBig_returns {ds : List (Decl .impure)} {Bs : List Name} {L : List MFunc} {C : Compiled} {F n k base lim : Nat}
    (hty : tyB (tableL ds [] Bs L) (codeL ds [] Bs L) = true)
    (he : freedB (evalCall (codeL ds [] Bs L ++ Cnt.cntFns) F n (mangle (nameStr bigN)) []
      ⟨base, base, lim, 0, []⟩) k = true) (h0 : base < 2 ^ 64) (h1 : lim ≤ 2 ^ 64) (l : Nat)
    (hlit : ds.map (compC (progC ds)) = L.map some)
    (hx : (("pg_alloc" :: "pg_free" :: kernelNames).all fun n =>
      ((envBig ctx mop).functions[sym n]?).isNone) = true)
    (hb : (MemoryState.ofModule (envBig ctx mop) l).nextBase = base)
    (hl : lim ≤ (MemoryState.ofModule (envBig ctx mop) l).heapLimit)
    (hC : compileProgRCN (progC ds) [bigN] = .ok C) (hm : rcModNB ds [] Bs C = true)
    (hs : numShapesB (envBig ctx mop) Tm ds [] Bs C = true) :
    ∃ r, interpretSym (envBig ctx mop) (sym (mangle (nameStr bigN))) #[] (MemoryState.ofModule (envBig ctx mop) l) =
      .ok r ∧ RunFreed (MemoryState.ofModule (envBig ctx mop) l).objects.size k r :=
  rcCnt_returns tok (envBig_handlers hx) hlit hC hm hs hty (envBig_eval hx lim) he
    (ofModule_ok _ l (by rw [hb]; exact h0)).1 (nla_ofModule _ l) hb h1 hl

end

/-! ## The runs in the kernel -/

/-- The run of the evaluator on the emitted `2^64`, from `nextBase = 66096` with room for 144 bytes. -/
theorem two64_eval : freedB (evalCall (codeL two64Ds [] [``Nat.add] [main64] ++ Cnt.cntFns) 100 10
    (mangle (nameStr bigN)) [] ⟨66096, 66096, 66096 + 144, 0, []⟩) (2 ^ 64) = true := by decide +kernel

/-- The run on the loop with 20 rounds, from `nextBase = 66160` with room for 1280 bytes. -/
theorem drop20_eval : freedB (evalCall (codeL (dropDs 20) [] dropBs [dropLit, main20] ++ Cnt.cntFns) 100 60
    (mangle (nameStr bigN)) [] ⟨66160, 66160, 66160 + 1280, 0, []⟩) 20 = true := by decide +kernel

theorem two64_ty : tyB (tableL two64Ds [] [``Nat.add] [main64]) (codeL two64Ds [] [``Nat.add] [main64]) = true := by
  decide +kernel
theorem drop20_ty : tyB (tableL (dropDs 20) [] dropBs [dropLit, main20])
    (codeL (dropDs 20) [] dropBs [dropLit, main20]) = true := by decide +kernel

/-! ## The theorems -/

section
variable {ctx : WfIRContext OpCode} {mop : OperationPtr} {C : Compiled} (l : Nat)
  (hx : (("pg_alloc" :: "pg_free" :: kernelNames).all fun n =>
    ((envBig ctx mop).functions[sym n]?).isNone) = true)
include hx

/-- **`2^64`**: VeIR's run returns the number, and only its two objects stay allocated. -/
theorem two64_returns (hlit : two64Ds.map (compC (progC two64Ds)) = [some main64])
    (hb : (MemoryState.ofModule (envBig ctx mop) l).nextBase = 66096)
    (hl : 66096 + 144 ≤ (MemoryState.ofModule (envBig ctx mop) l).heapLimit)
    (hC : compileProgRCN (progC two64Ds) [bigN] = .ok C) (hm : rcModNB two64Ds [] [``Nat.add] C = true)
    (hs : numShapesB (envBig ctx mop) Tm two64Ds [] [``Nat.add] C = true) :
    ∃ r, interpretSym (envBig ctx mop) (sym (mangle (nameStr bigN))) #[] (MemoryState.ofModule (envBig ctx mop) l) =
      .ok r ∧ RunFreed (MemoryState.ofModule (envBig ctx mop) l).objects.size (2 ^ 64) r :=
  envBig_returns two64_ty two64_eval (by decide) (by decide) l hlit hx hb hl hC hm hs

/-- **A loop that makes and drops 20 big numbers**: VeIR's run returns 20, and nothing stays allocated. -/
theorem drop20_returns (hlit : (dropDs 20).map (compC (progC (dropDs 20))) = [some dropLit, some main20])
    (hb : (MemoryState.ofModule (envBig ctx mop) l).nextBase = 66160)
    (hl : 66160 + 1280 ≤ (MemoryState.ofModule (envBig ctx mop) l).heapLimit)
    (hC : compileProgRCN (progC (dropDs 20)) [bigN] = .ok C) (hm : rcModNB (dropDs 20) [] dropBs C = true)
    (hs : numShapesB (envBig ctx mop) Tm (dropDs 20) [] dropBs C = true) :
    ∃ r, interpretSym (envBig ctx mop) (sym (mangle (nameStr bigN))) #[] (MemoryState.ofModule (envBig ctx mop) l) =
      .ok r ∧ RunFreed (MemoryState.ofModule (envBig ctx mop) l).objects.size 20 r :=
  envBig_returns drop20_ty drop20_eval (by decide) (by decide) l hlit hx hb hl hC hm hs

end

end PureVeirTest.RcEval
