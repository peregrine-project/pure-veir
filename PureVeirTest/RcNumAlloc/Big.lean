import PureVeirTest.RcNumAlloc.Run
import PureVeirTest.RcEval.Ex
import PureVeir.Proof.RcNumAlloc.EvalSound
import PureVeir.Proof.RcEval.Linked

/-!
# A program with products above `2^63` in a module with both allocators

`loop60_returns`: five rounds of `a := a * 2^60 % 1000003` from `a = 7`, each with one object of the arena. VeIR's run
of the parsed module returns 283558, every block of the arena is on a free list, and every block of the second
allocator is freed. From the second round on the product is above `2^63`, a number object (`prods`).
`loop60_returns_link`: the same with the machine code of the kernels.

The hypotheses `hR`, `hP`, `hb` are facts of the parsed module `M`. The kernel cannot run the parser; the `#guard`s of
`hypOkS` evaluate them. The run itself is evaluated by the kernel (`loop60_eval`).
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain
open PureVeir.Proof.RcLink PureVeir.Proof.Arena PureVeir.Proof.NumAlloc PureVeir.Proof.RcEval
open Veir Veir.Data PureVeirTest.VeirCheck PureVeirTest.SimNonVacuity PureVeirTest.RcMain
open PureVeir.Proof.Mpn (kernelNames kernelOracle)
open PureVeir.Proof.RcMain.Live.Bor (RunArena)

namespace PureVeirTest.RcNumAlloc

/-! ## The environment `envOwn` -/

open PureVeir.Proof.Mpn in
/-- Kernels that are their models return in every memory. -/
theorem evalKernels_of_oracle {ctx : WfIRContext OpCode} {M : ModuleEnv ctx}
    (e : ∀ n ∈ kernelNames, interpretSym M (PureVeir.Compiler.sym n) = kernelOracle (PureVeir.Compiler.sym n))
    (B : Nat) : EvalKernels M B := by
  have h := kernelOracle_models
  have hr := h.runs
  have hbit : ∀ o : BitOp, BitReturns B (interpretSym M (PureVeir.Compiler.sym o.kern)) := by
    intro o m rp ap bp as bs n _ hp
    rw [e _ (by cases o <;> simp [kernelNames, BitOp.kern])]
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
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, hbit⟩ <;> rw [e _ (by simp [kernelNames])]
  · exact hr.add
  · exact hr.sub
  · exact hr.mul
  · exact hr.and
  · exact hr.ior
  · exact hr.xor
  · exact hr.shift
  · intro m rp ap bp as bs n _ hp
    obtain ⟨m', rs, cy, h1, -⟩ := h.add m rp ap bp as bs n hp
    exact ⟨_, h1⟩
  · intro m rp ap bp as bs n _ hp
    obtain ⟨m', rs, cy, h1, -⟩ := h.sub m rp ap bp as bs n hp
    exact ⟨_, h1⟩
  · intro m rp up vp us vs _ hp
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
  · intro m rp up us sh lo _ hp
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

section
variable {ctx : WfIRContext OpCode} {mop : OperationPtr}

/-- The names of the externals have no function in the module. -/
def extsOwn (M : ModuleEnv ctx) : Bool :=
  ("pg_alloc" :: "pg_free" :: "pg_num_alloc" :: "pg_num_free" :: kernelNames).all fun n =>
    (M.functions[PureVeir.Compiler.sym n]?).isNone

variable (hx : extsOwn (envOwn ctx mop) = true)
include hx

theorem envOwn_none {n : String}
    (hn : n ∈ "pg_alloc" :: "pg_free" :: "pg_num_alloc" :: "pg_num_free" :: kernelNames) :
    (envOwn ctx mop).functions[PureVeir.Compiler.sym n]? = none :=
  Option.isNone_iff_eq_none.mp (List.all_eq_true.mp hx n hn)

theorem envOwn_num : NumHandlers (envOwn ctx mop) := by
  refine ⟨interpretSym_eq_external _ (envOwn_none hx (by simp)) ?_,
    interpretSym_eq_external _ (envOwn_none hx (by simp)) ?_⟩
  · simp [envOwn]
  · simp [envOwn, sym_ne (show "pg_num_free" ≠ "pg_num_alloc" by decide)]

theorem envOwn_ar : ArHandlers (envOwn ctx mop) Tm := by
  have hk : ∀ n, n ∉ kernelNames → PureVeir.Compiler.sym n ∉ kernelNames.map PureVeir.Compiler.sym := by
    intro n hn h
    obtain ⟨n', h1, h2⟩ := List.mem_map.mp h
    exact hn (sym_inj h2 ▸ h1)
  refine arHandlers_of_externals (envOwn_none hx (by simp)) ?_ (envOwn_none hx (by simp)) ?_
  · simp only [envOwn]
    rw [ite_eq_right (sym_ne (by decide)), ite_eq_right (sym_ne (by decide)), ite_eq_right (hk _ (by decide))]
    simp [PureVeirTest.Arena.FrontRun.extAr]
  · simp only [envOwn]
    rw [ite_eq_right (sym_ne (by decide)), ite_eq_right (sym_ne (by decide)), ite_eq_right (hk _ (by decide))]
    simp [PureVeirTest.Arena.FrontRun.extAr, sym_ne (show "pg_free" ≠ "pg_alloc" by decide)]

theorem envOwn_kernel {n : String} (hn : n ∈ kernelNames) :
    interpretSym (envOwn ctx mop) (PureVeir.Compiler.sym n) = kernelOracle (PureVeir.Compiler.sym n) := by
  funext a m
  refine interpretSym_eq_external _ (envOwn_none hx (by simp [hn])) ?_ a m
  obtain ⟨-, h1, h2, -, -⟩ := kernel_own n hn
  simp only [envOwn]
  rw [ite_eq_right (sym_ne h1), ite_eq_right (sym_ne h2), ite_eq_left (List.mem_map.mpr ⟨n, hn, rfl⟩)]

end

/-! ## The program -/

/-- The functions of a program in the linked module, without the runtime of the numbers and `pg_apply_1`. -/
def codeOf (ds : List (Decl .impure)) (root : Name) : List MFunc :=
  match compOwn ds root true true true with
  | .ok C => C.module.funcs.filter fun (f : MFunc) => !f.blocks.isEmpty && f.name != "pg_apply_1" &&
      !(ownFns.any fun (g : MFunc) => g.name == f.name)
  | .error _ => []

def loop60 : List (Decl .impure) := loopDs 5 (2 ^ 60) 7
def code60 : List MFunc := codeOf loop60 mainN

literal l0 := code60.getD 0 default
literal l1 := code60.getD 1 default
literal l2 := code60.getD 2 default
literal l3 := code60.getD 3 default
literal l4 := code60.getD 4 default
literal l5 := code60.getD 5 default
literal l6 := code60.getD 6 default
literal l7 := code60.getD 7 default

/-- The emitted functions, as a constructor term. -/
def lit60 : List MFunc := [l0, l1, l2, l3, l4, l5, l6, l7]

/-- The products of the rounds. -/
def prods : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, a => a * 2 ^ 60 :: prods n (a * 2 ^ 60 % 1000003)

theorem prods_big : ((prods 5 7).drop 1).all (fun x => decide (2 ^ 63 < x)) = true ∧ (prods 5 7).length = 5 := by
  decide +kernel

/-- The λpure run. -/
theorem loop60_runs : isNum 283558 (callDecl (progFull loop60) 400 mainN []) = true := by decide +kernel

/-- The run in the kernel: 4096 bytes of the arena, the first 8 size classes, 4096 bytes for the second allocator. -/
theorem loop60_eval : endS 8 (2 ^ 20) (2 ^ 20 + 2 ^ 24) (2 ^ 20 + 32) [(2 ^ 20, 32)] [(4, 2 ^ 20, 32)] 283558
    (evalCallS (lit60 ++ ownFns) 200 20 (mangle (nameStr mainN)) []
      (startS (2 ^ 20) 4096 (2 ^ 20 + 2 ^ 24) 8 arNext (arNext + 4096))) = true := by decide +kernel

theorem loop60_ty : tyS lit60 = true := by decide +kernel

/-- **A program with products above `2^63` and both allocators**: VeIR's run from the start of the module with an
    arena of 16 MB returns the number, and both allocators are empty at the end. There is no second alternative. -/
theorem loop60_returns {ctx : WfIRContext OpCode} {M : ModuleEnv ctx} (hM : ArHandlers M Tm) (hN : NumHandlers M)
    (hK : EvalKernels M (arNext + 4096)) (hR : ownShapesB M Tm = true)
    (hP : lit60.all (shapedB M Tm (tabS lit60)) = true) {l : Nat} (hl : arNext + 4096 ≤ l)
    (hb : (MemoryState.ofModule M l).nextBase ≤ 2 ^ 20) :
    ∃ m, SameOutside (withArena (2 ^ 24) (MemoryState.ofModule M l)) m allocState stLen ∧ m.heapLimit = l ∧
      ArStart (2 ^ 20) (2 ^ 20 + 2 ^ 24) m ∧
      ∃ r, interpretSym M (PureVeir.Compiler.sym (mangle (nameStr mainN))) #[] m = .ok r ∧
        RunArena (2 ^ 20) (2 ^ 20 + 2 ^ 24) 283558 r ∧ NumFreed m r.1 := by
  obtain ⟨m, h1, h2, h3, h4⟩ := arStart_module M l (2 ^ 24) (by decide) hb
  exact ⟨m, h1, h2, h4, num_returns PureVeirTest.RcLink.tok hM hN hR hP loop60_ty hK loop60_eval h4 (by decide)
    (by decide) (by decide) h3 (by decide) (by rw [h2]; exact hl)⟩

/-- The same in the environment `envOwn`, where the kernels are their models. -/
theorem loop60_returns_env {ctx : WfIRContext OpCode} {mop : OperationPtr} (hx : extsOwn (envOwn ctx mop) = true)
    (hR : ownShapesB (envOwn ctx mop) Tm = true)
    (hP : lit60.all (shapedB (envOwn ctx mop) Tm (tabS lit60)) = true) {l : Nat} (hl : arNext + 4096 ≤ l)
    (hb : (MemoryState.ofModule (envOwn ctx mop) l).nextBase ≤ 2 ^ 20) :
    ∃ m, SameOutside (withArena (2 ^ 24) (MemoryState.ofModule (envOwn ctx mop) l)) m allocState stLen ∧
      m.heapLimit = l ∧ ArStart (2 ^ 20) (2 ^ 20 + 2 ^ 24) m ∧
      ∃ r, interpretSym (envOwn ctx mop) (PureVeir.Compiler.sym (mangle (nameStr mainN))) #[] m = .ok r ∧
        RunArena (2 ^ 20) (2 ^ 20 + 2 ^ 24) 283558 r ∧ NumFreed m r.1 :=
  loop60_returns (envOwn_ar hx) (envOwn_num hx) (evalKernels_of_oracle (fun _ hn => envOwn_kernel hx hn) _) hR hP hl hb

open PureVeir.Proof.Mpn.X86 in
/-- The same with the machine code of the kernels, whose stack lies above the heap. -/
theorem loop60_returns_link {σ : Type} {X : Machine σ} (Bd : Builds X) (E : BitVec 64) (hB : KernelBytes X)
    (hE : arNext + 4096 + 152 ≤ E.toNat) {ctx : WfIRContext OpCode} {M : ModuleEnv ctx}
    (hk : ∀ n ∈ kernelNames, interpretSym M (PureVeir.Compiler.sym n) = linkOracle X Bd E (PureVeir.Compiler.sym n))
    (hM : ArHandlers M Tm) (hN : NumHandlers M) (hR : ownShapesB M Tm = true)
    (hP : lit60.all (shapedB M Tm (tabS lit60)) = true) {l : Nat} (hl : arNext + 4096 ≤ l)
    (hb : (MemoryState.ofModule M l).nextBase ≤ 2 ^ 20) :
    ∃ m, SameOutside (withArena (2 ^ 24) (MemoryState.ofModule M l)) m allocState stLen ∧ m.heapLimit = l ∧
      ArStart (2 ^ 20) (2 ^ 20 + 2 ^ 24) m ∧
      ∃ r, interpretSym M (PureVeir.Compiler.sym (mangle (nameStr mainN))) #[] m = .ok r ∧
        RunArena (2 ^ 20) (2 ^ 20 + 2 ^ 24) 283558 r ∧ NumFreed m r.1 :=
  loop60_returns hM hN (evalKernels_link Bd E hB hk hE) hR hP hl hb

/-! ## The hypotheses on the module, evaluated -/

/-- The literals `L` are the emitted functions; `hx`, `hR`, `hP`, `hb` of `loop60_returns_env`. -/
def hypOkS (ds : List (Decl .impure)) (root : Name) (L : List MFunc) (l : Nat) : Bool :=
  decide (codeOf ds root = L) &&
  match compOwn ds root true true true with
  | .error _ => false
  | .ok C => match parseModule C.module.print with
    | .error _ => false
    | .ok (ctx, mop) =>
      let M := envOwn ctx mop
      extsOwn M && ownShapesB M Tm && L.all (shapedB M Tm (tabS L)) &&
      decide ((MemoryState.ofModule M l).nextBase ≤ 2 ^ 20)

#guard hypOkS loop60 mainN lit60 (2 ^ 62)
-- controls: the literals of another program, and a function whose shape is not that of the module
#guard !hypOkS (loopDs 5 (2 ^ 59) 7) mainN lit60 (2 ^ 62)
#guard match compOwn loop60 mainN true true true with
  | .error _ => false
  | .ok C => match parseModule C.module.print with
    | .error _ => false
    | .ok (ctx, mop) => !((codeOf (loopDs 5 (2 ^ 59) 7) mainN).all (shapedB (envOwn ctx mop) Tm (tabS lit60)))

end PureVeirTest.RcNumAlloc
