import PureVeirTest.RcNumR.Need
import PureVeirTest.RcNumAlloc.Big
import PureVeirTest.RcRlink.CntTerm
import PureVeir.Proof.RcNumR.Returns

/-!
# A program with the result `2^64` returns

`two64_returns`: VeIR's run of the emitted, printed and parsed module of `main := 2^32 * 2^32`, with tagged words and jumps,
from the memory of the module, returns the number `2^64` and leaves only the result, in the environment `envP` (the plain
allocator, the kernels as their models). There is no second alternative: `BudgetS` of this program is proved, which
excludes `CountLimit`.

The hypotheses `hX`, `hC`, `hap` name the output of the passes and of the emitter, which are `partial`; `hJ`, `hO` are the checks
of this output; `hx`, `hR`, `hP`, `hroom` are facts of the parsed module, which the kernel cannot compute. The `#guard`s of
`sameCnt` and `hypOkP` evaluate them. The premises on the source and on the counted program are proved
by the kernel.
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain
open PureVeir.Proof.RcBlink PureVeir.Proof.RcRlink PureVeir.Proof.Arena PureVeir.Proof.NumAlloc PureVeir.Proof.Loop
open PureVeir.Proof.RcNumR
open Veir Veir.Data PureVeirTest.VeirCheck PureVeirTest.SimNonVacuity PureVeirTest.RcMain
open PureVeir.Proof.Mpn (kernelNames kernelOracle)
open PureVeir.Proof.RcLink PureVeir.Proof.RcFront
open PureVeirTest.RcNumAlloc (eN evalKernels_of_oracle)
open PureVeirTest.Loop (linkL)
open PureVeir.Proof.RcMain.Free (cntMode)
open PureVeirTest.RcRlink.Term
open PureVeir.Proof.RcMain.Free.Reu (tagsRB)
open PureVeir.Proof.RcEval (EvalKernels)

namespace PureVeirTest.RcNumR

attribute [local instance] PureVeir.Proof.Mpn.Cnt.cntStart cntMode

/-! ## The environment `envP` -/

section
variable {ctx : WfIRContext OpCode} {mop : OperationPtr} (hx : exts (envP ctx mop) = true)
include hx

theorem envP_none {n : String}
    (hn : n ∈ "pg_alloc" :: "pg_free" :: "pg_num_alloc" :: "pg_num_free" :: kernelNames) :
    (envP ctx mop).functions[PureVeir.Compiler.sym n]? = none :=
  Option.isNone_iff_eq_none.mp (List.all_eq_true.mp hx n hn)

theorem envP_rc : RcHandlers (envP ctx mop) :=
  rcHandlers_of_externals (envP_none hx (by simp)) (by simp [envP]) (envP_none hx (by simp))
    (by simp [envP, PureVeir.Proof.sym_ne (show "pg_free" ≠ "pg_alloc" by decide),
      PureVeir.Proof.sym_ne (show "pg_free" ≠ "pg_num_alloc" by decide)])

theorem envP_num : NumHandlers (envP ctx mop) :=
  ⟨interpretSym_eq_external _ (envP_none hx (by simp)) (by simp [envP]),
   interpretSym_eq_external _ (envP_none hx (by simp))
    (by simp [envP, PureVeir.Proof.sym_ne (show "pg_num_free" ≠ "pg_alloc" by decide),
      PureVeir.Proof.sym_ne (show "pg_num_free" ≠ "pg_num_alloc" by decide)])⟩

theorem envP_kern (B : Nat) : EvalKernels (envP ctx mop) B := by
  refine evalKernels_of_oracle (fun n hn => ?_) B
  funext a m
  refine interpretSym_eq_external _ (envP_none hx (by simp [hn])) ?_ a m
  have key : ∀ n ∈ kernelNames, n ≠ "pg_alloc" ∧ n ≠ "pg_num_alloc" ∧ n ≠ "pg_free" ∧ n ≠ "pg_num_free" := by decide
  obtain ⟨h1, h2, h3, h4⟩ := key n hn
  simp only [envP]
  rw [ite_eq_right (by simp [PureVeir.Proof.sym_ne h1, PureVeir.Proof.sym_ne h2]),
    ite_eq_right (by simp [PureVeir.Proof.sym_ne h3, PureVeir.Proof.sym_ne h4]),
    ite_eq_left (List.mem_map.mpr ⟨n, hn, rfl⟩)]
end

/-! ## The program -/

/-- The main function of `two64P`. -/
local notation "rootN" => PureVeirTest.RcNumAlloc.mainN

def two64x : Cnt := cntOf eN rootN two64P .br
/-- The counted program, as a term. -/
def two64X : Cnt := cnt_term% two64x

#guard sameCnt (cntOf eN rootN two64P .br) two64X

theorem two64_gate : rcCheckR 100 eN rootN two64P two64X = true := by decide +kernel
theorem two64_tags : tagsRB two64X.dr = true := by decide +kernel

/-- The bytes of the run. -/
theorem two64_bytes : bytesP 10 two64P rootN = 112 := by decide +kernel

/-- **A run with the result `2^64` returns.** -/
theorem two64_returns {ctx : WfIRContext OpCode} {mop : OperationPtr} (hx : exts (envP ctx mop) = true)
    (hR : ownShapesB (envP ctx mop) Tm = true) (hX : cntOf eN rootN two64P .br = two64X)
    {C : Compiled} (hC : emitR eN rootN two64P .br = .ok C)
    {ap : MFunc} (hap : applyFnRC (progC two64P) = .ok ap)
    (hJ : loopChk true (tableSD false C rootN two64X) = true)
    (hO : rcOutL false true true (tableSD false C rootN two64X) = true)
    (hP : rcParsedL (envP ctx mop) Tm false true true (tableSD false C rootN two64X)
      (arMod false true (loopMod true (dirMod false ap inlineDec C))) = true)
    {l : Nat} (hroom : (MemoryState.ofModule (envP ctx mop) l).nextBase + 112 ≤ min (2 ^ 64) l) :
    ∃ r, interpretSym (envP ctx mop) (PureVeir.Compiler.sym (mangle (nameStr rootN))) #[]
        (MemoryState.ofModule (envP ctx mop) l) = .ok r ∧
      Free.RunFreed (MemoryState.ofModule (envP ctx mop) l).objects.size (2 ^ 64) r ∧ NLA r.1 ∧
      r.1.depth = (MemoryState.ofModule (envP ctx mop) l).depth :=
  rcFrontP_returns_start_of_budget (B := 2 ^ 64) PureVeirTest.RcLink.tok (envP_rc hx) (envP_num hx) hR (envP_kern hx _) hX
    two64_gate hC hap hJ hO hP two64_tags two64_run two64_budget l (by omega)
    (by rw [two64_need, two64_bytes]) (by omega)

/-- The hypotheses of `two64_returns`, evaluated in a memory of `l` bytes. -/
def hypOkP (l : Nat → Nat) : Except String (List (String × Bool)) := do
  let (C, D) ← modP two64P rootN .br false
  let (ctx, mop) ← parseModule (linkL true false true D).module.print
  let M := envP ctx mop
  let t := tableSD false C rootN two64X
  let b := (MemoryState.ofModule M heapLimit).nextBase
  let l := l b
  return [("hx", exts M), ("hR", ownShapesB M Tm), ("hJ", loopChk true t), ("hO", rcOutL false true true t),
    ("hP", rcParsedL M Tm false true true t (arMod false true (loopMod true D))),
    ("hroom", decide ((MemoryState.ofModule M l).nextBase + 112 ≤ min (2 ^ 64) l))]

#guard PureVeirTest.Loop.bad (hypOkP fun b => b + 112) == []
-- control: one byte less
#guard PureVeirTest.Loop.bad (hypOkP fun b => b + 111) == ["hroom"]

/-! ## The stops -/

-- bases 0 and 1, and the number 0, do not stop a run at any exponent or shift
#guard (primStop ``Nat.pow [.num 1, .num (2 ^ 64)]).isEmpty && (primStop ``Nat.pow [.num 0, .num (2 ^ 64 + 5)]).isEmpty
#guard (primStop ``Nat.shiftLeft [.num 0, .num (2 ^ 64)]).isEmpty && (primStop ``Nat.shiftRight [.num 5, .num (2 ^ 64)]).isEmpty
#guard match primStop ``Nat.pow [.num 2, .num (2 ^ 64)] with | [.pow 2 _] => true | _ => false
#guard match primStop ``Nat.shiftLeft [.num 1, .num (2 ^ 64)] with | [.shift 1 _] => true | _ => false
-- `Stop.big` is not evaluated: `primB` of `2 ^ (2^64 - 1)` computes the number
-- a closure: the only stop of the run of `closT`; none in `cellT` and `factT`
#guard (stopCall (progC (srcD eN ``closT closDs)) 100000 ``closT []).any fun | .closure => true | _ => false
#guard (stopCall (progC (srcD eN ``cellT cellDs)) 100000 ``cellT []).isEmpty
#guard (stopCall (progC (srcD eN ``factT factDs)) 100000 ``factT []).isEmpty

end PureVeirTest.RcNumR

/-- info: 'PureVeirTest.RcNumR.two64_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PureVeirTest.RcNumR.two64_returns
