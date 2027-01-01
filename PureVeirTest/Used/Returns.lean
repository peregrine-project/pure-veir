import PureVeirTest.RcNumR.Returns
import PureVeirTest.Used.Harness

/-!
# A program with the result `2^64` returns in the part of its module

`two64_part`: the statement of `two64_returns` (`RcNumR/Returns.lean`) for the part `M'` of the module. The functions of the
module have their shapes in the whole module `M`, as before; the run, the memory and the room are those of `M'`; nothing is
asked of the externals but that they are those of `envP`. `hypPart` evaluates the hypotheses on the two parsed modules.
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain
open PureVeir.Proof.RcBlink PureVeir.Proof.RcRlink PureVeir.Proof.Arena PureVeir.Proof.NumAlloc PureVeir.Proof.Loop
open PureVeir.Proof.RcNumR PureVeirTest.RcNumR PureVeir.Proof.Used
open Veir Veir.Data PureVeirTest.VeirCheck PureVeirTest.SimNonVacuity PureVeirTest.RcMain
open PureVeir.Proof.Mpn (kernelNames kernelOracle)
open PureVeirTest.RcNumAlloc (eN)
open PureVeirTest.Loop (linkL)
open PureVeir.Proof.RcMain.Free (cntMode)

namespace PureVeirTest.Used

attribute [local instance] PureVeir.Proof.Mpn.Cnt.cntStart cntMode

local notation "rootN" => PureVeirTest.RcNumAlloc.mainN

section
variable {ctx ctx' : WfIRContext OpCode} {op : OperationPtr} {op' : OperationPtr} {K : List ByteArray} {k : Nat}

theorem envP_keptP : KeptP K (envP ctx' op') :=
  ⟨fun _ => by simp [envP], fun _ => by
    simp [envP, PureVeir.Proof.sym_ne (show "pg_free" ≠ "pg_alloc" by decide),
      PureVeir.Proof.sym_ne (show "pg_free" ≠ "pg_num_alloc" by decide)]⟩

theorem envP_keptN : KeptN K (envP ctx' op') :=
  ⟨fun _ => by simp [envP], fun _ => by
    simp [envP, PureVeir.Proof.sym_ne (show "pg_num_free" ≠ "pg_alloc" by decide),
      PureVeir.Proof.sym_ne (show "pg_num_free" ≠ "pg_num_alloc" by decide)]⟩

/-- The kernels of the part are their models. -/
theorem envP_keptK {M : ModuleEnv ctx} {s : ByteArray} (h : partB K k M (envP ctx' op') s = true) (B : Nat) :
    KernelsRet (keptO K (interpretSym (envP ctx' op'))) B := by
  obtain ⟨h1, h2, -, -⟩ := partB_sound h
  refine kernelsRet_congr (fun n hn => ?_) (kernelOracle_ret B)
  unfold keptO
  split
  · rename_i hs
    funext a m
    refine interpretSym_eq_external _ ((fun_iff h1 hs).mp (extsB_none h2 (by simp [hn]))) ?_ a m
    have key : ∀ n ∈ kernelNames, n ≠ "pg_alloc" ∧ n ≠ "pg_num_alloc" ∧ n ≠ "pg_free" ∧ n ≠ "pg_num_free" := by decide
    obtain ⟨h1, h2, h3, h4⟩ := key n hn
    simp only [envP]
    rw [ite_eq_right (by simp [PureVeir.Proof.sym_ne h1, PureVeir.Proof.sym_ne h2]),
      ite_eq_right (by simp [PureVeir.Proof.sym_ne h3, PureVeir.Proof.sym_ne h4]),
      ite_eq_left (List.mem_map.mpr ⟨n, hn, rfl⟩)]
  · rfl

/-- **The run of the part of the module returns `2^64`.** -/
theorem two64_part (hR : ownShapesB (envP ctx op) Tm = true) (hX : cntOf eN rootN two64P .br = two64X)
    {C : Compiled} (hC : emitR eN rootN two64P .br = .ok C)
    {ap : MFunc} (hap : applyFnRC (progC two64P) = .ok ap)
    (hJ : loopChk true (tableSD false C rootN two64X) = true)
    (hO : rcOutL false true true (tableSD false C rootN two64X) = true)
    (hP : rcParsedL (envP ctx op) Tm false true true (tableSD false C rootN two64X)
      (arMod false true (loopMod true (dirMod false ap inlineDec C))) = true)
    (hU : partB K k (envP ctx op) (envP ctx' op') (PureVeir.Compiler.sym (mangle (nameStr rootN))) = true)
    {l : Nat} (hroom : (MemoryState.ofModule (envP ctx' op') l).nextBase + 112 ≤ min (2 ^ 64) l) :
    ∃ r, interpretSym (envP ctx' op') (PureVeir.Compiler.sym (mangle (nameStr rootN))) #[]
        (MemoryState.ofModule (envP ctx' op') l) = .ok r ∧
      Free.RunFreed (MemoryState.ofModule (envP ctx' op') l).objects.size (2 ^ 64) r ∧ NLA r.1 ∧
      r.1.depth = (MemoryState.ofModule (envP ctx' op') l).depth :=
  used_rcFrontP_returns_start_of_budget (B := 2 ^ 64) PureVeirTest.RcLink.tok envP_keptP envP_keptN hR
    (envP_keptK hU _) hX two64_gate hC hap hJ hO hP hU two64_tags two64_run two64_budget l (by omega)
    (by rw [two64_need, two64_bytes]) (by omega)

end

/-- The hypotheses of `two64_part`, evaluated in a memory of `l` bytes; the part is `pruneMod` of the module, without the
    function `drop`. -/
def hypPart (l : Nat → Nat) (drop : String := "") : Except String (List (String × Bool)) := do
  let (C, D) ← modP two64P rootN .br false
  let P := (linkL true false true D).module
  let root := mangle (nameStr rootN)
  let P' := pruneMod [root] P
  let P' := { P' with funcs := P'.funcs.filter (·.name != drop) }
  let (ctx, op) ← parseModule P.print
  let (ctx', op') ← parseModule P'.print
  let M := envP ctx op
  let M' := envP ctx' op'
  let t := tableSD false C rootN two64X
  let l := l (MemoryState.ofModule M' heapLimit).nextBase
  return [("hR", ownShapesB M Tm), ("hJ", loopChk true t), ("hO", rcOutL false true true t),
    ("hP", rcParsedL M Tm false true true t (arMod false true (loopMod true D))),
    ("hU", partB ((usedNames [root] P).map PureVeir.Compiler.sym) bnd M M' (PureVeir.Compiler.sym root)),
    ("hroom", decide ((MemoryState.ofModule M' l).nextBase + 112 ≤ min (2 ^ 64) l))]

#guard PureVeirTest.Loop.bad (hypPart fun b => b + 112) == []
-- controls: one byte less, and a part without a function that it calls
#guard PureVeirTest.Loop.bad (hypPart fun b => b + 111) == ["hroom"]
#guard PureVeirTest.Loop.bad (hypPart (fun b => b + 112) "pg_limbs_nat") == ["hU"]

end PureVeirTest.Used

/-- info: 'PureVeirTest.Used.two64_part' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PureVeirTest.Used.two64_part
