import PureVeirTest.RcNumRt.Runs
import PureVeirTest.RcBig.Ex
import PureVeir.Proof.RcNumRt.MainCnt

/-!
# `rcCnt_module` for programs with big numbers

`cntOk ds Bs k` evaluates, on the module of `compileProgRCN`, which contains the counted runtime (printed, parsed and
verified by VeIR), every hypothesis of `rcCnt_module` that is a computation, VeIR's run and the run of the knot;
both runs have to return `k` and leave only the result allocated. The checks are in `LinkChecks.lean`. These
are evaluations, not proofs.

`cnt_veir`: the theorem from the start memory of the module, with the handlers and the kernels discharged for the
environment `envBig` (the stand-in `kernelOracle` of the kernels). `two64_veir`, `fact25_veir`, `drop200_veir`: for
`2^64`, the factorial of 25, and a loop that makes and drops 200 big numbers. The kernel evaluates the value and
the cost of the λpure program. The same theorem for 1000 rounds was accepted too, but the file then took 285 s.
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain
open PureVeir.Proof.RcLink Veir Veir.Data PureVeirTest.VeirCheck PureVeirTest.SimNonVacuity
open PureVeirTest.RcMain PureVeirTest.RcLink PureVeirTest.RcBig PureVeir.Proof.Mpn
open PureVeir.Proof.Mpn.Cnt (cntRuntime)
open PureVeir.Proof.RcMain.Free (decFnNLit RunFreed)
open PureVeir.Proof.RcMain.Free.CntLink

namespace PureVeirTest.RcNumRt

attribute [local instance] PureVeir.Proof.Mpn.Cnt.cntStart

/-! ## The evaluation -/

/-- The iterates of the limit with the `pg_dec` of `compileProgRCN`, compiled. -/
def chainN (T : MTy → TypeAttr) (fi : Nat) (E : CallOracle) : Nat → CallOracle
  | 0 => fun _ _ _ => .fail none
  | n + 1 => fun s a m =>
    if s = sym "pg_inc" then runFuncCFG T (chainN T fi E n) (fi + 4) incFnLit a m
    else if s = sym "pg_dec" then runFuncCFG T (chainN T fi E n) (fi + 6) decFnNLit a m
    else if s = sym "pg_free" then pgFreeModel a m
    else if s = sym "pg_alloc" then pgAlloc a m
    else E s a m

/-- The knot of the theorem in executable form: the iterate 20 for the limit, and the runs of the runtime without
    the check of their types. -/
def knotN (E : CallOracle) (T : MTy → TypeAttr) (fi : Nat)
    (fns : List (ByteArray × Nat × MFunc)) : Nat → CallOracle
  | 0 => chainN T fi (restF (E (sym "pg_free_big")) fun _ _ _ => .fail none) 20
  | n + 1 => chainN T fi (fun s a m => match fns.find? (fun q => q.1 == s) with
      | some q => runFuncCFG T (knotN E T fi fns n) q.2.1 q.2.2 a m
      | none => restF (E (sym "pg_free_big")) E s a m) 20

/-- The names of the hypotheses that fail. -/
def failing (l : List (String × Bool)) : List String := (l.filter fun x => !x.2).map (·.1)

/-- The hypotheses that fail, and value and live new objects of VeIR's run and of the knot's run. -/
def cntCheck (ds : List (Decl .impure)) (Bs : List Name) :
    Except String (List String × (Nat × Nat) × (Nat × Nat)) := do
  let C ← match compileProgRCN (progC ds) [bigN] with
    | .ok C => pure C | .error e => throw (toString e)
  let (ctx, mop) ← parseModule C.module.print
  let M := envBig ctx mop
  let m := MemoryState.ofModule M heapLimit
  let bad := failing [("rcFragB", rcFragB ds [] Bs), ("compB", compB ds),
    ("tagsNB", PureVeir.Proof.RcBig.tagsNB ds), ("no pg_free_big", !(namesC ds [] Bs).contains "pg_free_big"),
    ("rcTypB", rcTypB ds [] Bs), ("rcModNB", rcModNB ds [] Bs C),
    ("numShapesB", numShapesB M Tm ds [] Bs C),
    ("externals", ("pg_alloc" :: "pg_free" :: kernelNames).all fun n => (M.functions[sym n]?).isNone),
    ("nextBase", decide (m.nextBase < 2 ^ 64))]
  let s := sym (mangle (nameStr bigN))
  let live := fun m1 => (PureVeirTest.RcFree.liveO 0 m1).length - (PureVeirTest.RcFree.liveO 0 m).length
  let (m1, r1) ← BigCheck.okOf "VeIR" (interpretSym M s #[] m)
  let E := cntRuntime plainRun Tm 10000 (interpretSym M)
  let (m2, r2) ← BigCheck.okOf "knot" (knotN E Tm 10000 (fueled 10000 (tableC ds [] Bs)) 100 s #[] m)
  return (bad, (← BigCheck.rdNat m1 r1, live m1), (← BigCheck.rdNat m2 r2, live m2))

/-- Every hypothesis holds; both runs return `k` and leave only the result. -/
def cntOk (ds : List (Decl .impure)) (Bs : List Name) (k : Nat) : Bool :=
  let x := (k, if k < 2 ^ 63 then 0 else 2)
  match cntCheck ds Bs with
  | .ok (bad, a, b) => bad.isEmpty && a == x && b == x
  | .error _ => false

/-! ## The theorem -/

/-- `rcCnt_module` in the environment `envBig` from its start memory. -/
theorem cnt_veir {ds : List (Decl .impure)} {Bs : List Name} {k n₀ : Nat}
    (hf : rcFragB ds [] Bs = true) (ht : PureVeir.Proof.RcBig.tagsNB ds = true)
    (hbig : (namesC ds [] Bs).contains "pg_free_big" = false)
    (hr : bigN ∈ ds.map (·.name)) (ha : arC ds bigN = 0)
    (hev : isNum k (callDecl (progC ds) n₀ bigN []) = true)
    (hcost : costF (progC ds) bigN [] < 2 ^ 32)
    {ctx : WfIRContext OpCode} {mop : OperationPtr} {C : Compiled} (l : Nat)
    (hC : compileProgRCN (progC ds) [bigN] = .ok C)
    (hc : compB ds = true) (hty : rcTypB ds [] Bs = true) (hm : rcModNB ds [] Bs C = true)
    (hs : numShapesB (envBig ctx mop) Tm ds [] Bs C = true)
    (hx : (("pg_alloc" :: "pg_free" :: kernelNames).all fun n =>
      ((envBig ctx mop).functions[sym n]?).isNone) = true)
    (hb : (MemoryState.ofModule (envBig ctx mop) l).nextBase < 2 ^ 64) :
    (∃ r, interpretSym (envBig ctx mop) (sym (mangle (nameStr bigN))) #[]
      (MemoryState.ofModule (envBig ctx mop) l) = .ok r ∧
        RunFreed (MemoryState.ofModule (envBig ctx mop) l).objects.size k r) ∨
    ∀ F fi fuel n, ∃ op, knotCnt (envBig ctx mop) Tm F fi (fueled fuel (tableC ds [] Bs)) n
      (sym (mangle (nameStr bigN))) #[] (MemoryState.ofModule (envBig ctx mop) l) = .fail op :=
  rcCnt_module tok (envBig_handlers hx) (envBig_runs hx) hf hc ht
    (fun h => by rw [List.contains_iff_mem.mpr h] at hbig; cases hbig) hty hC hm hs hr ha
    (isNum_sound hev) hcost (ofModule_ok _ l hb).1 (ofModule_ok _ l hb).2 (nla_ofModule _ l)

def dropBs : List Name := [``Nat.beq, ``Nat.sub, ``Nat.add, ``Nat.ble]

theorem two64_runs : isNum (2 ^ 64) (callDecl (progC two64Ds) 400 bigN []) = true := by decide +kernel
theorem drop_runs : isNum 200 (callDecl (progC (dropDs 200)) 4000 bigN []) = true := by decide +kernel

section
variable {ctx : WfIRContext OpCode} {mop : OperationPtr} {C : Compiled} (l : Nat)
  (hx : (("pg_alloc" :: "pg_free" :: kernelNames).all fun n =>
    ((envBig ctx mop).functions[sym n]?).isNone) = true)
  (hb : (MemoryState.ofModule (envBig ctx mop) l).nextBase < 2 ^ 64)
include hx hb

/-- **`2^64`**: VeIR's run returns the number, and only its two objects stay allocated; or the model fails. -/
theorem two64_veir (hC : compileProgRCN (progC two64Ds) [bigN] = .ok C)
    (hc : compB two64Ds = true) (hty : rcTypB two64Ds [] [``Nat.add] = true)
    (hm : rcModNB two64Ds [] [``Nat.add] C = true)
    (hs : numShapesB (envBig ctx mop) Tm two64Ds [] [``Nat.add] C = true) :
    (∃ r, interpretSym (envBig ctx mop) (sym (mangle (nameStr bigN))) #[]
      (MemoryState.ofModule (envBig ctx mop) l) = .ok r ∧
        RunFreed (MemoryState.ofModule (envBig ctx mop) l).objects.size (2 ^ 64) r) ∨
    ∀ F fi fuel n, ∃ op, knotCnt (envBig ctx mop) Tm F fi (fueled fuel (tableC two64Ds [] [``Nat.add])) n
      (sym (mangle (nameStr bigN))) #[] (MemoryState.ofModule (envBig ctx mop) l) = .fail op :=
  cnt_veir (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    two64_runs (costF_lt two64_runs (by decide +kernel)) l hC hc hty hm hs hx hb

/-- **The factorial of 25**: the intermediate numbers are freed. -/
theorem fact25_veir (hC : compileProgRCN (progC factDs) [bigN] = .ok C)
    (hc : compB factDs = true) (hty : rcTypB factDs [] [``Nat.beq, ``Nat.sub, ``Nat.mul] = true)
    (hm : rcModNB factDs [] [``Nat.beq, ``Nat.sub, ``Nat.mul] C = true)
    (hs : numShapesB (envBig ctx mop) Tm factDs [] [``Nat.beq, ``Nat.sub, ``Nat.mul] C = true) :
    (∃ r, interpretSym (envBig ctx mop) (sym (mangle (nameStr bigN))) #[]
      (MemoryState.ofModule (envBig ctx mop) l) = .ok r ∧
        RunFreed (MemoryState.ofModule (envBig ctx mop) l).objects.size 15511210043330985984000000 r) ∨
    ∀ F fi fuel n, ∃ op, knotCnt (envBig ctx mop) Tm F fi
      (fueled fuel (tableC factDs [] [``Nat.beq, ``Nat.sub, ``Nat.mul])) n
      (sym (mangle (nameStr bigN))) #[] (MemoryState.ofModule (envBig ctx mop) l) = .fail op :=
  cnt_veir (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    fact_runs (costF_lt fact_runs (by decide +kernel)) l hC hc hty hm hs hx hb

/-- **A loop that makes and drops 200 big numbers**: nothing stays allocated. -/
theorem drop200_veir (hC : compileProgRCN (progC (dropDs 200)) [bigN] = .ok C)
    (hc : compB (dropDs 200) = true) (hty : rcTypB (dropDs 200) [] dropBs = true)
    (hm : rcModNB (dropDs 200) [] dropBs C = true)
    (hs : numShapesB (envBig ctx mop) Tm (dropDs 200) [] dropBs C = true) :
    (∃ r, interpretSym (envBig ctx mop) (sym (mangle (nameStr bigN))) #[]
      (MemoryState.ofModule (envBig ctx mop) l) = .ok r ∧
        RunFreed (MemoryState.ofModule (envBig ctx mop) l).objects.size 200 r) ∨
    ∀ F fi fuel n, ∃ op, knotCnt (envBig ctx mop) Tm F fi (fueled fuel (tableC (dropDs 200) [] dropBs)) n
      (sym (mangle (nameStr bigN))) #[] (MemoryState.ofModule (envBig ctx mop) l) = .fail op :=
  cnt_veir (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    drop_runs (costF_lt drop_runs (by decide +kernel)) l hC hc hty hm hs hx hb

end

end PureVeirTest.RcNumRt
