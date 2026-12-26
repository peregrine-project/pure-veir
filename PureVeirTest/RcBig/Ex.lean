import PureVeirTest.RcBig.Progs

/-!
# Runs with numbers of `2^63` and more under the counted emitter

* The `#guard`s: for each program of `Progs.lean` all hypotheses of `rcBig_module` that are
  computations hold on the parsed module, VeIR's run returns the number, and the run of the counted
  knot returns it, so the first alternative of the theorems is the one that holds. These are
  evaluations, not proofs: the kernel cannot run the emitter or the parser.
* `add_veir`, `mul_veir`, `fact_veir`: the theorem for three of them, with the handlers and the kernels
  discharged for the environment `envBig` (the stand-in `kernelOracle` of the kernels).
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain
open PureVeir.Proof.RcLink Veir Veir.Data PureVeirTest.VeirCheck PureVeirTest.SimNonVacuity
open PureVeirTest.RcMain PureVeirTest.RcLink PureVeir.Proof.Mpn PureVeir.Proof.RcBig.RcLink

namespace PureVeirTest.RcBig

#guard bigOk addDs [``Nat.add] (2 ^ 63)
#guard bigOk mulDs [``Nat.add, ``Nat.mul] (2 ^ 126)
#guard bigOk ovfDs [``Nat.add, ``Nat.mul] (2 ^ 124)
#guard bigOk divDs [``Nat.add, ``Nat.mul, ``Nat.div, ``Nat.sub] (2 ^ 63 - 1)
#guard bigOk modDs [``Nat.add, ``Nat.mul, ``Nat.mod] 1
#guard bigOk powDs [``Nat.add, ``Nat.pow] (2 ^ 186)
#guard bigOk shlDs [``Nat.add, ``Nat.shiftLeft] (2 ^ 133)
#guard bigOk ltDs [``Nat.add, ``Nat.mul, ``Nat.blt] (2 ^ 126)
#guard bigOk leDs [``Nat.add, ``Nat.mul, ``Nat.ble, ``Nat.div, ``Nat.beq] (2 ^ 63)
#guard bigOk factDs [``Nat.beq, ``Nat.sub, ``Nat.mul] 15511210043330985984000000
-- the new check on tags holds for the programs of the main counting development and the counting-link development
#guard PureVeir.Proof.RcBig.tagsNB fibDs
#guard PureVeir.Proof.RcBig.tagsNB fibCloDs
#guard PureVeir.Proof.RcBig.tagsNB (treeEDs.map (subD eV))
-- the control: a wrong number is not accepted
#guard !bigOk addDs [``Nat.add] (2 ^ 63 + 1)

/-! ## The hypotheses on the environment -/

section
variable {ctx : WfIRContext OpCode} {mop : OperationPtr}
  (hx : (("pg_alloc" :: "pg_free" :: kernelNames).all fun n =>
    ((envBig ctx mop).functions[sym n]?).isNone) = true)
include hx

theorem envBig_none {n : String} (hn : n ∈ "pg_alloc" :: "pg_free" :: kernelNames) :
    (envBig ctx mop).functions[sym n]? = none :=
  Option.isNone_iff_eq_none.mp (List.all_eq_true.mp hx n hn)

theorem envBig_kernel {n : String} (hn : n ∈ kernelNames) :
    interpretSym (envBig ctx mop) (sym n) = kernelOracle (sym n) := by
  funext a m
  refine interpretSym_eq_external _ (envBig_none hx (by simp [hn])) ?_ a m
  show (if sym n ∈ kernelNames.map sym then _ else _) = _
  rw [if_pos (List.mem_map.mpr ⟨n, hn, rfl⟩)]

theorem envBig_runs : KernelRuns (interpretSym (envBig ctx mop)) := by
  have h := kernelOracle_models.runs
  have e := fun n hn => envBig_kernel hx (n := n) hn
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [e _ (by simp [kernelNames])]
  · exact h.add
  · exact h.sub
  · exact h.mul
  · exact h.and
  · exact h.ior
  · exact h.xor
  · exact h.shift

theorem envBig_nla : KernelNLA (interpretSym (envBig ctx mop)) := fun n hn a m r h =>
  kernelOracle_nla n hn a m r (by rw [← envBig_kernel hx hn]; exact h)

theorem envBig_handlers : RcHandlers (envBig ctx mop) := by
  have hne : sym "pg_alloc" ≠ sym "pg_free" := sym_ne (by decide)
  have hk : ∀ n, n ∉ kernelNames → sym n ∉ kernelNames.map sym := fun n hn h => hn (sym_mem h)
  refine rcHandlers_of_externals (envBig_none hx (by simp)) ?_ (envBig_none hx (by simp)) ?_
  · show (if sym "pg_alloc" ∈ kernelNames.map sym then some (kernelOracle (sym "pg_alloc"))
      else externalsRC (sym "pg_alloc")) = _
    rw [if_neg (hk _ (by decide))]
    simp [externalsRC, externals, hne, sym_ne (show "pg_alloc" ≠ "lean_nat_overflow_mul" by decide)]
  · show (if sym "pg_free" ∈ kernelNames.map sym then some (kernelOracle (sym "pg_free"))
      else externalsRC (sym "pg_free")) = _
    rw [if_neg (hk _ (by decide))]
    simp [externalsRC]

end

/-! ## The theorems -/

/-- `rcBig_module` in the environment `envBig` from its start memory. -/
theorem big_veir {ds : List (Decl .impure)} {Bs : List Name} {k n₀ : Nat}
    (hf : rcFragB ds [] Bs = true) (ht : PureVeir.Proof.RcBig.tagsNB ds = true)
    (hr : bigN ∈ ds.map (·.name)) (ha : arC ds bigN = 0)
    (hev : isNum k (callDecl (progC ds) n₀ bigN []) = true)
    (hcost : costF (progC ds) bigN [] < 2 ^ 32)
    {ctx : WfIRContext OpCode} {mop : OperationPtr} {C : Compiled} (l : Nat)
    (hC : compileProgRC (progC ds) [bigN] = .ok C)
    (hc : compB ds = true) (hty : rcTypB ds [] Bs = true) (hm : rcModB ds [] Bs C = true)
    (hs : modShapesB (envBig ctx mop) Tm ds [] Bs C = true)
    (h1 : runtimeShapesB (envBig ctx mop) Tm = true) (h2 : glShapesB (envBig ctx mop) Tm = true)
    (hx : (("pg_alloc" :: "pg_free" :: kernelNames).all fun n =>
      ((envBig ctx mop).functions[sym n]?).isNone) = true)
    (hb : (MemoryState.ofModule (envBig ctx mop) l).nextBase < 2 ^ 64) :
    (∃ r, interpretSym (envBig ctx mop) (sym (mangle (nameStr bigN))) #[]
      (MemoryState.ofModule (envBig ctx mop) l) = .ok r ∧ RunBig k r) ∨
    ∀ F fi fuel n, ∃ op, knotBig (envBig ctx mop) Tm F fi (fueled fuel (tableC ds [] Bs)) n
      (sym (mangle (nameStr bigN))) #[] (MemoryState.ofModule (envBig ctx mop) l) = .fail op :=
  rcBig_module tok (envBig_handlers hx) h1 h2 (envBig_runs hx) (envBig_nla hx) hf hc ht hty hC hm hs hr ha
    (isNum_sound hev) hcost (ofModule_ok _ l hb).1 (ofModule_ok _ l hb).2 (nla_ofModule _ l)

theorem add_runs : isNum (2 ^ 63) (callDecl (progC addDs) 400 bigN []) = true := by decide +kernel
theorem mul_runs : isNum (2 ^ 126) (callDecl (progC mulDs) 400 bigN []) = true := by decide +kernel
theorem fact_runs : isNum 15511210043330985984000000 (callDecl (progC factDs) 400 bigN []) = true := by
  decide +kernel

section
variable {ctx : WfIRContext OpCode} {mop : OperationPtr} {C : Compiled} (l : Nat)
  (h1 : runtimeShapesB (envBig ctx mop) Tm = true) (h2 : glShapesB (envBig ctx mop) Tm = true)
  (hx : (("pg_alloc" :: "pg_free" :: kernelNames).all fun n =>
    ((envBig ctx mop).functions[sym n]?).isNone) = true)
  (hb : (MemoryState.ofModule (envBig ctx mop) l).nextBase < 2 ^ 64)
include h1 h2 hx hb

/-- **`2^62 + 2^62`**: VeIR's run returns a number object of value `2^63`, or the model fails. -/
theorem add_veir (hC : compileProgRC (progC addDs) [bigN] = .ok C)
    (hc : compB addDs = true) (hty : rcTypB addDs [] [``Nat.add] = true)
    (hm : rcModB addDs [] [``Nat.add] C = true)
    (hs : modShapesB (envBig ctx mop) Tm addDs [] [``Nat.add] C = true) :
    (∃ r, interpretSym (envBig ctx mop) (sym (mangle (nameStr bigN))) #[]
      (MemoryState.ofModule (envBig ctx mop) l) = .ok r ∧ RunBig (2 ^ 63) r) ∨
    ∀ F fi fuel n, ∃ op, knotBig (envBig ctx mop) Tm F fi (fueled fuel (tableC addDs [] [``Nat.add])) n
      (sym (mangle (nameStr bigN))) #[] (MemoryState.ofModule (envBig ctx mop) l) = .fail op :=
  big_veir (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) add_runs
    (costF_lt add_runs (by decide +kernel)) l hC hc hty hm hs h1 h2 hx hb

/-- **`2^63 * 2^63`**, a product of two number objects. -/
theorem mul_veir (hC : compileProgRC (progC mulDs) [bigN] = .ok C)
    (hc : compB mulDs = true) (hty : rcTypB mulDs [] [``Nat.add, ``Nat.mul] = true)
    (hm : rcModB mulDs [] [``Nat.add, ``Nat.mul] C = true)
    (hs : modShapesB (envBig ctx mop) Tm mulDs [] [``Nat.add, ``Nat.mul] C = true) :
    (∃ r, interpretSym (envBig ctx mop) (sym (mangle (nameStr bigN))) #[]
      (MemoryState.ofModule (envBig ctx mop) l) = .ok r ∧ RunBig (2 ^ 126) r) ∨
    ∀ F fi fuel n, ∃ op,
      knotBig (envBig ctx mop) Tm F fi (fueled fuel (tableC mulDs [] [``Nat.add, ``Nat.mul])) n
        (sym (mangle (nameStr bigN))) #[] (MemoryState.ofModule (envBig ctx mop) l) = .fail op :=
  big_veir (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) mul_runs
    (costF_lt mul_runs (by decide +kernel)) l hC hc hty hm hs h1 h2 hx hb

/-- **`fact 25`**, a recursion that holds number objects. -/
theorem fact_veir (hC : compileProgRC (progC factDs) [bigN] = .ok C)
    (hc : compB factDs = true) (hty : rcTypB factDs [] [``Nat.beq, ``Nat.sub, ``Nat.mul] = true)
    (hm : rcModB factDs [] [``Nat.beq, ``Nat.sub, ``Nat.mul] C = true)
    (hs : modShapesB (envBig ctx mop) Tm factDs [] [``Nat.beq, ``Nat.sub, ``Nat.mul] C = true) :
    (∃ r, interpretSym (envBig ctx mop) (sym (mangle (nameStr bigN))) #[]
      (MemoryState.ofModule (envBig ctx mop) l) = .ok r ∧
        RunBig 15511210043330985984000000 r) ∨
    ∀ F fi fuel n, ∃ op, knotBig (envBig ctx mop) Tm F fi
      (fueled fuel (tableC factDs [] [``Nat.beq, ``Nat.sub, ``Nat.mul])) n
        (sym (mangle (nameStr bigN))) #[] (MemoryState.ofModule (envBig ctx mop) l) = .fail op :=
  big_veir (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) fact_runs
    (costF_lt fact_runs (by decide +kernel)) l hC hc hty hm hs h1 h2 hx hb

end

end PureVeirTest.RcBig
