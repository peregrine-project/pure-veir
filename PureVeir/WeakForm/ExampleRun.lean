import PureVeir.WeakForm.Example
import PureVeir.WeakForm.Client

/-!
# Runs of the example that succeed

The program of `Example.lean`, from the empty memory with its symbols. No premise is left.

* `ex_comp`, `ex_emit`, `ex_names`: the checks that call the emitter or `mangle`, proved. `decide_cbv` evaluates by rewriting with
  equations that the kernel checks, so it can unfold the well-founded recursion of the emitter and rewrite its hash maps. The kernel
  alone cannot, since the hash function is opaque.
* `ex_counted_run`: with counts, `main` returns the closure, the client builds an argument, applies the closure and gets the result, all
  on `knotRC`. The conclusion is that of `emitted_weak_counted` at these runs.
* `ex_counted_heap`: the same with an argument that the client allocates on the heap and gets back.
  `ex_counted_freed`: the program returns the unit and consumes such an argument; `ex_counted_freed_dead`: no heap object allocated
  after the start is live at the end.
* `ex_run`: the same without counts, on `knotCall2` with its guard, from `emitted_weak`.

Each run is evaluated on the functions `runC` and `runP` of `Run.lean`, which are below the knots. This file is not a `module`, since
the evaluation needs the bodies of all definitions.
-/

namespace PureVeir.WeakForm.Example

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof Lean Lean.Compiler.LCNF
open PureVeir.Proof.Mpn.Cnt (cntStart)
open PureVeir.Proof.RcMain (progC arC fueled tableC)
open PureVeir.Proof.RcMain.Free (NumRt cntMode)

/-! ## The checks that call the emitter -/

/-- **The emitter with counts returns a function for each declaration.** -/
theorem ex_comp : RcMain.compB dsE = true := by decide_cbv
/-- **The emitter without counts returns the functions.** -/
theorem ex_emit : emitB (IProg.ofDecls dsE) dsE [pickN, mainN] [pickN] = true := by decide_cbv
theorem ex_names : namesB2 dsE = true := by decide +kernel
theorem ex_src : srcProgB dsE = true := by decide +kernel

/-- The boxed constructor of index 3 without fields. -/
def threeI : CtorInfo := { name := `three, cidx := 3, size := 0, usize := 0, ssize := 0 }
def threeV : IVal := .ctor threeI [] []

theorem robj_unit (R : RtCtx) [NoKinds R] (m : MemoryState) : RObj R m unitV 1 :=
  RObj_ctorN.mpr (.inl ⟨rfl, rfl, rfl, rfl, rfl, by decide, rfl⟩)
theorem robj_three (R : RtCtx) [NoKinds R] (m : MemoryState) : RObj R m threeV 7 :=
  RObj_ctorN.mpr (.inl ⟨rfl, rfl, rfl, rfl, rfl, by decide, rfl⟩)

/-! ## With counts -/

attribute [local instance] cntStart cntMode

/-- The start memory: the symbols of the table, and `2^32` bytes. -/
def m0C : MemoryState := startC ((tableC dsE [pickN] []).map (·.1)) (2 ^ 32)

theorem m0C_ok : HeapInv m0C ∧ GlobalsOK m0C := startC_ok _ _ (by decide_cbv)

/-- The budget of an application. -/
theorem ex_budget_of {a y : IVal} (h0 : callDecl (progC dsE) 9 pickN [unitV, a] = .ok y)
    (h1 : costCall (progC dsE) 9 pickN [unitV, a] = 0) {B : Nat} (hB : B < 100) :
    costF (progC dsE) mainN [] + (B + PapBudget (arC dsE) (costF (progC dsE)) (.pap pickN [unitV]) a) < 2 ^ 32 := by
  have h : costF (progC dsE) pickN [unitV, a] = 0 := by
    rw [← costCall_eq_costF (progC dsE) (n := 9) (by rw [h0]; simp)]; exact h1
  have h2 : arC dsE pickN = 2 := by decide +kernel
  simp only [PapBudget, h, h2, ex_cost, List.length_cons, List.length_nil, List.cons_append, List.nil_append]
  split <;> omega

/-- **With counts, from end to end**: `main` returns `pick u`, the client applies it to the unit constructor and gets it back. No premise.
    `F` is the fuel of the number runtime. -/
theorem ex_counted_run (F : Nat) :
    letI := rtE F
    ClientRuns TE dsE [pickN] [] mainN 0 20 5 m0C (.pap pickN [unitV]) (boxB 1) unitV unitV :=
  letI := rtE F
  clientRuns_of_clientB (ex_cntLinked ex_comp F) (failC_le _) (j := 3) (c := 65600) (p := 1) m0C_ok (by decide_cbv) ⟨10, by rfl⟩ ⟨10, by rfl⟩
    (builds_box (.ctor (by decide) rfl rfl rfl)) (ex_budget_of (by rfl) (by decide +kernel) (by decide))

/-- The other branch of `pick`: the constructor of index 3, the word 7, comes back. -/
theorem ex_counted_run3 (F : Nat) :
    letI := rtE F
    ClientRuns TE dsE [pickN] [] mainN 0 20 5 m0C (.pap pickN [unitV]) (boxB 7) threeV threeV :=
  letI := rtE F
  clientRuns_of_clientB (ex_cntLinked ex_comp F) (failC_le _) (j := 3) (c := 65600) (p := 7) m0C_ok (by decide_cbv) ⟨10, by rfl⟩ ⟨10, by rfl⟩
    (builds_box (.ctor (by decide) rfl rfl rfl)) (ex_budget_of (by rfl) (by decide +kernel) (by decide))

/-- A constructor of index 1 with one field, which is the unit constructor. -/
def someI : CtorInfo := { name := `some, cidx := 1, size := 1, usize := 0, ssize := 0 }
def someV : IVal := .ctor someI [unitV] []

/-- **The client allocates its argument** on the heap that `main` left, and gets the same object back: the word `x` that the client
    built is the word that the application returns. -/
theorem ex_counted_heap (F : Nat) :
    letI := rtE F
    ∃ x, ClientRunsAt TE dsE [pickN] [] mainN 0 20 5 m0C (.pap pickN [unitV]) (ctorB someI [1]) someV someV x x := by
  letI := rtE F
  obtain ⟨x, q, h, hx, hq⟩ := clientRunsAt_of_clientB (bld := ctorB someI [1]) (ex_cntLinked ex_comp F) (failC_le _)
    (fi := 0) (fuel := 20) (n := 5) (j := 3) (c := 65600) (p := fun x => x) m0C_ok (by decide_cbv) (g := .pap pickN [unitV]) (a := someV) (y := someV)
    ⟨10, by rfl⟩ ⟨10, by rfl⟩
    (builds_ctor rfl rfl (by decide) (by decide) (by decide) rfl rfl fun j h1 _ => by
      obtain rfl : j = 0 := by simp at h1; omega
      exact .ctor (by decide) rfl rfl rfl)
    (ex_budget_of (by rfl) (by decide +kernel) (by decide))
  rw [Nat.mod_eq_of_lt hx] at hq
  subst hq
  exact ⟨_, h⟩

/-- A constructor of index 0 with one field. -/
def boxI : CtorInfo := { name := `box, cidx := 0, size := 1, usize := 0, ssize := 0 }

/-- **The program frees the argument of the client**: on index 0 `pick u` returns `u`, and `pg_dec` frees the object. Its loop needs
    more fuel (`fi = 9`) than in the runs above. -/
theorem ex_counted_freed (F : Nat) :
    letI := rtE F
    ClientRuns TE dsE [pickN] [] mainN 9 20 5 m0C (.pap pickN [unitV]) (ctorB boxI [1]) (.ctor boxI [unitV] []) unitV :=
  letI := rtE F
  clientRuns_of_clientB (ex_cntLinked ex_comp F) (failC_le _) (j := 4) (c := 65600) (p := 1) m0C_ok (by decide_cbv) ⟨10, by rfl⟩ ⟨10, by rfl⟩
    (builds_ctor rfl rfl (by decide) (by decide) (by decide) rfl rfl fun j h1 _ => by
      obtain rfl : j = 0 := by simp at h1; omega
      exact .ctor (by decide) rfl rfl rfl)
    (ex_budget_of (by rfl) (by decide +kernel) (by decide))

/-- **Each heap object allocated after the start is dead at the end** of the runs of `ex_counted_freed`, so also the argument of the
    client. -/
theorem ex_counted_freed_dead (F : Nat) :
    letI := rtE F
    let K := PureVeir.Proof.RcMain.Free.knotRC TE 9 (fueled 20 (tableC dsE [pickN] [])) 5
    ∃ (r r' : MemoryState × Array RuntimeValue) (m : MemoryState) (c x : Nat),
      K (sym (mangle (nameStr mainN))) #[] m0C = .ok r ∧ r.2 = #[.addr (.val ⟨UInt64.ofNat c⟩)] ∧
      ctorB boxI [1] r.1 = .ok (m, x) ∧
      K (sym "pg_apply_1") #[.addr (.val ⟨UInt64.ofNat c⟩), .addr (.val ⟨UInt64.ofNat x⟩)] m = .ok r' ∧
      ∀ (i : Nat) (o : MemoryObject), r'.1.objects[i]? = some o → m0C.objects.size ≤ i → o.frame = none → o.live = false :=
  letI := rtE F
  (ex_counted_freed F).frees trivial rfl fun m q h => by
    rcases RObj_ctorN.mp h with h | h
    · have := h.2.2.2.2.2.2; unfold boxWord at this; omega
    · have := h.2.2.2.2.2; simp [ctorHasFields, unitI] at this

/-! ## Without counts -/

/-- The code is there: the premise of `emitted_weak`. -/
theorem ex_code' : LinkedCode TE RE (IProg.ofDecls dsE) fnsE mainN := ex_code ex_names ex_emit

def m0P : MemoryState := startC (fnsE.map fun fn => sym fn.name) (2 ^ 32)

theorem m0P_ok : HeapInv m0P ∧ GlobalsOK m0P := startC_ok _ _ (by decide_cbv)

/-- `main`, then the application of the closure at `65584` to the word `x`, which returns `y`. -/
def twoP (x y : Nat) : Bool :=
  okThen (runP TE fnsE 20 (sym (mangle (nameStr mainN))) #[] m0P) 65584 fun m =>
    okThen (runP TE fnsE 20 (sym "pg_apply_1") #[.addr (.val ⟨UInt64.ofNat 65584⟩), .addr (.val ⟨UInt64.ofNat x⟩)] m) y fun _ => true

theorem twoP_unit : twoP 1 1 = true := by decide_cbv
theorem twoP_three : twoP 7 7 = true := by decide_cbv

/-- The runs without counts succeed, on `knotCall2` with its guard, for an argument `a` that is the box `x` and the result `y`. -/
def PlainRuns (a y : IVal) (x : Nat) : Prop :=
  let K := knotCall2 TE RE (IProg.ofDecls dsE) fnsE 20
  ∃ (m₁ m₂ : MemoryState) (c q : Pointer),
    K (sym (mangle (nameStr mainN))) #[] m0P = .ok (m₁, #[.addr (.val c)]) ∧ HeapInv m₁ ∧
    RObj RE m₁ (.pap pickN [unitV]) c.address.toNat ∧ RObj RE m₁ a x ∧
    K (sym "pg_apply_1") #[.addr (.val c), .addr (.val ⟨UInt64.ofNat x⟩)] m₁ = .ok (m₂, #[.addr (.val q)]) ∧
    Extends m₁ m₂ ∧ HeapInv m₂ ∧ RObj RE m₂ y q.address.toNat

/-- **From two computed runs to the conclusion of `emitted_weak`.** -/
theorem ex_run_of {a y : IVal} {x p : Nat} (hrun : twoP x p = true) (hx : x < 2 ^ 64) (har : ∀ m, RObj RE m a x)
    (happ : (pureStr (IProg.ofDecls dsE)).app (.pap pickN [unitV]) a y) : PlainRuns a y x := by
  unfold PlainRuns
  intro K
  obtain ⟨m₁, h1, h2⟩ := okThen_sound hrun
  obtain ⟨m₂, h3, -⟩ := okThen_sound h2
  have tp : ∃ pa : LLVM.PointerType, (TE .ptr).val = .llvmPointerType pa := ⟨default, rfl⟩
  have ti : ∀ w, ∃ sg : IntegerType.Signedness, (TE (.i w)).val = .integerType ⟨w, sg⟩ := fun _ => ⟨_, rfl⟩
  obtain ⟨k1, hg⟩ := knotCall2_of_runP tp ti ex_src cE.widths m0P_ok.2 h1
  have k2 := (knotCall2_of_runP tp ti ex_src cE.widths hg h3).1
  obtain ⟨-, e1, e2⟩ := emitted_weak (RunMor.refl _) ex_code' (d := mainD) ⟨rfl, ⟨_, rfl⟩, rfl, rfl⟩
  have hs : (pureRun (IProg.ofDecls dsE) mainN).Res (.pap pickN [unitV]) := ⟨10, by rfl⟩
  obtain ⟨-, i1, c, hc, _, rfl, a1⟩ := e1 hs m0P_ok.1 k1
  have hx1 : (⟨UInt64.ofNat x⟩ : Pointer).address.toNat = x := UInt64.toNat_ofNat_of_lt' hx
  have hc' : (⟨UInt64.ofNat 65584⟩ : Pointer) = c := by simpa using hc
  rw [hc'] at k1 k2
  obtain ⟨b1, i2, q, hq, _, rfl, b2⟩ := e2 happ i1 ⟨_, rfl, a1⟩ ⟨a, rfl, by rw [hx1]; exact har _⟩ k2
  exact ⟨m₁, m₂, c, q, k1, i1, a1, har _, hq ▸ k2, b1, i2, b2⟩

/-- **Without counts, from end to end.** No premise. -/
theorem ex_run : PlainRuns unitV unitV 1 := ex_run_of twoP_unit (by decide) (robj_unit _) ⟨10, by rfl⟩
theorem ex_run3 : PlainRuns threeV threeV 7 := ex_run_of twoP_three (by decide) (robj_three _) ⟨10, by rfl⟩

end PureVeir.WeakForm.Example
