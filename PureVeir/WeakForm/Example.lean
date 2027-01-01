import PureVeir.WeakForm.Main
import PureVeir.WeakForm.PairStr
import PureVeir.Proof.Loop.Cnt
import PureVeir.Proof.MainProgClo

/-!
# A program that returns a function, and a client that applies it

`main` returns the closure `pick u`, with `pick u y := match y with | 0 => u | _ => y`. No client is in the program.

* `ex_apply`: `main_apply` at this program: a client that applies the result to the unit constructor, in any memory where the result
  still represents the closure, gets the unit constructor or a failure. The checks on the program are computed. `ex_keeps`: the
  result still represents it after writes and frees of objects that it does not reach.
* `ex_stuck`: on the erased value the source has no result. The `#guard` at the end shows that the emitted code returns there,
  so application is not reflected.
* `ex_code`: the code is there (`LinkedCode`). `ex_nil`: the empty list of functions meets `Linked` only.
* `ex_rcFrag`: the program passes the checks of the counted route. `ex_weak_counted`: any chain of passes down to λpure, then the
  counted route. `ex_apply_counted`: `main` with counts from any well-formed memory, then the application by a client. The one premise
  left on the program is `compB`. `ExampleRun.lean` proves it, and that the runs succeed.

This file is not a `module`, since the checks need the bodies of all definitions.
-/

namespace PureVeir.WeakForm.Example

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof Lean Lean.Compiler.LCNF

def vE (n : Nat) : FVarId := ⟨.num `_e n⟩
def tobjE : Lean.Expr := .const `tobj []
def parE (n : Nat) : Param .impure := { fvarId := vE n, binderName := `x, type := tobjE, borrow := false }
def unitI : CtorInfo := { name := `PUnit.unit, cidx := 0, size := 0, usize := 0, ssize := 0 }
def pickN : Name := `PureVeir.WeakForm.pick
def mainN : Name := `PureVeir.WeakForm.main

/-- `pick u y := match y with | 0 => u | _ => y`. -/
def pickD : Decl .impure :=
  { name := pickN, levelParams := [], type := tobjE, params := #[parE 1, parE 2],
    value := .code (.cases (.mk `T tobjE (vE 2) #[.ctorAlt unitI (.return (vE 1)) rfl, .default (.return (vE 2))])),
    inlineAttr? := none }

/-- `main := let u := (); pick u`. -/
def mainD : Decl .impure :=
  { name := mainN, levelParams := [], type := tobjE, params := #[],
    value := .code (
      .let { fvarId := vE 3, binderName := `u, type := tobjE, value := .ctor unitI #[] } <|
      .let { fvarId := vE 4, binderName := `f, type := tobjE, value := .pap pickN #[.fvar (vE 3)] } <|
      .return (vE 4)), inlineAttr? := none }

def dsE : List (Decl .impure) := [pickD, mainD]

def cE : Compiled := match compileProg (IProg.ofDecls dsE) [mainN] with
  | .ok C => C
  | .error _ => default

def TE : MTy → TypeAttr
  | .ptr => ⟨.llvmPointerType default, rfl⟩
  | .i w => ⟨.integerType (IntegerType.signless w), rfl⟩

abbrev RE : RtCtx := rtOf dsE cE.widths
def unitV : IVal := .ctor unitI [] []

theorem ex_frag : InFragment RE (IProg.ofDecls dsE) dsE = true := by decide +kernel
theorem ex_ar : arB dsE = true := by decide +kernel
theorem ex_clos : closB dsE [pickN] = true := by decide +kernel
theorem ex_main : evalDecl (IProg.ofDecls dsE) 10 mainN = .ok (.pap pickN [unitV]) := by rfl
theorem ex_app : applyVal (IProg.ofDecls dsE) 10 (.pap pickN [unitV]) [unitV] = .ok unitV := by rfl

/- The symbols are distinct and not those of the runtime. A premise in this file, proved in `ExampleRun.lean` (`ex_names`). -/
#guard namesB2 dsE

abbrev fnsE : List MFunc := fns2 (IProg.ofDecls dsE) dsE [pickN, mainN] [pickN]

theorem ex_linked (hnames : namesB2 dsE = true) : Linked TE RE (IProg.ofDecls dsE) fnsE where
  tptr := ⟨default, rfl⟩
  tint _ := ⟨_, rfl⟩
  rar := rtOf_rar dsE cE.widths
  rclo _ _ _ := rfl
  arAll := rtOf_arAll ex_ar
  linked := knotLinked2_of_checks ex_frag hnames ex_clos fun _ => rfl

/-- The code of `main` refers to no other name than `pick`, and it makes a closure of `pick`. -/
theorem ex_reach : reachB (IProg.ofDecls dsE) [pickN, mainN] [pickN] mainN = true := by decide +kernel

/- The emitter returns the two functions and the companion of `pick`. Proved in `ExampleRun.lean` (`ex_emit`). -/
#guard emitB (IProg.ofDecls dsE) dsE [pickN, mainN] [pickN]

/-- **The code is there.** -/
theorem ex_code (hnames : namesB2 dsE = true) (hemit : emitB (IProg.ofDecls dsE) dsE [pickN, mainN] [pickN] = true) :
    LinkedCode TE RE (IProg.ofDecls dsE) fnsE mainN :=
  linkedCode_of_checks (ex_linked hnames) (fun _ => rfl) ex_reach hemit

/-- The empty list of functions meets `Linked`, but not `LinkedCode`. -/
theorem ex_nil (hnames : namesB2 dsE = true) :
    Linked TE RE (IProg.ofDecls dsE) [] ∧ ¬ LinkedCode TE RE (IProg.ofDecls dsE) [] mainN :=
  ⟨(ex_linked hnames).nil, LinkedCode.not_nil (d := mainD) rfl⟩

/-- **The returned closure can be applied by a client**, in each memory `m₂` where it still represents `pick u`, at each bound `j`. -/
theorem ex_apply (hnames : namesB2 dsE = true) {k : Nat} {m₀ m₁ : MemoryState} {rs : Array RuntimeValue}
    (h₀ : HeapInv m₀) (hrun : knotCall2 TE RE (IProg.ofDecls dsE) fnsE k (sym (mangle (nameStr mainN))) #[] m₀ = .ok (m₁, rs)) :
    ∃ c, rs = #[.addr (.val c)] ∧ RObj RE m₁ (.pap pickN [unitV]) c.address.toNat ∧
      ∀ {j : Nat} {m₂ : MemoryState} {x : Pointer}, HeapInv m₂ → RObj RE m₂ (.pap pickN [unitV]) c.address.toNat →
      RObj RE m₂ unitV x.address.toNat →
      OkOrFail (knotCall2 TE RE (IProg.ofDecls dsE) fnsE j (sym "pg_apply_1") #[.addr (.val c), .addr (.val x)] m₂) fun r =>
        Extends m₂ r.1 ∧ HeapInv r.1 ∧ ∃ p : Pointer, r.2 = #[.addr (.val p)] ∧ RObj RE r.1 unitV p.address.toNat :=
  main_apply (ex_linked hnames) (d := mainD) ⟨rfl, ⟨_, rfl⟩, rfl, rfl⟩ ex_main ex_app h₀ hrun

/-- The closure still represents `pick u` after a client wrote to or freed objects that it does not reach. -/
theorem ex_keeps {m₁ m₂ : MemoryState} {c : Pointer} (hc : RObj RE m₁ (.pap pickN [unitV]) c.address.toNat)
    (hk : KeepsOn (Footprint m₁ c.address.toNat) m₁ m₂) : RObj RE m₂ (.pap pickN [unitV]) c.address.toNat :=
  RObj_keepsOn rfl (by simp [XVal, XVals, unitV]) hk hc

/-- On the erased value the source has no result, for each fuel. -/
theorem ex_stuck (v : IVal) : ¬ (pureStr (IProg.ofDecls dsE)).app (.pap pickN [unitV]) .erased v := by
  rintro ⟨n, h⟩
  have h1 := applyVal_mono _ h (by simp) (Nat.le_max_left n 10)
  have h2 : applyVal (IProg.ofDecls dsE) 10 (.pap pickN [unitV]) [.erased] = .stuck := by rfl
  rw [applyVal_mono _ h2 (by simp) (Nat.le_max_right n 10)] at h1
  cases h1

/-! ## The same program on the route with counts -/

theorem ex_rcFrag : RcMain.rcFragB dsE [pickN] [] = true := by decide +kernel
theorem ex_tags : RcBig.tagsNB dsE = true := by decide +kernel
theorem ex_big : (RcMain.namesC dsE [pickN] []).contains "pg_free_big" = false := by decide +kernel

/- `compB` is a premise in this file, proved in `ExampleRun.lean` (`ex_comp`). -/
#guard RcMain.compB dsE

open PureVeir.Proof.RcMain.Free (NumM LiveB NumRt RtCnt cntRep knotRC) in
/-- The counting pass and the emitter with counts, for this program. -/
noncomputable def exCnt [NumM] [LiveB] [NumRt] (hcomp : RcMain.compB dsE = true) (hC : RtCnt cntRep NumRt.rt)
    (fi fuel n : Nat) : KRunMor (pureRun (RcMain.progC dsE) mainN)
      (cntRun (knotRC TE fi (RcMain.fueled fuel (RcMain.tableC dsE [pickN] [])) n) (sym (mangle (nameStr mainN)))) :=
  cntKnotRun rfl rfl rfl rfl rfl fi fuel ex_rcFrag hcomp (fun _ => ex_tags) (fun _ => by simpa using ex_big) hC n
    (by simp [dsE, mainD]) (by decide +kernel)

/-! ### All premises discharged but the checks that call the emitter

The mode is `cntMode`: `pg_dec` frees numbers. The runtime is that of the functions on numbers over the ideal kernels. The program of this
file calls none of them. -/

open PureVeir.Proof.Mpn (guardOracle checkedRun checkedRun_ok)
open PureVeir.Proof.Mpn.Cnt (cntRuntime rtCnt_cntRuntime cntRuntime_freeOK cntStart)
open PureVeir.Proof.Loop (idealK idealK_runs idealK_arrRuns)
open PureVeir.Proof.RcMain (progC arC fueled tableC)
open PureVeir.Proof.RcMain.Free (NumRt LiveB cntMode knotRC rtF)

attribute [local instance] cntStart cntMode

/-- The runtime on numbers, with the fuel `F`. -/
@[reducible] noncomputable def rtE (F : Nat) : NumRt :=
  ⟨guardOracle (cntRuntime (checkedRun TE) TE F idealK), cntRuntime (checkedRun TE) TE F idealK (sym "pg_free_big"),
    fun _ => cntRuntime_freeOK (checkedRun_ok TE) ⟨default, rfl⟩ F idealK⟩

/-- The premises of the counted route. `hcomp` is `ex_comp` of `ExampleRun.lean`. -/
theorem ex_cntLinked (hcomp : RcMain.compB dsE = true) (F : Nat) :
    letI := rtE F; CntLinked TE dsE [pickN] [] mainN :=
  letI := rtE F
  { tptr := ⟨default, rfl⟩, tint := fun _ => ⟨_, rfl⟩, frag := ex_rcFrag, comp := hcomp, tags := fun _ => ex_tags
    big := fun _ => by simpa using ex_big
    rt := rtCnt_cntRuntime (T := TE) (checkedRun_ok TE) (fun _ => ⟨_, rfl⟩) ⟨default, rfl⟩ F idealK_runs idealK_arrRuns
    mem := by simp [dsE, mainD], ar := by decide +kernel }

/-- The budget of `main`. -/
theorem ex_cost : costF (progC dsE) mainN [] = 3 := by
  have h : callDecl (progC dsE) 9 mainN [] = .ok (.pap pickN [unitV]) := by rfl
  rw [← costCall_eq_costF (progC dsE) (n := 9) (by rw [h]; simp)]; decide +kernel

/-- The budget of the application of the result to the unit constructor. -/
theorem ex_budget : PapBudget (arC dsE) (costF (progC dsE)) (.pap pickN [unitV]) unitV = 1 := by
  have h0 : callDecl (progC dsE) 9 pickN [unitV, unitV] = .ok unitV := by rfl
  have h : costF (progC dsE) pickN [unitV, unitV] = 0 := by
    rw [← costCall_eq_costF (progC dsE) (n := 9) (by rw [h0]; simp)]; decide +kernel
  have h2 : arC dsE pickN = 2 := by decide +kernel
  simp [PapBudget, h, h2]

/-- **A chain of passes down to λpure, then the counting pass and the emitter with counts, for this program.** `m` is any chain, from
    any source. The premises left: `hcomp`, and the room for 3 references. -/
theorem ex_weak_counted [LiveB] {L : RunStr.{0}} (m : RunMor L (pureRun (progC dsE) mainN)) (hcomp : RcMain.compB dsE = true)
    (F fi fuel n : Nat) {X : L.str.V → Prop} {f : L.str.V} (hf : L.Res f) (hX : X f) (w : CW) {k : Nat} (hk : w.b = 3 + k) :
    letI := rtE F
    OkOrFail (knotRC TE fi (fueled fuel (tableC dsE [pickN] [])) n (sym (mangle (nameStr mainN))) #[] w.m)
      (RetC w.T k fun w' p => Extends w.view w'.view ∧
        (m.compK ((ex_cntLinked hcomp F).run fi fuel n)).toKMor.Realises X w' p) :=
  letI := rtE F
  weak_form_cnt m (ex_cntLinked hcomp F) fi fuel n hf hX w (by rw [ex_cost]; exact hk)

/-- **`main` with counts, then a client.** `main` runs from any well-formed memory `m₀`. If it returns, the client holds one reference
    `c` to the closure. In each world where `c` still represents the closure (each later world is one: `CVal.later`) and the client holds
    `c` and a reference `x` to the unit constructor, with room for one more reference, the application fails or returns a reference to the
    unit constructor. -/
theorem ex_apply_counted (hcomp : RcMain.compB dsE = true) (F fi fuel n n' : Nat) {m₀ : MemoryState} (h₀ : HeapInv m₀)
    (hg : GlobalsOK m₀) {r : MemoryState × Array RuntimeValue} :
    letI := rtE F
    letI : LiveB := ⟨m₀.objects.size⟩
    let K := knotRC TE fi (fueled fuel (tableC dsE [pickN] []))
    K n (sym (mangle (nameStr mainN))) #[] m₀ = .ok r →
    ∃ (w : CW) (c : Nat), w.m = r.1 ∧ w.T = [c] ∧ r.2 = #[.addr (.val ⟨UInt64.ofNat c⟩)] ∧
      CVal dsE [pickN] w (.pap pickN [unitV]) c ∧
      ∀ (w₂ : CW) (x k : Nat) (Tx : List Nat) (r' : MemoryState × Array RuntimeValue), CVal dsE [pickN] w₂ (.pap pickN [unitV]) c →
        CVal dsE [pickN] w₂ unitV x → w₂.T = c :: x :: Tx → w₂.b = 1 + k →
        K n' (sym "pg_apply_1") #[.addr (.val ⟨UInt64.ofNat c⟩), .addr (.val ⟨UInt64.ofNat x⟩)] w₂.m = .ok r' →
        ∃ (w₃ : CW) (p : Nat), w₃.m = r'.1 ∧ w₃.T = p :: Tx ∧ w₃.b = k ∧ r'.2 = #[.addr (.val ⟨UInt64.ofNat p⟩)] ∧
          CVal dsE [pickN] w₃ unitV p := by
  letI := rtE F
  letI : LiveB := ⟨m₀.objects.size⟩
  intro K hrun
  have H := ex_cntLinked hcomp F
  obtain ⟨-, h1, -⟩ := emitted_weak_counted (RunMor.refl _) H fi fuel n
  obtain ⟨-, -, h2⟩ := emitted_weak_counted (RunMor.refl _) H fi fuel n'
  have hs : (pureRun (progC dsE) mainN).Res (.pap pickN [unitV]) := ⟨10, by rfl⟩
  have ha : (pureStr (progC dsE)).app (.pap pickN [unitV]) unitV unitV := ⟨10, by rfl⟩
  obtain ⟨w, c, _, a1, a2, -, a4, -, rfl, a7⟩ := h1 hs (w := .start m₀ h₀ hg (fun _ => Nat.le_refl _) 3 (by decide))
    (k := 0) (by rw [ex_cost]; rfl) hrun
  refine ⟨w, c, a1, a2, a4, a7, fun w₂ x k Tx r' hc hx hT hk hrun' => ?_⟩
  obtain ⟨w₃, p, _, b1, b2, b3, b4, -, rfl, b7⟩ := h2 ha rfl rfl hc hx hT (by rw [ex_budget]; exact hk) hrun'
  exact ⟨w₃, p, b1, b2, b3, b4, b7⟩

/-! ## Runs of the emitted code

`runE` is the oracle of the knot without its guard, as `mirrorU` of `PureVeirTest/MainNonVacuity.lean`. -/

def runE (fns : List MFunc) : Nat → CallOracle
  | 0 => fun s a m => if s = sym "pg_alloc" then pgAlloc a m else .fail none
  | k + 1 => fun s a m =>
    if s = sym "pg_alloc" then pgAlloc a m
    else if s = sym "pg_apply_1" then applyOneFn (runE fns k) (TE (.i 16)) (TE .ptr) a m
    else match fns.find? (fun fn => sym fn.name == s) with
      | some fn => runFuncCFG TE (runE fns k) k fn a m
      | none => .fail none

def startE : MemoryState :=
  cE.module.funcs.foldl (fun m fn => m.addSymbol (sym fn.name) 1) { MemoryState.empty with heapLimit := 2 ^ 32 }

/-- `main`, then an allocation of the client, then the application of the result to `x`: the word that is returned. -/
def clientE (x : Nat) : Option Nat :=
  match runE cE.module.funcs 50 (sym (mangle (nameStr mainN))) #[] startE with
  | .ok (m, #[.addr (.val c)]) =>
    match m.alloc 64 with
    | .ok (m, _) =>
      match runE cE.module.funcs 50 (sym "pg_apply_1") #[.addr (.val c), .addr (.val ⟨UInt64.ofNat x⟩)] m with
      | .ok (_, #[.addr (.val p)]) => some p.address.toNat
      | _ => none
    | _ => none
  | _ => none

/- The functions of the theorem are functions of the module of `compileProg`. -/
#guard fnsE.all fun fn => cE.module.funcs.contains fn
/- The word 1 is the unit constructor, and also the erased value: the target returns on it. -/
#guard clientE (boxWord 0) == some (boxWord 0)
/- A constructor of index 3 without fields is returned as it is. -/
#guard clientE (boxWord 3) == some (boxWord 3)

end PureVeir.WeakForm.Example
