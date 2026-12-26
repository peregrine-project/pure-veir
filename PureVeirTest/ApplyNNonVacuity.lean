import PureVeirTest.BigNatNonVacuity

/-!
# Non-vacuity of the main theorem for the protocol `applyN`

The builtin-specification closure instance `R_fourAt` (a closure of `R_fourAt._lam_0`, which calls `Nat.add`)
compiled with `applyN := true`: its applications are one call of `pg_apply_w1` each, which calls
`pg_apply_n`. `fourNSR_correct` instantiates `pure_veir_correctNSR`: every program-side hypothesis
is discharged in the kernel (`namesN` added to those of the Lean-runtime `fourSR_correct`); the
module-side hypotheses are the shapes of the parsed module against the compiled functions, against
`applyNFnLit` and against `applyWrapLit j` (`j ∈ wsFour`), evaluated below; the runtime is any
external function `ext` of the module with `RuntimeSpec`.
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof Veir Veir.Data

namespace PureVeirTest.ApplyNNonVacuity

open PureVeirTest.SimNonVacuity PureVeirTest.MainNonVacuity PureVeirTest.MainBNonVacuity
open PureVeirTest.PrimNonVacuity PureVeirTest.BigNatNonVacuity

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The program compiled with `applyN := true`. -/
def compiledPN (ds : List (Decl .impure)) (root : Name) : Compiled :=
  match compileProg (IProg.ofDeclsP ds) [root] true with
  | .ok C => C
  | .error _ => default

/-- The arities of the wrappers of a compiled module. -/
def wrapArities (C : Compiled) : List Nat :=
  (List.range 17).filter fun j => 0 < j && (C.module.funcs.map (·.name)).contains (applyWrapName j)

open PureVeirTest.VeirCheck in
/-- The shapes of the parsed `pg_apply_n` and of the parsed wrappers of the arities `ws`. -/
def checkApplyN (C : Compiled) (ws : List Nat) : String :=
  match parseModule C.module.print with
  | .ok (ctx, mop) =>
    let M := moduleEnv ctx mop
    s!"funcShapedA pg_apply_n = {funcShapedA M Tm tyPtrAll applyNFnLit (vmList M applyNFnLit) (ptrList M applyNFnLit)}, wrappers {ws} = {ws.all fun j => funcShapedA M Tm tyPtrAll (applyWrapLit j) (vmList M (applyWrapLit j)) (ptrList M (applyWrapLit j))}"
  | .error e => s!"parse/verify: {e.take 200}"

/-- The arities of the wrappers of `R_fourAt`'s module. -/
def wsFour : List Nat := [1]

/-- info: (true, true, true) -/
#guard_msgs in
#eval (wrapArities (compiledPN dsFour rootFour) == wsFour,
  ((compiledPN dsFour rootFour).module.funcs.map (·.name)).contains "pg_apply_n",
  ((compiledPN dsFour rootFour).module.funcs.map (·.name)).contains "pg_apply_1" == false)

theorem four_namesN : namesN dsFour = true := by decide +kernel

/-- info: "shapesB true, pg_alloc external true, nextBase < 2^64 true, emitted builtins = primLit true" -/
#guard_msgs in
#eval checkAllP (compiledPN dsFour rootFour)
  (fns2P (IProg.ofDeclsP dsFour) dsFour fourNs fourCs fourPs true)
  (tyOfNP (fns2P (IProg.ofDeclsP dsFour) dsFour fourNs fourCs fourPs true) wsFour) (2 ^ 20)

/-- info: "funcShapedA pg_apply_n = true, wrappers [1] = true" -/
#guard_msgs in
#eval checkApplyN (compiledPN dsFour rootFour) wsFour

open PureVeirTest.VeirCheck in
/-- **`R_fourAt` through `pure_veir_correctNSR`** (the protocol `applyN`, closures, builtins and
    the runtime): with any runtime `ext` and representation `N` that meet `RuntimeSpec`. -/
theorem fourNSR_correct {ctx : WfIRContext OpCode} {mop : OperationPtr} (l : Nat)
    (ext : ByteArray → Option (Array RuntimeValue → MemoryState → Interp (MemoryState × Array RuntimeValue)))
    (hext : ext (sym "pg_alloc") = some pgAlloc)
    (hb : (MemoryState.ofModule (moduleEnv ctx mop) l).nextBase < 2 ^ 64)
    (hsh : shapesB (moduleEnv ctx mop) Tm
      (tyOfNP (fns2P (IProg.ofDeclsP dsFour) dsFour fourNs fourCs fourPs true) wsFour)
      (fns2P (IProg.ofDeclsP dsFour) dsFour fourNs fourCs fourPs true) = true)
    (hshN : funcShapedA (moduleEnv ctx mop) Tm tyPtrAll applyNFnLit
      (vmList (moduleEnv ctx mop) applyNFnLit) (ptrList (moduleEnv ctx mop) applyNFnLit) = true)
    (hshW : wsFour.all (fun j => funcShapedA (moduleEnv ctx mop) Tm tyPtrAll (applyWrapLit j)
      (vmList (moduleEnv ctx mop) (applyWrapLit j)) (ptrList (moduleEnv ctx mop) (applyWrapLit j))) = true)
    (hpa : ((moduleEnv ctx mop).functions[sym "pg_alloc"]?).isNone = true)
    (N : NatRep) (hrt : RuntimeSpec N (interpretSym (modRt ctx mop ext)) fourPs) :
    (∀ k, OkOrFail (knotCallNSE Tm (interpretSym (modRt ctx mop ext))
        (fns2P (IProg.ofDeclsP dsFour) dsFour fourNs fourCs fourPs true) wsFour k
        (sym (mangle (nameStr rootFour))) #[] (MemoryState.ofModule (modRt ctx mop ext) l))
      fun r => Extends (MemoryState.ofModule (modRt ctx mop ext) l) r.1 ∧ HeapInv r.1 ∧
        ∃ rv, r.2 = #[rv] ∧ Rv (rtOfP dsFour (compiledP dsFour rootFour).widths N) r.1 .obj (.num 4) rv) ∧
    (∀ k r, knotCallNSE Tm (interpretSym (modRt ctx mop ext))
        (fns2P (IProg.ofDeclsP dsFour) dsFour fourNs fourCs fourPs true) wsFour k
        (sym (mangle (nameStr rootFour))) #[] (MemoryState.ofModule (modRt ctx mop ext) l) = .ok r →
      interpretSym (modRt ctx mop ext) (sym (mangle (nameStr rootFour))) #[]
        (MemoryState.ofModule (modRt ctx mop ext) l) = .ok r ∧
      Extends (MemoryState.ofModule (modRt ctx mop ext) l) r.1 ∧ HeapInv r.1 ∧
      ∃ rv, r.2 = #[rv] ∧ Rv (rtOfP dsFour (compiledP dsFour rootFour).widths N) r.1 .obj (.num 4) rv) := by
  have halloc : ∀ a m, interpretSym (modRt ctx mop ext) (sym "pg_alloc") a m = pgAlloc a m :=
    fun a m => interpretSym_eq_external (modRt ctx mop ext) (Option.isNone_iff_eq_none.mp hpa) hext a m
  exact pure_veir_correctNSR N hrt four_frag four_src four_names four_namesN four_clos four_ar tm_ptr
    tm_int hsh hshN hshW halloc (ofModule_ok _ l hb).1 (d := dsFour[5]) ⟨rfl, ⟨_, rfl⟩, rfl, rfl⟩ four_eval

/-! ## The whole-program closure program -/

/-- The arities of the wrappers of the whole-program closure program. -/
def wsW : List Nat := [1]

/-- info: (true, true) -/
#guard_msgs in
#eval (wrapArities (compiledPN dsW mainName) == wsW, emittedP dsW mainName == [kcName, mainName])

theorem w_fragP : InFragment (rtOfP dsW (compiledP dsW mainName).widths) (IProg.ofDeclsP dsW) dsW = true := by
  decide +kernel
theorem w_srcP : srcProgB dsW = true := by decide +kernel
theorem w_namesP : namesP2 dsW = true := by decide +kernel
theorem w_namesN : namesN dsW = true := by decide +kernel
theorem w_closP : closB dsW [kcName] = true := by decide +kernel
theorem w_arP : arB dsW = true := by decide +kernel
theorem w_evalP : evalDecl (IProg.ofDeclsP dsW) 10 mainName = .ok (.ctor ciUnit [] []) := by rfl

/-- info: "shapesB true, pg_alloc external true, nextBase < 2^64 true, emitted builtins = primLit true" -/
#guard_msgs in
#eval checkAllP (compiledPN dsW mainName) (fns2P (IProg.ofDeclsP dsW) dsW [kcName, mainName] [kcName] [] true)
  (tyOfNP (fns2P (IProg.ofDeclsP dsW) dsW [kcName, mainName] [kcName] [] true) wsW) (2 ^ 20)

/-- info: "funcShapedA pg_apply_n = true, wrappers [1] = true" -/
#guard_msgs in
#eval checkApplyN (compiledPN dsW mainName) wsW

open PureVeirTest.VeirCheck in
/-- **The whole-program closure program through `pure_veir_correctNSR`** (protocol `applyN`). -/
theorem wNSR_correct {ctx : WfIRContext OpCode} {mop : OperationPtr} (l : Nat)
    (ext : ByteArray → Option (Array RuntimeValue → MemoryState → Interp (MemoryState × Array RuntimeValue)))
    (hext : ext (sym "pg_alloc") = some pgAlloc)
    (hb : (MemoryState.ofModule (moduleEnv ctx mop) l).nextBase < 2 ^ 64)
    (hsh : shapesB (moduleEnv ctx mop) Tm
      (tyOfNP (fns2P (IProg.ofDeclsP dsW) dsW [kcName, mainName] [kcName] [] true) wsW)
      (fns2P (IProg.ofDeclsP dsW) dsW [kcName, mainName] [kcName] [] true) = true)
    (hshN : funcShapedA (moduleEnv ctx mop) Tm tyPtrAll applyNFnLit
      (vmList (moduleEnv ctx mop) applyNFnLit) (ptrList (moduleEnv ctx mop) applyNFnLit) = true)
    (hshW : wsW.all (fun j => funcShapedA (moduleEnv ctx mop) Tm tyPtrAll (applyWrapLit j)
      (vmList (moduleEnv ctx mop) (applyWrapLit j)) (ptrList (moduleEnv ctx mop) (applyWrapLit j))) = true)
    (hpa : ((moduleEnv ctx mop).functions[sym "pg_alloc"]?).isNone = true)
    (N : NatRep) (hrt : RuntimeSpec N (interpretSym (modRt ctx mop ext)) []) :
    (∀ k, OkOrFail (knotCallNSE Tm (interpretSym (modRt ctx mop ext))
        (fns2P (IProg.ofDeclsP dsW) dsW [kcName, mainName] [kcName] [] true) wsW k
        (sym (mangle (nameStr mainName))) #[] (MemoryState.ofModule (modRt ctx mop ext) l))
      fun r => Extends (MemoryState.ofModule (modRt ctx mop ext) l) r.1 ∧ HeapInv r.1 ∧
        ∃ rv, r.2 = #[rv] ∧ Rv (rtOfP dsW (compiledP dsW mainName).widths N) r.1 .obj (.ctor ciUnit [] []) rv) ∧
    (∀ k r, knotCallNSE Tm (interpretSym (modRt ctx mop ext))
        (fns2P (IProg.ofDeclsP dsW) dsW [kcName, mainName] [kcName] [] true) wsW k
        (sym (mangle (nameStr mainName))) #[] (MemoryState.ofModule (modRt ctx mop ext) l) = .ok r →
      interpretSym (modRt ctx mop ext) (sym (mangle (nameStr mainName))) #[]
        (MemoryState.ofModule (modRt ctx mop ext) l) = .ok r ∧
      Extends (MemoryState.ofModule (modRt ctx mop ext) l) r.1 ∧ HeapInv r.1 ∧
      ∃ rv, r.2 = #[rv] ∧ Rv (rtOfP dsW (compiledP dsW mainName).widths N) r.1 .obj (.ctor ciUnit [] []) rv) := by
  have halloc : ∀ a m, interpretSym (modRt ctx mop ext) (sym "pg_alloc") a m = pgAlloc a m :=
    fun a m => interpretSym_eq_external (modRt ctx mop ext) (Option.isNone_iff_eq_none.mp hpa) hext a m
  exact pure_veir_correctNSR N hrt w_fragP w_srcP w_namesP w_namesN w_closP w_arP tm_ptr
    tm_int hsh hshN hshW halloc (ofModule_ok _ l hb).1 (d := mainDecl) ⟨rfl, ⟨_, rfl⟩, rfl, rfl⟩ w_evalP

end PureVeirTest.ApplyNNonVacuity
