import PureVeirTest.BigNatProg
import PureVeirTest.PrimNonVacuity

/-!
# Non-vacuity with a `Nat` result of `2^64` or more

`PureVeirTest.BigNat.big70` (`pw 70 1`, `pw n acc` doubles `acc` `n` times by a self tail call)
returns `2^70`. Its λpure program (transcribed by `#veir_transcribe`) calls `Nat.decEq`,
`Nat.sub` and `Nat.add`; the sums `acc + acc` reach `2^63` (the emitted `Nat.add` calls
`lean_big_usize_to_nat`) and exceed it (its arguments are then runtime number objects and it calls
`lean_nat_big_add`). `bigSR_correct` instantiates `pure_veir_correctSR` (the model with the
runtime) for this program: every program-side hypothesis is discharged in the kernel, the λpure
result `2^70` is a kernel computation; the module-side hypotheses are the whole-program checks, evaluated
(`checkAllP`); the runtime is any external function `ext` of the module (with `pg_alloc` the
allocator) and the representation of runtime numbers any `N` with `RuntimeSpec N (interpretSym M)
ps`, the one runtime hypothesis.
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof Veir Veir.Data

namespace PureVeirTest.BigNatNonVacuity

open PureVeirTest.SimNonVacuity PureVeirTest.MainNonVacuity PureVeirTest.MainBNonVacuity
open PureVeirTest.PrimNonVacuity

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def dsBig : List (Decl .impure) :=
[({ name := (`PureVeirTest.BigNat.big70), levelParams := [], type := (Lean.Expr.const `tobj []), params := #[], value := .code (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 96)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 7), type := (Lean.Expr.const `tobj []), value := (.fap (`PureVeirTest.BigNat.big70._closed_0) #[]) } : LetDecl .impure)
  (.return (⟨(Lean.Name.mkNum `_uniq 96)⟩ : FVarId))), inlineAttr? := none } : Decl .impure),
({ name := (`PureVeirTest.BigNat.big70._closed_0), levelParams := [], type := (Lean.Expr.const `tobj []), params := #[], value := .code (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 99)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 10), type := (Lean.Expr.const `tagged []), value := (.lit (.nat 1)) } : LetDecl .impure)
  (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 100)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 11), type := (Lean.Expr.const `tagged []), value := (.lit (.nat 70)) } : LetDecl .impure)
  (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 101)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 12), type := (Lean.Expr.const `tobj []), value := (.fap (`PureVeirTest.BigNat.pw) #[(.fvar (⟨(Lean.Name.mkNum `_uniq 100)⟩ : FVarId)), (.fvar (⟨(Lean.Name.mkNum `_uniq 99)⟩ : FVarId))]) } : LetDecl .impure)
  (.return (⟨(Lean.Name.mkNum `_uniq 101)⟩ : FVarId))))), inlineAttr? := none } : Decl .impure),
({ name := (`PureVeirTest.BigNat.pw), levelParams := [], type := (Lean.Expr.const `tobj []), params := #[({ fvarId := (⟨(Lean.Name.mkNum `_uniq 24)⟩ : FVarId), binderName := (`n), type := (Lean.Expr.const `tobj []), borrow := false } : Param .impure), ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 25)⟩ : FVarId), binderName := (`acc), type := (Lean.Expr.const `tobj []), borrow := false } : Param .impure)], value := .code (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 84)⟩ : FVarId), binderName := (`zero), type := (Lean.Expr.const `tagged []), value := (.lit (.nat 0)) } : LetDecl .impure)
  (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 85)⟩ : FVarId), binderName := (`isZero), type := (Lean.Expr.const `UInt8 []), value := (.fap (`Nat.decEq) #[(.fvar (⟨(Lean.Name.mkNum `_uniq 24)⟩ : FVarId)), (.fvar (⟨(Lean.Name.mkNum `_uniq 84)⟩ : FVarId))]) } : LetDecl .impure)
  (.cases (.mk (`UInt8) (Lean.Expr.const `tobj []) (⟨(Lean.Name.mkNum `_uniq 85)⟩ : FVarId) #[(.ctorAlt ({ name := (`Bool.true), cidx := 1, size := 0, usize := 0, ssize := 0 } : CtorInfo)
  (.return (⟨(Lean.Name.mkNum `_uniq 25)⟩ : FVarId))), (.ctorAlt ({ name := (`Bool.false), cidx := 0, size := 0, usize := 0, ssize := 0 } : CtorInfo)
  (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 86)⟩ : FVarId), binderName := (`one), type := (Lean.Expr.const `tagged []), value := (.lit (.nat 1)) } : LetDecl .impure)
  (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 63)⟩ : FVarId), binderName := (Lean.Name.mkNum `n 12), type := (Lean.Expr.const `tobj []), value := (.fap (`Nat.sub) #[(.fvar (⟨(Lean.Name.mkNum `_uniq 24)⟩ : FVarId)), (.fvar (⟨(Lean.Name.mkNum `_uniq 86)⟩ : FVarId))]) } : LetDecl .impure)
  (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 82)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 25), type := (Lean.Expr.const `tobj []), value := (.fap (`Nat.add) #[(.fvar (⟨(Lean.Name.mkNum `_uniq 25)⟩ : FVarId)), (.fvar (⟨(Lean.Name.mkNum `_uniq 25)⟩ : FVarId))]) } : LetDecl .impure)
  (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 83)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 26), type := (Lean.Expr.const `tobj []), value := (.fap (`PureVeirTest.BigNat.pw) #[(.fvar (⟨(Lean.Name.mkNum `_uniq 63)⟩ : FVarId)), (.fvar (⟨(Lean.Name.mkNum `_uniq 82)⟩ : FVarId))]) } : LetDecl .impure)
  (.return (⟨(Lean.Name.mkNum `_uniq 83)⟩ : FVarId)))))))])))), inlineAttr? := none } : Decl .impure)]

def rootBig : Name := `PureVeirTest.BigNat.big70

#eval progCheckP rootBig dsBig 5000
#eval (emittedP dsBig rootBig, primsOf dsBig rootBig)

theorem big_frag : InFragment (rtOfP dsBig (compiledP dsBig rootBig).widths) (IProg.ofDeclsP dsBig)
    dsBig = true := by decide +kernel
theorem big_src : srcProgB dsBig = true := by decide +kernel
theorem big_names : namesP dsBig = true := by decide +kernel
theorem big_ar : arB dsBig = true := by decide +kernel
/-- The λpure result is `2 ^ 70` (a kernel computation of a `Bool`; `rfl` on the equation exhausts
    the memory of the elaborator's definitional unfolding). -/
def isPow70 : PureVeir.Res IVal → Bool
  | .ok (.num n) => n == 2 ^ 70
  | _ => false

theorem big_eval_b : isPow70 (evalDecl (IProg.ofDeclsP dsBig) 5000 rootBig) = true := by
  decide +kernel

theorem big_eval : evalDecl (IProg.ofDeclsP dsBig) 5000 rootBig = .ok (.num (2 ^ 70)) := by
  have h := big_eval_b
  revert h
  generalize evalDecl (IProg.ofDeclsP dsBig) 5000 rootBig = r
  intro h
  match r, h with
  | .ok (.num n), h => simp only [isPow70, beq_iff_eq] at h; rw [h]

def bigNs : List Name := [`PureVeirTest.BigNat.big70, `PureVeirTest.BigNat.big70._closed_0,
  `PureVeirTest.BigNat.pw]
def bigPs : List Name := [``Nat.decEq, ``Nat.add, ``Nat.sub]

#eval (emittedP dsBig rootBig == bigNs, primsOf dsBig rootBig == bigPs)

/-- info: "shapesB true, pg_alloc external true, nextBase < 2^64 true, emitted builtins = primLit true" -/
#guard_msgs in
#eval checkAllP (compiledP dsBig rootBig) (fnsP (IProg.ofDeclsP dsBig) dsBig bigNs bigPs)
  (tyOfP (fnsP (IProg.ofDeclsP dsBig) dsBig bigNs bigPs)) (2 ^ 20)

/-- The functions of the knot. -/
abbrev fnsBig : List MFunc := fnsP (IProg.ofDeclsP dsBig) dsBig bigNs bigPs

/-- The parsed module with the runtime `ext` as its externals. -/
abbrev modRt (ctx : WfIRContext OpCode) (mop : OperationPtr)
    (ext : ByteArray → Option (Array RuntimeValue → MemoryState → Interp (MemoryState × Array RuntimeValue))) :
    ModuleEnv ctx :=
  { PureVeirTest.VeirCheck.moduleEnv ctx mop with externals := ext }

open PureVeirTest.VeirCheck in
/-- **`big70` through the main theorem with the runtime.** For the parsed module whose externals
    are a runtime `ext` (with `pg_alloc` the allocator) and every representation `N` of runtime
    numbers with `RuntimeSpec N (interpretSym M) ps`: every run of the model (`knotCallSE`, whose
    builtins call `ext` at the runtime entry points) fails or returns a value related to `2^70`
    (a runtime number object of value `2^70` in the result memory), and every terminating run is
    VeIR's. The program-side hypotheses are discharged in the kernel; the module-side ones are the
    checks `checkAllP` evaluates. -/
theorem bigSR_correct {ctx : WfIRContext OpCode} {mop : OperationPtr} (l : Nat)
    (ext : ByteArray → Option (Array RuntimeValue → MemoryState → Interp (MemoryState × Array RuntimeValue)))
    (hext : ext (sym "pg_alloc") = some pgAlloc)
    (hb : (MemoryState.ofModule (moduleEnv ctx mop) l).nextBase < 2 ^ 64)
    (hsh : shapesB (moduleEnv ctx mop) Tm (tyOfP fnsBig) fnsBig = true)
    (hpa : ((moduleEnv ctx mop).functions[sym "pg_alloc"]?).isNone = true)
    (N : NatRep) (hrt : RuntimeSpec N (interpretSym (modRt ctx mop ext)) bigPs) :
    (∀ k, OkOrFail (knotCallSE Tm (interpretSym (modRt ctx mop ext)) fnsBig k
        (sym (mangle (nameStr rootBig))) #[] (MemoryState.ofModule (modRt ctx mop ext) l))
      fun r => Extends (MemoryState.ofModule (modRt ctx mop ext) l) r.1 ∧ HeapInv r.1 ∧
        ∃ rv, r.2 = #[rv] ∧
          Rv (rtOfP dsBig (compiledP dsBig rootBig).widths N) r.1 .obj (.num (2 ^ 70)) rv) ∧
    (∀ k r, knotCallSE Tm (interpretSym (modRt ctx mop ext)) fnsBig k
        (sym (mangle (nameStr rootBig))) #[] (MemoryState.ofModule (modRt ctx mop ext) l) = .ok r →
      interpretSym (modRt ctx mop ext) (sym (mangle (nameStr rootBig))) #[]
        (MemoryState.ofModule (modRt ctx mop ext) l) = .ok r ∧
      Extends (MemoryState.ofModule (modRt ctx mop ext) l) r.1 ∧ HeapInv r.1 ∧
      ∃ rv, r.2 = #[rv] ∧
        Rv (rtOfP dsBig (compiledP dsBig rootBig).widths N) r.1 .obj (.num (2 ^ 70)) rv) := by
  have halloc : ∀ a m, interpretSym (modRt ctx mop ext) (sym "pg_alloc") a m = pgAlloc a m :=
    fun a m => interpretSym_eq_external (modRt ctx mop ext) (Option.isNone_iff_eq_none.mp hpa) hext a m
  exact pure_veir_correctSR N hrt big_frag big_src big_names big_ar tm_ptr tm_int hsh halloc
    (ofModule_ok _ l hb).1 (d := dsBig[0]) ⟨rfl, ⟨_, rfl⟩, rfl, rfl⟩ big_eval

open PureVeirTest.VeirCheck in
/-- The builtin-specification closure instance `R_fourAt` through `pure_veir_correct2SR` (closures, builtins and
    the runtime): with any runtime `ext` and representation `N` that meet `RuntimeSpec`. -/
theorem fourSR_correct {ctx : WfIRContext OpCode} {mop : OperationPtr} (l : Nat)
    (ext : ByteArray → Option (Array RuntimeValue → MemoryState → Interp (MemoryState × Array RuntimeValue)))
    (hext : ext (sym "pg_alloc") = some pgAlloc)
    (hb : (MemoryState.ofModule (moduleEnv ctx mop) l).nextBase < 2 ^ 64)
    (hsh : shapesB (moduleEnv ctx mop) Tm (tyOf2P (fns2P (IProg.ofDeclsP dsFour) dsFour fourNs fourCs fourPs))
      (fns2P (IProg.ofDeclsP dsFour) dsFour fourNs fourCs fourPs) = true)
    (hshA : funcShapedA (moduleEnv ctx mop) Tm tyPtrAll applyFnLit
      (vmList (moduleEnv ctx mop) applyFnLit) (ptrList (moduleEnv ctx mop) applyFnLit) = true)
    (hpa : ((moduleEnv ctx mop).functions[sym "pg_alloc"]?).isNone = true)
    (N : NatRep) (hrt : RuntimeSpec N (interpretSym (modRt ctx mop ext)) fourPs) :
    (∀ k, OkOrFail (knotCall2SE Tm (interpretSym (modRt ctx mop ext))
        (fns2P (IProg.ofDeclsP dsFour) dsFour fourNs fourCs fourPs) k
        (sym (mangle (nameStr rootFour))) #[] (MemoryState.ofModule (modRt ctx mop ext) l))
      fun r => Extends (MemoryState.ofModule (modRt ctx mop ext) l) r.1 ∧ HeapInv r.1 ∧
        ∃ rv, r.2 = #[rv] ∧ Rv (rtOfP dsFour (compiledP dsFour rootFour).widths N) r.1 .obj (.num 4) rv) ∧
    (∀ k r, knotCall2SE Tm (interpretSym (modRt ctx mop ext))
        (fns2P (IProg.ofDeclsP dsFour) dsFour fourNs fourCs fourPs) k
        (sym (mangle (nameStr rootFour))) #[] (MemoryState.ofModule (modRt ctx mop ext) l) = .ok r →
      interpretSym (modRt ctx mop ext) (sym (mangle (nameStr rootFour))) #[]
        (MemoryState.ofModule (modRt ctx mop ext) l) = .ok r ∧
      Extends (MemoryState.ofModule (modRt ctx mop ext) l) r.1 ∧ HeapInv r.1 ∧
      ∃ rv, r.2 = #[rv] ∧ Rv (rtOfP dsFour (compiledP dsFour rootFour).widths N) r.1 .obj (.num 4) rv) := by
  have halloc : ∀ a m, interpretSym (modRt ctx mop ext) (sym "pg_alloc") a m = pgAlloc a m :=
    fun a m => interpretSym_eq_external (modRt ctx mop ext) (Option.isNone_iff_eq_none.mp hpa) hext a m
  exact pure_veir_correct2SR N hrt four_frag four_src four_names four_clos four_ar tm_ptr tm_int hsh
    hshA halloc (ofModule_ok _ l hb).1 (d := dsFour[5]) ⟨rfl, ⟨_, rfl⟩, rfl, rfl⟩ four_eval

end PureVeirTest.BigNatNonVacuity
