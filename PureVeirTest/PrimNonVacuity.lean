import PureVeirTest.SrcCheckNonVacuity
import PureVeirTest.VeirFeatures
import PureVeirTest.Corpus.CorpusTests

/-!
# Non-vacuity of the main theorems with builtins

Programs that call builtins, transcribed by `#veir_transcribe` (the whole-program development), through
`pure_veir_correctSP` (no closures) and `pure_veir_correct2SP` (closures):

* `PureVeirTest.VeirFeat.f_loop` (`sumTo 200 0`, the control-flow simulation loop example): a self tail call (the
  loop), a `cases` on the `UInt8` that `Nat.decEq` returns, `Nat.sub` and `Nat.add`;
* `PureVeirTest.Corpus.Examples.R_fourAt` (`fourAt Nat Nat.succ Nat.zero`): the emitted part
  creates a closure of a λ that calls `Nat.add`, applied by `pg_apply_1`.

For each: `progCheckP` compares the module `compileProg` emits for the replayed program and for
the transcription, and the λpure results (`#guard_msgs`); the program-side hypotheses
(`InFragment`, `srcProgB`, `namesP`/`namesP2`, `arB`, `closB`) hold by `decide +kernel`; the
λpure result is a kernel run (`evalDecl … = .ok v` by `rfl`); that `compileBuiltin` emits the
literals of `primLit` is a kernel computation; `RuntimeSpec ps` is `runtimeSpec` (no `USize` builtin). The hypotheses on
the parsed module (`shapesB` with `tyOfP`/`tyOf2P`, the shapes of `pg_apply_1`, `pg_alloc`
external, the bound on VeIR's start memory) are the checks of the whole-program development, evaluated (`checkAllP`).
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof Veir Veir.Data

namespace PureVeirTest.PrimNonVacuity

open PureVeirTest.SimNonVacuity PureVeirTest.MainNonVacuity PureVeirTest.MainBNonVacuity

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- `progCheck` with builtins: the transcription as `IProg.ofDeclsP`. -/
def progCheckP (root : Name) (ds : List (Decl .impure)) (fuel : Nat) : MetaM String := do
  let (decls, env) ← replayImpure root
  let (m, _) ← closeProgram env decls
  let a := match compileProg (progOfMap m) [root] with
    | .ok C => C.module.print | .error e => toString e
  let b := match compileProg (IProg.ofDeclsP ds) [root] with
    | .ok C => C.module.print | .error e => toString e
  let va := showR (evalDecl (progOfMap m) fuel root)
  let vb := showR (evalDecl (IProg.ofDeclsP ds) fuel root)
  return s!"{root}: modules {if a == b then "same" else "differ"} ({a.length} characters), " ++
    s!"results {if va == vb then "same" else "differ"} ({vb})"

/-- The compiled program with builtins. -/
def compiledP (ds : List (Decl .impure)) (root : Name) : Compiled :=
  match compileProg (IProg.ofDeclsP ds) [root] with
  | .ok C => C
  | .error _ => default

/-- The declarations `compileProg` emits. -/
def emittedP (ds : List (Decl .impure)) (root : Name) : List Name :=
  (ds.filter fun d => ((compiledP ds root).module.funcs.map (·.name)).contains (mangle (nameStr d.name))).map
    (·.name)

/-- The builtins of `specPrims` that `compileProg` emits. -/
def primsOf (ds : List (Decl .impure)) (root : Name) : List Name :=
  specPrims.filter fun g => ((compiledP ds root).module.funcs.map (·.name)).contains (mangle (nameStr g))

open PureVeirTest.VeirCheck in
/-- The checks on the parsed module of `C` (as the whole-program `checkAll`), with `tyOfP`/`tyOf2P`, and
    whether the emitted builtins are the literals of `primLit` (by name). -/
def checkAllP (C : Compiled) (fns : List MFunc) (ty : ByteArray → Option MTy) (l : Nat) : String :=
  match parseModule C.module.print with
  | .ok (ctx, mop) =>
    let M := moduleEnv ctx mop
    let lits := specPrims.all fun g => match primLit g with
      | some fn => match C.module.funcs.find? (·.name == fn.name) with
        | some fn' => decide (fn' = fn)
        | none => true
      | none => true
    s!"shapesB {shapesB M Tm ty fns}, pg_alloc external {(M.functions[sym "pg_alloc"]?).isNone}, nextBase < 2^64 {decide ((MemoryState.ofModule M l).nextBase < 2 ^ 64)}, emitted builtins = primLit {lits}"
  | .error e => s!"parse/verify: {e.take 200}"

/-! ## The emitted builtins are the literals (kernel) -/

/-- A program without declarations or builtins: the emitter does not read the program when it
    compiles a builtin (`compileBuiltin`). -/
def P0 : IProg := { decl? := fun _ => none, prim? := fun _ => none }

theorem emit_decEq : (compileBuiltin P0 ``Nat.decEq).toOption = primLit ``Nat.decEq := by decide +kernel
theorem emit_beq : (compileBuiltin P0 ``Nat.beq).toOption = primLit ``Nat.beq := by decide +kernel
theorem emit_decLt : (compileBuiltin P0 ``Nat.decLt).toOption = primLit ``Nat.decLt := by decide +kernel
theorem emit_blt : (compileBuiltin P0 ``Nat.blt).toOption = primLit ``Nat.blt := by decide +kernel
theorem emit_decLe : (compileBuiltin P0 ``Nat.decLe).toOption = primLit ``Nat.decLe := by decide +kernel
theorem emit_ble : (compileBuiltin P0 ``Nat.ble).toOption = primLit ``Nat.ble := by decide +kernel
theorem emit_add : (compileBuiltin P0 ``Nat.add).toOption = primLit ``Nat.add := by decide +kernel
theorem emit_sub : (compileBuiltin P0 ``Nat.sub).toOption = primLit ``Nat.sub := by decide +kernel
theorem emit_mul : (compileBuiltin P0 ``Nat.mul).toOption = primLit ``Nat.mul := by decide +kernel
theorem emit_div : (compileBuiltin P0 ``Nat.div).toOption = primLit ``Nat.div := by decide +kernel
theorem emit_mod : (compileBuiltin P0 ``Nat.mod).toOption = primLit ``Nat.mod := by decide +kernel
theorem emit_Nat_shiftRight : (compileBuiltin P0 ``Nat.shiftRight).toOption = primLit ``Nat.shiftRight := by decide +kernel
theorem emit_Nat_pow : (compileBuiltin P0 ``Nat.pow).toOption = primLit ``Nat.pow := by decide +kernel
theorem emit_Nat_shiftLeft : (compileBuiltin P0 ``Nat.shiftLeft).toOption = primLit ``Nat.shiftLeft := by decide +kernel
theorem emit_Nat_gcd : (compileBuiltin P0 ``Nat.gcd).toOption = primLit ``Nat.gcd := by decide +kernel
theorem emit_Nat_log2 : (compileBuiltin P0 ``Nat.log2).toOption = primLit ``Nat.log2 := by decide +kernel
theorem emit_UInt8_add : (compileBuiltin P0 ``UInt8.add).toOption = primLit ``UInt8.add := by decide +kernel
theorem emit_UInt8_sub : (compileBuiltin P0 ``UInt8.sub).toOption = primLit ``UInt8.sub := by decide +kernel
theorem emit_UInt8_mul : (compileBuiltin P0 ``UInt8.mul).toOption = primLit ``UInt8.mul := by decide +kernel
theorem emit_UInt8_xor : (compileBuiltin P0 ``UInt8.xor).toOption = primLit ``UInt8.xor := by decide +kernel
theorem emit_UInt8_div : (compileBuiltin P0 ``UInt8.div).toOption = primLit ``UInt8.div := by decide +kernel
theorem emit_UInt8_ofNat : (compileBuiltin P0 ``UInt8.ofNat).toOption = primLit ``UInt8.ofNat := by decide +kernel
theorem emit_UInt8_toNat : (compileBuiltin P0 ``UInt8.toNat).toOption = primLit ``UInt8.toNat := by decide +kernel
theorem emit_UInt16_add : (compileBuiltin P0 ``UInt16.add).toOption = primLit ``UInt16.add := by decide +kernel
theorem emit_UInt16_ofNat : (compileBuiltin P0 ``UInt16.ofNat).toOption = primLit ``UInt16.ofNat := by decide +kernel
theorem emit_UInt16_toNat : (compileBuiltin P0 ``UInt16.toNat).toOption = primLit ``UInt16.toNat := by decide +kernel
theorem emit_UInt32_add : (compileBuiltin P0 ``UInt32.add).toOption = primLit ``UInt32.add := by decide +kernel
theorem emit_UInt32_ofNat : (compileBuiltin P0 ``UInt32.ofNat).toOption = primLit ``UInt32.ofNat := by decide +kernel
theorem emit_UInt32_toNat : (compileBuiltin P0 ``UInt32.toNat).toOption = primLit ``UInt32.toNat := by decide +kernel
theorem emit_UInt32_decLt : (compileBuiltin P0 ``UInt32.decLt).toOption = primLit ``UInt32.decLt := by decide +kernel
theorem emit_UInt64_add : (compileBuiltin P0 ``UInt64.add).toOption = primLit ``UInt64.add := by decide +kernel
theorem emit_UInt64_mul : (compileBuiltin P0 ``UInt64.mul).toOption = primLit ``UInt64.mul := by decide +kernel
theorem emit_UInt64_mod : (compileBuiltin P0 ``UInt64.mod).toOption = primLit ``UInt64.mod := by decide +kernel
theorem emit_UInt64_shiftLeft : (compileBuiltin P0 ``UInt64.shiftLeft).toOption = primLit ``UInt64.shiftLeft := by decide +kernel
theorem emit_UInt64_decEq : (compileBuiltin P0 ``UInt64.decEq).toOption = primLit ``UInt64.decEq := by decide +kernel
theorem emit_UInt64_ofNat : (compileBuiltin P0 ``UInt64.ofNat).toOption = primLit ``UInt64.ofNat := by decide +kernel
theorem emit_getObjTagNat : (compileBuiltin P0 `getObjTagNat).toOption = primLit `getObjTagNat := by decide +kernel
theorem emit_USize_mul : (compileBuiltin P0 ``USize.mul).toOption = primLit ``USize.mul := by decide +kernel
theorem emit_USize_sub : (compileBuiltin P0 ``USize.sub).toOption = primLit ``USize.sub := by decide +kernel
theorem emit_USize_ofNat : (compileBuiltin P0 ``USize.ofNat).toOption = primLit ``USize.ofNat := by decide +kernel
theorem emit_USize_toNat : (compileBuiltin P0 ``USize.toNat).toOption = primLit ``USize.toNat := by decide +kernel
theorem emit_UInt64_toNat : (compileBuiltin P0 ``UInt64.toNat).toOption = primLit ``UInt64.toNat := by decide +kernel

/-! ## A loop with a scalar `cases`: `VeirFeat.f_loop` -/

def dsLoop : List (Decl .impure) :=
[({ name := (`PureVeirTest.VeirFeat.f_loop._closed_0), levelParams := [], type := (Lean.Expr.const `tobj []), params := #[], value := .code (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 112)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 10), type := (Lean.Expr.const `tagged []), value := (.lit (.nat 0)) } : LetDecl .impure)
  (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 113)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 11), type := (Lean.Expr.const `tagged []), value := (.lit (.nat 200)) } : LetDecl .impure)
  (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 114)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 12), type := (Lean.Expr.const `tobj []), value := (.fap (`PureVeirTest.VeirFeat.sumTo) #[(.fvar (⟨(Lean.Name.mkNum `_uniq 113)⟩ : FVarId)), (.fvar (⟨(Lean.Name.mkNum `_uniq 112)⟩ : FVarId))]) } : LetDecl .impure)
  (.return (⟨(Lean.Name.mkNum `_uniq 114)⟩ : FVarId))))), inlineAttr? := none } : Decl .impure),
({ name := (`PureVeirTest.VeirFeat.f_loop), levelParams := [], type := (Lean.Expr.const `tobj []), params := #[], value := .code (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 109)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 7), type := (Lean.Expr.const `tobj []), value := (.fap (`PureVeirTest.VeirFeat.f_loop._closed_0) #[]) } : LetDecl .impure)
  (.return (⟨(Lean.Name.mkNum `_uniq 109)⟩ : FVarId))), inlineAttr? := none } : Decl .impure),
({ name := (`PureVeirTest.VeirFeat.sumTo), levelParams := [], type := (Lean.Expr.const `tobj []), params := #[({ fvarId := (⟨(Lean.Name.mkNum `_uniq 26)⟩ : FVarId), binderName := (`n), type := (Lean.Expr.const `tobj []), borrow := false } : Param .impure), ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 27)⟩ : FVarId), binderName := (`acc), type := (Lean.Expr.const `tobj []), borrow := false } : Param .impure)], value := .code (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 100)⟩ : FVarId), binderName := (`zero), type := (Lean.Expr.const `tagged []), value := (.lit (.nat 0)) } : LetDecl .impure)
  (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 101)⟩ : FVarId), binderName := (`isZero), type := (Lean.Expr.const `UInt8 []), value := (.fap (`Nat.decEq) #[(.fvar (⟨(Lean.Name.mkNum `_uniq 26)⟩ : FVarId)), (.fvar (⟨(Lean.Name.mkNum `_uniq 100)⟩ : FVarId))]) } : LetDecl .impure)
  (.cases (.mk (`UInt8) (Lean.Expr.const `tobj []) (⟨(Lean.Name.mkNum `_uniq 101)⟩ : FVarId) #[(.ctorAlt ({ name := (`Bool.true), cidx := 1, size := 0, usize := 0, ssize := 0 } : CtorInfo)
  (.return (⟨(Lean.Name.mkNum `_uniq 27)⟩ : FVarId))), (.ctorAlt ({ name := (`Bool.false), cidx := 0, size := 0, usize := 0, ssize := 0 } : CtorInfo)
  (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 102)⟩ : FVarId), binderName := (`one), type := (Lean.Expr.const `tagged []), value := (.lit (.nat 1)) } : LetDecl .impure)
  (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 72)⟩ : FVarId), binderName := (Lean.Name.mkNum `n 16), type := (Lean.Expr.const `tobj []), value := (.fap (`Nat.sub) #[(.fvar (⟨(Lean.Name.mkNum `_uniq 26)⟩ : FVarId)), (.fvar (⟨(Lean.Name.mkNum `_uniq 102)⟩ : FVarId))]) } : LetDecl .impure)
  (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 96)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 34), type := (Lean.Expr.const `tobj []), value := (.fap (`Nat.add) #[(.fvar (⟨(Lean.Name.mkNum `_uniq 27)⟩ : FVarId)), (.fvar (⟨(Lean.Name.mkNum `_uniq 72)⟩ : FVarId))]) } : LetDecl .impure)
  (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 98)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 36), type := (Lean.Expr.const `tobj []), value := (.fap (`Nat.add) #[(.fvar (⟨(Lean.Name.mkNum `_uniq 96)⟩ : FVarId)), (.fvar (⟨(Lean.Name.mkNum `_uniq 102)⟩ : FVarId))]) } : LetDecl .impure)
  (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 99)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 37), type := (Lean.Expr.const `tobj []), value := (.fap (`PureVeirTest.VeirFeat.sumTo) #[(.fvar (⟨(Lean.Name.mkNum `_uniq 72)⟩ : FVarId)), (.fvar (⟨(Lean.Name.mkNum `_uniq 98)⟩ : FVarId))]) } : LetDecl .impure)
  (.return (⟨(Lean.Name.mkNum `_uniq 99)⟩ : FVarId))))))))])))), inlineAttr? := none } : Decl .impure)]

def rootLoop : Name := `PureVeirTest.VeirFeat.f_loop

#eval progCheckP rootLoop dsLoop 5000
#eval (emittedP dsLoop rootLoop, primsOf dsLoop rootLoop)

theorem loop_frag : InFragment (rtOfP dsLoop (compiledP dsLoop rootLoop).widths) (IProg.ofDeclsP dsLoop)
    dsLoop = true := by decide +kernel
theorem loop_src : srcProgB dsLoop = true := by decide +kernel
theorem loop_names : namesP dsLoop = true := by decide +kernel
theorem loop_ar : arB dsLoop = true := by decide +kernel
theorem loop_eval : evalDecl (IProg.ofDeclsP dsLoop) 5000 rootLoop = .ok (.num 20100) := by rfl

def loopNs : List Name := [`PureVeirTest.VeirFeat.f_loop._closed_0, `PureVeirTest.VeirFeat.f_loop,
  `PureVeirTest.VeirFeat.sumTo]
def loopPs : List Name := [``Nat.decEq, ``Nat.add, ``Nat.sub]

#eval (emittedP dsLoop rootLoop == loopNs, primsOf dsLoop rootLoop == loopPs)

/-- info: "shapesB true, pg_alloc external true, nextBase < 2^64 true, emitted builtins = primLit true" -/
#guard_msgs in
#eval checkAllP (compiledP dsLoop rootLoop) (fnsP (IProg.ofDeclsP dsLoop) dsLoop loopNs loopPs)
  (tyOfP (fnsP (IProg.ofDeclsP dsLoop) dsLoop loopNs loopPs)) (2 ^ 20)

open PureVeirTest.VeirCheck in
/-- `f_loop` on the module environment of a parsed module: every program-side hypothesis of
    `pure_veir_correctSP` discharged in the kernel, `RuntimeSpec ps` by `runtimeSpec`; the
    hypotheses left are the checks `checkAllP` evaluates. -/
theorem loopS_correct {ctx : WfIRContext OpCode} {mop : OperationPtr} (l : Nat)
    (hb : (MemoryState.ofModule (moduleEnv ctx mop) l).nextBase < 2 ^ 64)
    (hsh : shapesB (moduleEnv ctx mop) Tm (tyOfP (fnsP (IProg.ofDeclsP dsLoop) dsLoop loopNs loopPs))
      (fnsP (IProg.ofDeclsP dsLoop) dsLoop loopNs loopPs) = true)
    (hpa : ((moduleEnv ctx mop).functions[sym "pg_alloc"]?).isNone = true) :
    (∀ k, OkOrFail (knotCallS Tm (fnsP (IProg.ofDeclsP dsLoop) dsLoop loopNs loopPs) k
        (sym (mangle (nameStr rootLoop))) #[] (MemoryState.ofModule (moduleEnv ctx mop) l))
      fun r => Extends (MemoryState.ofModule (moduleEnv ctx mop) l) r.1 ∧ HeapInv r.1 ∧
        ∃ rv, r.2 = #[rv] ∧ Rv (rtOfP dsLoop (compiledP dsLoop rootLoop).widths) r.1 .obj (.num 20100) rv) ∧
    (∀ k r, knotCallS Tm (fnsP (IProg.ofDeclsP dsLoop) dsLoop loopNs loopPs) k
        (sym (mangle (nameStr rootLoop))) #[] (MemoryState.ofModule (moduleEnv ctx mop) l) = .ok r →
      interpretSym (moduleEnv ctx mop) (sym (mangle (nameStr rootLoop))) #[]
        (MemoryState.ofModule (moduleEnv ctx mop) l) = .ok r ∧
      Extends (MemoryState.ofModule (moduleEnv ctx mop) l) r.1 ∧ HeapInv r.1 ∧
      ∃ rv, r.2 = #[rv] ∧ Rv (rtOfP dsLoop (compiledP dsLoop rootLoop).widths) r.1 .obj (.num 20100) rv) :=
  pure_veir_correctSP (platformSpec (by decide)) loop_frag loop_src loop_names loop_ar tm_ptr tm_int hsh
    (alloc_moduleEnv hpa) (ofModule_ok _ l hb).1 (d := dsLoop[1]) ⟨rfl, ⟨_, rfl⟩, rfl, rfl⟩ loop_eval

/-! ## A closure of a λ that calls a builtin: `Corpus.Examples.R_fourAt` -/

def dsFour : List (Decl .impure) :=
[({ name := (`PureVeirTest.Corpus.Examples.Ex.twiceAt), levelParams := [], type := (Lean.Expr.const `tobj []), params := #[({ fvarId := (⟨(Lean.Name.mkNum `_uniq 471)⟩ : FVarId), binderName := (`α), type := (Lean.Expr.const `lcErased []), borrow := false } : Param .impure), ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 472)⟩ : FVarId), binderName := (`f), type := (Lean.Expr.const `tobj []), borrow := false } : Param .impure), ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 473)⟩ : FVarId), binderName := (`x), type := (Lean.Expr.const `tobj []), borrow := false } : Param .impure)], value := .code (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 474)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 4), type := (Lean.Expr.const `tobj []), value := (.fap (`PureVeirTest.Corpus.Examples.Ex.twiceAt._redArg) #[(.fvar (⟨(Lean.Name.mkNum `_uniq 472)⟩ : FVarId)), (.fvar (⟨(Lean.Name.mkNum `_uniq 473)⟩ : FVarId))]) } : LetDecl .impure)
  (.return (⟨(Lean.Name.mkNum `_uniq 474)⟩ : FVarId))), inlineAttr? := none } : Decl .impure),
({ name := (`PureVeirTest.Corpus.Examples.Ex.twiceAt._redArg), levelParams := [], type := (Lean.Expr.const `tobj []), params := #[({ fvarId := (⟨(Lean.Name.mkNum `_uniq 465)⟩ : FVarId), binderName := (`f), type := (Lean.Expr.const `tobj []), borrow := false } : Param .impure), ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 466)⟩ : FVarId), binderName := (`x), type := (Lean.Expr.const `tobj []), borrow := false } : Param .impure)], value := .code (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 468)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 1), type := (Lean.Expr.const `tobj []), value := (.fvar (⟨(Lean.Name.mkNum `_uniq 465)⟩ : FVarId) #[(.fvar (⟨(Lean.Name.mkNum `_uniq 466)⟩ : FVarId))]) } : LetDecl .impure)
  (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 469)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 2), type := (Lean.Expr.const `tobj []), value := (.fvar (⟨(Lean.Name.mkNum `_uniq 465)⟩ : FVarId) #[(.fvar (⟨(Lean.Name.mkNum `_uniq 468)⟩ : FVarId))]) } : LetDecl .impure)
  (.return (⟨(Lean.Name.mkNum `_uniq 469)⟩ : FVarId)))), inlineAttr? := none } : Decl .impure),
({ name := (`PureVeirTest.Corpus.Examples.Ex.fourAt), levelParams := [], type := (Lean.Expr.const `tobj []), params := #[({ fvarId := (⟨(Lean.Name.mkNum `_uniq 502)⟩ : FVarId), binderName := (`α), type := (Lean.Expr.const `lcErased []), borrow := false } : Param .impure), ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 503)⟩ : FVarId), binderName := (`s), type := (Lean.Expr.const `tobj []), borrow := false } : Param .impure), ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 504)⟩ : FVarId), binderName := (`z), type := (Lean.Expr.const `tobj []), borrow := false } : Param .impure)], value := .code (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 505)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 6), type := (Lean.Expr.const `tobj []), value := (.fap (`PureVeirTest.Corpus.Examples.Ex.fourAt._redArg) #[(.fvar (⟨(Lean.Name.mkNum `_uniq 503)⟩ : FVarId)), (.fvar (⟨(Lean.Name.mkNum `_uniq 504)⟩ : FVarId))]) } : LetDecl .impure)
  (.return (⟨(Lean.Name.mkNum `_uniq 505)⟩ : FVarId))), inlineAttr? := none } : Decl .impure),
({ name := (`PureVeirTest.Corpus.Examples.Ex.fourAt._redArg), levelParams := [], type := (Lean.Expr.const `tobj []), params := #[({ fvarId := (⟨(Lean.Name.mkNum `_uniq 494)⟩ : FVarId), binderName := (`s), type := (Lean.Expr.const `tobj []), borrow := false } : Param .impure), ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 495)⟩ : FVarId), binderName := (`z), type := (Lean.Expr.const `tobj []), borrow := false } : Param .impure)], value := .code (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 500)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 4), type := (Lean.Expr.const `tobj []), value := (.fap (`PureVeirTest.Corpus.Examples.Ex.twiceAt._redArg) #[(.fvar (⟨(Lean.Name.mkNum `_uniq 494)⟩ : FVarId)), (.fvar (⟨(Lean.Name.mkNum `_uniq 495)⟩ : FVarId))]) } : LetDecl .impure)
  (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 501)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 5), type := (Lean.Expr.const `tobj []), value := (.fap (`PureVeirTest.Corpus.Examples.Ex.twiceAt._redArg) #[(.fvar (⟨(Lean.Name.mkNum `_uniq 494)⟩ : FVarId)), (.fvar (⟨(Lean.Name.mkNum `_uniq 500)⟩ : FVarId))]) } : LetDecl .impure)
  (.return (⟨(Lean.Name.mkNum `_uniq 501)⟩ : FVarId)))), inlineAttr? := none } : Decl .impure),
({ name := (`PureVeirTest.Corpus.Examples.R_fourAt._lam_0), levelParams := [], type := (Lean.Expr.const `tobj []), params := #[({ fvarId := (⟨(Lean.Name.mkNum `_uniq 516)⟩ : FVarId), binderName := (`n), type := (Lean.Expr.const `tobj []), borrow := false } : Param .impure)], value := .code (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 517)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 7), type := (Lean.Expr.const `tagged []), value := (.lit (.nat 1)) } : LetDecl .impure)
  (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 518)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 8), type := (Lean.Expr.const `tobj []), value := (.fap (`Nat.add) #[(.fvar (⟨(Lean.Name.mkNum `_uniq 516)⟩ : FVarId)), (.fvar (⟨(Lean.Name.mkNum `_uniq 517)⟩ : FVarId))]) } : LetDecl .impure)
  (.return (⟨(Lean.Name.mkNum `_uniq 518)⟩ : FVarId)))), inlineAttr? := none } : Decl .impure),
({ name := (`PureVeirTest.Corpus.Examples.R_fourAt), levelParams := [], type := (Lean.Expr.const `tobj []), params := #[], value := .code (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 515)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 6), type := (Lean.Expr.const `tobj []), value := (.fap (`PureVeirTest.Corpus.Examples.R_fourAt._closed_1) #[]) } : LetDecl .impure)
  (.return (⟨(Lean.Name.mkNum `_uniq 515)⟩ : FVarId))), inlineAttr? := none } : Decl .impure),
({ name := (`PureVeirTest.Corpus.Examples.R_fourAt._closed_0), levelParams := [], type := (Lean.Expr.const `obj []), params := #[], value := .code (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 519)⟩ : FVarId), binderName := (Lean.Name.mkNum `_f 9), type := (Lean.Expr.const `obj []), value := (.pap (`PureVeirTest.Corpus.Examples.R_fourAt._lam_0) #[]) } : LetDecl .impure)
  (.return (⟨(Lean.Name.mkNum `_uniq 519)⟩ : FVarId))), inlineAttr? := none } : Decl .impure),
({ name := (`PureVeirTest.Corpus.Examples.R_fourAt._closed_1), levelParams := [], type := (Lean.Expr.const `tobj []), params := #[], value := .code (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 520)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 10), type := (Lean.Expr.const `tagged []), value := (.lit (.nat 0)) } : LetDecl .impure)
  (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 521)⟩ : FVarId), binderName := (Lean.Name.mkNum `_f 11), type := (Lean.Expr.const `obj []), value := (.fap (`PureVeirTest.Corpus.Examples.R_fourAt._closed_0) #[]) } : LetDecl .impure)
  (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 522)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 12), type := (Lean.Expr.const `tobj []), value := (.fap (`PureVeirTest.Corpus.Examples.Ex.fourAt._redArg) #[(.fvar (⟨(Lean.Name.mkNum `_uniq 521)⟩ : FVarId)), (.fvar (⟨(Lean.Name.mkNum `_uniq 520)⟩ : FVarId))]) } : LetDecl .impure)
  (.return (⟨(Lean.Name.mkNum `_uniq 522)⟩ : FVarId))))), inlineAttr? := none } : Decl .impure)]

def rootFour : Name := `PureVeirTest.Corpus.Examples.R_fourAt

#eval progCheckP rootFour dsFour 1000
#eval (emittedP dsFour rootFour, primsOf dsFour rootFour, (compiledP dsFour rootFour).clos)

def fourNs : List Name := [`PureVeirTest.Corpus.Examples.Ex.twiceAt._redArg,
  `PureVeirTest.Corpus.Examples.Ex.fourAt._redArg, `PureVeirTest.Corpus.Examples.R_fourAt._lam_0,
  `PureVeirTest.Corpus.Examples.R_fourAt, `PureVeirTest.Corpus.Examples.R_fourAt._closed_0,
  `PureVeirTest.Corpus.Examples.R_fourAt._closed_1]
def fourCs : List Name := [`PureVeirTest.Corpus.Examples.R_fourAt._lam_0]
def fourPs : List Name := [``Nat.add]

/-- info: (true, true, true) -/
#guard_msgs in
#eval (emittedP dsFour rootFour == fourNs, primsOf dsFour rootFour == fourPs,
  (compiledP dsFour rootFour).clos.map (·.2) == fourCs)

theorem four_frag : InFragment (rtOfP dsFour (compiledP dsFour rootFour).widths) (IProg.ofDeclsP dsFour)
    dsFour = true := by decide +kernel
theorem four_src : srcProgB dsFour = true := by decide +kernel
theorem four_names : namesP2 dsFour = true := by decide +kernel
theorem four_clos : closB dsFour fourCs = true := by decide +kernel
theorem four_ar : arB dsFour = true := by decide +kernel
theorem four_eval : evalDecl (IProg.ofDeclsP dsFour) 1000 rootFour = .ok (.num 4) := by rfl

/-- info: "shapesB true, pg_alloc external true, nextBase < 2^64 true, emitted builtins = primLit true" -/
#guard_msgs in
#eval checkAllP (compiledP dsFour rootFour) (fns2P (IProg.ofDeclsP dsFour) dsFour fourNs fourCs fourPs)
  (tyOf2P (fns2P (IProg.ofDeclsP dsFour) dsFour fourNs fourCs fourPs)) (2 ^ 20)

/-- info: "funcShapedA pg_apply_1 = true" -/
#guard_msgs in
#eval checkApply (compiledP dsFour rootFour)

open PureVeirTest.VeirCheck in
/-- `R_fourAt` (a closure of `R_fourAt._lam_0`, which calls `Nat.add`, applied by `pg_apply_1`)
    on the module environment of a parsed module, through `pure_veir_correct2SP`: every
    program-side hypothesis discharged in the kernel, `RuntimeSpec ps` by `runtimeSpec`; the
    hypotheses left are the checks that `checkAllP` and `checkApply` evaluate. -/
theorem fourS_correct {ctx : WfIRContext OpCode} {mop : OperationPtr} (l : Nat)
    (hb : (MemoryState.ofModule (moduleEnv ctx mop) l).nextBase < 2 ^ 64)
    (hsh : shapesB (moduleEnv ctx mop) Tm (tyOf2P (fns2P (IProg.ofDeclsP dsFour) dsFour fourNs fourCs fourPs))
      (fns2P (IProg.ofDeclsP dsFour) dsFour fourNs fourCs fourPs) = true)
    (hshA : funcShapedA (moduleEnv ctx mop) Tm tyPtrAll applyFnLit
      (vmList (moduleEnv ctx mop) applyFnLit) (ptrList (moduleEnv ctx mop) applyFnLit) = true)
    (hpa : ((moduleEnv ctx mop).functions[sym "pg_alloc"]?).isNone = true) :
    (∀ k, OkOrFail (knotCall2S Tm (fns2P (IProg.ofDeclsP dsFour) dsFour fourNs fourCs fourPs) k
        (sym (mangle (nameStr rootFour))) #[] (MemoryState.ofModule (moduleEnv ctx mop) l))
      fun r => Extends (MemoryState.ofModule (moduleEnv ctx mop) l) r.1 ∧ HeapInv r.1 ∧
        ∃ rv, r.2 = #[rv] ∧ Rv (rtOfP dsFour (compiledP dsFour rootFour).widths) r.1 .obj (.num 4) rv) ∧
    (∀ k r, knotCall2S Tm (fns2P (IProg.ofDeclsP dsFour) dsFour fourNs fourCs fourPs) k
        (sym (mangle (nameStr rootFour))) #[] (MemoryState.ofModule (moduleEnv ctx mop) l) = .ok r →
      interpretSym (moduleEnv ctx mop) (sym (mangle (nameStr rootFour))) #[]
        (MemoryState.ofModule (moduleEnv ctx mop) l) = .ok r ∧
      Extends (MemoryState.ofModule (moduleEnv ctx mop) l) r.1 ∧ HeapInv r.1 ∧
      ∃ rv, r.2 = #[rv] ∧ Rv (rtOfP dsFour (compiledP dsFour rootFour).widths) r.1 .obj (.num 4) rv) :=
  pure_veir_correct2SP (platformSpec (by decide)) four_frag four_src four_names four_clos four_ar tm_ptr tm_int hsh
    hshA (alloc_moduleEnv hpa) (ofModule_ok _ l hb).1 (d := dsFour[5]) ⟨rfl, ⟨_, rfl⟩, rfl, rfl⟩
    four_eval

/-! ## Join points: `VeirFeat.f_jp` (the control-flow simulation join-point example)

`jps a b := let x := if a < b then a + 1 else b * 2; let y := if x % 3 == 0 then x / 3 else x + 7;
x + y`, called on three pairs; the body has two join points and calls `Nat.decLt`, `Nat.add`,
`Nat.mul`, `Nat.mod`, `Nat.decEq`, `Nat.div`. -/

def dsJp : List (Decl .impure) :=
[({ name := (`PureVeirTest.VeirFeat.f_jp), levelParams := [], type := (Lean.Expr.const `tobj []), params := #[], value := .code (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 397)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 22), type := (Lean.Expr.const `tobj []), value := (.fap (`PureVeirTest.VeirFeat.f_jp._closed_5) #[]) } : LetDecl .impure)
  (.return (⟨(Lean.Name.mkNum `_uniq 397)⟩ : FVarId))), inlineAttr? := none } : Decl .impure),
({ name := (`PureVeirTest.VeirFeat.f_jp._closed_5), levelParams := [], type := (Lean.Expr.const `tobj []), params := #[], value := .code (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 419)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 43), type := (Lean.Expr.const `tobj []), value := (.fap (`PureVeirTest.VeirFeat.f_jp._closed_4) #[]) } : LetDecl .impure)
  (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 420)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 44), type := (Lean.Expr.const `tobj []), value := (.fap (`PureVeirTest.VeirFeat.f_jp._closed_0) #[]) } : LetDecl .impure)
  (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 421)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 45), type := (Lean.Expr.const `obj []), value := (.ctor ({ name := (`List.cons), cidx := 1, size := 2, usize := 0, ssize := 0 } : CtorInfo) #[(.fvar (⟨(Lean.Name.mkNum `_uniq 420)⟩ : FVarId)), (.fvar (⟨(Lean.Name.mkNum `_uniq 419)⟩ : FVarId))]) } : LetDecl .impure)
  (.return (⟨(Lean.Name.mkNum `_uniq 421)⟩ : FVarId))))), inlineAttr? := none } : Decl .impure),
({ name := (`PureVeirTest.VeirFeat.f_jp._closed_0), levelParams := [], type := (Lean.Expr.const `tobj []), params := #[], value := .code (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 404)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 28), type := (Lean.Expr.const `tagged []), value := (.lit (.nat 5)) } : LetDecl .impure)
  (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 405)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 29), type := (Lean.Expr.const `tagged []), value := (.lit (.nat 1)) } : LetDecl .impure)
  (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 406)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 30), type := (Lean.Expr.const `tobj []), value := (.fap (`PureVeirTest.VeirFeat.jps) #[(.fvar (⟨(Lean.Name.mkNum `_uniq 405)⟩ : FVarId)), (.fvar (⟨(Lean.Name.mkNum `_uniq 404)⟩ : FVarId))]) } : LetDecl .impure)
  (.return (⟨(Lean.Name.mkNum `_uniq 406)⟩ : FVarId))))), inlineAttr? := none } : Decl .impure),
({ name := (`PureVeirTest.VeirFeat.f_jp._closed_3), levelParams := [], type := (Lean.Expr.const `tobj []), params := #[], value := .code (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 413)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 37), type := (Lean.Expr.const `tagged []), value := (.ctor ({ name := (`List.nil), cidx := 0, size := 0, usize := 0, ssize := 0 } : CtorInfo) #[]) } : LetDecl .impure)
  (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 414)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 38), type := (Lean.Expr.const `tobj []), value := (.fap (`PureVeirTest.VeirFeat.f_jp._closed_2) #[]) } : LetDecl .impure)
  (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 415)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 39), type := (Lean.Expr.const `obj []), value := (.ctor ({ name := (`List.cons), cidx := 1, size := 2, usize := 0, ssize := 0 } : CtorInfo) #[(.fvar (⟨(Lean.Name.mkNum `_uniq 414)⟩ : FVarId)), (.fvar (⟨(Lean.Name.mkNum `_uniq 413)⟩ : FVarId))]) } : LetDecl .impure)
  (.return (⟨(Lean.Name.mkNum `_uniq 415)⟩ : FVarId))))), inlineAttr? := none } : Decl .impure),
({ name := (`PureVeirTest.VeirFeat.f_jp._closed_2), levelParams := [], type := (Lean.Expr.const `tobj []), params := #[], value := .code (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 410)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 34), type := (Lean.Expr.const `tagged []), value := (.lit (.nat 4)) } : LetDecl .impure)
  (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 411)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 35), type := (Lean.Expr.const `tagged []), value := (.lit (.nat 4)) } : LetDecl .impure)
  (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 412)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 36), type := (Lean.Expr.const `tobj []), value := (.fap (`PureVeirTest.VeirFeat.jps) #[(.fvar (⟨(Lean.Name.mkNum `_uniq 411)⟩ : FVarId)), (.fvar (⟨(Lean.Name.mkNum `_uniq 411)⟩ : FVarId))]) } : LetDecl .impure)
  (.return (⟨(Lean.Name.mkNum `_uniq 412)⟩ : FVarId))))), inlineAttr? := none } : Decl .impure),
({ name := (`PureVeirTest.VeirFeat.f_jp._closed_4), levelParams := [], type := (Lean.Expr.const `tobj []), params := #[], value := .code (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 416)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 40), type := (Lean.Expr.const `tobj []), value := (.fap (`PureVeirTest.VeirFeat.f_jp._closed_3) #[]) } : LetDecl .impure)
  (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 417)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 41), type := (Lean.Expr.const `tobj []), value := (.fap (`PureVeirTest.VeirFeat.f_jp._closed_1) #[]) } : LetDecl .impure)
  (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 418)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 42), type := (Lean.Expr.const `obj []), value := (.ctor ({ name := (`List.cons), cidx := 1, size := 2, usize := 0, ssize := 0 } : CtorInfo) #[(.fvar (⟨(Lean.Name.mkNum `_uniq 417)⟩ : FVarId)), (.fvar (⟨(Lean.Name.mkNum `_uniq 416)⟩ : FVarId))]) } : LetDecl .impure)
  (.return (⟨(Lean.Name.mkNum `_uniq 418)⟩ : FVarId))))), inlineAttr? := none } : Decl .impure),
({ name := (`PureVeirTest.VeirFeat.jps), levelParams := [], type := (Lean.Expr.const `tobj []), params := #[({ fvarId := (⟨(Lean.Name.mkNum `_uniq 131)⟩ : FVarId), binderName := (`a), type := (Lean.Expr.const `tobj []), borrow := false } : Param .impure), ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 132)⟩ : FVarId), binderName := (`b), type := (Lean.Expr.const `tobj []), borrow := false } : Param .impure)], value := .code (.jp (FunDecl.mk (⟨(Lean.Name.mkNum `_uniq 269)⟩ : FVarId) (Lean.Name.mkNum `_jp 52) #[({ fvarId := (⟨(Lean.Name.mkNum `_uniq 195)⟩ : FVarId), binderName := (Lean.Name.mkNum `_y 17), type := (Lean.Expr.const `tobj []), borrow := false } : Param .impure)] (Lean.Expr.const `tobj [])
  (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 230)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 24), type := (Lean.Expr.const `tagged []), value := (.lit (.nat 3)) } : LetDecl .impure)
  (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 285)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 64), type := (Lean.Expr.const `tobj []), value := (.fap (`Nat.mod) #[(.fvar (⟨(Lean.Name.mkNum `_uniq 195)⟩ : FVarId)), (.fvar (⟨(Lean.Name.mkNum `_uniq 230)⟩ : FVarId))]) } : LetDecl .impure)
  (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 234)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 28), type := (Lean.Expr.const `tagged []), value := (.lit (.nat 0)) } : LetDecl .impure)
  (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 371)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 124), type := (Lean.Expr.const `UInt8 []), value := (.fap (`Nat.decEq) #[(.fvar (⟨(Lean.Name.mkNum `_uniq 285)⟩ : FVarId)), (.fvar (⟨(Lean.Name.mkNum `_uniq 234)⟩ : FVarId))]) } : LetDecl .impure)
  (.cases (.mk (`UInt8) (Lean.Expr.const `tobj []) (⟨(Lean.Name.mkNum `_uniq 371)⟩ : FVarId) #[(.ctorAlt ({ name := (`Bool.false), cidx := 0, size := 0, usize := 0, ssize := 0 } : CtorInfo)
  (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 245)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 38), type := (Lean.Expr.const `tagged []), value := (.lit (.nat 7)) } : LetDecl .impure)
  (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 322)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 89), type := (Lean.Expr.const `tobj []), value := (.fap (`Nat.add) #[(.fvar (⟨(Lean.Name.mkNum `_uniq 195)⟩ : FVarId)), (.fvar (⟨(Lean.Name.mkNum `_uniq 245)⟩ : FVarId))]) } : LetDecl .impure)
  (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 325)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 92), type := (Lean.Expr.const `tobj []), value := (.fap (`Nat.add) #[(.fvar (⟨(Lean.Name.mkNum `_uniq 195)⟩ : FVarId)), (.fvar (⟨(Lean.Name.mkNum `_uniq 322)⟩ : FVarId))]) } : LetDecl .impure)
  (.return (⟨(Lean.Name.mkNum `_uniq 325)⟩ : FVarId)))))), (.ctorAlt ({ name := (`Bool.true), cidx := 1, size := 0, usize := 0, ssize := 0 } : CtorInfo)
  (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 333)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 98), type := (Lean.Expr.const `tobj []), value := (.fap (`Nat.div) #[(.fvar (⟨(Lean.Name.mkNum `_uniq 195)⟩ : FVarId)), (.fvar (⟨(Lean.Name.mkNum `_uniq 230)⟩ : FVarId))]) } : LetDecl .impure)
  (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 340)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 101), type := (Lean.Expr.const `tobj []), value := (.fap (`Nat.add) #[(.fvar (⟨(Lean.Name.mkNum `_uniq 195)⟩ : FVarId)), (.fvar (⟨(Lean.Name.mkNum `_uniq 333)⟩ : FVarId))]) } : LetDecl .impure)
  (.return (⟨(Lean.Name.mkNum `_uniq 340)⟩ : FVarId)))))])))))))
  (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 148)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 1), type := (Lean.Expr.const `UInt8 []), value := (.fap (`Nat.decLt) #[(.fvar (⟨(Lean.Name.mkNum `_uniq 131)⟩ : FVarId)), (.fvar (⟨(Lean.Name.mkNum `_uniq 132)⟩ : FVarId))]) } : LetDecl .impure)
  (.cases (.mk (`UInt8) (Lean.Expr.const `tobj []) (⟨(Lean.Name.mkNum `_uniq 148)⟩ : FVarId) #[(.ctorAlt ({ name := (`Bool.false), cidx := 0, size := 0, usize := 0, ssize := 0 } : CtorInfo)
  (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 172)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 6), type := (Lean.Expr.const `tagged []), value := (.lit (.nat 2)) } : LetDecl .impure)
  (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 349)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 108), type := (Lean.Expr.const `tobj []), value := (.fap (`Nat.mul) #[(.fvar (⟨(Lean.Name.mkNum `_uniq 132)⟩ : FVarId)), (.fvar (⟨(Lean.Name.mkNum `_uniq 172)⟩ : FVarId))]) } : LetDecl .impure)
  (.jmp (⟨(Lean.Name.mkNum `_uniq 269)⟩ : FVarId) #[(.fvar (⟨(Lean.Name.mkNum `_uniq 349)⟩ : FVarId))])))), (.ctorAlt ({ name := (`Bool.true), cidx := 1, size := 0, usize := 0, ssize := 0 } : CtorInfo)
  (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 191)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 13), type := (Lean.Expr.const `tagged []), value := (.lit (.nat 1)) } : LetDecl .impure)
  (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 364)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 117), type := (Lean.Expr.const `tobj []), value := (.fap (`Nat.add) #[(.fvar (⟨(Lean.Name.mkNum `_uniq 131)⟩ : FVarId)), (.fvar (⟨(Lean.Name.mkNum `_uniq 191)⟩ : FVarId))]) } : LetDecl .impure)
  (.jmp (⟨(Lean.Name.mkNum `_uniq 269)⟩ : FVarId) #[(.fvar (⟨(Lean.Name.mkNum `_uniq 364)⟩ : FVarId))]))))])))), inlineAttr? := none } : Decl .impure),
({ name := (`PureVeirTest.VeirFeat.f_jp._closed_1), levelParams := [], type := (Lean.Expr.const `tobj []), params := #[], value := .code (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 407)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 31), type := (Lean.Expr.const `tagged []), value := (.lit (.nat 2)) } : LetDecl .impure)
  (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 408)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 32), type := (Lean.Expr.const `tagged []), value := (.lit (.nat 9)) } : LetDecl .impure)
  (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 409)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 33), type := (Lean.Expr.const `tobj []), value := (.fap (`PureVeirTest.VeirFeat.jps) #[(.fvar (⟨(Lean.Name.mkNum `_uniq 408)⟩ : FVarId)), (.fvar (⟨(Lean.Name.mkNum `_uniq 407)⟩ : FVarId))]) } : LetDecl .impure)
  (.return (⟨(Lean.Name.mkNum `_uniq 409)⟩ : FVarId))))), inlineAttr? := none } : Decl .impure)]

def rootJp : Name := `PureVeirTest.VeirFeat.f_jp

#eval progCheckP rootJp dsJp 1000
#eval (emittedP dsJp rootJp, primsOf dsJp rootJp, dsJp.findIdx? (·.name == rootJp))

def jpNs : List Name := [`PureVeirTest.VeirFeat.f_jp, `PureVeirTest.VeirFeat.f_jp._closed_5,
  `PureVeirTest.VeirFeat.f_jp._closed_0, `PureVeirTest.VeirFeat.f_jp._closed_3,
  `PureVeirTest.VeirFeat.f_jp._closed_2, `PureVeirTest.VeirFeat.f_jp._closed_4,
  `PureVeirTest.VeirFeat.jps, `PureVeirTest.VeirFeat.f_jp._closed_1]
def jpPs : List Name := [``Nat.decEq, ``Nat.decLt, ``Nat.add, ``Nat.mul, ``Nat.div, ``Nat.mod]

/-- info: (true, true) -/
#guard_msgs in
#eval (emittedP dsJp rootJp == jpNs, primsOf dsJp rootJp == jpPs)

def ciCons : CtorInfo := { name := ``List.cons, cidx := 1, size := 2, usize := 0, ssize := 0 }
def ciNil : CtorInfo := { name := ``List.nil, cidx := 0, size := 0, usize := 0, ssize := 0 }

/-- `[jps 1 5, jps 9 2, jps 4 4] = [11, 15, 23]`. -/
def jpVal : IVal :=
  .ctor ciCons [.num 11, .ctor ciCons [.num 15, .ctor ciCons [.num 23, .ctor ciNil [] []] []] []] []

theorem jp_frag : InFragment (rtOfP dsJp (compiledP dsJp rootJp).widths) (IProg.ofDeclsP dsJp)
    dsJp = true := by decide +kernel
theorem jp_src : srcProgB dsJp = true := by decide +kernel
theorem jp_names : namesP dsJp = true := by decide +kernel
theorem jp_ar : arB dsJp = true := by decide +kernel
theorem jp_eval : evalDecl (IProg.ofDeclsP dsJp) 1000 rootJp = .ok jpVal := by rfl

/-- info: "shapesB true, pg_alloc external true, nextBase < 2^64 true, emitted builtins = primLit true" -/
#guard_msgs in
#eval checkAllP (compiledP dsJp rootJp) (fnsP (IProg.ofDeclsP dsJp) dsJp jpNs jpPs)
  (tyOfP (fnsP (IProg.ofDeclsP dsJp) dsJp jpNs jpPs)) (2 ^ 20)

open PureVeirTest.VeirCheck in
/-- `f_jp` (join points, six builtins) on the module environment of a parsed module, through
    `pure_veir_correctSP`. -/
theorem jpS_correct {ctx : WfIRContext OpCode} {mop : OperationPtr} (l : Nat)
    (hb : (MemoryState.ofModule (moduleEnv ctx mop) l).nextBase < 2 ^ 64)
    (hsh : shapesB (moduleEnv ctx mop) Tm (tyOfP (fnsP (IProg.ofDeclsP dsJp) dsJp jpNs jpPs))
      (fnsP (IProg.ofDeclsP dsJp) dsJp jpNs jpPs) = true)
    (hpa : ((moduleEnv ctx mop).functions[sym "pg_alloc"]?).isNone = true) :
    (∀ k, OkOrFail (knotCallS Tm (fnsP (IProg.ofDeclsP dsJp) dsJp jpNs jpPs) k
        (sym (mangle (nameStr rootJp))) #[] (MemoryState.ofModule (moduleEnv ctx mop) l))
      fun r => Extends (MemoryState.ofModule (moduleEnv ctx mop) l) r.1 ∧ HeapInv r.1 ∧
        ∃ rv, r.2 = #[rv] ∧ Rv (rtOfP dsJp (compiledP dsJp rootJp).widths) r.1 .obj jpVal rv) ∧
    (∀ k r, knotCallS Tm (fnsP (IProg.ofDeclsP dsJp) dsJp jpNs jpPs) k
        (sym (mangle (nameStr rootJp))) #[] (MemoryState.ofModule (moduleEnv ctx mop) l) = .ok r →
      interpretSym (moduleEnv ctx mop) (sym (mangle (nameStr rootJp))) #[]
        (MemoryState.ofModule (moduleEnv ctx mop) l) = .ok r ∧
      Extends (MemoryState.ofModule (moduleEnv ctx mop) l) r.1 ∧ HeapInv r.1 ∧
      ∃ rv, r.2 = #[rv] ∧ Rv (rtOfP dsJp (compiledP dsJp rootJp).widths) r.1 .obj jpVal rv) :=
  pure_veir_correctSP (platformSpec (by decide)) jp_frag jp_src jp_names jp_ar tm_ptr tm_int hsh
    (alloc_moduleEnv hpa) (ofModule_ok _ l hb).1 (d := dsJp[0]) ⟨rfl, ⟨_, rfl⟩, rfl, rfl⟩ jp_eval

end PureVeirTest.PrimNonVacuity

/-! The platform field of `RuntimeSpec ps` for programs with `USize` builtins: the width of
`USize` in the compiled λpure semantics, `System.Platform.numBits`, is opaque in the kernel; on
this platform it evaluates to 64. -/
#guard System.Platform.numBits = 64
