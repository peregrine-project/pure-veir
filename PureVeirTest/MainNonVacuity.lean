import PureVeir.Proof.MainProg
import PureVeir.Proof.LinkShaped
import PureVeirTest.SimNonVacuity
import PureVeirTest.Corpus.CorpusRegress
import PureVeirTest.Corpus.CorpusTests
import PureVeirTest.VeirTranscribe
import PureVeirTest.VeirHarness

/-!
# Non-vacuity of the main theorem

Three programs of the corpus, transcribed by `#veir_transcribe` (the closed λpure program that
`toImpure` produces, every declaration):

* `PureVeirTest.Regress.cases.Cases.isRed_t` (calls: `isRed_t` calls `isRed_t._closed_0`, which
  calls `isRed` on a `UInt8` and `isRed` cases on it);
* `PureVeirTest.Regress.lcnf.More.joinShared_t` (a recursive function: `add` on unary naturals
  calls itself);
* `PureVeirTest.Corpus.Examples.R_isZeroZero` (closures: two `pap`s and an application).

`progCheck` compiles the replayed program and the transcription with `compileProg` and compares
the printed modules and the λpure results (`#guard_msgs`). For each program the program-side
hypotheses of `pure_veir_correct_decls` are discharged by computation in the kernel
(`InFragment`, the link check, arities), the λpure result is a kernel run (`evalDecl … = .ok v`
by `decide`), and the conclusion is instantiated; the hypotheses left are those on VeIR's module
environment (`FuncShaped` of the emitted functions, the external `pg_alloc`) and on the start
memory.
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof Veir Veir.Data

namespace PureVeirTest.MainNonVacuity

open PureVeirTest.SimNonVacuity

set_option maxRecDepth 100000
set_option maxHeartbeats 0

partial def showV : IVal → String
  | .num n => s!"num {n}"
  | .erased => "erased"
  | .ctor i os sc => s!"ctor {i.name} [{", ".intercalate (os.map showV)}] {sc}"
  | .pap f us => s!"pap {f} [{", ".intercalate (us.map showV)}]"
  | _ => "other"

def showR : PureVeir.Res IVal → String
  | .ok v => s!"ok ({showV v})"
  | .stuck => "stuck"
  | .timeout => "timeout"

def progCheck (root : Name) (ds : List (Decl .impure)) (fuel : Nat) : MetaM String := do
  let (decls, env) ← replayImpure root
  let (m, _) ← closeProgram env decls
  let a := match compileProg (progOfMap m) [root] with
    | .ok C => C.module.print | .error e => toString e
  let b := match compileProg (IProg.ofDecls ds) [root] with
    | .ok C => C.module.print | .error e => toString e
  let va := showR (evalDecl (progOfMap m) fuel root)
  let vb := showR (evalDecl (IProg.ofDecls ds) fuel root)
  return s!"{root}: modules {if a == b then "same" else "differ"} ({a.length} characters), " ++
    s!"results {if va == vb then "same" else "differ"} ({vb})"

/-- The compiled program (`default` if the emitter fails, which the checks below exclude). -/
def compiled (ds : List (Decl .impure)) (root : Name) : Compiled :=
  match compileProg (IProg.ofDecls ds) [root] with
  | .ok C => C
  | .error _ => default

/-- The declarations `compileProg` emits (those reachable from the root). -/
def emitted (ds : List (Decl .impure)) (root : Name) : List Name :=
  (ds.filter fun d => ((compiled ds root).module.funcs.map (·.name)).contains (mangle (nameStr d.name))).map
    (·.name)

/-! ## Calls: `Cases.isRed_t` -/

def dsCall : List (Decl .impure) :=
[({ name := (`PureVeirTest.Regress.cases.Cases.isRed_t._closed_0), levelParams := [], type := (Lean.Expr.const `UInt8 []), params := #[], value := .code (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 53)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 3), type := (Lean.Expr.const `UInt8 []), value := (.lit (.uint8 2)) } : LetDecl .impure)
  (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 54)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 4), type := (Lean.Expr.const `UInt8 []), value := (.fap (`PureVeirTest.Regress.cases.Cases.isRed) #[(.fvar (⟨(Lean.Name.mkNum `_uniq 53)⟩ : FVarId))]) } : LetDecl .impure)
  (.return (⟨(Lean.Name.mkNum `_uniq 54)⟩ : FVarId)))), inlineAttr? := none } : Decl .impure),
({ name := (`PureVeirTest.Regress.cases.Cases.isRed_t), levelParams := [], type := (Lean.Expr.const `UInt8 []), params := #[], value := .code (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 52)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 2), type := (Lean.Expr.const `UInt8 []), value := (.fap (`PureVeirTest.Regress.cases.Cases.isRed_t._closed_0) #[]) } : LetDecl .impure)
  (.return (⟨(Lean.Name.mkNum `_uniq 52)⟩ : FVarId))), inlineAttr? := none } : Decl .impure),
({ name := (`PureVeirTest.Regress.cases.Cases.isRed), levelParams := [], type := (Lean.Expr.const `UInt8 []), params := #[({ fvarId := (⟨(Lean.Name.mkNum `_uniq 17)⟩ : FVarId), binderName := (Lean.Name.mkNum `x 1), type := (Lean.Expr.const `UInt8 []), borrow := false } : Param .impure)], value := .code (.cases (.mk (`UInt8) (Lean.Expr.const `UInt8 []) (⟨(Lean.Name.mkNum `_uniq 17)⟩ : FVarId) #[(.ctorAlt ({ name := (`PureVeirTest.Regress.cases.Cases.Color.red), cidx := 0, size := 0, usize := 0, ssize := 0 } : CtorInfo)
  (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 49)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 15), type := (Lean.Expr.const `UInt8 []), value := (.lit (.uint8 1)) } : LetDecl .impure)
  (.return (⟨(Lean.Name.mkNum `_uniq 49)⟩ : FVarId)))), (.default
  (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 50)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 16), type := (Lean.Expr.const `UInt8 []), value := (.lit (.uint8 0)) } : LetDecl .impure)
  (.return (⟨(Lean.Name.mkNum `_uniq 50)⟩ : FVarId))))])), inlineAttr? := none } : Decl .impure)]

def rootCall : Name := `PureVeirTest.Regress.cases.Cases.isRed_t

#eval progCheck rootCall dsCall 100

/-! ## Recursion: `More.joinShared_t` -/

def dsRec : List (Decl .impure) :=
[({ name := (`PureVeirTest.Regress.lcnf.More.n1._closed_0), levelParams := [], type := (Lean.Expr.const `tobj []), params := #[], value := .code (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 276)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 3), type := (Lean.Expr.const `tagged []), value := (.ctor ({ name := (`PureVeirTest.Regress.lcnf.More.LN.z), cidx := 0, size := 0, usize := 0, ssize := 0 } : CtorInfo) #[]) } : LetDecl .impure)
  (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 277)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 4), type := (Lean.Expr.const `obj []), value := (.ctor ({ name := (`PureVeirTest.Regress.lcnf.More.LN.s), cidx := 1, size := 1, usize := 0, ssize := 0 } : CtorInfo) #[(.fvar (⟨(Lean.Name.mkNum `_uniq 276)⟩ : FVarId))]) } : LetDecl .impure)
  (.return (⟨(Lean.Name.mkNum `_uniq 277)⟩ : FVarId)))), inlineAttr? := none } : Decl .impure),
({ name := (`PureVeirTest.Regress.lcnf.More.joinShared_t), levelParams := [], type := (Lean.Expr.const `tobj []), params := #[], value := .code (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 360)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 3), type := (Lean.Expr.const `tobj []), value := (.fap (`PureVeirTest.Regress.lcnf.More.joinShared_t._closed_0) #[]) } : LetDecl .impure)
  (.return (⟨(Lean.Name.mkNum `_uniq 360)⟩ : FVarId))), inlineAttr? := none } : Decl .impure),
({ name := (`PureVeirTest.Regress.lcnf.More.n1), levelParams := [], type := (Lean.Expr.const `tobj []), params := #[], value := .code (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 275)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 2), type := (Lean.Expr.const `tobj []), value := (.fap (`PureVeirTest.Regress.lcnf.More.n1._closed_0) #[]) } : LetDecl .impure)
  (.return (⟨(Lean.Name.mkNum `_uniq 275)⟩ : FVarId))), inlineAttr? := none } : Decl .impure),
({ name := (`PureVeirTest.Regress.lcnf.More.add), levelParams := [], type := (Lean.Expr.const `tobj []), params := #[({ fvarId := (⟨(Lean.Name.mkNum `_uniq 235)⟩ : FVarId), binderName := (Lean.Name.mkNum `x 1), type := (Lean.Expr.const `tobj []), borrow := false } : Param .impure), ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 236)⟩ : FVarId), binderName := (Lean.Name.mkNum `x 2), type := (Lean.Expr.const `tobj []), borrow := false } : Param .impure)], value := .code (.cases (.mk (`tobj) (Lean.Expr.const `tobj []) (⟨(Lean.Name.mkNum `_uniq 235)⟩ : FVarId) #[(.ctorAlt ({ name := (`PureVeirTest.Regress.lcnf.More.LN.z), cidx := 0, size := 0, usize := 0, ssize := 0 } : CtorInfo)
  (.return (⟨(Lean.Name.mkNum `_uniq 236)⟩ : FVarId))), (.ctorAlt ({ name := (`PureVeirTest.Regress.lcnf.More.LN.s), cidx := 1, size := 1, usize := 0, ssize := 0 } : CtorInfo)
  (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 268)⟩ : FVarId), binderName := (Lean.Name.mkNum `n 10), type := (Lean.Expr.const `tobj []), value := (.oproj 0 (⟨(Lean.Name.mkNum `_uniq 235)⟩ : FVarId)) } : LetDecl .impure)
  (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 272)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 14), type := (Lean.Expr.const `tobj []), value := (.fap (`PureVeirTest.Regress.lcnf.More.add) #[(.fvar (⟨(Lean.Name.mkNum `_uniq 268)⟩ : FVarId)), (.fvar (⟨(Lean.Name.mkNum `_uniq 236)⟩ : FVarId))]) } : LetDecl .impure)
  (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 273)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 15), type := (Lean.Expr.const `obj []), value := (.ctor ({ name := (`PureVeirTest.Regress.lcnf.More.LN.s), cidx := 1, size := 1, usize := 0, ssize := 0 } : CtorInfo) #[(.fvar (⟨(Lean.Name.mkNum `_uniq 272)⟩ : FVarId))]) } : LetDecl .impure)
  (.return (⟨(Lean.Name.mkNum `_uniq 273)⟩ : FVarId))))))])), inlineAttr? := none } : Decl .impure),
({ name := (`PureVeirTest.Regress.lcnf.More.joinShared_t._closed_0), levelParams := [], type := (Lean.Expr.const `tobj []), params := #[], value := .code (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 361)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 4), type := (Lean.Expr.const `tobj []), value := (.fap (`PureVeirTest.Regress.lcnf.More.n1) #[]) } : LetDecl .impure)
  (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 362)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 5), type := (Lean.Expr.const `UInt8 []), value := (.lit (.uint8 1)) } : LetDecl .impure)
  (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 363)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 6), type := (Lean.Expr.const `UInt8 []), value := (.lit (.uint8 1)) } : LetDecl .impure)
  (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 364)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 7), type := (Lean.Expr.const `tobj []), value := (.fap (`PureVeirTest.Regress.lcnf.More.joinShared) #[(.fvar (⟨(Lean.Name.mkNum `_uniq 363)⟩ : FVarId)), (.fvar (⟨(Lean.Name.mkNum `_uniq 363)⟩ : FVarId)), (.fvar (⟨(Lean.Name.mkNum `_uniq 361)⟩ : FVarId))]) } : LetDecl .impure)
  (.return (⟨(Lean.Name.mkNum `_uniq 364)⟩ : FVarId)))))), inlineAttr? := none } : Decl .impure),
({ name := (`PureVeirTest.Regress.lcnf.More.joinShared), levelParams := [], type := (Lean.Expr.const `tobj []), params := #[({ fvarId := (⟨(Lean.Name.mkNum `_uniq 292)⟩ : FVarId), binderName := (`a), type := (Lean.Expr.const `UInt8 []), borrow := false } : Param .impure), ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 293)⟩ : FVarId), binderName := (`b), type := (Lean.Expr.const `UInt8 []), borrow := false } : Param .impure), ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 294)⟩ : FVarId), binderName := (`n), type := (Lean.Expr.const `tobj []), borrow := false } : Param .impure)], value := .code (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 296)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 1), type := (Lean.Expr.const `tobj []), value := (.fap (`PureVeirTest.Regress.lcnf.More.n1) #[]) } : LetDecl .impure)
  (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 297)⟩ : FVarId), binderName := (`k), type := (Lean.Expr.const `tobj []), value := (.fap (`PureVeirTest.Regress.lcnf.More.add) #[(.fvar (⟨(Lean.Name.mkNum `_uniq 294)⟩ : FVarId)), (.fvar (⟨(Lean.Name.mkNum `_uniq 296)⟩ : FVarId))]) } : LetDecl .impure)
  (.cases (.mk (`UInt8) (Lean.Expr.const `tobj []) (⟨(Lean.Name.mkNum `_uniq 292)⟩ : FVarId) #[(.ctorAlt ({ name := (`PureVeirTest.Regress.lcnf.More.LB.f), cidx := 0, size := 0, usize := 0, ssize := 0 } : CtorInfo)
  (.return (⟨(Lean.Name.mkNum `_uniq 297)⟩ : FVarId))), (.ctorAlt ({ name := (`PureVeirTest.Regress.lcnf.More.LB.t), cidx := 1, size := 0, usize := 0, ssize := 0 } : CtorInfo)
  (.cases (.mk (`UInt8) (Lean.Expr.const `tobj []) (⟨(Lean.Name.mkNum `_uniq 293)⟩ : FVarId) #[(.ctorAlt ({ name := (`PureVeirTest.Regress.lcnf.More.LB.f), cidx := 0, size := 0, usize := 0, ssize := 0 } : CtorInfo)
  (.return (⟨(Lean.Name.mkNum `_uniq 297)⟩ : FVarId))), (.ctorAlt ({ name := (`PureVeirTest.Regress.lcnf.More.LB.t), cidx := 1, size := 0, usize := 0, ssize := 0 } : CtorInfo)
  (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 357)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 30), type := (Lean.Expr.const `tobj []), value := (.fap (`PureVeirTest.Regress.lcnf.More.add) #[(.fvar (⟨(Lean.Name.mkNum `_uniq 297)⟩ : FVarId)), (.fvar (⟨(Lean.Name.mkNum `_uniq 297)⟩ : FVarId))]) } : LetDecl .impure)
  (.return (⟨(Lean.Name.mkNum `_uniq 357)⟩ : FVarId))))])))])))), inlineAttr? := none } : Decl .impure)]

def rootRec : Name := `PureVeirTest.Regress.lcnf.More.joinShared_t

#eval progCheck rootRec dsRec 100

/-! ## Closures: `R_isZeroZero` -/

def dsClo : List (Decl .impure) :=
[({ name := (`PureVeirTest.Corpus.Examples.Ex.isZero._redArg._lam_1), levelParams := [], type := (Lean.Expr.const `tobj []), params := #[({ fvarId := (⟨(Lean.Name.mkNum `_uniq 57)⟩ : FVarId), binderName := (`f), type := (Lean.Expr.const `tobj []), borrow := false } : Param .impure), ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 58)⟩ : FVarId), binderName := (Lean.Name.mkNum `x 6), type := (Lean.Expr.const `tobj []), borrow := false } : Param .impure)], value := .code (.return (⟨(Lean.Name.mkNum `_uniq 57)⟩ : FVarId)), inlineAttr? := none } : Decl .impure),
({ name := (`PureVeirTest.Corpus.Examples.Ex.zero), levelParams := [], type := (Lean.Expr.const `tobj []), params := #[({ fvarId := (⟨(Lean.Name.mkNum `_uniq 81)⟩ : FVarId), binderName := (Lean.Name.mkNum `x 4), type := (Lean.Expr.const `lcErased []), borrow := false } : Param .impure), ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 82)⟩ : FVarId), binderName := (Lean.Name.mkNum `x 5), type := (Lean.Expr.const `tobj []), borrow := false } : Param .impure), ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 83)⟩ : FVarId), binderName := (`z), type := (Lean.Expr.const `tobj []), borrow := false } : Param .impure)], value := .code (.return (⟨(Lean.Name.mkNum `_uniq 83)⟩ : FVarId)), inlineAttr? := none } : Decl .impure),
({ name := (`PureVeirTest.Corpus.Examples.Ex.isZero), levelParams := [], type := (Lean.Expr.const `tobj []), params := #[({ fvarId := (⟨(Lean.Name.mkNum `_uniq 52)⟩ : FVarId), binderName := (`n), type := (Lean.Expr.const `tobj []), borrow := false } : Param .impure), ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 53)⟩ : FVarId), binderName := (`α), type := (Lean.Expr.const `lcErased []), borrow := false } : Param .impure), ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 54)⟩ : FVarId), binderName := (`t), type := (Lean.Expr.const `tobj []), borrow := false } : Param .impure), ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 55)⟩ : FVarId), binderName := (`f), type := (Lean.Expr.const `tobj []), borrow := false } : Param .impure)], value := .code (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 56)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 5), type := (Lean.Expr.const `tobj []), value := (.fap (`PureVeirTest.Corpus.Examples.Ex.isZero._redArg) #[(.fvar (⟨(Lean.Name.mkNum `_uniq 52)⟩ : FVarId)), (.fvar (⟨(Lean.Name.mkNum `_uniq 54)⟩ : FVarId)), (.fvar (⟨(Lean.Name.mkNum `_uniq 55)⟩ : FVarId))]) } : LetDecl .impure)
  (.return (⟨(Lean.Name.mkNum `_uniq 56)⟩ : FVarId))), inlineAttr? := none } : Decl .impure),
({ name := (`PureVeirTest.Corpus.Examples.R_isZeroZero._closed_0), levelParams := [], type := (Lean.Expr.const `tobj []), params := #[], value := .code (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 126)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 5), type := (Lean.Expr.const `UInt8 []), value := (.lit (.uint8 0)) } : LetDecl .impure)
  (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 127)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 6), type := (Lean.Expr.const `UInt8 []), value := (.lit (.uint8 1)) } : LetDecl .impure)
  (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 128)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 7), type := (Lean.Expr.const `tobj []), value := (.fap (`PureVeirTest.Corpus.Examples.Ex.isZeroZero._redArg) #[(.fvar (⟨(Lean.Name.mkNum `_uniq 127)⟩ : FVarId)), (.fvar (⟨(Lean.Name.mkNum `_uniq 126)⟩ : FVarId))]) } : LetDecl .impure)
  (.return (⟨(Lean.Name.mkNum `_uniq 128)⟩ : FVarId))))), inlineAttr? := none } : Decl .impure),
({ name := (`PureVeirTest.Corpus.Examples.Ex.isZeroZero._redArg._lam_0), levelParams := [], type := (Lean.Expr.const `tobj []), params := #[({ fvarId := (⟨(Lean.Name.mkNum `_uniq 118)⟩ : FVarId), binderName := (Lean.Name.mkNum `_y 14), type := (Lean.Expr.const `lcErased []), borrow := false } : Param .impure), ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 119)⟩ : FVarId), binderName := (Lean.Name.mkNum `_y 15), type := (Lean.Expr.const `tobj []), borrow := false } : Param .impure), ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 120)⟩ : FVarId), binderName := (Lean.Name.mkNum `_y 16), type := (Lean.Expr.const `tobj []), borrow := false } : Param .impure)], value := .code (.return (⟨(Lean.Name.mkNum `_uniq 120)⟩ : FVarId)), inlineAttr? := none } : Decl .impure),
({ name := (`PureVeirTest.Corpus.Examples.Ex.isZeroZero._redArg), levelParams := [], type := (Lean.Expr.const `tobj []), params := #[({ fvarId := (⟨(Lean.Name.mkNum `_uniq 101)⟩ : FVarId), binderName := (Lean.Name.mkNum `a 1), type := (Lean.Expr.const `tobj []), borrow := false } : Param .impure), ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 102)⟩ : FVarId), binderName := (Lean.Name.mkNum `a 2), type := (Lean.Expr.const `tobj []), borrow := false } : Param .impure)], value := .code (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 112)⟩ : FVarId), binderName := (Lean.Name.mkNum `_f 9), type := (Lean.Expr.const `tobj []), value := (.fap (`PureVeirTest.Corpus.Examples.Ex.isZeroZero._redArg._closed_0) #[]) } : LetDecl .impure)
  (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 113)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 10), type := (Lean.Expr.const `tobj []), value := (.fap (`PureVeirTest.Corpus.Examples.Ex.isZero._redArg) #[(.fvar (⟨(Lean.Name.mkNum `_uniq 112)⟩ : FVarId)), (.fvar (⟨(Lean.Name.mkNum `_uniq 101)⟩ : FVarId)), (.fvar (⟨(Lean.Name.mkNum `_uniq 102)⟩ : FVarId))]) } : LetDecl .impure)
  (.return (⟨(Lean.Name.mkNum `_uniq 113)⟩ : FVarId)))), inlineAttr? := none } : Decl .impure),
({ name := (`PureVeirTest.Corpus.Examples.Ex.isZeroZero._redArg._closed_0), levelParams := [], type := (Lean.Expr.const `tobj []), params := #[], value := .code (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 121)⟩ : FVarId), binderName := (Lean.Name.mkNum `_f 17), type := (Lean.Expr.const `obj []), value := (.pap (`PureVeirTest.Corpus.Examples.Ex.isZeroZero._redArg._lam_0) #[]) } : LetDecl .impure)
  (.return (⟨(Lean.Name.mkNum `_uniq 121)⟩ : FVarId))), inlineAttr? := none } : Decl .impure),
({ name := (`PureVeirTest.Corpus.Examples.R_isZeroZero), levelParams := [], type := (Lean.Expr.const `UInt8 []), params := #[], value := .code (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 125)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 4), type := (Lean.Expr.const `tobj []), value := (.fap (`PureVeirTest.Corpus.Examples.R_isZeroZero._closed_0) #[]) } : LetDecl .impure)
  (.return (⟨(Lean.Name.mkNum `_uniq 125)⟩ : FVarId))), inlineAttr? := none } : Decl .impure),
({ name := (`PureVeirTest.Corpus.Examples.Ex.isZero._redArg), levelParams := [], type := (Lean.Expr.const `tobj []), params := #[({ fvarId := (⟨(Lean.Name.mkNum `_uniq 39)⟩ : FVarId), binderName := (`n), type := (Lean.Expr.const `tobj []), borrow := false } : Param .impure), ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 41)⟩ : FVarId), binderName := (`t), type := (Lean.Expr.const `tobj []), borrow := false } : Param .impure), ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 42)⟩ : FVarId), binderName := (`f), type := (Lean.Expr.const `tobj []), borrow := false } : Param .impure)], value := .code (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 49)⟩ : FVarId), binderName := (Lean.Name.mkNum `_f 2), type := (Lean.Expr.const `obj []), value := (.pap (`PureVeirTest.Corpus.Examples.Ex.isZero._redArg._lam_1) #[(.fvar (⟨(Lean.Name.mkNum `_uniq 42)⟩ : FVarId))]) } : LetDecl .impure)
  (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 50)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 3), type := (Lean.Expr.const `tobj []), value := (.fvar (⟨(Lean.Name.mkNum `_uniq 39)⟩ : FVarId) #[.erased, (.fvar (⟨(Lean.Name.mkNum `_uniq 49)⟩ : FVarId)), (.fvar (⟨(Lean.Name.mkNum `_uniq 41)⟩ : FVarId))]) } : LetDecl .impure)
  (.return (⟨(Lean.Name.mkNum `_uniq 50)⟩ : FVarId)))), inlineAttr? := none } : Decl .impure),
({ name := (`PureVeirTest.Corpus.Examples.Ex.zero._redArg), levelParams := [], type := (Lean.Expr.const `tobj []), params := #[({ fvarId := (⟨(Lean.Name.mkNum `_uniq 79)⟩ : FVarId), binderName := (`z), type := (Lean.Expr.const `tobj []), borrow := false } : Param .impure)], value := .code (.return (⟨(Lean.Name.mkNum `_uniq 79)⟩ : FVarId)), inlineAttr? := none } : Decl .impure),
({ name := (`PureVeirTest.Corpus.Examples.Ex.isZeroZero), levelParams := [], type := (Lean.Expr.const `tobj []), params := #[({ fvarId := (⟨(Lean.Name.mkNum `_uniq 114)⟩ : FVarId), binderName := (`α), type := (Lean.Expr.const `lcErased []), borrow := false } : Param .impure), ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 115)⟩ : FVarId), binderName := (Lean.Name.mkNum `a 11), type := (Lean.Expr.const `tobj []), borrow := false } : Param .impure), ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 116)⟩ : FVarId), binderName := (Lean.Name.mkNum `a 12), type := (Lean.Expr.const `tobj []), borrow := false } : Param .impure)], value := .code (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 117)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 13), type := (Lean.Expr.const `tobj []), value := (.fap (`PureVeirTest.Corpus.Examples.Ex.isZeroZero._redArg) #[(.fvar (⟨(Lean.Name.mkNum `_uniq 115)⟩ : FVarId)), (.fvar (⟨(Lean.Name.mkNum `_uniq 116)⟩ : FVarId))]) } : LetDecl .impure)
  (.return (⟨(Lean.Name.mkNum `_uniq 117)⟩ : FVarId))), inlineAttr? := none } : Decl .impure)]

def rootClo : Name := `PureVeirTest.Corpus.Examples.R_isZeroZero

#eval progCheck rootClo dsClo 100

def checks (ds : List (Decl .impure)) (root : Name) : String :=
  let C := compiled ds root
  let P := IProg.ofDecls ds
  s!"frag {InFragment (rtOf ds C.widths) P ds}, link {linkB P ds (knotFns C)}, ar {arB ds}, " ++
    s!"per decl {ds.map fun d => declB (rtOf ds C.widths) P d}"

#eval checks dsCall rootCall
#eval checks dsRec rootRec
#eval checks dsClo rootClo

/-! ## Closures: `auto_inline.useAll_t` -/

def dsClo2 : List (Decl .impure) :=
[({ name := (`PureVeirTest.Regress.auto_inline.instLet._closed_0), levelParams := [], type := (Lean.Expr.const `obj []), params := #[], value := .code (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 283)⟩ : FVarId), binderName := (`s), type := (Lean.Expr.const `tobj []), value := (.fap (`PureVeirTest.Regress.auto_inline.instApp._closed_0) #[]) } : LetDecl .impure)
  (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 284)⟩ : FVarId), binderName := (Lean.Name.mkNum `_f 6), type := (Lean.Expr.const `obj []), value := (.pap (`PureVeirTest.Regress.auto_inline.instLet._lam_1) #[(.fvar (⟨(Lean.Name.mkNum `_uniq 283)⟩ : FVarId))]) } : LetDecl .impure)
  (.return (⟨(Lean.Name.mkNum `_uniq 284)⟩ : FVarId)))), inlineAttr? := none } : Decl .impure),
({ name := (`PureVeirTest.Regress.auto_inline.i0._lam_1), levelParams := [], type := (Lean.Expr.const `tobj []), params := #[({ fvarId := (⟨(Lean.Name.mkNum `_uniq 126)⟩ : FVarId), binderName := (`n), type := (Lean.Expr.const `tobj []), borrow := false } : Param .impure)], value := .code (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 127)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 4), type := (Lean.Expr.const `obj []), value := (.ctor ({ name := (`PureVeirTest.Regress.auto_inline.N.s), cidx := 1, size := 1, usize := 0, ssize := 0 } : CtorInfo) #[(.fvar (⟨(Lean.Name.mkNum `_uniq 126)⟩ : FVarId))]) } : LetDecl .impure)
  (.return (⟨(Lean.Name.mkNum `_uniq 127)⟩ : FVarId))), inlineAttr? := none } : Decl .impure),
({ name := (`PureVeirTest.Regress.auto_inline.i1), levelParams := [], type := (Lean.Expr.const `obj []), params := #[], value := .code (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 135)⟩ : FVarId), binderName := (Lean.Name.mkNum `_f 5), type := (Lean.Expr.const `obj []), value := (.fap (`PureVeirTest.Regress.auto_inline.i1._closed_0) #[]) } : LetDecl .impure)
  (.return (⟨(Lean.Name.mkNum `_uniq 135)⟩ : FVarId))), inlineAttr? := none } : Decl .impure),
({ name := (`PureVeirTest.Regress.auto_inline.C0.f), levelParams := [], type := (Lean.Expr.const `tobj []), params := #[({ fvarId := (⟨(Lean.Name.mkNum `_uniq 113)⟩ : FVarId), binderName := (`self), type := (Lean.Expr.const `obj []), borrow := false } : Param .impure), ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 114)⟩ : FVarId), binderName := (Lean.Name.mkNum `a 1), type := (Lean.Expr.const `tobj []), borrow := false } : Param .impure)], value := .code (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 118)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 3), type := (Lean.Expr.const `tobj []), value := (.fvar (⟨(Lean.Name.mkNum `_uniq 113)⟩ : FVarId) #[(.fvar (⟨(Lean.Name.mkNum `_uniq 114)⟩ : FVarId))]) } : LetDecl .impure)
  (.return (⟨(Lean.Name.mkNum `_uniq 118)⟩ : FVarId))), inlineAttr? := none } : Decl .impure),
({ name := (`PureVeirTest.Regress.auto_inline.instLet), levelParams := [], type := (Lean.Expr.const `obj []), params := #[], value := .code (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 277)⟩ : FVarId), binderName := (Lean.Name.mkNum `_f 3), type := (Lean.Expr.const `obj []), value := (.fap (`PureVeirTest.Regress.auto_inline.instLet._closed_0) #[]) } : LetDecl .impure)
  (.return (⟨(Lean.Name.mkNum `_uniq 277)⟩ : FVarId))), inlineAttr? := none } : Decl .impure),
({ name := (`PureVeirTest.Regress.auto_inline.useAll_t), levelParams := [], type := (Lean.Expr.const `tobj []), params := #[], value := .code (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 404)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 2), type := (Lean.Expr.const `tobj []), value := (.fap (`PureVeirTest.Regress.auto_inline.useAll_t._closed_0) #[]) } : LetDecl .impure)
  (.return (⟨(Lean.Name.mkNum `_uniq 404)⟩ : FVarId))), inlineAttr? := none } : Decl .impure),
({ name := (`PureVeirTest.Regress.auto_inline.instApp._closed_0), levelParams := [], type := (Lean.Expr.const `tobj []), params := #[], value := .code (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 253)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 4), type := (Lean.Expr.const `tagged []), value := (.ctor ({ name := (`PureVeirTest.Regress.auto_inline.N.z), cidx := 0, size := 0, usize := 0, ssize := 0 } : CtorInfo) #[]) } : LetDecl .impure)
  (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 254)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 5), type := (Lean.Expr.const `tobj []), value := (.fap (`PureVeirTest.Regress.auto_inline.dbl) #[(.fvar (⟨(Lean.Name.mkNum `_uniq 253)⟩ : FVarId))]) } : LetDecl .impure)
  (.return (⟨(Lean.Name.mkNum `_uniq 254)⟩ : FVarId)))), inlineAttr? := none } : Decl .impure),
({ name := (`PureVeirTest.Regress.auto_inline.instLam), levelParams := [], type := (Lean.Expr.const `obj []), params := #[], value := .code (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 288)⟩ : FVarId), binderName := (Lean.Name.mkNum `_f 2), type := (Lean.Expr.const `obj []), value := (.fap (`PureVeirTest.Regress.auto_inline.instLam._closed_0) #[]) } : LetDecl .impure)
  (.return (⟨(Lean.Name.mkNum `_uniq 288)⟩ : FVarId))), inlineAttr? := none } : Decl .impure),
({ name := (`PureVeirTest.Regress.auto_inline.C1.f), levelParams := [], type := (Lean.Expr.const `tobj []), params := #[({ fvarId := (⟨(Lean.Name.mkNum `_uniq 98)⟩ : FVarId), binderName := (`self), type := (Lean.Expr.const `obj []), borrow := false } : Param .impure), ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 99)⟩ : FVarId), binderName := (Lean.Name.mkNum `a 1), type := (Lean.Expr.const `tobj []), borrow := false } : Param .impure)], value := .code (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 103)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 3), type := (Lean.Expr.const `tobj []), value := (.fvar (⟨(Lean.Name.mkNum `_uniq 98)⟩ : FVarId) #[(.fvar (⟨(Lean.Name.mkNum `_uniq 99)⟩ : FVarId))]) } : LetDecl .impure)
  (.return (⟨(Lean.Name.mkNum `_uniq 103)⟩ : FVarId))), inlineAttr? := none } : Decl .impure),
({ name := (`PureVeirTest.Regress.auto_inline.i2._closed_0), levelParams := [], type := (Lean.Expr.const `obj []), params := #[], value := .code (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 169)⟩ : FVarId), binderName := (Lean.Name.mkNum `_f 19), type := (Lean.Expr.const `obj []), value := (.pap (`PureVeirTest.Regress.auto_inline.i2._lam_1) #[]) } : LetDecl .impure)
  (.return (⟨(Lean.Name.mkNum `_uniq 169)⟩ : FVarId))), inlineAttr? := none } : Decl .impure),
({ name := (`PureVeirTest.Regress.auto_inline.i1._lam_1), levelParams := [], type := (Lean.Expr.const `tobj []), params := #[({ fvarId := (⟨(Lean.Name.mkNum `_uniq 143)⟩ : FVarId), binderName := (`n), type := (Lean.Expr.const `tobj []), borrow := false } : Param .impure)], value := .code (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 144)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 12), type := (Lean.Expr.const `obj []), value := (.ctor ({ name := (`PureVeirTest.Regress.auto_inline.N.s), cidx := 1, size := 1, usize := 0, ssize := 0 } : CtorInfo) #[(.fvar (⟨(Lean.Name.mkNum `_uniq 143)⟩ : FVarId))]) } : LetDecl .impure)
  (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 145)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 13), type := (Lean.Expr.const `obj []), value := (.ctor ({ name := (`PureVeirTest.Regress.auto_inline.N.s), cidx := 1, size := 1, usize := 0, ssize := 0 } : CtorInfo) #[(.fvar (⟨(Lean.Name.mkNum `_uniq 144)⟩ : FVarId))]) } : LetDecl .impure)
  (.return (⟨(Lean.Name.mkNum `_uniq 145)⟩ : FVarId)))), inlineAttr? := none } : Decl .impure),
({ name := (`PureVeirTest.Regress.auto_inline.i3._lam_1), levelParams := [], type := (Lean.Expr.const `tobj []), params := #[({ fvarId := (⟨(Lean.Name.mkNum `_uniq 193)⟩ : FVarId), binderName := (`n), type := (Lean.Expr.const `tobj []), borrow := false } : Param .impure)], value := .code (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 194)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 21), type := (Lean.Expr.const `obj []), value := (.ctor ({ name := (`PureVeirTest.Regress.auto_inline.N.s), cidx := 1, size := 1, usize := 0, ssize := 0 } : CtorInfo) #[(.fvar (⟨(Lean.Name.mkNum `_uniq 193)⟩ : FVarId))]) } : LetDecl .impure)
  (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 195)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 22), type := (Lean.Expr.const `obj []), value := (.ctor ({ name := (`PureVeirTest.Regress.auto_inline.N.s), cidx := 1, size := 1, usize := 0, ssize := 0 } : CtorInfo) #[(.fvar (⟨(Lean.Name.mkNum `_uniq 194)⟩ : FVarId))]) } : LetDecl .impure)
  (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 196)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 23), type := (Lean.Expr.const `obj []), value := (.ctor ({ name := (`PureVeirTest.Regress.auto_inline.N.s), cidx := 1, size := 1, usize := 0, ssize := 0 } : CtorInfo) #[(.fvar (⟨(Lean.Name.mkNum `_uniq 195)⟩ : FVarId))]) } : LetDecl .impure)
  (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 197)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 24), type := (Lean.Expr.const `obj []), value := (.ctor ({ name := (`PureVeirTest.Regress.auto_inline.N.s), cidx := 1, size := 1, usize := 0, ssize := 0 } : CtorInfo) #[(.fvar (⟨(Lean.Name.mkNum `_uniq 196)⟩ : FVarId))]) } : LetDecl .impure)
  (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 198)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 25), type := (Lean.Expr.const `obj []), value := (.ctor ({ name := (`PureVeirTest.Regress.auto_inline.N.s), cidx := 1, size := 1, usize := 0, ssize := 0 } : CtorInfo) #[(.fvar (⟨(Lean.Name.mkNum `_uniq 197)⟩ : FVarId))]) } : LetDecl .impure)
  (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 199)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 26), type := (Lean.Expr.const `obj []), value := (.ctor ({ name := (`PureVeirTest.Regress.auto_inline.N.s), cidx := 1, size := 1, usize := 0, ssize := 0 } : CtorInfo) #[(.fvar (⟨(Lean.Name.mkNum `_uniq 198)⟩ : FVarId))]) } : LetDecl .impure)
  (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 200)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 27), type := (Lean.Expr.const `obj []), value := (.ctor ({ name := (`PureVeirTest.Regress.auto_inline.N.s), cidx := 1, size := 1, usize := 0, ssize := 0 } : CtorInfo) #[(.fvar (⟨(Lean.Name.mkNum `_uniq 199)⟩ : FVarId))]) } : LetDecl .impure)
  (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 201)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 28), type := (Lean.Expr.const `obj []), value := (.ctor ({ name := (`PureVeirTest.Regress.auto_inline.N.s), cidx := 1, size := 1, usize := 0, ssize := 0 } : CtorInfo) #[(.fvar (⟨(Lean.Name.mkNum `_uniq 200)⟩ : FVarId))]) } : LetDecl .impure)
  (.return (⟨(Lean.Name.mkNum `_uniq 201)⟩ : FVarId)))))))))), inlineAttr? := none } : Decl .impure),
({ name := (`PureVeirTest.Regress.auto_inline.depthInst), levelParams := [], type := (Lean.Expr.const `tobj []), params := #[({ fvarId := (⟨(Lean.Name.mkNum `_uniq 312)⟩ : FVarId), binderName := (`n), type := (Lean.Expr.const `tobj []), borrow := false } : Param .impure)], value := .code (.cases (.mk (`tobj) (Lean.Expr.const `tobj []) (⟨(Lean.Name.mkNum `_uniq 312)⟩ : FVarId) #[(.ctorAlt ({ name := (`PureVeirTest.Regress.auto_inline.N.z), cidx := 0, size := 0, usize := 0, ssize := 0 } : CtorInfo)
  (.return (⟨(Lean.Name.mkNum `_uniq 312)⟩ : FVarId))), (.ctorAlt ({ name := (`PureVeirTest.Regress.auto_inline.N.s), cidx := 1, size := 1, usize := 0, ssize := 0 } : CtorInfo)
  (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 322)⟩ : FVarId), binderName := (`m), type := (Lean.Expr.const `tobj []), value := (.oproj 0 (⟨(Lean.Name.mkNum `_uniq 312)⟩ : FVarId)) } : LetDecl .impure)
  (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 324)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 5), type := (Lean.Expr.const `tobj []), value := (.fap (`PureVeirTest.Regress.auto_inline.depthInst) #[(.fvar (⟨(Lean.Name.mkNum `_uniq 322)⟩ : FVarId))]) } : LetDecl .impure)
  (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 326)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 7), type := (Lean.Expr.const `obj []), value := (.ctor ({ name := (`PureVeirTest.Regress.auto_inline.N.s), cidx := 1, size := 1, usize := 0, ssize := 0 } : CtorInfo) #[(.fvar (⟨(Lean.Name.mkNum `_uniq 324)⟩ : FVarId))]) } : LetDecl .impure)
  (.return (⟨(Lean.Name.mkNum `_uniq 326)⟩ : FVarId))))))])), inlineAttr? := none } : Decl .impure),
({ name := (`PureVeirTest.Regress.auto_inline.i3._closed_0), levelParams := [], type := (Lean.Expr.const `obj []), params := #[], value := .code (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 202)⟩ : FVarId), binderName := (Lean.Name.mkNum `_f 29), type := (Lean.Expr.const `obj []), value := (.pap (`PureVeirTest.Regress.auto_inline.i3._lam_1) #[]) } : LetDecl .impure)
  (.return (⟨(Lean.Name.mkNum `_uniq 202)⟩ : FVarId))), inlineAttr? := none } : Decl .impure),
({ name := (`PureVeirTest.Regress.auto_inline.useAll), levelParams := [], type := (Lean.Expr.const `tobj []), params := #[({ fvarId := (⟨(Lean.Name.mkNum `_uniq 334)⟩ : FVarId), binderName := (`n), type := (Lean.Expr.const `tobj []), borrow := false } : Param .impure)], value := .code (.jp (FunDecl.mk (⟨(Lean.Name.mkNum `_uniq 361)⟩ : FVarId) (Lean.Name.mkNum `_jp 20) #[({ fvarId := (⟨(Lean.Name.mkNum `_uniq 356)⟩ : FVarId), binderName := (Lean.Name.mkNum `_y 15), type := (Lean.Expr.const `tobj []), borrow := false } : Param .impure)] (Lean.Expr.const `tobj [])
  (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 381)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 38), type := (Lean.Expr.const `obj []), value := (.ctor ({ name := (`PureVeirTest.Regress.auto_inline.N.s), cidx := 1, size := 1, usize := 0, ssize := 0 } : CtorInfo) #[(.fvar (⟨(Lean.Name.mkNum `_uniq 356)⟩ : FVarId))]) } : LetDecl .impure)
  (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 382)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 39), type := (Lean.Expr.const `tobj []), value := (.fap (`PureVeirTest.Regress.auto_inline.dbl) #[(.fvar (⟨(Lean.Name.mkNum `_uniq 381)⟩ : FVarId))]) } : LetDecl .impure)
  (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 359)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 18), type := (Lean.Expr.const `tobj []), value := (.fap (`PureVeirTest.Regress.auto_inline.dblNo) #[(.fvar (⟨(Lean.Name.mkNum `_uniq 382)⟩ : FVarId))]) } : LetDecl .impure)
  (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 383)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 40), type := (Lean.Expr.const `obj []), value := (.ctor ({ name := (`PureVeirTest.Regress.auto_inline.N.s), cidx := 1, size := 1, usize := 0, ssize := 0 } : CtorInfo) #[(.fvar (⟨(Lean.Name.mkNum `_uniq 359)⟩ : FVarId))]) } : LetDecl .impure)
  (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 384)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 41), type := (Lean.Expr.const `obj []), value := (.ctor ({ name := (`PureVeirTest.Regress.auto_inline.N.s), cidx := 1, size := 1, usize := 0, ssize := 0 } : CtorInfo) #[(.fvar (⟨(Lean.Name.mkNum `_uniq 383)⟩ : FVarId))]) } : LetDecl .impure)
  (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 385)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 42), type := (Lean.Expr.const `obj []), value := (.ctor ({ name := (`PureVeirTest.Regress.auto_inline.N.s), cidx := 1, size := 1, usize := 0, ssize := 0 } : CtorInfo) #[(.fvar (⟨(Lean.Name.mkNum `_uniq 384)⟩ : FVarId))]) } : LetDecl .impure)
  (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 386)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 43), type := (Lean.Expr.const `obj []), value := (.ctor ({ name := (`PureVeirTest.Regress.auto_inline.N.s), cidx := 1, size := 1, usize := 0, ssize := 0 } : CtorInfo) #[(.fvar (⟨(Lean.Name.mkNum `_uniq 385)⟩ : FVarId))]) } : LetDecl .impure)
  (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 387)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 44), type := (Lean.Expr.const `obj []), value := (.ctor ({ name := (`PureVeirTest.Regress.auto_inline.N.s), cidx := 1, size := 1, usize := 0, ssize := 0 } : CtorInfo) #[(.fvar (⟨(Lean.Name.mkNum `_uniq 386)⟩ : FVarId))]) } : LetDecl .impure)
  (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 388)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 45), type := (Lean.Expr.const `obj []), value := (.ctor ({ name := (`PureVeirTest.Regress.auto_inline.N.s), cidx := 1, size := 1, usize := 0, ssize := 0 } : CtorInfo) #[(.fvar (⟨(Lean.Name.mkNum `_uniq 387)⟩ : FVarId))]) } : LetDecl .impure)
  (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 389)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 46), type := (Lean.Expr.const `obj []), value := (.ctor ({ name := (`PureVeirTest.Regress.auto_inline.N.s), cidx := 1, size := 1, usize := 0, ssize := 0 } : CtorInfo) #[(.fvar (⟨(Lean.Name.mkNum `_uniq 388)⟩ : FVarId))]) } : LetDecl .impure)
  (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 390)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 47), type := (Lean.Expr.const `obj []), value := (.ctor ({ name := (`PureVeirTest.Regress.auto_inline.N.s), cidx := 1, size := 1, usize := 0, ssize := 0 } : CtorInfo) #[(.fvar (⟨(Lean.Name.mkNum `_uniq 389)⟩ : FVarId))]) } : LetDecl .impure)
  (.return (⟨(Lean.Name.mkNum `_uniq 390)⟩ : FVarId))))))))))))))
  (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 378)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 35), type := (Lean.Expr.const `tagged []), value := (.ctor ({ name := (`PureVeirTest.Regress.auto_inline.N.z), cidx := 0, size := 0, usize := 0, ssize := 0 } : CtorInfo) #[]) } : LetDecl .impure)
  (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 379)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 36), type := (Lean.Expr.const `tobj []), value := (.fap (`PureVeirTest.Regress.auto_inline.instApp._closed_0) #[]) } : LetDecl .impure)
  (.cases (.mk (`tobj) (Lean.Expr.const `tobj []) (⟨(Lean.Name.mkNum `_uniq 379)⟩ : FVarId) #[(.ctorAlt ({ name := (`PureVeirTest.Regress.auto_inline.N.z), cidx := 0, size := 0, usize := 0, ssize := 0 } : CtorInfo)
  (.unreach (Lean.Expr.const `tobj []))), (.ctorAlt ({ name := (`PureVeirTest.Regress.auto_inline.N.s), cidx := 1, size := 1, usize := 0, ssize := 0 } : CtorInfo)
  (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 350)⟩ : FVarId), binderName := (`_m), type := (Lean.Expr.const `tobj []), value := (.oproj 0 (⟨(Lean.Name.mkNum `_uniq 379)⟩ : FVarId)) } : LetDecl .impure)
  (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 353)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 12), type := (Lean.Expr.const `tobj []), value := (.fap (`PureVeirTest.Regress.auto_inline.depthInst) #[(.fvar (⟨(Lean.Name.mkNum `_uniq 334)⟩ : FVarId))]) } : LetDecl .impure)
  (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 400)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 54), type := (Lean.Expr.const `tobj []), value := (.fap (`PureVeirTest.Regress.auto_inline.dbl) #[(.fvar (⟨(Lean.Name.mkNum `_uniq 353)⟩ : FVarId))]) } : LetDecl .impure)
  (.jmp (⟨(Lean.Name.mkNum `_uniq 361)⟩ : FVarId) #[(.fvar (⟨(Lean.Name.mkNum `_uniq 400)⟩ : FVarId))])))))]))))), inlineAttr? := none } : Decl .impure),
({ name := (`PureVeirTest.Regress.auto_inline.Depth.val), levelParams := [], type := (Lean.Expr.const `tobj []), params := #[({ fvarId := (⟨(Lean.Name.mkNum `_uniq 305)⟩ : FVarId), binderName := (`n), type := (Lean.Expr.const `tobj []), borrow := false } : Param .impure), ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 306)⟩ : FVarId), binderName := (`self), type := (Lean.Expr.const `tobj []), borrow := false } : Param .impure)], value := .code (.return (⟨(Lean.Name.mkNum `_uniq 306)⟩ : FVarId)), inlineAttr? := none } : Decl .impure),
({ name := (`PureVeirTest.Regress.auto_inline.C2.f), levelParams := [], type := (Lean.Expr.const `tobj []), params := #[({ fvarId := (⟨(Lean.Name.mkNum `_uniq 83)⟩ : FVarId), binderName := (`self), type := (Lean.Expr.const `obj []), borrow := false } : Param .impure), ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 84)⟩ : FVarId), binderName := (Lean.Name.mkNum `a 1), type := (Lean.Expr.const `tobj []), borrow := false } : Param .impure)], value := .code (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 88)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 3), type := (Lean.Expr.const `tobj []), value := (.fvar (⟨(Lean.Name.mkNum `_uniq 83)⟩ : FVarId) #[(.fvar (⟨(Lean.Name.mkNum `_uniq 84)⟩ : FVarId))]) } : LetDecl .impure)
  (.return (⟨(Lean.Name.mkNum `_uniq 88)⟩ : FVarId))), inlineAttr? := none } : Decl .impure),
({ name := (`PureVeirTest.Regress.auto_inline.i1._closed_0), levelParams := [], type := (Lean.Expr.const `obj []), params := #[], value := .code (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 146)⟩ : FVarId), binderName := (Lean.Name.mkNum `_f 14), type := (Lean.Expr.const `obj []), value := (.pap (`PureVeirTest.Regress.auto_inline.i1._lam_1) #[]) } : LetDecl .impure)
  (.return (⟨(Lean.Name.mkNum `_uniq 146)⟩ : FVarId))), inlineAttr? := none } : Decl .impure),
({ name := (`PureVeirTest.Regress.auto_inline.instNo), levelParams := [], type := (Lean.Expr.const `obj []), params := #[], value := .code (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 243)⟩ : FVarId), binderName := (Lean.Name.mkNum `_f 2), type := (Lean.Expr.const `obj []), value := (.fap (`PureVeirTest.Regress.auto_inline.i0._closed_0) #[]) } : LetDecl .impure)
  (.return (⟨(Lean.Name.mkNum `_uniq 243)⟩ : FVarId))), inlineAttr? := none } : Decl .impure),
({ name := (`PureVeirTest.Regress.auto_inline.i0._closed_0), levelParams := [], type := (Lean.Expr.const `obj []), params := #[], value := .code (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 128)⟩ : FVarId), binderName := (Lean.Name.mkNum `_f 5), type := (Lean.Expr.const `obj []), value := (.pap (`PureVeirTest.Regress.auto_inline.i0._lam_1) #[]) } : LetDecl .impure)
  (.return (⟨(Lean.Name.mkNum `_uniq 128)⟩ : FVarId))), inlineAttr? := none } : Decl .impure),
({ name := (`PureVeirTest.Regress.auto_inline.dbl), levelParams := [], type := (Lean.Expr.const `tobj []), params := #[({ fvarId := (⟨(Lean.Name.mkNum `_uniq 207)⟩ : FVarId), binderName := (`n), type := (Lean.Expr.const `tobj []), borrow := false } : Param .impure)], value := .code (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 208)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 1), type := (Lean.Expr.const `obj []), value := (.ctor ({ name := (`PureVeirTest.Regress.auto_inline.N.s), cidx := 1, size := 1, usize := 0, ssize := 0 } : CtorInfo) #[(.fvar (⟨(Lean.Name.mkNum `_uniq 207)⟩ : FVarId))]) } : LetDecl .impure)
  (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 209)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 2), type := (Lean.Expr.const `obj []), value := (.ctor ({ name := (`PureVeirTest.Regress.auto_inline.N.s), cidx := 1, size := 1, usize := 0, ssize := 0 } : CtorInfo) #[(.fvar (⟨(Lean.Name.mkNum `_uniq 208)⟩ : FVarId))]) } : LetDecl .impure)
  (.return (⟨(Lean.Name.mkNum `_uniq 209)⟩ : FVarId)))), inlineAttr? := none } : Decl .impure),
({ name := (`PureVeirTest.Regress.auto_inline.instLet._lam_1), levelParams := [], type := (Lean.Expr.const `tobj []), params := #[({ fvarId := (⟨(Lean.Name.mkNum `_uniq 279)⟩ : FVarId), binderName := (`s), type := (Lean.Expr.const `tobj []), borrow := false } : Param .impure), ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 280)⟩ : FVarId), binderName := (`_i), type := (Lean.Expr.const `tobj []), borrow := false } : Param .impure)], value := .code (.return (⟨(Lean.Name.mkNum `_uniq 279)⟩ : FVarId)), inlineAttr? := none } : Decl .impure),
({ name := (`PureVeirTest.Regress.auto_inline.dblNo), levelParams := [], type := (Lean.Expr.const `tobj []), params := #[({ fvarId := (⟨(Lean.Name.mkNum `_uniq 215)⟩ : FVarId), binderName := (`n), type := (Lean.Expr.const `tobj []), borrow := false } : Param .impure)], value := .code (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 216)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 1), type := (Lean.Expr.const `tobj []), value := (.fap (`PureVeirTest.Regress.auto_inline.dbl) #[(.fvar (⟨(Lean.Name.mkNum `_uniq 215)⟩ : FVarId))]) } : LetDecl .impure)
  (.return (⟨(Lean.Name.mkNum `_uniq 216)⟩ : FVarId))), inlineAttr? := none } : Decl .impure),
({ name := (`PureVeirTest.Regress.auto_inline.C3.f), levelParams := [], type := (Lean.Expr.const `tobj []), params := #[({ fvarId := (⟨(Lean.Name.mkNum `_uniq 68)⟩ : FVarId), binderName := (`self), type := (Lean.Expr.const `obj []), borrow := false } : Param .impure), ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 69)⟩ : FVarId), binderName := (Lean.Name.mkNum `a 1), type := (Lean.Expr.const `tobj []), borrow := false } : Param .impure)], value := .code (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 73)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 3), type := (Lean.Expr.const `tobj []), value := (.fvar (⟨(Lean.Name.mkNum `_uniq 68)⟩ : FVarId) #[(.fvar (⟨(Lean.Name.mkNum `_uniq 69)⟩ : FVarId))]) } : LetDecl .impure)
  (.return (⟨(Lean.Name.mkNum `_uniq 73)⟩ : FVarId))), inlineAttr? := none } : Decl .impure),
({ name := (`PureVeirTest.Regress.auto_inline.instApp), levelParams := [], type := (Lean.Expr.const `tobj []), params := #[], value := .code (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 249)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 2), type := (Lean.Expr.const `tobj []), value := (.fap (`PureVeirTest.Regress.auto_inline.instApp._closed_0) #[]) } : LetDecl .impure)
  (.return (⟨(Lean.Name.mkNum `_uniq 249)⟩ : FVarId))), inlineAttr? := none } : Decl .impure),
({ name := (`PureVeirTest.Regress.auto_inline.i0), levelParams := [], type := (Lean.Expr.const `obj []), params := #[], value := .code (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 124)⟩ : FVarId), binderName := (Lean.Name.mkNum `_f 2), type := (Lean.Expr.const `obj []), value := (.fap (`PureVeirTest.Regress.auto_inline.i0._closed_0) #[]) } : LetDecl .impure)
  (.return (⟨(Lean.Name.mkNum `_uniq 124)⟩ : FVarId))), inlineAttr? := none } : Decl .impure),
({ name := (`PureVeirTest.Regress.auto_inline.dblYes), levelParams := [], type := (Lean.Expr.const `tobj []), params := #[({ fvarId := (⟨(Lean.Name.mkNum `_uniq 222)⟩ : FVarId), binderName := (`n), type := (Lean.Expr.const `tobj []), borrow := false } : Param .impure)], value := .code (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 223)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 1), type := (Lean.Expr.const `tobj []), value := (.fap (`PureVeirTest.Regress.auto_inline.dbl) #[(.fvar (⟨(Lean.Name.mkNum `_uniq 222)⟩ : FVarId))]) } : LetDecl .impure)
  (.return (⟨(Lean.Name.mkNum `_uniq 223)⟩ : FVarId))), inlineAttr? := none } : Decl .impure),
({ name := (`PureVeirTest.Regress.auto_inline.instLam._closed_0), levelParams := [], type := (Lean.Expr.const `obj []), params := #[], value := .code (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 290)⟩ : FVarId), binderName := (Lean.Name.mkNum `_f 4), type := (Lean.Expr.const `obj []), value := (.pap (`PureVeirTest.Regress.auto_inline.dbl) #[]) } : LetDecl .impure)
  (.return (⟨(Lean.Name.mkNum `_uniq 290)⟩ : FVarId))), inlineAttr? := none } : Decl .impure),
({ name := (`PureVeirTest.Regress.auto_inline.OpNo.op), levelParams := [], type := (Lean.Expr.const `tobj []), params := #[({ fvarId := (⟨(Lean.Name.mkNum `_uniq 233)⟩ : FVarId), binderName := (`self), type := (Lean.Expr.const `obj []), borrow := false } : Param .impure), ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 234)⟩ : FVarId), binderName := (Lean.Name.mkNum `a 1), type := (Lean.Expr.const `tobj []), borrow := false } : Param .impure)], value := .code (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 238)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 3), type := (Lean.Expr.const `tobj []), value := (.fvar (⟨(Lean.Name.mkNum `_uniq 233)⟩ : FVarId) #[(.fvar (⟨(Lean.Name.mkNum `_uniq 234)⟩ : FVarId))]) } : LetDecl .impure)
  (.return (⟨(Lean.Name.mkNum `_uniq 238)⟩ : FVarId))), inlineAttr? := none } : Decl .impure),
({ name := (`PureVeirTest.Regress.auto_inline.i3), levelParams := [], type := (Lean.Expr.const `obj []), params := #[], value := .code (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 176)⟩ : FVarId), binderName := (Lean.Name.mkNum `_f 5), type := (Lean.Expr.const `obj []), value := (.fap (`PureVeirTest.Regress.auto_inline.i3._closed_0) #[]) } : LetDecl .impure)
  (.return (⟨(Lean.Name.mkNum `_uniq 176)⟩ : FVarId))), inlineAttr? := none } : Decl .impure),
({ name := (`PureVeirTest.Regress.auto_inline.Tbl.get), levelParams := [], type := (Lean.Expr.const `tobj []), params := #[({ fvarId := (⟨(Lean.Name.mkNum `_uniq 263)⟩ : FVarId), binderName := (`self), type := (Lean.Expr.const `obj []), borrow := false } : Param .impure), ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 264)⟩ : FVarId), binderName := (Lean.Name.mkNum `a 1), type := (Lean.Expr.const `tobj []), borrow := false } : Param .impure)], value := .code (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 268)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 3), type := (Lean.Expr.const `tobj []), value := (.fvar (⟨(Lean.Name.mkNum `_uniq 263)⟩ : FVarId) #[(.fvar (⟨(Lean.Name.mkNum `_uniq 264)⟩ : FVarId))]) } : LetDecl .impure)
  (.return (⟨(Lean.Name.mkNum `_uniq 268)⟩ : FVarId))), inlineAttr? := none } : Decl .impure),
({ name := (`PureVeirTest.Regress.auto_inline.useAll_t._closed_0), levelParams := [], type := (Lean.Expr.const `tobj []), params := #[], value := .code (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 405)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 3), type := (Lean.Expr.const `tagged []), value := (.ctor ({ name := (`PureVeirTest.Regress.auto_inline.N.z), cidx := 0, size := 0, usize := 0, ssize := 0 } : CtorInfo) #[]) } : LetDecl .impure)
  (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 406)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 4), type := (Lean.Expr.const `tobj []), value := (.fap (`PureVeirTest.Regress.auto_inline.useAll) #[(.fvar (⟨(Lean.Name.mkNum `_uniq 405)⟩ : FVarId))]) } : LetDecl .impure)
  (.return (⟨(Lean.Name.mkNum `_uniq 406)⟩ : FVarId)))), inlineAttr? := none } : Decl .impure),
({ name := (`PureVeirTest.Regress.auto_inline.Depth.val._redArg), levelParams := [], type := (Lean.Expr.const `tobj []), params := #[({ fvarId := (⟨(Lean.Name.mkNum `_uniq 300)⟩ : FVarId), binderName := (`self), type := (Lean.Expr.const `tobj []), borrow := false } : Param .impure)], value := .code (.return (⟨(Lean.Name.mkNum `_uniq 300)⟩ : FVarId)), inlineAttr? := none } : Decl .impure),
({ name := (`PureVeirTest.Regress.auto_inline.i2._lam_1), levelParams := [], type := (Lean.Expr.const `tobj []), params := #[({ fvarId := (⟨(Lean.Name.mkNum `_uniq 164)⟩ : FVarId), binderName := (`n), type := (Lean.Expr.const `tobj []), borrow := false } : Param .impure)], value := .code (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 165)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 15), type := (Lean.Expr.const `obj []), value := (.ctor ({ name := (`PureVeirTest.Regress.auto_inline.N.s), cidx := 1, size := 1, usize := 0, ssize := 0 } : CtorInfo) #[(.fvar (⟨(Lean.Name.mkNum `_uniq 164)⟩ : FVarId))]) } : LetDecl .impure)
  (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 166)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 16), type := (Lean.Expr.const `obj []), value := (.ctor ({ name := (`PureVeirTest.Regress.auto_inline.N.s), cidx := 1, size := 1, usize := 0, ssize := 0 } : CtorInfo) #[(.fvar (⟨(Lean.Name.mkNum `_uniq 165)⟩ : FVarId))]) } : LetDecl .impure)
  (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 167)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 17), type := (Lean.Expr.const `obj []), value := (.ctor ({ name := (`PureVeirTest.Regress.auto_inline.N.s), cidx := 1, size := 1, usize := 0, ssize := 0 } : CtorInfo) #[(.fvar (⟨(Lean.Name.mkNum `_uniq 166)⟩ : FVarId))]) } : LetDecl .impure)
  (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 168)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 18), type := (Lean.Expr.const `obj []), value := (.ctor ({ name := (`PureVeirTest.Regress.auto_inline.N.s), cidx := 1, size := 1, usize := 0, ssize := 0 } : CtorInfo) #[(.fvar (⟨(Lean.Name.mkNum `_uniq 167)⟩ : FVarId))]) } : LetDecl .impure)
  (.return (⟨(Lean.Name.mkNum `_uniq 168)⟩ : FVarId)))))), inlineAttr? := none } : Decl .impure),
({ name := (`PureVeirTest.Regress.auto_inline.i2), levelParams := [], type := (Lean.Expr.const `obj []), params := #[], value := .code (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 153)⟩ : FVarId), binderName := (Lean.Name.mkNum `_f 5), type := (Lean.Expr.const `obj []), value := (.fap (`PureVeirTest.Regress.auto_inline.i2._closed_0) #[]) } : LetDecl .impure)
  (.return (⟨(Lean.Name.mkNum `_uniq 153)⟩ : FVarId))), inlineAttr? := none } : Decl .impure)]

def rootClo2 : Name := `PureVeirTest.Regress.auto_inline.useAll_t

#eval progCheck rootClo2 dsClo2 1000
#eval checks dsClo2 rootClo2

/-! ## The instances -/

theorem tm_ptr : ∃ pa : LLVM.PointerType, (Tm .ptr).val = .llvmPointerType pa := ⟨default, rfl⟩
theorem tm_int : ∀ w, ∃ sg : IntegerType.Signedness, (Tm (.i w)).val = .integerType ⟨w, sg⟩ :=
  fun _ => ⟨_, rfl⟩


theorem call_frag : InFragment (rtOf dsCall (compiled dsCall rootCall).widths) (IProg.ofDecls dsCall) dsCall = true := by
  decide +kernel
/- `#eval`: the symbols of the declarations are distinct and not `pg_alloc`/`pg_apply_1`
    (`mangle` uses `String.foldl`, which the kernel does not reduce in v4.36). -/
#eval namesB dsCall
theorem call_ar : arB dsCall = true := by decide +kernel
theorem call_eval : evalDecl (IProg.ofDecls dsCall) 100 rootCall = .ok (.num 0) := by rfl

/- `#eval`: `compileProg` emits the declarations' own compilations (`linkB`). -/
#eval linkB (IProg.ofDecls dsCall) dsCall (knotFns (compiled dsCall rootCall))

/-- `isRed_t`: the λpure result is `0` (`isRed` of the `UInt8` 2); every program-side hypothesis of the main theorem is discharged. -/
theorem call_correct {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {m₀ : MemoryState}
    (hnames : namesB dsCall = true)
    (hfl : ∀ fn ∈ declFns (IProg.ofDecls dsCall) dsCall (emitted dsCall rootCall), FuncShaped M Tm fn)
    (halloc : ∀ a m, interpretSym M (sym "pg_alloc") a m = pgAlloc a m)
    (hheap : HeapInv m₀) (hglob : GlobalsOK m₀) :
    (∀ k, OkOrFail (knotCall Tm (rtOf dsCall (compiled dsCall rootCall).widths) (IProg.ofDecls dsCall)
        (declFns (IProg.ofDecls dsCall) dsCall (emitted dsCall rootCall)) k (sym (mangle (nameStr rootCall))) #[] m₀)
      fun r => Extends m₀ r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧
        Rv (rtOf dsCall (compiled dsCall rootCall).widths) r.1 (.u 8) (.num 0) rv) ∧
    (∀ k r, knotCall Tm (rtOf dsCall (compiled dsCall rootCall).widths) (IProg.ofDecls dsCall)
        (declFns (IProg.ofDecls dsCall) dsCall (emitted dsCall rootCall)) k (sym (mangle (nameStr rootCall))) #[] m₀ = .ok r →
      interpretSym M (sym (mangle (nameStr rootCall))) #[] m₀ = .ok r ∧
      Extends m₀ r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧
        Rv (rtOf dsCall (compiled dsCall rootCall).widths) r.1 (.u 8) (.num 0) rv) :=
  pure_veir_correct_ds call_frag hnames call_ar tm_ptr tm_int
    (fun fn h => funcLinkCFG_of_funcShaped (hfl fn h)) halloc hheap hglob
    (d := dsCall[1]) ⟨rfl, ⟨_, rfl⟩, rfl, rfl⟩ call_eval

def lnZ : CtorInfo :=
  { name := `PureVeirTest.Regress.lcnf.More.LN.z, cidx := 0, size := 0, usize := 0, ssize := 0 }
def lnS : CtorInfo :=
  { name := `PureVeirTest.Regress.lcnf.More.LN.s, cidx := 1, size := 1, usize := 0, ssize := 0 }

theorem rec_frag : InFragment (rtOf dsRec (compiled dsRec rootRec).widths) (IProg.ofDecls dsRec) dsRec = true := by
  decide +kernel
/- `#eval`: the symbols of the declarations are distinct and not `pg_alloc`/`pg_apply_1`
    (`mangle` uses `String.foldl`, which the kernel does not reduce in v4.36). -/
#eval namesB dsRec
theorem rec_ar : arB dsRec = true := by decide +kernel
theorem rec_eval : evalDecl (IProg.ofDecls dsRec) 100 rootRec = .ok (.ctor lnS [.ctor lnS [.ctor lnS [.ctor lnS [.ctor lnZ [] []] []] []] []] []) := by rfl

/- `#eval`: `compileProg` emits the declarations' own compilations (`linkB`). -/
#eval linkB (IProg.ofDecls dsRec) dsRec (knotFns (compiled dsRec rootRec))

/-- `joinShared_t`: the λpure result is the unary 4 (`add` is recursive); every program-side hypothesis of the main theorem is discharged. -/
theorem rec_correct {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {m₀ : MemoryState}
    (hnames : namesB dsRec = true)
    (hfl : ∀ fn ∈ declFns (IProg.ofDecls dsRec) dsRec (emitted dsRec rootRec), FuncShaped M Tm fn)
    (halloc : ∀ a m, interpretSym M (sym "pg_alloc") a m = pgAlloc a m)
    (hheap : HeapInv m₀) (hglob : GlobalsOK m₀) :
    (∀ k, OkOrFail (knotCall Tm (rtOf dsRec (compiled dsRec rootRec).widths) (IProg.ofDecls dsRec)
        (declFns (IProg.ofDecls dsRec) dsRec (emitted dsRec rootRec)) k (sym (mangle (nameStr rootRec))) #[] m₀)
      fun r => Extends m₀ r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧
        Rv (rtOf dsRec (compiled dsRec rootRec).widths) r.1 (.obj) (.ctor lnS [.ctor lnS [.ctor lnS [.ctor lnS [.ctor lnZ [] []] []] []] []] []) rv) ∧
    (∀ k r, knotCall Tm (rtOf dsRec (compiled dsRec rootRec).widths) (IProg.ofDecls dsRec)
        (declFns (IProg.ofDecls dsRec) dsRec (emitted dsRec rootRec)) k (sym (mangle (nameStr rootRec))) #[] m₀ = .ok r →
      interpretSym M (sym (mangle (nameStr rootRec))) #[] m₀ = .ok r ∧
      Extends m₀ r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧
        Rv (rtOf dsRec (compiled dsRec rootRec).widths) r.1 (.obj) (.ctor lnS [.ctor lnS [.ctor lnS [.ctor lnS [.ctor lnZ [] []] []] []] []] []) rv) :=
  pure_veir_correct_ds rec_frag hnames rec_ar tm_ptr tm_int
    (fun fn h => funcLinkCFG_of_funcShaped (hfl fn h)) halloc hheap hglob
    (d := dsRec[1]) ⟨rfl, ⟨_, rfl⟩, rfl, rfl⟩ rec_eval

/-! ### The same program with the emitter's flag `bitTag` on

The `cases` of `add` (`LN.z`, no fields; `LN.s`, one field) is compiled to a test of the low bit of
the pointer. -/

/-- The value of `joinShared_t`: the unary 4. -/
def recVal : IVal :=
  .ctor lnS [.ctor lnS [.ctor lnS [.ctor lnS [.ctor lnZ [] []] []] []] []] []

theorem rec_frag_bit : InFragment (rtOf dsRec (compiled dsRec rootRec).widths true)
    (IProg.ofDecls dsRec) dsRec = true := by
  decide +kernel

/-- `#guard`: with the flag, the code of `add` differs from its code without. -/
def bitDiffers (d : Decl .impure) : Bool :=
  match PureVeir.Compiler.compileDecl (IProg.ofDecls dsRec) {} d false false,
    PureVeir.Compiler.compileDecl (IProg.ofDecls dsRec) {} d false true with
  | .ok (f, _), .ok (f', _) => decide (f ≠ f')
  | _, _ => false

#guard dsRec.map bitDiffers == [false, false, false, true, false, false]

/-- **`joinShared_t` with the flag on**: the end-to-end theorem for the code that tests the low bit
    of the pointer. -/
theorem rec_correct_bit {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {m₀ : MemoryState}
    (hnames : namesB dsRec = true)
    (hfl : ∀ fn ∈ declFns (IProg.ofDecls dsRec) dsRec (emitted dsRec rootRec) false true,
      FuncShaped M Tm fn)
    (halloc : ∀ a m, interpretSym M (sym "pg_alloc") a m = pgAlloc a m)
    (hheap : HeapInv m₀) (hglob : GlobalsOK m₀) :
    (∀ k, OkOrFail (knotCall Tm (rtOf dsRec (compiled dsRec rootRec).widths true)
        (IProg.ofDecls dsRec) (declFns (IProg.ofDecls dsRec) dsRec (emitted dsRec rootRec) false true)
        k (sym (mangle (nameStr rootRec))) #[] m₀)
      fun r => Extends m₀ r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧
        Rv (rtOf dsRec (compiled dsRec rootRec).widths true) r.1 .obj recVal rv) ∧
    (∀ k r, knotCall Tm (rtOf dsRec (compiled dsRec rootRec).widths true) (IProg.ofDecls dsRec)
        (declFns (IProg.ofDecls dsRec) dsRec (emitted dsRec rootRec) false true)
        k (sym (mangle (nameStr rootRec))) #[] m₀ = .ok r →
      interpretSym M (sym (mangle (nameStr rootRec))) #[] m₀ = .ok r ∧
      Extends m₀ r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧
        Rv (rtOf dsRec (compiled dsRec rootRec).widths true) r.1 .obj recVal rv) :=
  pure_veir_correct_ds rec_frag_bit hnames rec_ar tm_ptr tm_int
    (fun fn h => funcLinkCFG_of_funcShaped (hfl fn h)) halloc hheap hglob
    (d := dsRec[1]) ⟨rfl, ⟨_, rfl⟩, rfl, rfl⟩ rec_eval

def nZ : CtorInfo :=
  { name := `PureVeirTest.Regress.auto_inline.N.z, cidx := 0, size := 0, usize := 0, ssize := 0 }
def nS : CtorInfo :=
  { name := `PureVeirTest.Regress.auto_inline.N.s, cidx := 1, size := 1, usize := 0, ssize := 0 }
/-- The unary `k` of `auto_inline.N`. -/
def nVal : Nat → IVal
  | 0 => .ctor nZ [] []
  | k + 1 => .ctor nS [nVal k] []

theorem clo_frag : InFragment (rtOf dsClo2 (compiled dsClo2 rootClo2).widths) (IProg.ofDecls dsClo2) dsClo2 = true := by
  decide +kernel
/- `#eval`: the symbols of the declarations are distinct and not `pg_alloc`/`pg_apply_1`. -/
#eval namesB dsClo2
theorem clo_ar : arB dsClo2 = true := by decide +kernel
theorem clo_eval : evalDecl (IProg.ofDecls dsClo2) 1000 rootClo2 = .ok (nVal 15) := by rfl

/- `#eval`: `compileProg` emits the declarations' own compilations (`linkB`). -/
#eval linkB (IProg.ofDecls dsClo2) dsClo2 (knotFns (compiled dsClo2 rootClo2))

/-- `auto_inline.useAll_t` (closures: a `pap` of `dbl` and applications of closures): the λpure result is the unary 15; every program-side hypothesis of the main theorem is discharged. The model fails at the applications (`pg_apply_1` is not among the functions of the knot), so (ii) is vacuous for this program; (i) and the discharge of the hypotheses are not. -/
theorem clo_correct {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {m₀ : MemoryState}
    (hnames : namesB dsClo2 = true)
    (hfl : ∀ fn ∈ declFns (IProg.ofDecls dsClo2) dsClo2 (emitted dsClo2 rootClo2), FuncShaped M Tm fn)
    (halloc : ∀ a m, interpretSym M (sym "pg_alloc") a m = pgAlloc a m)
    (hheap : HeapInv m₀) (hglob : GlobalsOK m₀) :
    (∀ k, OkOrFail (knotCall Tm (rtOf dsClo2 (compiled dsClo2 rootClo2).widths) (IProg.ofDecls dsClo2)
        (declFns (IProg.ofDecls dsClo2) dsClo2 (emitted dsClo2 rootClo2)) k (sym (mangle (nameStr rootClo2))) #[] m₀)
      fun r => Extends m₀ r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧
        Rv (rtOf dsClo2 (compiled dsClo2 rootClo2).widths) r.1 (.obj) (nVal 15) rv) ∧
    (∀ k r, knotCall Tm (rtOf dsClo2 (compiled dsClo2 rootClo2).widths) (IProg.ofDecls dsClo2)
        (declFns (IProg.ofDecls dsClo2) dsClo2 (emitted dsClo2 rootClo2)) k (sym (mangle (nameStr rootClo2))) #[] m₀ = .ok r →
      interpretSym M (sym (mangle (nameStr rootClo2))) #[] m₀ = .ok r ∧
      Extends m₀ r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧
        Rv (rtOf dsClo2 (compiled dsClo2 rootClo2).widths) r.1 (.obj) (nVal 15) rv) :=
  pure_veir_correct_ds clo_frag hnames clo_ar tm_ptr tm_int
    (fun fn h => funcLinkCFG_of_funcShaped (hfl fn h)) halloc hheap hglob
    (d := dsClo2[5]) ⟨rfl, ⟨_, rfl⟩, rfl, rfl⟩ clo_eval

/-! ## The start memory

The empty memory (with any heap limit) satisfies the hypotheses on the start memory; the
corollaries `*_correct_empty` below have only the hypotheses on VeIR's module environment
(`FuncShaped`, the external `pg_alloc`) and the symbol check `namesB` (evaluated above). -/

theorem globalsOK_empty (L : Nat) : GlobalsOK { MemoryState.empty with heapLimit := L } := by
  refine ⟨fun s i h => by simp [MemoryState.empty] at h, fun s i o s' i' o' h => ?_⟩
  simp [MemoryState.empty] at h

theorem call_correct_empty {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} (L : Nat)
    (hnames : namesB dsCall = true)
    (hfl : ∀ fn ∈ declFns (IProg.ofDecls dsCall) dsCall (emitted dsCall rootCall), FuncShaped M Tm fn)
    (halloc : ∀ a m, interpretSym M (sym "pg_alloc") a m = pgAlloc a m) :
    ∀ k r, knotCall Tm (rtOf dsCall (compiled dsCall rootCall).widths) (IProg.ofDecls dsCall)
        (declFns (IProg.ofDecls dsCall) dsCall (emitted dsCall rootCall)) k (sym (mangle (nameStr rootCall))) #[]
        { MemoryState.empty with heapLimit := L } = .ok r →
      interpretSym M (sym (mangle (nameStr rootCall))) #[] { MemoryState.empty with heapLimit := L } = .ok r ∧
      ∃ rv, r.2 = #[rv] ∧ Rv (rtOf dsCall (compiled dsCall rootCall).widths) r.1 (.u 8) (.num 0) rv :=
  fun k r h =>
    have H := (call_correct hnames hfl halloc (heapInv_empty L) (globalsOK_empty L)).2 k r h
    ⟨H.1, H.2.2.2⟩

theorem rec_correct_empty {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} (L : Nat)
    (hnames : namesB dsRec = true)
    (hfl : ∀ fn ∈ declFns (IProg.ofDecls dsRec) dsRec (emitted dsRec rootRec), FuncShaped M Tm fn)
    (halloc : ∀ a m, interpretSym M (sym "pg_alloc") a m = pgAlloc a m) :
    ∀ k r, knotCall Tm (rtOf dsRec (compiled dsRec rootRec).widths) (IProg.ofDecls dsRec)
        (declFns (IProg.ofDecls dsRec) dsRec (emitted dsRec rootRec)) k (sym (mangle (nameStr rootRec))) #[]
        { MemoryState.empty with heapLimit := L } = .ok r →
      interpretSym M (sym (mangle (nameStr rootRec))) #[] { MemoryState.empty with heapLimit := L } = .ok r ∧
      ∃ rv, r.2 = #[rv] ∧ Rv (rtOf dsRec (compiled dsRec rootRec).widths) r.1 (.obj) (.ctor lnS [.ctor lnS [.ctor lnS [.ctor lnS [.ctor lnZ [] []] []] []] []] []) rv :=
  fun k r h =>
    have H := (rec_correct hnames hfl halloc (heapInv_empty L) (globalsOK_empty L)).2 k r h
    ⟨H.1, H.2.2.2⟩

theorem clo_correct_empty {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} (L : Nat)
    (hnames : namesB dsClo2 = true)
    (hfl : ∀ fn ∈ declFns (IProg.ofDecls dsClo2) dsClo2 (emitted dsClo2 rootClo2), FuncShaped M Tm fn)
    (halloc : ∀ a m, interpretSym M (sym "pg_alloc") a m = pgAlloc a m) :
    ∀ k r, knotCall Tm (rtOf dsClo2 (compiled dsClo2 rootClo2).widths) (IProg.ofDecls dsClo2)
        (declFns (IProg.ofDecls dsClo2) dsClo2 (emitted dsClo2 rootClo2)) k (sym (mangle (nameStr rootClo2))) #[]
        { MemoryState.empty with heapLimit := L } = .ok r →
      interpretSym M (sym (mangle (nameStr rootClo2))) #[] { MemoryState.empty with heapLimit := L } = .ok r ∧
      ∃ rv, r.2 = #[rv] ∧ Rv (rtOf dsClo2 (compiled dsClo2 rootClo2).widths) r.1 (.obj) (nVal 15) rv :=
  fun k r h =>
    have H := (clo_correct hnames hfl halloc (heapInv_empty L) (globalsOK_empty L)).2 k r h
    ⟨H.1, H.2.2.2⟩

/-! ## Evidence for part (ii): the model returns

`mirrorU`: the oracle of the knot without its guard (computable), with the run-time model model of
`pg_apply_1` (`applyOneFn`) and the emitted functions of the whole module (declarations,
companions `f._clo`). `#eval` runs it on the three programs, from a memory with one object per
function symbol (as `MemoryState.ofModule` gives), and compares the result with the λpure value
by the layout (`relResult` of the differential harness). This is evidence, not a proof, that the
premise of part (ii) (a terminating run of the model) is met: the guard of `knotCall` (global
objects in place, conforming arguments, `SrcOK` of the callee) is not evaluated here. -/

def mirrorU (T : MTy → TypeAttr) (fns : List MFunc) : Nat → CallOracle
  | 0 => fun s a m => if s = sym "pg_alloc" then pgAlloc a m else .fail none
  | k + 1 => fun s a m =>
    if s = sym "pg_alloc" then pgAlloc a m
    else if s = sym "pg_apply_1" then applyOneFn (mirrorU T fns k) (T (.i 16)) (T .ptr) a m
    else match fns.find? (fun fn => sym fn.name == s) with
      | some fn => runFuncCFG T (mirrorU T fns k) k fn a m
      | none => .fail none

def startMem (C : Compiled) : MemoryState :=
  C.module.funcs.foldl (fun m fn => m.addSymbol (sym fn.name) 1)
    { MemoryState.empty with heapLimit := 2 ^ 32 }

def modelRun (ds : List (Decl .impure)) (root : Name) (k fuel : Nat) : String :=
  let C := compiled ds root
  match mirrorU Tm C.module.funcs k (sym (mangle (nameStr root))) #[] (startMem C) with
  | .ok (m, rs) =>
    match rs.toList, evalDecl (IProg.ofDecls ds) fuel root with
    | [rv], .ok v =>
      match PureVeirTest.VeirCheck.relResult C m v rv with
      | .ok () => s!"{root}: the model returns a value related to the λpure result"
      | .error e => s!"{root}: the model returns, but: {e}"
    | _, _ => s!"{root}: unexpected"
  | .ub _ => s!"{root}: ub"
  | .fail _ => s!"{root}: fail"

#eval modelRun dsCall rootCall 50 100
#eval modelRun dsRec rootRec 200 100
#eval modelRun dsClo2 rootClo2 400 1000

/- `#eval`: the functions of the knot are functions of `compileProg`'s module. -/
#eval (declFns (IProg.ofDecls dsCall) dsCall (emitted dsCall rootCall)).all fun fn =>
  (compiled dsCall rootCall).module.funcs.contains fn
#eval (declFns (IProg.ofDecls dsRec) dsRec (emitted dsRec rootRec)).all fun fn =>
  (compiled dsRec rootRec).module.funcs.contains fn
#eval (declFns (IProg.ofDecls dsClo2) dsClo2 (emitted dsClo2 rootClo2)).all fun fn =>
  (compiled dsClo2 rootClo2).module.funcs.contains fn

/-! ## Closures: a written program

The closure programs of the corpus whose emitted part creates closures all apply a primitive
(`Nat.add`, …) inside a λ, which `InFragment` excludes (`#veir_whole` over the reachable
declarations: `R_two._lam_1` calls `Nat.add`, and so on). The written program below creates a
closure (`pap kc [u]`) and applies it (`fvar`, compiled to `pg_apply_1` and the companion
`kc._clo`); it goes through the knot with closures (`pure_veir_correct2_ds`). -/

def fvW (k : Nat) : FVarId := ⟨.num `_w k⟩
def tobjE : Expr := .const `tobj []
def ciUnit : CtorInfo := { name := `PUnit.unit, cidx := 0, size := 0, usize := 0, ssize := 0 }
def kcName : Name := `PV5.kc
def mainName : Name := `PV5.main

def kcDecl : Decl .impure :=
  { name := kcName, levelParams := [], type := tobjE,
    params := #[{ fvarId := fvW 1, binderName := `x, type := tobjE, borrow := false },
                { fvarId := fvW 2, binderName := `y, type := tobjE, borrow := false }],
    value := .code (.return (fvW 1)), inlineAttr? := none }

def mainDecl : Decl .impure :=
  { name := mainName, levelParams := [], type := tobjE, params := #[],
    value := .code (
      .let { fvarId := fvW 3, binderName := `u, type := tobjE, value := .ctor ciUnit #[] } <|
      .let { fvarId := fvW 4, binderName := `f, type := tobjE, value := .pap kcName #[.fvar (fvW 3)] } <|
      .let { fvarId := fvW 5, binderName := `r, type := tobjE, value := .fvar (fvW 4) #[.fvar (fvW 3)] } <|
      .return (fvW 5)), inlineAttr? := none }

def dsW : List (Decl .impure) := [kcDecl, mainDecl]

#eval checks dsW mainName
#eval (compiled dsW mainName).clos.map (·.2)
#eval namesB2 dsW
#eval (fns2 (IProg.ofDecls dsW) dsW (emitted dsW mainName) [kcName]).all fun fn =>
  (compiled dsW mainName).module.funcs.contains fn
#eval modelRun dsW mainName 50 100

theorem w_frag : InFragment (rtOf dsW (compiled dsW mainName).widths) (IProg.ofDecls dsW) dsW = true := by
  decide +kernel
theorem w_ar : arB dsW = true := by decide +kernel
theorem w_clos : closB dsW [kcName] = true := by decide +kernel
theorem w_eval : evalDecl (IProg.ofDecls dsW) 10 mainName = .ok (.ctor ciUnit [] []) := by rfl

/-- The written closure program: the λpure result is the unit constructor, obtained by applying
    the closure `kc u` to `u`; every program-side hypothesis of the main theorem with closures is
    discharged. -/
theorem w_correct {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {m₀ : MemoryState}
    (hnames : namesB2 dsW = true)
    (hfl : ∀ fn ∈ fns2 (IProg.ofDecls dsW) dsW (emitted dsW mainName) [kcName], FuncShaped M Tm fn)
    (happ : ApplyLink M Tm)
    (halloc : ∀ a m, interpretSym M (sym "pg_alloc") a m = pgAlloc a m)
    (hheap : HeapInv m₀) (hglob : GlobalsOK m₀) :
    (∀ k, OkOrFail (knotCall2 Tm (rtOf dsW (compiled dsW mainName).widths) (IProg.ofDecls dsW)
        (fns2 (IProg.ofDecls dsW) dsW (emitted dsW mainName) [kcName]) k
        (sym (mangle (nameStr mainName))) #[] m₀)
      fun r => Extends m₀ r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧
        Rv (rtOf dsW (compiled dsW mainName).widths) r.1 .obj (.ctor ciUnit [] []) rv) ∧
    (∀ k r, knotCall2 Tm (rtOf dsW (compiled dsW mainName).widths) (IProg.ofDecls dsW)
        (fns2 (IProg.ofDecls dsW) dsW (emitted dsW mainName) [kcName]) k
        (sym (mangle (nameStr mainName))) #[] m₀ = .ok r →
      interpretSym M (sym (mangle (nameStr mainName))) #[] m₀ = .ok r ∧
      Extends m₀ r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧
        Rv (rtOf dsW (compiled dsW mainName).widths) r.1 .obj (.ctor ciUnit [] []) rv) :=
  pure_veir_correct2_ds w_frag hnames w_clos w_ar tm_ptr tm_int
    (fun fn h => funcLinkCFG_of_funcShaped (hfl fn h)) happ halloc hheap hglob
    (d := mainDecl) ⟨rfl, ⟨_, rfl⟩, rfl, rfl⟩ w_eval

/-! ## At VeIR's start memory

`MemoryState.ofModule M l` (the memory of the differential harness) satisfies the hypotheses on
the start memory when its objects lie below `2^64` (`ofModule_ok`). -/

theorem call_correct_ofModule {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} (l : Nat)
    (hb : (MemoryState.ofModule M l).nextBase < 2 ^ 64)
    (hnames : namesB dsCall = true)
    (hfl : ∀ fn ∈ declFns (IProg.ofDecls dsCall) dsCall (emitted dsCall rootCall), FuncShaped M Tm fn)
    (halloc : ∀ a m, interpretSym M (sym "pg_alloc") a m = pgAlloc a m) :
    ∀ k r, knotCall Tm (rtOf dsCall (compiled dsCall rootCall).widths) (IProg.ofDecls dsCall)
        (declFns (IProg.ofDecls dsCall) dsCall (emitted dsCall rootCall)) k (sym (mangle (nameStr rootCall))) #[] (MemoryState.ofModule M l) = .ok r →
      interpretSym M (sym (mangle (nameStr rootCall))) #[] (MemoryState.ofModule M l) = .ok r ∧
      ∃ rv, r.2 = #[rv] ∧ Rv (rtOf dsCall (compiled dsCall rootCall).widths) r.1 (.u 8) (.num 0) rv :=
  fun k r h =>
    have H := (call_correct hnames hfl halloc (ofModule_ok M l hb).1 (ofModule_ok M l hb).2).2 k r h
    ⟨H.1, H.2.2.2⟩

theorem rec_correct_ofModule {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} (l : Nat)
    (hb : (MemoryState.ofModule M l).nextBase < 2 ^ 64)
    (hnames : namesB dsRec = true)
    (hfl : ∀ fn ∈ declFns (IProg.ofDecls dsRec) dsRec (emitted dsRec rootRec), FuncShaped M Tm fn)
    (halloc : ∀ a m, interpretSym M (sym "pg_alloc") a m = pgAlloc a m) :
    ∀ k r, knotCall Tm (rtOf dsRec (compiled dsRec rootRec).widths) (IProg.ofDecls dsRec)
        (declFns (IProg.ofDecls dsRec) dsRec (emitted dsRec rootRec)) k (sym (mangle (nameStr rootRec))) #[] (MemoryState.ofModule M l) = .ok r →
      interpretSym M (sym (mangle (nameStr rootRec))) #[] (MemoryState.ofModule M l) = .ok r ∧
      ∃ rv, r.2 = #[rv] ∧ Rv (rtOf dsRec (compiled dsRec rootRec).widths) r.1 (.obj) (.ctor lnS [.ctor lnS [.ctor lnS [.ctor lnS [.ctor lnZ [] []] []] []] []] []) rv :=
  fun k r h =>
    have H := (rec_correct hnames hfl halloc (ofModule_ok M l hb).1 (ofModule_ok M l hb).2).2 k r h
    ⟨H.1, H.2.2.2⟩

theorem w_correct_ofModule {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} (l : Nat)
    (hb : (MemoryState.ofModule M l).nextBase < 2 ^ 64)
    (hnames : namesB2 dsW = true)
    (hfl : ∀ fn ∈ fns2 (IProg.ofDecls dsW) dsW (emitted dsW mainName) [kcName], FuncShaped M Tm fn)
    (happ : ApplyLink M Tm)
    (halloc : ∀ a m, interpretSym M (sym "pg_alloc") a m = pgAlloc a m) :
    ∀ k r, knotCall2 Tm (rtOf dsW (compiled dsW mainName).widths) (IProg.ofDecls dsW)
        (fns2 (IProg.ofDecls dsW) dsW (emitted dsW mainName) [kcName]) k (sym (mangle (nameStr mainName))) #[] (MemoryState.ofModule M l) = .ok r →
      interpretSym M (sym (mangle (nameStr mainName))) #[] (MemoryState.ofModule M l) = .ok r ∧
      ∃ rv, r.2 = #[rv] ∧ Rv (rtOf dsW (compiled dsW mainName).widths) r.1 (.obj) (.ctor ciUnit [] []) rv :=
  fun k r h =>
    have H := (w_correct hnames hfl happ halloc (ofModule_ok M l hb).1 (ofModule_ok M l hb).2).2 k r h
    ⟨H.1, H.2.2.2⟩


/-! ## With the masked link (no hypothesis on VeIR's call results)

`pure_veir_correctC_ds`: the link of each emitted function is `FuncShapedC` (the shapes for
every oracle whose results conform to `tyOf`), which needs, besides the shapes `#veir_shapes`
checks, that each call operation's result type is the declared result type `tyOf` gives for its
callee; `callTypesB` evaluates that on the functions of the knot. -/

def callTypesB (fns : List MFunc) : Bool :=
  fns.all fun fn => fn.blocks.all fun b => b.ops.toList.all fun
    | .call _ rty f _ => tyOf fns (sym f) == some rty
    | _ => true

#eval callTypesB (declFns (IProg.ofDecls dsCall) dsCall (emitted dsCall rootCall))
#eval callTypesB (declFns (IProg.ofDecls dsRec) dsRec (emitted dsRec rootRec))
#eval callTypesB (declFns (IProg.ofDecls dsClo2) dsClo2 (emitted dsClo2 rootClo2))

theorem callC_correct {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {m₀ : MemoryState}
    (hnames : namesB dsCall = true)
    (hsh : ∀ fn ∈ declFns (IProg.ofDecls dsCall) dsCall (emitted dsCall rootCall),
      FuncShapedC M Tm (tyOf (declFns (IProg.ofDecls dsCall) dsCall (emitted dsCall rootCall))) fn)
    (halloc : ∀ a m, interpretSym M (sym "pg_alloc") a m = pgAlloc a m)
    (hheap : HeapInv m₀) (hglob : GlobalsOK m₀) :
    ∀ k r, knotCallC Tm (rtOf dsCall (compiled dsCall rootCall).widths) (IProg.ofDecls dsCall)
        (declFns (IProg.ofDecls dsCall) dsCall (emitted dsCall rootCall)) k
        (sym (mangle (nameStr rootCall))) #[] m₀ = .ok r →
      interpretSym M (sym (mangle (nameStr rootCall))) #[] m₀ = .ok r ∧
      ∃ rv, r.2 = #[rv] ∧ Rv (rtOf dsCall (compiled dsCall rootCall).widths) r.1 (.u 8) (.num 0) rv :=
  fun k r h =>
    have H := (pure_veir_correctC_ds call_frag hnames call_ar tm_ptr tm_int hsh halloc hheap hglob
      (d := dsCall[1]) ⟨rfl, ⟨_, rfl⟩, rfl, rfl⟩ call_eval).2 k r h
    ⟨H.1, H.2.2.2⟩

theorem recC_correct {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {m₀ : MemoryState}
    (hnames : namesB dsRec = true)
    (hsh : ∀ fn ∈ declFns (IProg.ofDecls dsRec) dsRec (emitted dsRec rootRec),
      FuncShapedC M Tm (tyOf (declFns (IProg.ofDecls dsRec) dsRec (emitted dsRec rootRec))) fn)
    (halloc : ∀ a m, interpretSym M (sym "pg_alloc") a m = pgAlloc a m)
    (hheap : HeapInv m₀) (hglob : GlobalsOK m₀) :
    ∀ k r, knotCallC Tm (rtOf dsRec (compiled dsRec rootRec).widths) (IProg.ofDecls dsRec)
        (declFns (IProg.ofDecls dsRec) dsRec (emitted dsRec rootRec)) k
        (sym (mangle (nameStr rootRec))) #[] m₀ = .ok r →
      interpretSym M (sym (mangle (nameStr rootRec))) #[] m₀ = .ok r ∧
      ∃ rv, r.2 = #[rv] ∧ Rv (rtOf dsRec (compiled dsRec rootRec).widths) r.1 .obj
        (.ctor lnS [.ctor lnS [.ctor lnS [.ctor lnS [.ctor lnZ [] []] []] []] []] []) rv :=
  fun k r h =>
    have H := (pure_veir_correctC_ds rec_frag hnames rec_ar tm_ptr tm_int hsh halloc hheap hglob
      (d := dsRec[1]) ⟨rfl, ⟨_, rfl⟩, rfl, rfl⟩ rec_eval).2 k r h
    ⟨H.1, H.2.2.2⟩

/- `#eval`: the call operations of the closure program have the result types `tyOf2` gives. -/
#eval (fns2 (IProg.ofDecls dsW) dsW (emitted dsW mainName) [kcName]).all fun fn => fn.blocks.all fun b =>
  b.ops.toList.all fun
    | .call _ rty f _ => tyOf2 (fns2 (IProg.ofDecls dsW) dsW (emitted dsW mainName) [kcName]) (sym f) == some rty
    | _ => true

/-- The written closure program through the knot with closures and the masked link. -/
theorem wC_correct {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} (l : Nat)
    (hb : (MemoryState.ofModule M l).nextBase < 2 ^ 64)
    (hnames : namesB2 dsW = true)
    (hsh : ∀ fn ∈ fns2 (IProg.ofDecls dsW) dsW (emitted dsW mainName) [kcName],
      FuncShapedC M Tm (tyOf2 (fns2 (IProg.ofDecls dsW) dsW (emitted dsW mainName) [kcName])) fn)
    (happ : ApplyLinkC M Tm)
    (halloc : ∀ a m, interpretSym M (sym "pg_alloc") a m = pgAlloc a m) :
    ∀ k r, knotCall2C Tm (rtOf dsW (compiled dsW mainName).widths) (IProg.ofDecls dsW)
        (fns2 (IProg.ofDecls dsW) dsW (emitted dsW mainName) [kcName]) k
        (sym (mangle (nameStr mainName))) #[] (MemoryState.ofModule M l) = .ok r →
      interpretSym M (sym (mangle (nameStr mainName))) #[] (MemoryState.ofModule M l) = .ok r ∧
      ∃ rv, r.2 = #[rv] ∧ Rv (rtOf dsW (compiled dsW mainName).widths) r.1 .obj (.ctor ciUnit [] []) rv :=
  fun k r h =>
    have H := (pure_veir_correct2C_ds w_frag hnames w_clos w_ar tm_ptr tm_int hsh happ halloc
      (ofModule_ok M l hb).1 (ofModule_ok M l hb).2 (d := mainDecl) ⟨rfl, ⟨_, rfl⟩, rfl, rfl⟩ w_eval).2 k r h
    ⟨H.1, H.2.2.2⟩

end PureVeirTest.MainNonVacuity
