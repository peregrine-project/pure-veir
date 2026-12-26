import PureVeirTest.VeirFragmentScan

/-!
# Transcription of a closed λpure program as Lean terms (the whole-program development)

`#veir_transcribe t` replays Lean's compiler on `t` up to `toImpure`, closes the program
(`closeProgram`) and prints its declarations as Lean source (`Decl .impure` terms built with the
constructors of LCNF). The printed text is pasted into the non-vacuity file, where
`progCheck` compiles both the replayed program and the transcription with `compileProg` and
compares the printed modules and the λpure results.
-/

open Lean Lean.Compiler.LCNF Lean.Elab Lean.Elab.Command Lean.Meta
open PureVeir.Impure PureVeir.Compiler

namespace PureVeirTest.VeirTranscribe

def rs {α : Type} [Repr α] (a : α) : String := s!"({(repr a).pretty 1000000})"

def fvS (x : FVarId) : String := s!"(⟨{rs x.name}⟩ : FVarId)"

def argS : Arg .impure → String
  | .fvar x => s!"(.fvar {fvS x})"
  | .erased => ".erased"
  | .type e _ => s!"(.type {rs e})"

def argsS (as : Array (Arg .impure)) : String :=
  "#[" ++ ", ".intercalate (as.toList.map argS) ++ "]"

def ciS (i : CtorInfo) : String :=
  s!"(\{ name := {rs i.name}, cidx := {i.cidx}, size := {i.size}, usize := {i.usize}, ssize := {i.ssize} } : CtorInfo)"

def litS : LitValue → String
  | .nat n => s!"(.nat {n})"
  | .str s => s!"(.str {repr s})"
  | .uint8 v => s!"(.uint8 {v})"
  | .uint16 v => s!"(.uint16 {v})"
  | .uint32 v => s!"(.uint32 {v})"
  | .uint64 v => s!"(.uint64 {v})"
  | .usize v => s!"(.usize {v})"

def letValS : LetValue .impure → String
  | .lit l => s!"(.lit {litS l})"
  | .erased => ".erased"
  | .ctor i args _ => s!"(.ctor {ciS i} {argsS args})"
  | .oproj i x _ => s!"(.oproj {i} {fvS x})"
  | .uproj i x _ => s!"(.uproj {i} {fvS x})"
  | .sproj n off x _ => s!"(.sproj {n} {off} {fvS x})"
  | .fap f args _ => s!"(.fap {rs f} {argsS args})"
  | .pap f args _ => s!"(.pap {rs f} {argsS args})"
  | .fvar f args => s!"(.fvar {fvS f} {argsS args})"
  | _ => "(sorry_unsupported)"

def paramS (p : Param .impure) : String :=
  s!"(\{ fvarId := {fvS p.fvarId}, binderName := {rs p.binderName}, type := {rs p.type}, borrow := {p.borrow} } : Param .impure)"

def paramsS (ps : Array (Param .impure)) : String :=
  "#[" ++ ", ".intercalate (ps.toList.map paramS) ++ "]"

partial def codeS : Code .impure → String
  | .let d k =>
    s!"(.let (\{ fvarId := {fvS d.fvarId}, binderName := {rs d.binderName}, type := {rs d.type}, value := {letValS d.value} } : LetDecl .impure)\n  {codeS k})"
  | .jp d k =>
    s!"(.jp (FunDecl.mk {fvS d.fvarId} {rs d.binderName} {paramsS d.params} {rs d.type}\n  {codeS d.value})\n  {codeS k})"
  | .jmp j args => s!"(.jmp {fvS j} {argsS args})"
  | .cases cs =>
    let alts := cs.alts.toList.map fun
      | .ctorAlt i c _ => s!"(.ctorAlt {ciS i}\n  {codeS c})"
      | .default c => s!"(.default\n  {codeS c})"
      | .alt .. => "(sorry_unsupported)"
    s!"(.cases (.mk {rs cs.typeName} {rs cs.resultType} {fvS cs.discr} #[{", ".intercalate alts}]))"
  | .return x => s!"(.return {fvS x})"
  | .unreach e => s!"(.unreach {rs e})"
  | .sset x i off y ty k _ => s!"(.sset {fvS x} {i} {off} {fvS y} {rs ty}\n  {codeS k})"
  | .uset x i y k _ => s!"(.uset {fvS x} {i} {fvS y}\n  {codeS k})"
  | _ => "(sorry_unsupported)"

def declS (d : Decl .impure) : String :=
  match d.value with
  | .code c =>
    s!"(\{ name := {rs d.name}, levelParams := [], type := {rs d.type}, params := {paramsS d.params},\n  value := .code\n  {codeS c}, inlineAttr? := none } : Decl .impure)"
  | .extern _ => "(sorry_extern)"

elab "#veir_transcribe " id:ident : command => liftTermElabM do
  let n ← realizeGlobalConstNoOverloadWithInfo id
  let (decls, env) ← replayImpure n
  let (m, _) ← closeProgram env decls
  let ds := m.toList.map (·.2)
  logInfo m!"[{",\n".intercalate (ds.map declS)}]"

end PureVeirTest.VeirTranscribe
