import PureVeirTest.VeirHarness

/-!
# How much of the corpus the fragment of this file covers

The simulation of this file covers the code `CodeOK R Pg sl Δ rt Γ c` admits: `let` of `lit`
(fixed-width, or a `Nat` below `2^63` at an object binder), `erased`, `ctor`, `oproj`, `uproj`,
`sproj`, `fap` of a declaration of the program (`SigT`, any signature), `pap` and `fvar` with
object arguments, `cases` on an object or on a scalar, `jp`, `jmp`, `return`, `unreach`,
`sset`/`uset` in the initialisation chain of the constructor they follow, and self tail calls.

`#veir_fragment t₁ …` classifies every declaration of every compiled program by the first
construct of its body that falls outside that list, and reports the counts. It is a measurement
of the corpus, not a proof: the semantic premises of the theorems (`SrcOK`, the layout facts of
`R`, the specifications of the callees) are not checked here, so a declaration counted as
"inside" is one whose *constructs* the fragment admits.

The categories reported are:

* `inside`: every construct is one of the above;
* `prim`: a `fap`, `pap` or `fvar` of a name with no declaration in the program (the emitter
  compiles the primitives of `Pg.prim?` inline, and this file has no specification for them);
* `store`: an `sset`/`uset` that does not initialise the constructor it follows;
* `reset`, `reuse`, `oset`, `setTag`, `inc`, `dec`, `del`, `fun`: a construct the emitter itself
  rejects (`throwU`), so no compiled program contains one;
* `litBig`: a `Nat` literal of `2^63` or more (outside the first emitter table).
-/

namespace PureVeirTest.VeirFragmentScan

open Lean Lean.Compiler.LCNF Lean.Elab Lean.Elab.Command Lean.Meta
open PureVeir.Impure PureVeir.Compiler

/-- The first construct of a body outside the fragment, if any. -/
partial def outside (P : IProg) (self : Name) (chain : Option FVarId) :
    Code .impure → Option String
  | .let d k =>
    let here : Option String :=
      match d.value with
      | .lit (.nat n) => if n ≥ 2 ^ 63 then some "litBig" else none
      | .lit (.str _) => some "litStr"
      | .lit _ => none
      | .erased => none
      | .ctor _ _ => none
      | .oproj _ _ => none
      | .uproj _ _ => none
      | .sproj _ _ _ => none
      | .fap f args =>
        if f == self then none
        else if (P.decl? f).isSome then none else some "prim"
      | .pap f _ => if (P.decl? f).isSome then none else some "prim"
      | .fvar _ _ => none
      | .proj .. => some "proj"
      | .const .. => some "const"
      | .reset .. => some "reset"
      | .reuse .. => some "reuse"
      | .box .. => some "box"
      | .unbox .. => some "unbox"
      | .isShared .. => some "isShared"
    match here with
    | some s => some s
    | none =>
      let c := match d.value with
        | .ctor _ _ => some d.fvarId
        | _ => none
      outside P self c k
  | .jp d k => (outside P self none d.value).or (outside P self none k)
  | .cases cs =>
    cs.alts.foldl (fun acc alt => acc.or (outside P self none alt.getCode)) none
  | .sset x _ _ _ _ k _ =>
    if chain == some x then outside P self chain k else some "store"
  | .uset x _ _ k _ =>
    if chain == some x then outside P self chain k else some "store"
  | .return _ => none
  | .unreach _ => none
  | .jmp _ _ => none
  | .oset .. => some "oset"
  | .setTag .. => some "setTag"
  | .inc .. => some "inc"
  | .dec .. => some "dec"
  | .del .. => some "del"
  | .fun .. => some "fun"

/-- `#veir_fragment t₁ …`: the declarations of the compiled programs inside the fragment, and the
    first construct outside it for the others. -/
elab "#veir_fragment " ids:ident* : command => liftTermElabM do
  let mut nprog := 0
  let mut ndecl := 0
  let mut ninside := 0
  let mut counts : Array (String × Nat) := #[]
  for id in ids do
    let n ← realizeGlobalConstNoOverloadWithInfo id
    let r ← try
        let (decls, env) ← replayImpure n
        let (m, _) ← closeProgram env decls
        pure (some m)
      catch _ => pure none
    let some m := r | continue
    let P := progOfMap m
    let .ok _ := compileProg P [n] | continue
    nprog := nprog + 1
    for (_, d) in m.toList do
      ndecl := ndecl + 1
      match d.value with
      | .extern _ => pure ()
      | .code c =>
        match outside P d.name none c with
        | none => ninside := ninside + 1
        | some s =>
          counts := match counts.findIdx? (·.1 == s) with
            | some i => counts.modify i fun (a, c) => (a, c + 1)
            | none => counts.push (s, 1)
  let summary := ", ".intercalate (counts.toList.map fun (k, c) => s!"{k} {c}")
  logInfo m!"programs {nprog}, declarations {ndecl}, inside the fragment {ninside}; outside: {summary}"

end PureVeirTest.VeirFragmentScan
