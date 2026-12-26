import PureVeirTest.Replay

/-!
# Differential testing of the impure semantics (PIR-SEM)

`#lcnf_check_impure f`, for a declaration `f` without parameters whose type has a `ToExpr`
instance, replays the compiler on `f` and on the test declarations it depends on up to `toImpure`
(`PureVeirTest.PassDiff.runGroup`, with the caches reset as `#lcnf_passdiff` resets them), closes the
result under references with the `toImpure` output of the stored mono declarations
(`PureVeir.Impure.closeProgram`), runs the impure semantics (`PureVeir.Impure.evalDecl`), and
compares the value with Lean's native evaluation of `f`. On agreement it logs the value; on a stuck
evaluation it names the construct (from a diagnostic copy of the interpreter), and on a mismatch it
gives the mismatch.

The comparison (`cmpImpure`) reads the native value with the constructor layouts of the compiler
(`getCtorLayout`): a constructor of an enumeration is its tag; a structure with one relevant field
(`hasTrivialImpureStructure?`) is that field; any other constructor is an object with the same
name and tag, whose object fields and scalar fields are compared through the layout. Numbers,
fixed-width numbers, `Char`, `Int`, strings and arrays as in `#lcnf_check_mono`.

Ported from `proof/LcnfProof/Test/ImpureCheck.lean` of lean-to-lambdabox (
45f6b84, Lean v4.35.0); `#lcnf_passdiff_impure` is not ported.

`set_option lcnfCheck.perturb true` makes `Nat.add` wrong by one (a negative control).
`set_option lcnfImpure.dump true` prints the `toImpure` output of the replayed declarations.
-/

open Lean Meta Elab Command Lean.Compiler.LCNF

namespace PureVeir.Impure
open PureVeirTest

register_option lcnfImpure.dump : Bool := {
  defValue := false
  descr := "#lcnf_check_impure: print the toImpure output of the replayed declarations"
}

partial def IVal.fmt : IVal → Format
  | .erased => "□"
  | .num n => format n
  | .str s => repr s
  | .ctor i [] [] => format i.name
  | .ctor i objs sc =>
    let f := objs.foldl (fun (f : Format) a => f ++ " " ++ a.fmt) (format i.name)
    Format.paren (sc.foldl (fun (f : Format) (k, m) => f ++ s!" #{k}={m}") f)
  | .pap f args => s!"<pap {f} {args.length}>"
  | .jp .. => "<join point>"

/-! ## Comparison with native values -/

/-- Whether an impure type is a scalar type (`Lean.Expr.isScalar` of `LCNF/Types.lean`). -/
def isScalarType (ty : Expr) : Bool :=
  match ty with
  | .const n [] => [``Float, ``Float32, ``UInt8, ``UInt16, ``UInt32, ``UInt64, ``USize].contains n
  | _ => false

/-- A native `Int` value: `OfNat.ofNat Int n _`, possibly under `Neg.neg`, or a literal that
`Expr.int?` reads. -/
partial def intLit? (e : Expr) : Option Int :=
  match_expr e with
  | OfNat.ofNat t n _ =>
    if t.isConstOf ``Int then (n.rawNatLit? <|> n.nat?).map Int.ofNat else none
  | Neg.neg t _ a => if t.isConstOf ``Int then (intLit? a).map (- ·) else none
  | _ => e.int?

/-- `none` if the impure value `v` and the native value `e` agree, else a mismatch. -/
partial def cmpImpure (v : IVal) (e : Expr) : MetaM (Option MessageData) := do
  let e ← instantiateMVars e
  let numCmp (k : Nat) : Option MessageData :=
    if let .num k' := v then (if k == k' then none else some m!"{k'} ≠ {k}")
    else some m!"{v.fmt} ≠ {k}"
  -- `Expr.nat?` also accepts `OfNat.ofNat Int n _`, which is compared as an `Int` below.
  let natType := match_expr e with | OfNat.ofNat t _ _ => t.isConstOf ``Nat | _ => true
  if let some k := (if natType then e.nat? else none) <|> e.rawNatLit? then return numCmp k
  if let some k := intLit? e then
    return match v with
      | .ctor i [.num m] _ =>
        let k' : Int := if i.name == ``Int.negSucc then .negSucc m else .ofNat m
        if k == k' then none else some m!"{v.fmt} ≠ {k}"
      | _ => some m!"{v.fmt} ≠ {k}"
  if let some k ← fixedNat? e then return numCmp k
  if e.isAppOfArity ``List.toArray 2 then
    return ← cmpImpure v (mkApp2 (mkConst ``Array.mk [Level.zero]) e.appFn!.appArg! e.appArg!)
  if let .lit (.strVal s) := e then
    return if let .str s' := v then (if s == s' then none else some m!"{repr s'} ≠ {repr s}")
      else some m!"{v.fmt} ≠ {repr s}"
  let .const c _ := e.getAppFn | return some m!"unexpected native value {e}"
  let some (.ctorInfo ci) := (← getEnv).find? c | do
    let e' ← whnf e
    if e' == e then return some m!"unexpected native value {e}" else return ← cmpImpure v e'
  let args := e.getAppArgs
  if let some info ← hasTrivialImpureStructure? ci.induct then
    let some a := args[ci.numParams + info.fieldIdx]? | return some m!"{c}: missing field"
    return ← cmpImpure v a
  let ty ← nameToImpureType ci.induct
  if isScalarType ty then return numCmp ci.cidx
  let layout ← getCtorLayout c
  match v with
  | .ctor i objs sc =>
    if i.name != c || i.cidx != layout.ctorInfo.cidx then return some m!"{i.name} ≠ {c}"
    for h : k in [0:layout.fieldInfo.size] do
      let some a := args[ci.numParams + k]? | return some m!"{c}: missing field {k}"
      let scalar (key : Nat) : MetaM (Option MessageData) := do
        match sc.find? (·.1 == key) with
        | some (_, m) => cmpImpure (.num m) a
        | none => return some m!"{c}: scalar field {key} not set"
      let r ← match layout.fieldInfo[k] with
        | .object j _ =>
          match objs[j]? with
          | some va => cmpImpure va a
          | none => pure (some m!"{c}: object field {j} missing")
        -- v4.36: an object field of a constructor with more than `maxCtorNumObjs` object fields
        -- is in the spill object at `depth`, reached through field `spillLinkIdx`.
        | .spilled depth j _ =>
          let rec spill : Nat → IVal → Option IVal
            | 0, .ctor _ os _ => os[j]?
            | d + 1, .ctor _ os _ => os[spillLinkIdx]?.bind (spill d)
            | _, _ => none
          match spill depth v with
          | some va => cmpImpure va a
          | none => pure (some m!"{c}: spilled field {depth}.{j} missing")
        | .usize j => scalar j
        | .scalar _ off _ => scalar (layout.ctorInfo.size + layout.ctorInfo.usize + off)
        | .erased | .void => pure none
      if let some m := r then return some m
    return none
  | _ => return some m!"{v.fmt} ≠ {e}"

/-! ## A diagnostic copy of the interpreter

The equations of `evalCode`, `evalLet`, `callDecl` and `applyVal`, with a description of the
construct at each stuck case. Used only to describe a `stuck` verdict of `evalDecl`. -/

def ivalDesc : IVal → String
  | .erased => "□" | .num n => s!"num {n}" | .str _ => "str"
  | .ctor i _ _ => s!"ctor {i.name}" | .pap f as => s!"pap {f}/{as.length}" | .jp .. => "jp"

def letDesc : LetValue .impure → String
  | .reset .. => "reset" | .reuse .. => "reuse" | .box .. => "box" | .unbox .. => "unbox"
  | .isShared .. => "isShared" | _ => "let"

def codeDesc : Code .impure → String
  | .unreach _ => "unreachable" | .oset .. => "oset" | .setTag .. => "setTag" | .inc .. => "inc"
  | .dec .. => "dec" | .del .. => "del" | _ => "code"

def dArgVals (ρ : IEnv) (args : Array (Arg .impure)) : PassDiff.DRes (List IVal) :=
  args.toList.mapM fun
    | .fvar x => .ofOption "unbound variable" (ρ.find? x)
    | _ => .ok .erased

mutual
  partial def diagCode (P : IProg) : Nat → IEnv → Code .impure → PassDiff.DRes IVal
    | 0, _, _ => .timeout
    | n + 1, ρ, .let d k => do
      let v ← diagLet P n ρ d.value
      diagCode P n ((d.fvarId, v) :: ρ) k
    | n + 1, ρ, .jp d k => diagCode P n ((d.fvarId, .jp ρ (jpParams d) d.value) :: ρ) k
    | n + 1, ρ, .jmp j args => do
      let vs ← dArgVals ρ args
      match ρ.find? j with
      | some (.jp ρ' ps body) =>
        if ps.length == vs.length then diagCode P n (bindParams ρ' ps vs) body
        else .stuck "jmp: arity"
      | _ => .stuck "jmp: not a join point"
    | n + 1, ρ, .cases c =>
      match ρ.find? c.discr with
      | some v =>
        match tagOf v with
        | some t =>
          match altForTag c.alts.toList t with
          | some code => diagCode P n ρ code
          | none => .stuck s!"cases {c.typeName}: no alternative for tag {t}"
        | none => .stuck s!"cases {c.typeName} on {ivalDesc v}"
      | none => .stuck "cases: unbound discriminant"
    | _ + 1, ρ, .return x => .ofOption "return: unbound variable" (ρ.find? x)
    | n + 1, ρ, .uset x i y k _ =>
      match setScalar ρ x y i with
      | .ok ρ' => diagCode P n ρ' k
      | _ => .stuck "uset"
    | n + 1, ρ, .sset x i off y _ k _ =>
      match setScalar ρ x y (i + off) with
      | .ok ρ' => diagCode P n ρ' k
      | _ => .stuck "sset"
    | _ + 1, _, c => .stuck (codeDesc c)

  partial def diagLet (P : IProg) : Nat → IEnv → LetValue .impure → PassDiff.DRes IVal
    | 0, _, _ => .timeout
    | _ + 1, _, .lit l => .ok (litVal l)
    | _ + 1, _, .erased => .ok .erased
    | _ + 1, ρ, .ctor i args _ => do
      let vs ← dArgVals ρ args
      if vs.length == i.size then .ok (.ctor i vs []) else .stuck s!"ctor {i.name}: size"
    | _ + 1, ρ, .oproj i x _ =>
      match ρ.find? x with
      | some (.ctor c objs _) => .ofOption s!"oproj {i} of {c.name}: out of range" objs[i]?
      | some v => .stuck s!"oproj {i} of {ivalDesc v}"
      | none => .stuck "oproj: unbound"
    | _ + 1, ρ, .uproj i x _ =>
      match scalarAt (ρ.find? x) i with | .ok v => .ok v | _ => .stuck "uproj"
    | _ + 1, ρ, .sproj m off x _ =>
      match scalarAt (ρ.find? x) (m + off) with | .ok v => .ok v | _ => .stuck "sproj"
    | n + 1, ρ, .fap f args _ => do
      let vs ← dArgVals ρ args
      diagCall P n f vs
    | _ + 1, ρ, .pap f args _ => do
      let vs ← dArgVals ρ args
      match P.arity? f with
      | some ar => if vs.length < ar then .ok (.pap f vs) else .stuck s!"pap {f}: not partial"
      | none => .stuck s!"pap {f}: no code and no builtin"
    | n + 1, ρ, .fvar f args => do
      let vs ← dArgVals ρ args
      match ρ.find? f with
      | some v => diagApply P n v vs
      | none => .stuck "application of an unbound variable"
    | _ + 1, _, v => .stuck (letDesc v)

  partial def diagCall (P : IProg) : Nat → Name → List IVal → PassDiff.DRes IVal
    | 0, _, _ => .timeout
    | n + 1, f, vs =>
      match P.decl? f with
      | some d =>
        match d.value with
        | .code body =>
          if d.params.size == vs.length then diagCode P n (bindParams [] (declParams d) vs) body
          else .stuck s!"fap {f}: arity {d.params.size}, {vs.length} arguments"
        | .extern _ => .stuck s!"extern {f}"
      | none =>
        match P.prim? f with
        | some (ar, g) =>
          if ar == vs.length then .ofOption s!"builtin {f} on {vs.map ivalDesc}" (g vs)
          else .stuck s!"builtin {f}: arity {ar}, {vs.length} arguments"
        | none => .stuck s!"{f}: no code and no builtin"

  partial def diagApply (P : IProg) : Nat → IVal → List IVal → PassDiff.DRes IVal
    | 0, _, _ => .timeout
    | _ + 1, v, [] => .ok v
    | n + 1, .pap f us, vs@(_ :: _) =>
      let all := us ++ vs
      match P.arity? f with
      | some ar =>
        if all.length < ar then .ok (.pap f all)
        else do
          let r ← diagCall P n f (all.take ar)
          diagApply P n r (all.drop ar)
      | none => .stuck s!"pap {f}: no code and no builtin"
    | _ + 1, v, _ :: _ => .stuck s!"application of {ivalDesc v}"
end

def diagDecl (P : IProg) (fuel : Nat) (c : Name) : PassDiff.DRes IVal :=
  match P.decl? c with
  | some d =>
    match d.value with
    | .code body => if d.params.isEmpty then diagCode P fuel [] body else .ok (.pap c [])
    | .extern _ => .stuck s!"extern {c}"
  | none => .stuck s!"{c}: no declaration"

/-! ## The commands -/

/-- The result of the impure semantics on `n`, in the program of the replayed declarations
`decls` closed in the environment `env`. -/
def impureVerdict (n : Name) (native : Expr) (decls : Array (Decl .impure)) (env : Environment)
    (fuel : Nat) (perturb : Bool := false) : MetaM (Except String IVal) := do
  let (m, failed) ← closeProgram env decls perturb
  let P := progOfMap m perturb
  let failMsg := if failed.isEmpty then "" else s!" (toImpure failed on {failed.toList})"
  match evalDecl P fuel n with
  | .ok v => match ← cmpImpure v native with
    | none => return .ok v
    | some msg => return .error s!"disagree: {← msg.toString}{failMsg}"
  | .timeout => return .error s!"timeout{failMsg}"
  | .stuck =>
    match diagDecl P fuel n with
    | .stuck why => return .error s!"stuck: {why}{failMsg}"
    | _ => return .error s!"stuck{failMsg}"

/-- Replay the pipeline of `n` and its dependencies up to `toImpure`: the `toImpure` output of
all replayed groups, the environment of the replay after the `toImpure` of `n`'s group, and the
mono declarations that `toImpure` received. -/
def replayImpureMono (n : Name) :
    MetaM (Array (Decl .impure) × Environment × Array (Decl .pure)) := do
  let groups ← PassDiff.depGroups n
  withoutModifyingEnv do
    unsafe PassDiff.resetSpecCache (groups.foldl (· ++ ·) #[])
    PassDiff.resetClosedTermCache (groups.foldl (· ++ ·) #[])
    let snaps ← groups.mapM fun g => do
      try (PassDiff.runGroup g).run
      catch e => throwError "#lcnf_check_impure: {n}: the replay of {g} fails: {e.toMessageData}"
    let imp := snaps.foldl (fun acc ss =>
      acc ++ ((ss.find? (·.pass == `toImpure)).map (·.imp)).getD #[]) #[]
    let some s := snaps.back!.find? (·.pass == `toImpure)
      | throwError "#lcnf_check_impure: {n}: no toImpure output"
    if lcnfImpure.dump.get (← getOptions) then
      for d in imp do
        logInfo m!"{← ppDecl' d .impure}"
    -- the input of `toImpure`: the output of `saveMono`, before `normalizeFVarIds`
    let mono := snaps.foldl (fun acc ss =>
      acc ++ ((ss.find? (·.pass == `saveMono)).bind (·.decls)).getD #[]) #[]
    return (imp, s.env, mono)

/-- `replayImpureMono` without the mono declarations. -/
def replayImpure (n : Name) : MetaM (Array (Decl .impure) × Environment) := do
  let (imp, env, _) ← replayImpureMono n
  return (imp, env)

/-- The clock of `#lcnf_check_impure`. -/
def impureFuel : Nat := 10000000

elab "#lcnf_check_impure " id:ident : command => liftTermElabM do
  let n ← realizeGlobalConstNoOverloadWithInfo id
  let ci ← getConstInfo n
  unless ci.levelParams.isEmpty do throwError "#lcnf_check_impure: {n} is universe polymorphic"
  let perturb := lcnfCheck.perturb.get (← getOptions)
  let te ← mkAppM ``ToExpr.toExpr #[mkConst n]
  let native ← unsafe evalExpr Expr (mkConst ``Expr) te
  let (decls, env) ← replayImpure n
  match ← impureVerdict n native decls env impureFuel perturb with
  | .ok v => logInfo m!"{n} = {v.fmt}"
  | .error msg => throwError "#lcnf_check_impure: {n}: {msg}"

end PureVeir.Impure
