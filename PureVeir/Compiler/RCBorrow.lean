module

public import PureVeir.Compiler.RC
import all Lean.Compiler.LCNF.Basic

/-!
# Borrowed parameters in the reference-counting pass

The owned-only pass `PureVeir.Compiler.RC.rcDecl` is owned-only: every object parameter owns one
reference. This module adds the borrowed parameters of Ullrich and de Moura ("Counting Immutable
Beans", IFL 2019, §5; Lean's `InferBorrow` and `ExplicitRC`).

* `inferBorrow P roots`: a signature (per declaration reached from `roots`, per parameter, `true`
  for owned). A parameter is owned if the body consumes it: it is a field of a constructor or a
  partial application, the closure or an argument of a closure application, the returned
  variable, an argument of a `jmp` (join-point parameters are owned), an argument at an owned
  parameter of a declaration, or a variable projected from it is consumed (`let z := oproj i x`
  with `z` consumed makes `x` owned). In a tail call of a declaration (`let z := g ys; return z`,
  or `let z := g ys; jmp j z` to a join point that returns its parameter, directly or through
  another such join point), an owned argument makes the parameter of `g` owned, so that no `dec`
  follows the call (Lean's `preserveTailCall`). Entry points (`roots`) and the names of partial applications (reached
  through closures: `g._clo` passes owned arguments) keep owned parameters. A fixpoint over all
  reached declarations (mutual recursion included), from all parameters borrowed.
* `rcCodeB`: the owned-only insertion with borrowed variables `bor` (the borrowed parameters and, with
  `projB`, the projections of borrowed variables, as in Lean's `ExplicitRC`). A borrowed variable
  holds no reference: it is never decremented, and it is incremented at each owning use. At a
  call of a declaration, an owned variable at a borrowed parameter is passed without `inc`; if it
  dies there it is decremented after the call (and incremented once more before the call when it
  is also consumed by the same call).
* `rcDeclB`, `rcProgB`: the pass on declarations and programs under a signature; the owned-only
  `rcDecl`/`rcProg` are the signature that owns every parameter (`rcCodeB` with `bor = []` makes
  the same choices as `rcCode`).

Nothing here is proved; see `PureVeir/Proof/RCBorrow*.lean`.
-/

@[expose] public section

namespace PureVeir.Compiler.RCB

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler.RC

/-! ## Names of a program -/

/-- The names of the `fap` and `pap` values of code. -/
def callees : Code .impure → List Name
  | .let d k =>
    (match d.value with | .fap f _ _ | .pap f _ _ => [f] | _ => []) ++ callees k
  | .jp d k => callees d.value ++ callees k
  | .cases cs => cs.alts.attach.toList.flatMap fun ⟨a, _⟩ => callees a.getCode
  | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _ => callees k
  | _ => []
termination_by c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (cases d; simp [FunDecl.value]; omega)
    | (rename_i h; have := Array.sizeOf_lt_of_mem h; have := Alt.sizeOf_getCode_lt a
       have := Cases.sizeOf_alts_lt cs; omega)

/-- The names of the `pap` values of code. -/
def papNames : Code .impure → List Name
  | .let d k => (match d.value with | .pap f _ _ => [f] | _ => []) ++ papNames k
  | .jp d k => papNames d.value ++ papNames k
  | .cases cs => cs.alts.attach.toList.flatMap fun ⟨a, _⟩ => papNames a.getCode
  | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _ => papNames k
  | _ => []
termination_by c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (cases d; simp [FunDecl.value]; omega)
    | (rename_i h; have := Array.sizeOf_lt_of_mem h; have := Alt.sizeOf_getCode_lt a
       have := Cases.sizeOf_alts_lt cs; omega)

/-- The body of a declaration with code. -/
def bodyOf (P : IProg) (f : Name) : Option (Decl .impure × Code .impure) :=
  match P.decl? f with
  | some d => match d.value with
    | .code b => some (d, b)
    | .extern _ => none
  | none => none

/-- The declarations with code reached from `roots` through `fap` and `pap` (a worklist bounded
    as `compileProg`'s). -/
def reach (P : IProg) (roots : List Name) : List Name :=
  go 100000 roots []
where
  go : Nat → List Name → List Name → List Name
  | 0, _, acc => acc.reverse
  | _, [], acc => acc.reverse
  | n + 1, f :: todo, acc =>
    if acc.contains f then go n todo acc
    else match bodyOf P f with
      | some (_, b) => go n (todo ++ callees b) (f :: acc)
      | none => go n todo acc

/-! ## Signatures -/

/-- A borrow signature: per declaration, per parameter, `true` if owned. A declaration or a
    position without entry is owned. -/
abbrev Sig := List (Name × List Bool)

def Sig.flags (S : Sig) (f : Name) : Option (List Bool) := (S.find? (·.1 == f)).map (·.2)

/-- Whether the parameter `i` of `f` is owned. -/
def Sig.owned (S : Sig) (f : Name) (i : Nat) : Bool :=
  match S.flags f with
  | some fl => fl.getD i true
  | none => true

def Sig.set (S : Sig) (f : Name) (fl : List Bool) : Sig :=
  (f, fl) :: S.filter (·.1 != f)

def isObjParam (p : Param .impure) : Bool :=
  match rtyOf p.type with | .ok .obj => true | _ => false

/-- The flags of the owned-only context (`Ctx.params`): `true` at an owned object parameter; `none` for a
    name without code (a builtin, whose arguments are all borrowed). -/
def paramFlagsB (P : IProg) (S : Sig) (f : Name) : Option (List Bool) :=
  match P.decl? f with
  | some d => some (d.params.toList.zipIdx.map fun (p, i) => isObjParam p && S.owned f i)
  | none => none

/-! ## Owning uses -/

/-- The variables at the positions of `args` whose flag is `true` (missing flags: `true`). -/
def flaggedVars (fl : List Bool) (args : Array (Arg .impure)) : List FVarId :=
  args.toList.zipIdx.filterMap fun (a, i) =>
    match a with
    | .fvar x => if fl.getD i true then some x else none
    | _ => none

/-- The variables at the positions of `args` whose flag is `false`. -/
def unflaggedVars (fl : List Bool) (args : Array (Arg .impure)) : List FVarId :=
  args.toList.zipIdx.filterMap fun (a, i) =>
    match a with
    | .fvar x => if fl.getD i true then none else some x
    | _ => none

/-- The variables that a `let` value consumes under the parameter flags `F` (object positions
    are filtered by the caller). -/
def ownUsesLet (F : Name → Option (List Bool)) : LetValue .impure → List FVarId
  | .ctor _ args _ | .pap _ args _ => argsVars args
  | .fvar f args => f :: argsVars args
  | .fap f args _ => match F f with
    | some fl => flaggedVars fl args
    | none => []
  | .reset _ x _ => [x]
  | .reuse x _ _ args _ => x :: argsVars args
  | _ => []

/-- The variables code consumes (with join-point parameters owned). -/
def ownUses (F : Name → Option (List Bool)) : Code .impure → List FVarId
  | .let d k => ownUsesLet F d.value ++ ownUses F k
  | .jp d k => ownUses F d.value ++ ownUses F k
  | .jmp _ args => argsVars args
  | .cases cs => cs.alts.attach.toList.flatMap fun ⟨a, _⟩ => ownUses F a.getCode
  | .return x => [x]
  | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _ => ownUses F k
  | _ => []
termination_by c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (cases d; simp [FunDecl.value]; omega)
    | (rename_i h; have := Array.sizeOf_lt_of_mem h; have := Alt.sizeOf_getCode_lt a
       have := Cases.sizeOf_alts_lt cs; omega)

/-- The projections `(z, x)` of `let z := oproj i x` in code. -/
def projs : Code .impure → List (FVarId × FVarId)
  | .let d k => (match d.value with | .oproj _ x _ => [(d.fvarId, x)] | _ => []) ++ projs k
  | .jp d k => projs d.value ++ projs k
  | .cases cs => cs.alts.attach.toList.flatMap fun ⟨a, _⟩ => projs a.getCode
  | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _ => projs k
  | _ => []
termination_by c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (cases d; simp [FunDecl.value]; omega)
    | (rename_i h; have := Array.sizeOf_lt_of_mem h; have := Alt.sizeOf_getCode_lt a
       have := Cases.sizeOf_alts_lt cs; omega)

/-- Whether `args` is the single variable `z`. -/
def argsIs (args : Array (Arg .impure)) (z : FVarId) : Bool :=
  match args.toList with
  | [Arg.fvar y] => y == z
  | _ => false

/-- The tail calls of code: `let z := fap g ys; return z`, and `let z := fap g ys; jmp j z` to a
    join point of `rj` (join points whose body returns their only parameter, directly or by such
    a jump; pass B and the λpure passes leave such join points after a `cases`). -/
def tailCalls (rj : List FVarId) : Code .impure → List (Name × Array (Arg .impure))
  | .let d k =>
    (match d.value, k with
     | .fap g ys _, .return z => if z == d.fvarId then [(g, ys)] else []
     | .fap g ys _, .jmp j args => if rj.contains j && argsIs args d.fvarId then [(g, ys)] else []
     | _, _ => []) ++ tailCalls rj k
  | .jp d k =>
    let ret := match d.params.toList, d.value with
      | [p], .return z => z == p.fvarId
      | [p], .jmp j' args => rj.contains j' && argsIs args p.fvarId
      | _, _ => false
    tailCalls rj d.value ++ tailCalls (if ret then d.fvarId :: rj else rj) k
  | .cases cs => cs.alts.attach.toList.flatMap fun ⟨a, _⟩ => tailCalls rj a.getCode
  | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _ => tailCalls rj k
  | _ => []
termination_by c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (cases d; simp [FunDecl.value]; omega)
    | (rename_i h; have := Array.sizeOf_lt_of_mem h; have := Alt.sizeOf_getCode_lt a
       have := Cases.sizeOf_alts_lt cs; omega)

/-- Close `S` under the projections backwards: `z ∈ S` and `(z, x)` give `x ∈ S`. -/
def closeBack (E : List (FVarId × FVarId)) : Nat → List FVarId → List FVarId
  | 0, S => S
  | n + 1, S =>
    let S' := S ++ (E.filter fun (z, x) => S.contains z && !S.contains x).map (·.2)
    if S'.length == S.length then S else closeBack E n S'

/-- Close `B` under the projections forwards: `x ∈ B` and `(z, x)` give `z ∈ B`. -/
def closeFwd (E : List (FVarId × FVarId)) : Nat → List FVarId → List FVarId
  | 0, B => B
  | n + 1, B =>
    let B' := B ++ (E.filter fun (z, x) => B.contains x && !B.contains z).map (·.1)
    if B'.length == B.length then B else closeFwd E n B'

/-- The borrowed variables of a body under the signature: the borrowed object parameters and, with
    `projB`, the projections of borrowed variables. -/
def borVars (projB : Bool) (S : Sig) (f : Name) (d : Decl .impure) (b : Code .impure) : List FVarId :=
  let E := projs b
  let ps := d.params.toList.zipIdx.filterMap fun (p, i) =>
    if isObjParam p && !S.owned f i then some p.fvarId else none
  if projB then closeFwd E (E.length + 1) ps else ps

/-- One round of the inference for the declaration `f`: the parameters the body consumes
    (directly or through a projection) become owned. -/
def ownRound (P : IProg) (S : Sig) (f : Name) (d : Decl .impure) (b : Code .impure) : List Bool :=
  let E := projs b
  let own := closeBack E (E.length + 1) (ownUses (paramFlagsB P S) b)
  d.params.toList.zipIdx.map fun (p, i) => S.owned f i || own.contains p.fvarId

/-- The tail-call rule for the body of `f`: an owned object argument of a tail call of a
    declaration makes the parameter owned. -/
def tailRound (projB : Bool) (P : IProg) (S : Sig) (f : Name) (d : Decl .impure) (b : Code .impure) :
    Sig :=
  let bor := borVars projB S f d b
  (tailCalls [] b).foldl (fun S (g, ys) =>
    match bodyOf P g with
    | some (dg, _) =>
      let fl := dg.params.toList.zipIdx.map fun (_, i) =>
        S.owned g i || match ys[i]? with
          | some (.fvar y) => !bor.contains y
          | _ => false
      S.set g fl
    | none => S) S

/-- One round over all declarations. -/
def round (projB : Bool) (P : IProg) (fs : List Name) (keep : List Name) (S : Sig) : Sig :=
  fs.foldl (fun S f =>
    if keep.contains f then S else
    match bodyOf P f with
    | some (d, b) => tailRound projB P (S.set f (ownRound P S f d b)) f d b
    | none => S) S

/-- The number of owned flags (the measure of the fixpoint). -/
def Sig.ownedCount (S : Sig) (fs : List Name) : Nat :=
  (fs.map fun f => ((S.flags f).getD []).countP id).sum

/-- **Borrow inference**: the fixpoint of `round` from all parameters borrowed, except the entry
    points `roots` and the names of partial applications. `projB`: the choice of `rcCodeB` for the
    projections of borrowed variables (borrowed, or incremented), which the tail-call rule follows. -/
def inferBorrow (P : IProg) (roots : List Name) (projB : Bool := true) : Sig :=
  let fs := reach P roots
  let keep := roots ++ fs.flatMap fun f => match bodyOf P f with
    | some (_, b) => papNames b
    | none => []
  let S0 : Sig := fs.filterMap fun f => match bodyOf P f with
    | some (d, _) => some (f, d.params.toList.map fun _ => keep.contains f)
    | none => none
  let n := (fs.map fun f => match bodyOf P f with | some (d, _) => d.params.size | none => 0).sum
  go fs keep (n + 2) S0
where
  go (fs keep : List Name) : Nat → Sig → Sig
  | 0, S => S
  | k + 1, S =>
    let S' := round projB P fs keep S
    if S'.ownedCount fs == S.ownedCount fs then S' else go fs keep k S'

/-! ## The insertion with borrowed variables -/

/-- The owned-only context with the borrowed variables `bor` (they hold no reference) and the choice
    `projB` (a projection of a borrowed variable is borrowed; otherwise it is incremented). -/
structure CtxB extends RC.Ctx where
  bor : List FVarId := []
  projB : Bool := true

/-- The object variables at borrowed parameters of a call of a declaration with code. -/
def borUses (C : CtxB) : LetValue .impure → List FVarId
  | .fap f args _ => match C.params f with
    | some fl => (unflaggedVars fl args).filter C.isObj
    | none => []
  | _ => []

/-- The tail of a block with borrowed variables: one reference for each of `need` out of `Δ`
    (the owned-only `settle`), and one increment per need of a borrowed variable. -/
def settleB (C : CtxB) (Δ : List FVarId) (need : List FVarId) (k : Code .impure) : Code .impure :=
  decs (Δ.filter fun x => count need x == 0)
    (incs (Δ.map fun x => (x, count need x - 1))
      (incs ((need.eraseDups.filter fun x => C.bor.contains x && !Δ.contains x).map
        fun x => (x, count need x)) k))

/-- Insert `inc`/`dec` into code, with the owned variables `Δ` and the borrowed variables
    `C.bor`. -/
def rcCodeB (C : CtxB) (Δ : List FVarId) : Code .impure → Code .impure
  | .let d k =>
    let Lk := live C.toCtx k
    let cons := consumed C.toCtx d.value
    let consD := cons.eraseDups
    let bu := borUses C d.value
    -- before the let: owned variables as in the owned-only development, one more reference when also passed to a
    -- borrowed parameter; borrowed variables one increment per consumption
    let pre := consD.filterMap fun x =>
      if Δ.contains x then
        some (x, count cons x + (if Lk.contains x || bu.contains x then 1 else 0) - 1)
      else if C.bor.contains x then some (x, count cons x) else none
    let dead := Δ.filter fun x => !(Lk.contains x) && (!(consD.contains x) || bu.contains x)
    let y := d.fvarId
    let isProj := match d.value with | .oproj .. => true | _ => false
    let yBor := C.projB && C.isObj y && match d.value with
      | .oproj _ x _ => C.bor.contains x
      | _ => false
    let yOwned := C.isObj y && Lk.contains y && !yBor
    let Δ' := (Δ.filter fun x => Lk.contains x) ++ (if yOwned then [y] else [])
    let C' : CtxB := if yBor then { C with bor := y :: C.bor } else C
    let post : Code .impure → Code .impure := fun k => initAfter C.toCtx y d.value (
      let k := decs dead k
      if C.isObj y && !Lk.contains y && !isProj then mkDec y k
      else if isProj && yOwned then mkInc y 1 k else k)
    incs pre (.let d (post (rcCodeB C' Δ' k)))
  | .jp d k =>
    let b := (live C.toCtx d.value).filter fun x => !(d.params.toList.any (·.fvarId == x))
    let own := Δ.filter fun x => b.contains x
    let ps := objParams C.toCtx d.params
    let C' : CtxB := { C with jps := (d.fvarId, d.params.toList.map (fun p => C.isObj p.fvarId), own) :: C.jps }
    let lb := live C.toCtx d.value
    let body := decs (ps.filter fun x => !(lb.contains x))
      (rcCodeB C (own ++ ps.filter fun x => lb.contains x) d.value)
    .jp (funWith d body) (rcCodeB C' Δ k)
  | .jmp j args =>
    settleB C Δ (ownedArgs C.toCtx (C.jpObj j) args ++ C.jpFV j) (.jmp j args)
  | .cases cs =>
    .cases (cs.updateAlts (cs.alts.attach.map fun ⟨a, _⟩ =>
      let la := live C.toCtx a.getCode
      let Δa := Δ.filter fun x => la.contains x
      altWith a (decs (Δ.filter fun x => !(la.contains x)) (rcCodeB C Δa a.getCode))))
  | .return x => settleB C Δ (if C.isObj x then [x] else []) (.return x)
  | .unreach ty => .unreach ty
  | .uset x i y k h =>
    let Lk := live C.toCtx k
    .uset x i y (decs (Δ.filter fun z => !(Lk.contains z)) (rcCodeB C (Δ.filter Lk.contains) k)) h
  | .sset x i off y ty k h =>
    let Lk := live C.toCtx k
    .sset x i off y ty
      (decs (Δ.filter fun z => !(Lk.contains z)) (rcCodeB C (Δ.filter Lk.contains) k)) h
  | c => c
termination_by c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (cases d; simp [FunDecl.value]; omega)
    | (rename_i h; have := Array.sizeOf_lt_of_mem h; have := Alt.sizeOf_getCode_lt a
       have := Cases.sizeOf_alts_lt cs; omega)

/-! ## Declarations and programs -/

/-- The context of a declaration under the signature `S`: the owned-only, with the call flags of `S` and
    the borrowed object parameters. -/
def declCtxB (P : IProg) (S : Sig) (d : Decl .impure) (init : Bool := false) (projB : Bool := true) :
    CtxB :=
  let C := declCtx P d init
  { C with params := paramFlagsB P S
           bor := d.params.toList.zipIdx.filterMap fun (p, i) =>
             if C.isObj p.fvarId && !S.owned d.name i then some p.fvarId else none
           projB }

/-- The pass on a declaration under `S`: the owned object parameters as in the owned-only development, the borrowed ones
    hold no reference (never decremented). -/
def rcDeclB (P : IProg) (S : Sig) (d : Decl .impure) (init : Bool := false) (projB : Bool := true) :
    Decl .impure :=
  match d.value with
  | .code b =>
    let C := declCtxB P S d init projB
    let ps := (objParams C.toCtx d.params).filter fun x => !C.bor.contains x
    let lb := live C.toCtx b
    { d with value := .code (decs (ps.filter fun x => !(lb.contains x))
        (rcCodeB C (ps.filter fun x => lb.contains x) b)) }
  | .extern _ => d

/-- The pass on a program under `S`. -/
def rcProgB (P : IProg) (S : Sig) (init : Bool := false) (projB : Bool := true) : IProg :=
  { P with decl? := fun f => (P.decl? f).map (rcDeclB P S · init projB) }

end PureVeir.Compiler.RCB
