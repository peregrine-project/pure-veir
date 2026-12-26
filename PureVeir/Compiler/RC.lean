module

public import PureVeir.Compiler.Emit
import all Lean.Compiler.LCNF.Basic

/-!
# Reference counting on λpure: an owned-only `inc`/`dec` insertion pass

`rcDecl P d` inserts `inc` and `dec` instructions (Lean's `Code.inc`, `Code.dec`) into the body of
the λpure declaration `d`. It is the owned-only variant of the algorithm of Lean's `ExplicitRC`
(Ullrich and de Moura, "Counting immutable beans", IFL 2019, §4) without borrow inference: every
parameter, `let` binder and join-point parameter of object representation (`rtyOf` is `.obj`)
owns one reference.

* An *owning* use consumes one reference: the object fields of `ctor`, the arguments of `fap` at
  object parameters of a declaration with code, the arguments of `pap`, the closure and the
  arguments of `fvar` (`pg_apply_1` consumes both), the variable of `return`, the arguments of
  `jmp` at object parameters, and the owned free variables of the body of the join point a `jmp`
  enters.
* A *borrowing* use reads the object: the discriminant of `cases`, the object of `oproj`, `uproj`,
  `sproj`, `uset`, `sset`, the arguments of builtins (which do not consume their arguments), and
  the arguments of `fap` at scalar parameters.
* Before an owning use that is not the last, the variable is incremented; after the last use of a
  variable that is not consumed there, it is decremented. A `cases` alternative starts by
  decrementing the owned variables it does not use; a `return` or `jmp` decrements every owned
  variable it does not consume.
* `let y := oproj i x` borrows a field of `x`: `inc y` follows it (before a `dec x`).

`eraseRC` removes the `inc` and `dec` instructions; `eraseRC (rcCode …) = c` for code without them
(`PureVeir.Proof.RCPass`).
-/

@[expose] public section

namespace PureVeir.Compiler.RC

open Lean Lean.Compiler.LCNF PureVeir.Impure

/-! ## Free variables -/

/-- An alternative with its code replaced (`Alt.updateCode` is opaque). -/
def altWith : Alt .impure → Code .impure → Alt .impure
  | .alt n ps _ h, c => .alt n ps c h
  | .ctorAlt i _ h, c => .ctorAlt i c h
  | .default _, c => .default c

/-- A join-point declaration with its body replaced. -/
def funWith (d : FunDecl .impure) (c : Code .impure) : FunDecl .impure :=
  .mk d.fvarId d.binderName d.params d.type c

/-- The variables an argument reads. -/
def argVars : Arg .impure → List FVarId
  | .fvar x => [x]
  | _ => []

def argsVars (args : Array (Arg .impure)) : List FVarId := args.toList.flatMap argVars

/-- The variables a `let` value reads. -/
def letVars : LetValue .impure → List FVarId
  | .ctor _ args _ | .fap _ args _ | .pap _ args _ => argsVars args
  | .fvar f args => f :: argsVars args
  | .oproj _ x _ | .uproj _ x _ | .sproj _ _ x _ => [x]
  | .reset _ x _ => [x]
  | .reuse x _ _ args _ => x :: argsVars args
  | .box _ x _ | .unbox x _ | .isShared x _ => [x]
  | _ => []

/-- The free variables of code (with repetitions), where a `jmp j` reads the free variables `J j`
    of the body of `j`. -/
def fv (J : FVarId → List FVarId) : Code .impure → List FVarId
  | .let d k => letVars d.value ++ (fv J k).filter (· != d.fvarId)
  | .jp d k =>
    let b := (fv J d.value).filter fun x => !(d.params.toList.any (·.fvarId == x))
    fv (fun j => if j == d.fvarId then b else J j) k
  | .jmp j args => argsVars args ++ J j
  | .cases cs => cs.discr :: cs.alts.attach.toList.flatMap fun ⟨a, _⟩ => fv J a.getCode
  | .return x => [x]
  | .unreach _ => []
  | .uset x _ y k _ => x :: y :: fv J k
  | .sset x _ _ y _ k _ => x :: y :: fv J k
  | .inc x _ _ _ k _ | .dec x _ _ _ _ k _ => x :: fv J k
  | .oset x _ y k _ => x :: argVars y ++ fv J k
  | .setTag x _ k _ | .del x k _ => x :: fv J k
  | .fun _ k _ => fv J k
termination_by c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (cases d; simp [FunDecl.value]; omega)
    | (rename_i h; have := Array.sizeOf_lt_of_mem h; have := Alt.sizeOf_getCode_lt a
       have := Cases.sizeOf_alts_lt cs; omega)

/-! ## The inserted instructions -/

/-- `inc x` (`n` references, checked, not known persistent). -/
def mkInc (x : FVarId) (n : Nat) (k : Code .impure) : Code .impure := .inc x n true false k rfl

/-- `dec x` (one reference, checked, not known persistent). -/
def mkDec (x : FVarId) (k : Code .impure) : Code .impure := .dec x 1 true false none k rfl

/-- The marked `inc` (`check = false`, `persistent = true`) after an allocation: the emitter
    stores `hw`, the counted header word of the new object, over its persistent header. -/
def mkInit (x : FVarId) (hw : Nat) (k : Code .impure) : Code .impure := .inc x hw false true k rfl

/-- The counted header word of a new object: `m_rc = 1`, `m_cs_sz = size` (below `2^16`, else
    `0`), `m_other`, `m_tag` (`EmitRC.headerWordRC tag other size 1`). -/
def initWord (tag other size : Nat) : Nat :=
  headerWord tag other + (if size < 2 ^ 16 then size else 0) * 2 ^ 32 + 1

/-- The counted header word of the object a `let` value allocates (`allocObj` in `genLet`). -/
def initHdr : LetValue .impure → Option Nat
  | .ctor i _ _ => if i.size == 0 && i.usize == 0 && i.ssize == 0 then none
      else some (initWord i.cidx i.size (ctorBytes i.size i.usize i.ssize))
  | .pap _ args _ => some (initWord cloTag 0 (cloObjOff args.size))
  | _ => none

/-- Increments by the given counts (a count `0` inserts nothing). -/
def incs : List (FVarId × Nat) → Code .impure → Code .impure
  | [], k => k
  | (x, n) :: xs, k => if n == 0 then incs xs k else mkInc x n (incs xs k)

/-- Decrements of the given variables. -/
def decs : List FVarId → Code .impure → Code .impure
  | [], k => k
  | x :: xs, k => mkDec x (decs xs k)

/-! ## The pass -/

/-- What the pass knows: the variables of object representation, the representations of the
    parameters of the declarations with code (`none` for a builtin: all arguments borrowed), and,
    per join point, its parameters' object flags and the owned free variables of its body. -/
structure Ctx where
  isObj : FVarId → Bool
  params : Name → Option (List Bool)
  jps : List (FVarId × List Bool × List FVarId) := []
  /-- Initialise the header of every allocated object with a count (`mkInit`): the pass of the
      route with counted headers (`compileProgRC`). Without it, allocated objects keep the
      persistent header (the route of `compileDecl_rc_correct`). -/
  init : Bool := false

/-- After `let y := v`: the initialisation of the header of the object `v` allocates. -/
def initAfter (C : Ctx) (y : FVarId) (v : LetValue .impure) (k : Code .impure) : Code .impure :=
  if C.init && C.isObj y then
    match initHdr v with
    | some hw => mkInit y hw k
    | none => k
  else k

def Ctx.jpFV (C : Ctx) (j : FVarId) : List FVarId :=
  ((C.jps.find? (·.1 == j)).map (·.2.2)).getD []

def Ctx.jpObj (C : Ctx) (j : FVarId) : List Bool :=
  ((C.jps.find? (·.1 == j)).map (·.2.1)).getD []

/-- The object arguments at the positions whose flag is `true` (missing flags: `true`). -/
def ownedArgs (C : Ctx) (flags : List Bool) (args : Array (Arg .impure)) : List FVarId :=
  (args.toList.zipIdx.filterMap fun (a, i) =>
    match a with
    | .fvar x => if flags.getD i true && C.isObj x then some x else none
    | _ => none)

/-- The variables a `let` value consumes (owning uses, with repetitions). -/
def consumed (C : Ctx) : LetValue .impure → List FVarId
  | .ctor _ args _ | .pap _ args _ => ownedArgs C [] args
  | .fvar f args => (if C.isObj f then [f] else []) ++ ownedArgs C [] args
  | .fap f args _ =>
    match C.params f with
    | some flags => ownedArgs C flags args
    | none => []
  | _ => []

def count (xs : List FVarId) (x : FVarId) : Nat := xs.countP (· == x)

/-- Live variables of code in the context's join points. -/
def live (C : Ctx) (c : Code .impure) : List FVarId := fv C.jpFV c

/-- The tail of a block: give one reference for each of `need` (with repetitions) out of the
    owned set `Δ`, decrementing the owned variables not needed and incrementing those needed
    more than once. -/
def settle (Δ : List FVarId) (need : List FVarId) (k : Code .impure) : Code .impure :=
  decs (Δ.filter fun x => count need x == 0)
    (incs (Δ.map fun x => (x, count need x - 1)) k)

/-- The parameters of a join point or declaration of object representation. -/
def objParams (C : Ctx) (ps : Array (Param .impure)) : List FVarId :=
  ps.toList.filterMap fun p => if C.isObj p.fvarId then some p.fvarId else none

/-- Insert `inc`/`dec` into code, with the owned variables `Δ` (each holding one reference). -/
def rcCode (C : Ctx) (Δ : List FVarId) : Code .impure → Code .impure
  | .let d k =>
    let Lk := live C k
    let cons := consumed C d.value
    let consD := cons.eraseDups
    -- before the let: one more reference for every consumed variable still live after it, and
    -- for every repetition
    let pre := consD.filterMap fun x =>
      if Δ.contains x then some (x, count cons x + (if Lk.contains x then 1 else 0) - 1) else none
    -- the borrowed variables that die here, decremented after the let
    let dead := Δ.filter fun x => !(Lk.contains x) && !(consD.contains x)
    let y := d.fvarId
    let isProj := match d.value with | .oproj .. => true | _ => false
    let yOwned := C.isObj y && Lk.contains y
    let Δ' := (Δ.filter fun x => Lk.contains x) ++ (if yOwned then [y] else [])
    let post : Code .impure → Code .impure := fun k => initAfter C y d.value (
      let k := decs dead k
      -- an unused object result is released at once; a projection's is borrowed
      if C.isObj y && !Lk.contains y && !isProj then mkDec y k
      else if isProj && yOwned then mkInc y 1 k else k)
    incs pre (.let d (post (rcCode C Δ' k)))
  | .jp d k =>
    let b := (live C d.value).filter fun x => !(d.params.toList.any (·.fvarId == x))
    let own := Δ.filter fun x => b.contains x
    let ps := objParams C d.params
    let C' := { C with jps := (d.fvarId, d.params.toList.map (fun p => C.isObj p.fvarId), own) :: C.jps }
    -- the body: the owned free variables and the object parameters; unused parameters released
    let lb := live C d.value
    let body := decs (ps.filter fun x => !(lb.contains x))
      (rcCode C (own ++ ps.filter fun x => lb.contains x) d.value)
    .jp (funWith d body) (rcCode C' Δ k)
  | .jmp j args =>
    settle Δ (ownedArgs C (C.jpObj j) args ++ C.jpFV j) (.jmp j args)
  | .cases cs =>
    .cases (cs.updateAlts (cs.alts.attach.map fun ⟨a, _⟩ =>
      let la := live C a.getCode
      let Δa := Δ.filter fun x => la.contains x
      altWith a (decs (Δ.filter fun x => !(la.contains x)) (rcCode C Δa a.getCode))))
  | .return x => settle Δ (if C.isObj x then [x] else []) (.return x)
  | .unreach ty => .unreach ty
  | .uset x i y k h =>
    let Lk := live C k
    .uset x i y (decs (Δ.filter fun z => !(Lk.contains z)) (rcCode C (Δ.filter Lk.contains) k)) h
  | .sset x i off y ty k h =>
    let Lk := live C k
    .sset x i off y ty
      (decs (Δ.filter fun z => !(Lk.contains z)) (rcCode C (Δ.filter Lk.contains) k)) h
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

/-- The variables of object representation of code (`let` binders, join-point parameters). -/
def objVarsCode : Code .impure → List FVarId
  | .let d k =>
    (match rtyOf d.type with | .ok .obj => [d.fvarId] | _ => []) ++ objVarsCode k
  | .jp d k =>
    d.params.toList.filterMap (fun p => match rtyOf p.type with | .ok .obj => some p.fvarId | _ => none)
      ++ objVarsCode d.value ++ objVarsCode k
  | .cases cs => cs.alts.attach.toList.flatMap fun ⟨a, _⟩ => objVarsCode a.getCode
  | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _ => objVarsCode k
  | _ => []
termination_by c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (cases d; simp [FunDecl.value]; omega)
    | (rename_i h; have := Array.sizeOf_lt_of_mem h; have := Alt.sizeOf_getCode_lt a
       have := Cases.sizeOf_alts_lt cs; omega)

/-- The object flags of the parameters of a declaration with code; `none` for a builtin. -/
def paramFlags (P : IProg) (f : Name) : Option (List Bool) :=
  match P.decl? f with
  | some d => some (d.params.toList.map fun p => match rtyOf p.type with | .ok .obj => true | _ => false)
  | none => none

/-- The context of a declaration. -/
def declCtx (P : IProg) (d : Decl .impure) (init : Bool := false) : Ctx :=
  let objs := (d.params.toList.filterMap fun p =>
    match rtyOf p.type with | .ok .obj => some p.fvarId | _ => none) ++
    (match d.value with | .code b => objVarsCode b | _ => [])
  -- a list, not a hash set: the kernel evaluates the pass (`decide +kernel` in the tests)
  { isObj := fun x => objs.contains x, params := paramFlags P, init }

/-- The pass on a declaration: the object parameters are owned; those the body does not use are
    released at its start. -/
def rcDecl (P : IProg) (d : Decl .impure) (init : Bool := false) : Decl .impure :=
  match d.value with
  | .code b =>
    let C := declCtx P d init
    let ps := objParams C d.params
    let lb := live C b
    { d with value := .code (decs (ps.filter fun x => !(lb.contains x))
        (rcCode C (ps.filter fun x => lb.contains x) b)) }
  | .extern _ => d

/-- The pass on a program: every declaration with code. -/
def rcProg (P : IProg) (init : Bool := false) : IProg :=
  { P with decl? := fun f => (P.decl? f).map (rcDecl P · init) }

/-! ## Erasure -/

/-- Remove the `inc` and `dec` instructions. -/
def eraseRC : Code .impure → Code .impure
  | .let d k => .let d (eraseRC k)
  | .jp d k => .jp (funWith d (eraseRC d.value)) (eraseRC k)
  | .cases cs => .cases (cs.updateAlts (cs.alts.attach.map fun ⟨a, _⟩ => altWith a (eraseRC a.getCode)))
  | .uset x i y k h => .uset x i y (eraseRC k) h
  | .sset x i off y ty k h => .sset x i off y ty (eraseRC k) h
  | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _ => eraseRC k
  | c => c
termination_by c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (cases d; simp [FunDecl.value]; omega)
    | (rename_i h; have := Array.sizeOf_lt_of_mem h; have := Alt.sizeOf_getCode_lt a
       have := Cases.sizeOf_alts_lt cs; omega)

end PureVeir.Compiler.RC
