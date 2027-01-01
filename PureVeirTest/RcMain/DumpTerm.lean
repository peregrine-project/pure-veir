import PureVeirTest.RcMain.Census

/-!
# A λpure dump as a closed Lean term

`dump_term% "p"` reads `perf/reuse-alloc/out/suite/p.k.is.lpure` with the parser of `Census.lean` at
elaboration and gives the list of its declarations as a term built from the constructors below, for
evaluation in the kernel. With `dump_num% "p"` the variables are numbers (`_pb.21` is
`.num _pb 21`) and not one string.
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler

namespace PureVeirTest.RcMain.Dump

abbrev C := Code .impure
abbrev L := LetValue .impure

def qTy (n : Name) : Lean.Expr := .const n []
def qFv (n : Name) : FVarId := ⟨n⟩
def qA (n : Name) : Arg .impure := .fvar ⟨n⟩
def qE : Arg .impure := .erased
def qCi (n : Name) (a b : Nat) : CtorInfo := { name := n, cidx := a, size := b, usize := 0, ssize := 0 }
def qPar (n : Name) : Param .impure :=
  { fvarId := ⟨n⟩, binderName := `x, type := .const `tobj [], borrow := false }
def qLit (n : Nat) : L := .lit (.nat n)
def qEr : L := .erased
def qProj (i : Nat) (x : Name) : L := .oproj i ⟨x⟩
def qFap (f : Name) (as : List (Arg .impure)) : L := .fap f as.toArray
def qPap (f : Name) (as : List (Arg .impure)) : L := .pap f as.toArray
def qAp (f : Name) (as : List (Arg .impure)) : L := .fvar ⟨f⟩ as.toArray
def qCtor (c : CtorInfo) (as : List (Arg .impure)) : L := .ctor c as.toArray
def qLet (x : Name) (t : Name) (v : L) (k : C) : C :=
  .let { fvarId := ⟨x⟩, binderName := `v, type := .const t [], value := v } k
def qJp (j : Name) (ps : List (Param .impure)) (b k : C) : C :=
  .jp (.mk ⟨j⟩ `j ps.toArray (.const `tobj []) b) k
def qJmp (j : Name) (as : List (Arg .impure)) : C := .jmp ⟨j⟩ as.toArray
def qRet (x : Name) : C := .return ⟨x⟩
def qAlt (c : CtorInfo) (k : C) : Alt .impure := .ctorAlt c k rfl
def qCases (x : Name) (as : List (Alt .impure)) : C := .cases (.mk `T (.const `tobj []) ⟨x⟩ as.toArray)
def qDecl (n : Name) (ps : List (Param .impure)) (b : C) : Decl .impure :=
  { name := n, levelParams := [], type := .const `tobj [], params := ps.toArray, value := .code b,
    inlineAttr? := none }

/-- `num`: the name of a variable is split at the dots. -/
def nm (num : Bool) (x : FVarId) : Lean.Expr :=
  toExpr (if num then Census.toName (x.name.toString (escape := false)) else x.name)

def app (f : Name) (as : Array Lean.Expr) : Lean.Expr := mkAppN (.const (`PureVeirTest.RcMain.Dump ++ f) []) as

def lst (ty : Lean.Expr) (as : List Lean.Expr) : Lean.Expr :=
  as.foldr (fun a l => mkApp3 (.const ``List.cons [.zero]) ty a l) (.app (.const ``List.nil [.zero]) ty)

def imp (n : Name) : Lean.Expr := .app (.const n []) (.const ``Purity.impure [])

def args (num : Bool) (as : Array (Arg .impure)) : Lean.Expr :=
  lst (imp ``Arg) (as.toList.map fun | .fvar x => app `qA #[nm num x] | _ => app `qE #[])

def ci (c : CtorInfo) : Lean.Expr := app `qCi #[toExpr c.name, toExpr c.cidx, toExpr c.size]

def val (num : Bool) : LetValue .impure → Except String Lean.Expr
  | .lit (.nat n) => .ok (app `qLit #[toExpr n])
  | .erased => .ok (app `qEr #[])
  | .oproj i x _ => .ok (app `qProj #[toExpr i, nm num x])
  | .fap f as _ => .ok (app `qFap #[toExpr f, args num as])
  | .pap f as _ => .ok (app `qPap #[toExpr f, args num as])
  | .fvar f as => .ok (app `qAp #[nm num f, args num as])
  | .ctor c as _ => if c.usize == 0 && c.ssize == 0 then .ok (app `qCtor #[ci c, args num as])
      else .error "scalar fields"
  | _ => .error "value"

def pars (num : Bool) (ps : Array (Param .impure)) : Lean.Expr :=
  lst (imp ``Param) (ps.toList.map fun p => app `qPar #[nm num p.fvarId])

partial def code (num : Bool) : Code .impure → Except String Lean.Expr
  | .let d k => do
    let .const t _ := d.type | throw "type"
    return app `qLet #[nm num d.fvarId, toExpr t, ← val num d.value, ← code num k]
  | .jp d k => return app `qJp #[nm num d.fvarId, pars num d.params, ← code num d.value, ← code num k]
  | .jmp j as => return app `qJmp #[nm num j, args num as]
  | .return x => return app `qRet #[nm num x]
  | .cases cs => do
    let as ← cs.alts.toList.mapM fun
      | .ctorAlt c k _ => return app `qAlt #[ci c, ← code num k]
      | _ => throw "alternative"
    return app `qCases #[nm num cs.discr, lst (imp ``Alt) as]
  | _ => throw "code"

def declE (num : Bool) (d : Decl .impure) : Except String Lean.Expr := do
  let .code b := d.value | throw "extern"
  return app `qDecl #[toExpr d.name, pars num d.params, ← code num b]

def term (num : Bool) (p : String) : IO Lean.Expr := do
  let s ← Census.readDump p
  match (do (← Census.decls (Census.lines s)).mapM (declE num) : Except String (List Lean.Expr)) with
  | .error e => throw (IO.userError s!"{p}: {e}")
  | .ok es => return lst (imp ``Decl) es

elab "dump_term% " s:str : term => term false s.getString
elab "dump_num% " s:str : term => term true s.getString

end PureVeirTest.RcMain.Dump
