import PureVeirTest.RcMain.BinTrees
import PureVeir.Proof.RcRlink.FrontS

/-!
# The counted program as a closed Lean term

The passes of `compileProgRCBR` are `partial`, so the kernel cannot run them. `cnt_term% X` evaluates the
constant `X : Cnt` at elaboration and gives the value as a term built from constructors, for evaluation
in the kernel. **No field is dropped**: a value with a part that the translation does not have gives an
error. So `cntE X = cntE Y` compares all of `X` and `Y`.
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof.RcRlink
open PureVeir.Proof.RcMain.Live.Reu

namespace PureVeirTest.RcRlink.Term

abbrev C := Code .impure
abbrev L := LetValue .impure

def qC (n : Name) : Lean.Expr := .const n []
def qF (n : Name) : FVarId := ⟨n⟩
def qAv (n : Name) : Arg .impure := .fvar ⟨n⟩
def qAe : Arg .impure := .erased
def qCi (n : Name) (a b c d : Nat) : CtorInfo := { name := n, cidx := a, size := b, usize := c, ssize := d }
def qPar (x b : Name) (t : Lean.Expr) (o : Bool) : Param .impure :=
  { fvarId := ⟨x⟩, binderName := b, type := t, borrow := o }
def qLitN (n : Nat) : L := .lit (.nat n)
def qLitS (s : String) : L := .lit (.str s)
def qEr : L := .erased
def qProj (i : Nat) (x : Name) : L := .oproj i ⟨x⟩
def qFap (f : Name) (as : List (Arg .impure)) : L := .fap f as.toArray
def qPap (f : Name) (as : List (Arg .impure)) : L := .pap f as.toArray
def qAp (f : Name) (as : List (Arg .impure)) : L := .fvar ⟨f⟩ as.toArray
def qCtor (c : CtorInfo) (as : List (Arg .impure)) : L := .ctor c as.toArray
def qLet (x b : Name) (t : Lean.Expr) (v : L) (k : C) : C :=
  .let { fvarId := ⟨x⟩, binderName := b, type := t, value := v } k
def qJp (j b : Name) (ps : List (Param .impure)) (t : Lean.Expr) (v k : C) : C :=
  .jp (.mk ⟨j⟩ b ps.toArray t v) k
def qJmp (j : Name) (as : List (Arg .impure)) : C := .jmp ⟨j⟩ as.toArray
def qRet (x : Name) : C := .return ⟨x⟩
def qInc (x : Name) (n : Nat) (c p : Bool) (k : C) : C := .inc ⟨x⟩ n c p k
def qDec (x : Name) (n : Nat) (c p : Bool) (k : C) : C := .dec ⟨x⟩ n c p none k
def qDecO (x : Name) (n : Nat) (c p : Bool) (o : Nat) (k : C) : C := .dec ⟨x⟩ n c p (some o) k
def qAlt (c : CtorInfo) (k : C) : Alt .impure := .ctorAlt c k rfl
def qDef (k : C) : Alt .impure := .default k
def qCases (n : Name) (t : Lean.Expr) (x : Name) (as : List (Alt .impure)) : C :=
  .cases (.mk n t ⟨x⟩ as.toArray)
def qDecl (n : Name) (t : Lean.Expr) (ps : List (Param .impure)) (s r : Bool) (b : C) : Decl .impure :=
  { name := n, levelParams := [], type := t, params := ps.toArray, safe := s, value := .code b,
    recursive := r, inlineAttr? := none }
def qFl (n : Name) (b : List Bool) : Name × List Bool := (n, b)
def qYs (n : Name) (b : List FVarId) : Name × List FVarId := (n, b)

abbrev M := Except String

def app (f : Name) (as : Array Lean.Expr) : Lean.Expr := mkAppN (.const (`PureVeirTest.RcRlink.Term ++ f) []) as
def lst (ty : Lean.Expr) (as : List Lean.Expr) : Lean.Expr :=
  as.foldr (fun a l => mkApp3 (.const ``List.cons [.zero]) ty a l) (.app (.const ``List.nil [.zero]) ty)
def imp (n : Name) : Lean.Expr := .app (.const n []) (.const ``Purity.impure [])
def prod (a b : Lean.Expr) : Lean.Expr := mkApp2 (.const ``Prod [.zero, .zero]) a b
def fv (x : FVarId) : Lean.Expr := toExpr x.name

def ty : Lean.Expr → M Lean.Expr
  | .const n [] => .ok (app `qC #[toExpr n])
  | t => .error s!"type {t}"

def arg : Arg .impure → M Lean.Expr
  | .fvar x => .ok (app `qAv #[fv x])
  | .erased => .ok (app `qAe #[])
  | .type _ h => nomatch h

def args (as : Array (Arg .impure)) : M Lean.Expr := return lst (imp ``Arg) (← as.toList.mapM arg)
def ci (c : CtorInfo) : Lean.Expr :=
  app `qCi #[toExpr c.name, toExpr c.cidx, toExpr c.size, toExpr c.usize, toExpr c.ssize]

def val : LetValue .impure → M Lean.Expr
  | .lit (.nat n) => .ok (app `qLitN #[toExpr n])
  | .lit (.str s) => .ok (app `qLitS #[toExpr s])
  | .erased => .ok (app `qEr #[])
  | .oproj i x _ => .ok (app `qProj #[toExpr i, fv x])
  | .fap f as _ => return app `qFap #[toExpr f, ← args as]
  | .pap f as _ => return app `qPap #[toExpr f, ← args as]
  | .fvar f as => return app `qAp #[fv f, ← args as]
  | .ctor c as _ => return app `qCtor #[ci c, ← args as]
  | _ => .error "value"

def pars (ps : Array (Param .impure)) : M Lean.Expr :=
  return lst (imp ``Param) (← ps.toList.mapM fun p =>
    return app `qPar #[fv p.fvarId, toExpr p.binderName, ← ty p.type, toExpr p.borrow])

partial def code : Code .impure → M Lean.Expr
  | .let d k => return app `qLet #[fv d.fvarId, toExpr d.binderName, ← ty d.type, ← val d.value, ← code k]
  | .jp (.mk j b ps t v) k => return app `qJp #[fv j, toExpr b, ← pars ps, ← ty t, ← code v, ← code k]
  | .jmp j as => return app `qJmp #[fv j, ← args as]
  | .return x => .ok (app `qRet #[fv x])
  | .inc x n c p k _ => return app `qInc #[fv x, toExpr n, toExpr c, toExpr p, ← code k]
  | .dec x n c p none k _ => return app `qDec #[fv x, toExpr n, toExpr c, toExpr p, ← code k]
  | .dec x n c p (some o) k _ => return app `qDecO #[fv x, toExpr n, toExpr c, toExpr p, toExpr o, ← code k]
  | .cases (.mk n t x as) => do
    let as ← as.toList.mapM fun
      | .ctorAlt c k _ => return app `qAlt #[ci c, ← code k]
      | .default k => return app `qDef #[← code k]
      | .alt _ _ _ h => nomatch h
    return app `qCases #[toExpr n, ← ty t, fv x, lst (imp ``Alt) as]
  | _ => throw "code"

def decl (d : Decl .impure) : M Lean.Expr := do
  let .code b := d.value | throw "extern"
  unless d.levelParams.isEmpty && d.inlineAttr?.isNone do throw "declaration"
  return app `qDecl #[toExpr d.name, ← ty d.type, ← pars d.params, toExpr d.safe, toExpr d.recursive, ← code b]

def sk : Sk → Lean.Expr
  | .reset n m => mkApp2 (.const ``Sk.reset []) (toExpr n) (toExpr m)
  | .reuse n m => mkApp2 (.const ``Sk.reuse []) (toExpr n) (toExpr m)
  | .reuseD n m => mkApp2 (.const ``Sk.reuseD []) (toExpr n) (toExpr m)

def fvs (l : List FVarId) : Lean.Expr := lst (.const ``FVarId []) (l.map fun x => app `qF #[fv x])

def nameE : Lean.Expr := .const ``Name []

/-- The counted program as a term. -/
def cntE (X : Cnt) : M Lean.Expr := do
  let ds := fun l => return lst (imp ``Decl) (← l.mapM decl)
  let sks := fun l => lst (.const ``Sk []) (l.map sk)
  return mkAppN (.const ``Cnt.mk []) #[← ds X.dr, ← ds X.rd, sks X.ss, sks X.sk, toExpr X.mok, toExpr X.no,
    lst (prod nameE (.app (.const ``List [.zero]) (.const ``Bool [])))
      (X.fl.map fun q => app `qFl #[toExpr q.1, toExpr q.2]),
    lst (prod nameE (.app (.const ``List [.zero]) (.const ``FVarId [])))
      (X.ys.map fun q => app `qYs #[toExpr q.1, fvs q.2])]

/-- The source as a term. -/
def srcE (ds : List (Decl .impure)) : M Lean.Expr := return lst (imp ``Decl) (← ds.mapM decl)

/-- The two counted programs are equal, field by field. -/
def sameCnt (X Y : Cnt) : Bool :=
  match cntE X, cntE Y with
  | .ok a, .ok b => a == b
  | _, _ => false

unsafe def cntImpl (n : Name) : Elab.TermElabM Lean.Expr := do
  match cntE (← evalConst Cnt n) with
  | .ok e => return e
  | .error e => throwError e
@[implemented_by cntImpl] opaque cntT (n : Name) : Elab.TermElabM Lean.Expr

unsafe def srcImpl (n : Name) : Elab.TermElabM Lean.Expr := do
  match srcE (← evalConst (List (Decl .impure)) n) with
  | .ok e => return e
  | .error e => throwError e
@[implemented_by srcImpl] opaque srcT (n : Name) : Elab.TermElabM Lean.Expr

elab "src_term% " x:ident : term => do srcT (← realizeGlobalConstNoOverload x)
elab "cnt_term% " x:ident : term => do cntT (← realizeGlobalConstNoOverload x)

end PureVeirTest.RcRlink.Term
