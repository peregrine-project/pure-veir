module

public import PureVeir.Compiler.RC
public import PureVeir.Semantics.Impure
import all Lean.Compiler.LCNF.Basic

/-!
# Distinct names for the variables of a declaration

A pass on λpure before all others. `uqD d` names the parameters and the bound variables of `d` by the numbers `0, 1, …`
in the order of the text. After it no name is bound twice in a declaration, also not in two alternatives of a `cases`, and no
name is one that a later pass makes. The pass leaves out a join point that no code jumps to, and writes `let x := ◾; return x`
for `unreach`.

A front end that copies the body of a function into two alternatives gives a program in which a name is bound twice. Borrow
inference has one answer for each name in a declaration, so it needs distinct names. An inlined body that does not return
leaves a join point without a jump.

`PureVeir.Proof.Gate.Uniq` proves that the pass changes no result.
-/

@[expose] public section

namespace PureVeir.Compiler.Uniq

open Lean Lean.Compiler.LCNF PureVeir.Impure

/-- The variable with the number `n`. -/
def uN (n : Nat) : FVarId := ⟨.num `_u n⟩

/-- New names for the variables in scope, innermost first. -/
abbrev Rn := List (FVarId × FVarId)

def Rn.ap (σ : Rn) (x : FVarId) : FVarId := ((List.find? (·.1 == x) σ).map (·.2)).getD x

/-- The variables `xs` get the numbers from `n` on. -/
def rnB (σ : Rn) : List FVarId → Nat → Rn
  | [], _ => σ
  | x :: xs, n => rnB ((x, uN n) :: σ) xs (n + 1)

/-- An argument that is a type is erased. -/
def rnA (σ : Rn) : Arg .impure → Arg .impure
  | .fvar x => .fvar (σ.ap x)
  | _ => .erased

def rnL (σ : Rn) : LetValue .impure → LetValue .impure
  | .fap f as h => .fap f (as.map (rnA σ)) h
  | .pap f as h => .pap f (as.map (rnA σ)) h
  | .ctor c as h => .ctor c (as.map (rnA σ)) h
  | .fvar f as => .fvar (σ.ap f) (as.map (rnA σ))
  | .oproj i x h => .oproj i (σ.ap x) h
  | .uproj i x h => .uproj i (σ.ap x) h
  | .sproj n o x h => .sproj n o (σ.ap x) h
  | v => v

/-- The parameters with the numbers from `n` on. -/
def rnPl : List (Param .impure) → Nat → List (Param .impure)
  | [], _ => []
  | p :: ps, n => { p with fvarId := uN n } :: rnPl ps (n + 1)

/-! ## Occurrences -/

def occA (x : FVarId) : Arg .impure → Bool
  | .fvar y => y == x
  | _ => false

def occL (x : FVarId) : LetValue .impure → Bool
  | .fap _ as _ | .pap _ as _ | .ctor _ as _ => as.toList.any (occA x)
  | .fvar f as => f == x || as.toList.any (occA x)
  | .oproj _ y _ | .uproj _ y _ | .sproj _ _ y _ => y == x
  | _ => false

mutual
/-- The code reads the variable `x`, or jumps to it. -/
def occC (x : FVarId) : Code .impure → Bool
  | .let d k => occL x d.value || occC x k
  | .jp (.mk _ _ _ _ v) k => occC x v || occC x k
  | .jmp j as => j == x || as.toList.any (occA x)
  | .cases (.mk _ _ y alts) => y == x || occAs x alts
  | .return y => y == x
  | .uset y _ z k _ => y == x || z == x || occC x k
  | .sset y _ _ z _ k _ => y == x || z == x || occC x k
  | .inc y _ _ _ k _ => y == x || occC x k
  | .dec y _ _ _ _ k _ => y == x || occC x k
  | _ => false

def occAs (x : FVarId) : Array (Alt .impure) → Bool
  | ⟨l⟩ => occAl x l

def occAl (x : FVarId) : List (Alt .impure) → Bool
  | [] => false
  | a :: l => occAt x a || occAl x l

def occAt (x : FVarId) : Alt .impure → Bool
  | .ctorAlt _ c _ => occC x c
  | .default c => occC x c
  | .alt _ _ c _ => occC x c
end

/-! ## The pass -/

/-- `let x := ◾`. -/
def erasedU (n : Nat) : LetDecl .impure :=
  { fvarId := uN n, binderName := `u, type := .const `tobj [], value := .erased }

mutual
/-- The code with new names from the number `n` on, and the next number. A join point that no code jumps to is left out.
    Unreachable code returns `◾`. -/
def uqC (σ : Rn) (n : Nat) : Code .impure → Code .impure × Nat
  | .let d k =>
    let r := uqC ((d.fvarId, uN n) :: σ) (n + 1) k
    (.let { d with fvarId := uN n, value := rnL σ d.value } r.1, r.2)
  | .jp (.mk j b ps t v) k =>
    let r := uqC (rnB σ (ps.toList.map (·.fvarId)) (n + 1)) (n + 1 + ps.size) v
    let s := uqC ((j, uN n) :: σ) r.2 k
    (if occC (uN n) s.1 then .jp (.mk (uN n) b (rnPl ps.toList (n + 1)).toArray t r.1) s.1 else s.1, s.2)
  | .jmp j as => (.jmp (σ.ap j) (as.map (rnA σ)), n)
  | .cases (.mk tn t x alts) => let r := uqAs σ n alts; (.cases (.mk tn t (σ.ap x) r.1), r.2)
  | .return x => (.return (σ.ap x), n)
  | .uset x i y k h => let r := uqC σ n k; (.uset (σ.ap x) i (σ.ap y) r.1 h, r.2)
  | .sset x i o y t k h => let r := uqC σ n k; (.sset (σ.ap x) i o (σ.ap y) t r.1 h, r.2)
  | .inc x m c p k h => let r := uqC σ n k; (.inc (σ.ap x) m c p r.1 h, r.2)
  | .dec x m c p o k h => let r := uqC σ n k; (.dec (σ.ap x) m c p o r.1 h, r.2)
  | .unreach _ => (.let (erasedU n) (.return (uN n)), n + 1)
  | c => (c, n)

def uqAs (σ : Rn) (n : Nat) : Array (Alt .impure) → Array (Alt .impure) × Nat
  | ⟨l⟩ => let r := uqAl σ n l; (⟨r.1⟩, r.2)

/-- The alternatives, one after the other. -/
def uqAl (σ : Rn) (n : Nat) : List (Alt .impure) → List (Alt .impure) × Nat
  | [] => ([], n)
  | a :: l => let r := uqA σ n a; let s := uqAl σ r.2 l; (r.1 :: s.1, s.2)

def uqA (σ : Rn) (n : Nat) : Alt .impure → Alt .impure × Nat
  | .ctorAlt i c h => let r := uqC σ n c; (.ctorAlt i r.1 h, r.2)
  | .default c => let r := uqC σ n c; (.default r.1, r.2)
  | .alt m ps c h => (.alt m ps c h, n)
end

/-- **The pass on a declaration.** -/
def uqD (d : Decl .impure) : Decl .impure :=
  match d.value with
  | .code b =>
    { d with
      params := (rnPl d.params.toList 0).toArray
      value := .code (uqC (rnB [] (declParams d) 0) d.params.size b).1 }
  | .extern _ => d

/-- **The pass on a program.** -/
def uqP (ds : List (Decl .impure)) : List (Decl .impure) := ds.map uqD

/-! ## One argument at a time

The counted language applies a closure to one argument. `apD` writes `let x := f a b; k` as `let x := f a; let x := x b; k`. It
uses the name `x` again, so `uqD` comes after it. If `x` is also an argument, the text stays as it is. -/

/-- `let d := f a₁ … aₘ; k`, one argument at a time. -/
def chA (d : LetDecl .impure) (k : Code .impure) : FVarId → List (Arg .impure) → Code .impure
  | _, [] => k
  | f, a :: as => .let { d with value := .fvar f #[a] } (chA d k d.fvarId as)

def apL (d : LetDecl .impure) (k : Code .impure) : Code .impure :=
  match d.value with
  | .fvar f as => if 1 < as.size ∧ as.toList.any (occA d.fvarId) = false then chA d k f as.toList else .let d k
  | _ => .let d k

mutual
def apC : Code .impure → Code .impure
  | .let d k => apL d (apC k)
  | .jp (.mk j b ps t v) k => .jp (.mk j b ps t (apC v)) (apC k)
  | .cases (.mk tn t x alts) => .cases (.mk tn t x (apAs alts))
  | .uset x i y k h => .uset x i y (apC k) h
  | .sset x i o y t k h => .sset x i o y t (apC k) h
  | .inc x m c p k h => .inc x m c p (apC k) h
  | .dec x m c p o k h => .dec x m c p o (apC k) h
  | c => c

def apAs : Array (Alt .impure) → Array (Alt .impure)
  | ⟨l⟩ => ⟨apAl l⟩

def apAl : List (Alt .impure) → List (Alt .impure)
  | [] => []
  | a :: l => apA a :: apAl l

def apA : Alt .impure → Alt .impure
  | .ctorAlt i c h => .ctorAlt i (apC c) h
  | .default c => .default (apC c)
  | .alt m ps c h => .alt m ps c h
end

/-- A declaration in which a closure is applied to one argument at a time. -/
def apD (d : Decl .impure) : Decl .impure :=
  match d.value with
  | .code b => { d with value := .code (apC b) }
  | .extern _ => d

def apP (ds : List (Decl .impure)) : List (Decl .impure) := ds.map apD

/-- **What a front end applies to its program before the back end**: closures take one argument at a time, and names are
    distinct. -/
def nmP (ds : List (Decl .impure)) : List (Decl .impure) := uqP (apP ds)

end PureVeir.Compiler.Uniq
