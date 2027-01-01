module

public import PureVeir.Compiler.RC
public import PureVeir.Semantics.Builtins
public import PureVeir.Semantics.Program
import all Lean.Compiler.LCNF.Basic

/-!
# Indices of the type `USize` as numbers

Lean compiles `for x in a`, `Array.foldl` and `Array.map` to loops whose index has the type `USize`. The counted programs have
no parameter of a machine type. λpure has a `USize` as a number, so the pass `uszDs` makes the index a natural number: it changes the
types and the literals, and calls the operations on numbers in place of those on `USize` (`uszRen`). A comparison and a read
or write by an index is one operation on numbers; an operation that wraps around at `2 ^ numBits` is a function of the program
(`uszFns`), whose result is computed without a large number while it is below `2 ^ (numBits - 2)`.

A closure of such an operation becomes a closure of its replacement. The proof is `Proof/ArrFront/USz.lean`.
-/

@[expose] public section

namespace PureVeir.Compiler

open Lean Lean.Compiler.LCNF PureVeir.Impure

/-! ## The functions that wrap around -/

/-- The names of the added functions. -/
def uszN (i : Nat) : Name := .num `pg_usize i
def uszV (i : Nat) : FVarId := ⟨.num `_uz i⟩
def uszTy : Expr := .const `tobj []

def uszLet (i : Nat) (v : LetValue .impure) (ty : Expr := uszTy) : LetDecl .impure :=
  { fvarId := uszV i, binderName := .num `_uz i, type := ty, value := v }
def uszOp (f : Name) (i j : Nat) : LetValue .impure := .fap f #[.fvar (uszV i), .fvar (uszV j)]
def uszPar (i : Nat) : Param .impure := { fvarId := uszV i, binderName := .num `_uz i, type := uszTy, borrow := false }
def uszIf (x : Nat) (no yes : Code .impure) : Code .impure :=
  .cases ⟨``Bool, uszTy, uszV x,
    #[.ctorAlt { name := ``Bool.false, cidx := 0, size := 0, usize := 0, ssize := 0 } no,
      .ctorAlt { name := ``Bool.true, cidx := 1, size := 0, usize := 0, ssize := 0 } yes]⟩
def uszDecl (i : Nat) (ps : List Nat) (b : Code .impure) : Decl .impure :=
  { name := uszN i, levelParams := [], type := uszTy, params := (ps.map uszPar).toArray, value := .code b, inlineAttr? := none }

/-- A quarter of the modulus. -/
def uszQ : Nat := 2 ^ (System.Platform.numBits - 2)

/-- The number `x` modulo `2 ^ numBits`; the variables from `i` on are new. -/
def uszWrap (x i : Nat) : Code .impure :=
  .let (uszLet i (.lit (.nat uszQ))) <| .let (uszLet (i + 1) (uszOp ``Nat.decLt x i) (.const ``UInt8 [])) <|
  uszIf (i + 1)
    (.let (uszLet (i + 2) (.lit (.nat 4))) <| .let (uszLet (i + 3) (uszOp ``Nat.mul i (i + 2))) <|
      .let (uszLet (i + 4) (uszOp ``Nat.mod x (i + 3))) <| .return (uszV (i + 4)))
    (.return (uszV x))

/-- `a + (2 ^ numBits - b)` modulo `2 ^ numBits`, where `q` has a quarter of the modulus. -/
def uszSubSlow (a b q i : Nat) : Code .impure :=
  .let (uszLet i (.lit (.nat 4))) <| .let (uszLet (i + 1) (uszOp ``Nat.mul q i)) <|
  .let (uszLet (i + 2) (uszOp ``Nat.sub (i + 1) b)) <| .let (uszLet (i + 3) (uszOp ``Nat.add a (i + 2))) <|
  .let (uszLet (i + 4) (uszOp ``Nat.mod (i + 3) (i + 1))) <| .return (uszV (i + 4))

def uszOfNat : Decl .impure := uszDecl 0 [0] (uszWrap 0 1)
def uszAdd : Decl .impure := uszDecl 1 [10, 11] (.let (uszLet 12 (uszOp ``Nat.add 10 11)) (uszWrap 12 13))
def uszMul : Decl .impure := uszDecl 2 [20, 21] (.let (uszLet 22 (uszOp ``Nat.mul 20 21)) (uszWrap 22 23))
/-- The difference at once if `b ≤ a` and `a` is small. -/
def uszSub : Decl .impure := uszDecl 3 [30, 31] <|
  .let (uszLet 32 (.lit (.nat uszQ))) <| .let (uszLet 33 (uszOp ``Nat.decLt 30 32) (.const ``UInt8 [])) <|
  uszIf 33 (uszSubSlow 30 31 32 40) <|
    .let (uszLet 34 (uszOp ``Nat.decLe 31 30) (.const ``UInt8 [])) <|
    uszIf 34 (uszSubSlow 30 31 32 50) (.let (uszLet 35 (uszOp ``Nat.sub 30 31)) (.return (uszV 35)))
def uszSize : Decl .impure := uszDecl 4 [60, 61] (.let (uszLet 62 (uszOp ``Array.size 60 61)) (uszWrap 62 63))

def uszFns : List (Decl .impure) := [uszOfNat, uszAdd, uszMul, uszSub, uszSize]

/-! ## The pass -/

/-- **The operation on numbers for an operation on `USize`**; other names stay. -/
def uszRen : Name → Name
  | ``USize.decLt => ``Nat.decLt
  | ``USize.decLe => ``Nat.decLe
  | ``USize.decEq => ``Nat.decEq
  | ``USize.ofNat | ``USize.toNat => uszN 0
  | ``USize.add => uszN 1
  | ``USize.mul => uszN 2
  | ``USize.sub => uszN 3
  | ``Array.usize => uszN 4
  | ``Array.uget => ``Array.getInternal
  | ``Array.uset => ``Array.set
  | f => f

/-- The type of a variable. -/
def uszT (t : Expr) : Expr := if t.isConstOf ``USize then uszTy else t

def uszLV : LetValue .impure → LetValue .impure
  | .lit (.usize n) => .lit (.nat n.toNat)
  | .fap f args h => .fap (uszRen f) args h
  | .pap f args h => .pap (uszRen f) args h
  | v => v

def uszP (p : Param .impure) : Param .impure := { p with type := uszT p.type }
def uszF (d : FunDecl .impure) (c : Code .impure) : FunDecl .impure := .mk d.fvarId d.binderName (d.params.map uszP) (uszT d.type) c

/-- The pass on code. -/
def uszK : Code .impure → Code .impure
  | .let d k => .let { d with type := uszT d.type, value := uszLV d.value } (uszK k)
  | .jp d k => .jp (uszF d (uszK d.value)) (uszK k)
  | .cases cs => .cases (cs.updateAlts (cs.alts.attach.map fun ⟨a, _⟩ => RC.altWith a (uszK a.getCode)))
  | .uset x i y k h => .uset x i y (uszK k) h
  | .sset x i off y ty k h => .sset x i off y ty (uszK k) h
  | .inc x n c p k h => .inc x n c p (uszK k) h
  | .dec x n c p o k h => .dec x n c p o (uszK k) h
  | c => c
termination_by c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (cases d; simp [FunDecl.value]; omega)
    | (rename_i h; have := Array.sizeOf_lt_of_mem h; have := Alt.sizeOf_getCode_lt a
       have := Cases.sizeOf_alts_lt cs; omega)

def uszD (d : Decl .impure) : Decl .impure :=
  { d with type := uszT d.type, params := d.params.map uszP, value := match d.value with | .code b => .code (uszK b) | v => v }

/-! ## The source -/

/-- **The builtins of the source**: those of λpure, and `Array.usize`, which has no meaning in `impurePrims`. -/
def srcPrims (f : Name) : Option (Nat × (List IVal → Option IVal)) :=
  if f = ``Array.usize then
    some (2, fun | [_, a] => (arrOfI? a).map (.num <| ·.length % 2 ^ System.Platform.numBits) | _ => none)
  else impurePrims false f

/-- **The source program**: a name with a builtin has no declaration, as in `progOfMap`. -/
def progSrc (ds : List (Decl .impure)) : IProg where
  decl? f := if (srcPrims f).isSome then none else ds.find? (·.name == f)
  prim? := srcPrims

/-- **The program without `USize`**: the declarations that are no builtins, after the pass, and the added functions. -/
def uszDs (ds : List (Decl .impure)) : List (Decl .impure) :=
  (ds.filter fun d => (srcPrims d.name).isNone).map uszD ++ uszFns

/-- The names of the added functions are new. -/
def uszOK (ds : List (Decl .impure)) : Bool :=
  uszFns.all fun h => (srcPrims h.name).isNone && ds.all fun d => d.name != h.name

end PureVeir.Compiler
