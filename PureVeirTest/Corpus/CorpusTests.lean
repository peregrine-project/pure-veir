import Lean

/-!
# Differential tests on the programs of `tests/corpus`

The programs of `tests/corpus/*.lean` with a first-order result, copied verbatim (each source
file in its own namespace, with its own namespaces nested inside), each run by `#lcnf_check` on a
small input. Church-numeral programs are tested through their READOUTs, the applications to
`Nat`/`Nat.succ`/`Nat.zero` or `Bool`/`true`/`false` that the corpus erases. Programs that depend
on an axiom, on `LeanToLambdaBox`, or that are `noncomputable` are left out; see
`corpus-inventory.md` next to this file for the list of included and excluded programs.

Each check is preceded by a line `-- CHECK <source file>:<original decl name> input=<input>`.
-/

set_option linter.unusedVariables false

/-! ## tests/corpus/Examples.lean -/

namespace PureVeirTest.Corpus.Examples

-- from tests/corpus/Examples.lean
namespace Ex

universe u v w

def CNat : Type 1 := ∀ α : Type, (α → α) → α → α

def zero : CNat := fun _ _ z => z
def succ (n : CNat) : CNat := fun α s z => s (n α s z)
def add (m n : CNat) : CNat := fun α s z => m α s (n α s z)
def mul (m n : CNat) : CNat := fun α s => m α (n α s)
/-- `pow m n = m ^ n`: iterate `m α` (at type `α → α`) `n` times. -/
def pow (m n : CNat) : CNat := fun α => n (α → α) (m α)
/-- Predecessor by iteration at type `(α → α) → α`. -/
def pred (n : CNat) : CNat :=
  fun α s z => n ((α → α) → α) (fun g h => h (g s)) (fun _ => z) (fun x => x)

def one : CNat := succ zero
def two : CNat := succ one
def three : CNat := add two one
def six : CNat := mul two three
def eight : CNat := pow two three
def nine : CNat := pow three two
def five : CNat := pred six

def CBool : Type 1 := ∀ α : Type, α → α → α

def ctrue : CBool := fun _ t _ => t
def cfalse : CBool := fun _ _ f => f
def cnot (b : CBool) : CBool := fun α t f => b α f t
def cand (a b : CBool) : CBool := fun α t f => a α (b α t f) f
def isZero (n : CNat) : CBool := fun α t f => n α (fun _ => f) t
/-- if-then-else at any `α : Type`. -/
def cite (b : CBool) {α : Type} (t e : α) : α := b α t e
/-- if-then-else between Church numerals, pointwise (a `CNat` lives in `Type 1`). -/
def citeN (b : CBool) (t e : CNat) : CNat := fun α s z => cite b (t α s z) (e α s z)

def isZeroSix : CBool := isZero six
def isZeroZero : CBool := isZero zero
def notAnd : CBool := cnot (cand ctrue cfalse)
def pickN : CNat := citeN (isZero zero) three six

def pid {α : Sort u} (a : α) : α := a
def comp {α : Sort u} {β : Sort v} {γ : Sort w} (g : β → γ) (f : α → β) : α → γ := fun x => g (f x)
def pconst {α : Sort u} {β : Sort v} (a : α) (_ : β) : α := a
def pflip {α : Sort u} {β : Sort v} {γ : Sort w} (f : α → β → γ) (b : β) (a : α) : γ := f a b

/-- `pid` at `Sort 2` (on a `CNat`) and at `Sort 1` (on `α`). -/
def pidTwoLevels : CNat := fun α s z => pid (α := α) (pid six α s z)
/-- `comp` at `Sort 2` (on `CNat → CNat`) and at `Sort 1` inside. -/
def compEx : CNat := comp succ (comp succ succ) three
/-- `pflip` at `Sort 2` with a `CBool` argument. -/
def pflipEx : CNat := pflip (fun (_ : CBool) (n : CNat) => n) two ctrue

def CNatU := ∀ α : Sort u, (α → α) → α → α
def twoU : CNatU.{u} := fun _ s z => s (s z)
def threeU : CNatU.{u} := fun _ s z => s (s (s z))
def mulU (m n : CNatU.{u}) : CNatU.{u} := fun α s => m α (n α s)
def sixU : CNatU.{u} := mulU twoU threeU
/-- The same definition at `u := 1`, as a `CNat`. -/
def sixU1 : CNat := sixU.{1}

def twiceAt (α : Type) (f : α → α) (x : α) : α := f (f x)
/-- A type argument in argument position: erased to □. -/
def fourAt : CNat := fun α s z => twiceAt α s (twiceAt α s z)
/-- A type-former argument `F`. -/
def twiceF (F : Type → Type) (g : ∀ β, F β → F β) (β : Type) (x : F β) : F β := g β (g β x)
/-- `twiceF` at `F := fun γ => γ → γ`: the result type `F α` is a β-redex. -/
def fourF : CNat := fun α s z => twiceF (fun γ => γ → γ) (fun _ f x => f (f x)) α s z

def Endo (α : Type) : Type := α → α
def twiceE {α : Type} (f : Endo α) : Endo α := fun x => f (f x)
def CNatE : Type 1 := ∀ α : Type, Endo α → Endo α
def fourE : CNatE := fun _ f => twiceE (twiceE f)
def ofCNatE (n : CNatE) : CNat := n
def fourE' : CNat := ofCNatE fourE

def MyType : Type 1 := Type
def Pairish (α : Type) : MyType := α → α → α
def firstOf {α : Type} (p : Pairish α) (x y : α) : α := p x y
def pairEx : CNat := fun α s z => firstOf (α := α) (fun a _ => s a) z z

def applyPoly (f : ∀ {α : Type}, α → α) : CNat := fun _ s z => f (s (f z))
def polyEx : CNat := applyPoly (fun x => x)
def polyExPid : CNat := applyPoly (fun x => pid x)

theorem pp : ∀ p : Prop, p → p := fun _ h => h

/-- An argument of type `∀ p : Prop, p → p`. -/
def withPolyProof (_ : ∀ p : Prop, p → p) (n : CNat) : CNat := n
/-- A theorem as a higher-order proof argument. -/
def theoremFnArg : CNat := withPolyProof pp two
/-- A proof lambda as argument. -/
def lambdaProofArg : CNat := withPolyProof (fun _ h => h) two

/-- A let with a relevant value. -/
def letVal : CNat := let x := two; add x x
/-- A let binding a type, and a let whose type is that type. -/
def letType : CNat := let T : Type 1 := CNat; let y : T := three; y
/-- A let binding a function. -/
def letFun : CNat := let f : CNat → CNat := succ; f (f two)
/-- `have` (a non-dependent let). -/
def haveVal : CNat := have x := three; mul x x
/-- Lets under binders: a relevant value, a type variable, and a value typed by it. -/
def letInner : CNat := fun α s z => let s2 := fun y => s (s y); let β := α; let z' : β := z; s2 (s2 z')

def succE : CNat → CNat := succ
def add2 : CNat → CNat := add two
def seven : CNat := add2 five

opaque opaqueTwo : CNat := two
def opaqueEx : CNat := succ opaqueTwo

def twoImpl : CNat := three
/-- `@[implemented_by]`: the compiled Lean program would use `twoImpl`. -/
@[implemented_by twoImpl] def twoSpec : CNat := two
def implEx : CNat := succ twoSpec

@[inline] def inlTwo : CNat := two
@[macro_inline] def mfirst (a _b : CNat) : CNat := a
def attrEx : CNat := mfirst inlTwo three

def P' : Prop := ∀ p : Prop, p → p
theorem hP' : P' := fun _ h => h
def guard' (_ : P') (n : CNat) : CNat := n
/-- A λ-proof as argument. -/
def lamProofArg' : CNat := guard' (fun _ h => h) six
/-- A theorem constant as argument. -/
def thmProofArg' : CNat := guard' hP' six
/-- A let binding a λ-proof. -/
def letProof' : CNat := let h : P' := fun _ x => x; guard' h six
/-- A proof variable passed on. -/
def passProof' (h : P') : CNat := guard' h three
def passProofEx' : CNat := passProof' (fun _ x => x)
/-- A proof whose proposition is `CNatU.{0}` (the impredicative numeral type). -/
def mixU (_ : CNatU.{0}) (n : CNat) : CNat := n
def mixUEx : CNat := mixU twoU.{0} six

/-- A proof whose proposition's sort is a let-bound alias of `Prop`. -/
def letSortAlias : CNat := let S' : Type := Prop; let Q' : S' := P'; let h : Q' := hP'; guard' h six

end Ex

-- from tests/corpus/Examples.lean (READOUT section: `#erase (Ex.<p> Nat Nat.succ Nat.zero)`)
def R_zero : Nat := Ex.zero Nat Nat.succ Nat.zero
def R_two : Nat := Ex.two Nat Nat.succ Nat.zero
def R_six : Nat := Ex.six Nat Nat.succ Nat.zero
def R_eight : Nat := Ex.eight Nat Nat.succ Nat.zero
def R_nine : Nat := Ex.nine Nat Nat.succ Nat.zero
def R_five : Nat := Ex.five Nat Nat.succ Nat.zero
def R_isZeroSix : Bool := Ex.isZeroSix Bool true false
def R_isZeroZero : Bool := Ex.isZeroZero Bool true false
def R_notAnd : Bool := Ex.notAnd Bool true false
def R_pickN : Nat := Ex.pickN Nat Nat.succ Nat.zero
def R_pidTwoLevels : Nat := Ex.pidTwoLevels Nat Nat.succ Nat.zero
def R_compEx : Nat := Ex.compEx Nat Nat.succ Nat.zero
def R_pflipEx : Nat := Ex.pflipEx Nat Nat.succ Nat.zero
def R_sixU1 : Nat := Ex.sixU1 Nat Nat.succ Nat.zero
def R_fourAt : Nat := Ex.fourAt Nat Nat.succ Nat.zero
def R_fourF : Nat := Ex.fourF Nat Nat.succ Nat.zero
def R_fourE' : Nat := Ex.fourE' Nat Nat.succ Nat.zero
def R_pairEx : Nat := Ex.pairEx Nat Nat.succ Nat.zero
def R_polyEx : Nat := Ex.polyEx Nat Nat.succ Nat.zero
def R_polyExPid : Nat := Ex.polyExPid Nat Nat.succ Nat.zero
def R_theoremFnArg : Nat := Ex.theoremFnArg Nat Nat.succ Nat.zero
def R_lambdaProofArg : Nat := Ex.lambdaProofArg Nat Nat.succ Nat.zero
def R_letVal : Nat := Ex.letVal Nat Nat.succ Nat.zero
def R_letType : Nat := Ex.letType Nat Nat.succ Nat.zero
def R_letFun : Nat := Ex.letFun Nat Nat.succ Nat.zero
def R_haveVal : Nat := Ex.haveVal Nat Nat.succ Nat.zero
def R_letInner : Nat := Ex.letInner Nat Nat.succ Nat.zero
def R_seven : Nat := Ex.seven Nat Nat.succ Nat.zero
def R_opaqueEx : Nat := Ex.opaqueEx Nat Nat.succ Nat.zero
def R_implEx : Nat := Ex.implEx Nat Nat.succ Nat.zero
def R_attrEx : Nat := Ex.attrEx Nat Nat.succ Nat.zero
def R_lamProofArg' : Nat := Ex.lamProofArg' Nat Nat.succ Nat.zero
def R_thmProofArg' : Nat := Ex.thmProofArg' Nat Nat.succ Nat.zero
def R_letProof' : Nat := Ex.letProof' Nat Nat.succ Nat.zero
def R_passProofEx' : Nat := Ex.passProofEx' Nat Nat.succ Nat.zero
def R_mixUEx : Nat := Ex.mixUEx Nat Nat.succ Nat.zero
def R_letSortAlias : Nat := Ex.letSortAlias Nat Nat.succ Nat.zero
def R_topLet : Nat := (let x := Ex.two; Ex.mul x x) Nat Nat.succ Nat.zero

-- CHECK tests/corpus/Examples.lean:zero input=Nat Nat.succ Nat.zero
-- CHECK tests/corpus/Examples.lean:two input=Nat Nat.succ Nat.zero
-- CHECK tests/corpus/Examples.lean:six input=Nat Nat.succ Nat.zero
-- CHECK tests/corpus/Examples.lean:eight input=Nat Nat.succ Nat.zero
-- CHECK tests/corpus/Examples.lean:nine input=Nat Nat.succ Nat.zero
-- CHECK tests/corpus/Examples.lean:five input=Nat Nat.succ Nat.zero
-- CHECK tests/corpus/Examples.lean:isZeroSix input=Bool true false
-- CHECK tests/corpus/Examples.lean:isZeroZero input=Bool true false
-- CHECK tests/corpus/Examples.lean:notAnd input=Bool true false
-- CHECK tests/corpus/Examples.lean:pickN input=Nat Nat.succ Nat.zero
-- CHECK tests/corpus/Examples.lean:pidTwoLevels input=Nat Nat.succ Nat.zero
-- CHECK tests/corpus/Examples.lean:compEx input=Nat Nat.succ Nat.zero
-- CHECK tests/corpus/Examples.lean:pflipEx input=Nat Nat.succ Nat.zero
-- CHECK tests/corpus/Examples.lean:sixU1 input=Nat Nat.succ Nat.zero
-- CHECK tests/corpus/Examples.lean:fourAt input=Nat Nat.succ Nat.zero
-- CHECK tests/corpus/Examples.lean:fourF input=Nat Nat.succ Nat.zero
-- CHECK tests/corpus/Examples.lean:fourE' input=Nat Nat.succ Nat.zero
-- CHECK tests/corpus/Examples.lean:pairEx input=Nat Nat.succ Nat.zero
-- CHECK tests/corpus/Examples.lean:polyEx input=Nat Nat.succ Nat.zero
-- CHECK tests/corpus/Examples.lean:polyExPid input=Nat Nat.succ Nat.zero
-- CHECK tests/corpus/Examples.lean:theoremFnArg input=Nat Nat.succ Nat.zero
-- CHECK tests/corpus/Examples.lean:lambdaProofArg input=Nat Nat.succ Nat.zero
-- CHECK tests/corpus/Examples.lean:letVal input=Nat Nat.succ Nat.zero
-- CHECK tests/corpus/Examples.lean:letType input=Nat Nat.succ Nat.zero
-- CHECK tests/corpus/Examples.lean:letFun input=Nat Nat.succ Nat.zero
-- CHECK tests/corpus/Examples.lean:haveVal input=Nat Nat.succ Nat.zero
-- CHECK tests/corpus/Examples.lean:letInner input=Nat Nat.succ Nat.zero
-- CHECK tests/corpus/Examples.lean:seven input=Nat Nat.succ Nat.zero
-- CHECK tests/corpus/Examples.lean:opaqueEx input=Nat Nat.succ Nat.zero
-- CHECK tests/corpus/Examples.lean:implEx input=Nat Nat.succ Nat.zero
-- CHECK tests/corpus/Examples.lean:attrEx input=Nat Nat.succ Nat.zero
-- CHECK tests/corpus/Examples.lean:lamProofArg' input=Nat Nat.succ Nat.zero
-- CHECK tests/corpus/Examples.lean:thmProofArg' input=Nat Nat.succ Nat.zero
-- CHECK tests/corpus/Examples.lean:letProof' input=Nat Nat.succ Nat.zero
-- CHECK tests/corpus/Examples.lean:passProofEx' input=Nat Nat.succ Nat.zero
-- CHECK tests/corpus/Examples.lean:mixUEx input=Nat Nat.succ Nat.zero
-- CHECK tests/corpus/Examples.lean:letSortAlias input=Nat Nat.succ Nat.zero
-- CHECK tests/corpus/Examples.lean:(let x := Ex.two; Ex.mul x x) input=Nat Nat.succ Nat.zero

end PureVeirTest.Corpus.Examples

/-! ## tests/corpus/Defects.lean -/

namespace PureVeirTest.Corpus.Defects

-- from tests/corpus/Defects.lean
namespace Defects

def seven : Nat := 7

def «ns"q».f (n : Nat) : Nat := n

inductive «Q"T» where | «m"k»
def useQ : «Q"T» → Nat | .«m"k» => 0

def colA.«a b» : Nat := 1
def colA.a_u32b : Nat := 2

def MyFun := Nat → Nat
def g : MyFun := fun x => x
def viaCases (n : Nat) : Nat := @Nat.casesOn (fun _ => Nat) n 0 g

def andElim (p q : Prop) (h : p ∧ q) : Nat := match h with | ⟨_, _⟩ => 7

def castTo (α : Type) (h : α = Nat) (x : α) : Nat := h ▸ x

def log2 (n : Nat) : Nat := if n < 2 then 0 else 1 + log2 (n / 2)
termination_by n
decreasing_by omega

structure RS where
  val : Nat
  kids : List RS
def rsVal (r : RS) : Nat := r.val

mutual
@[inline] def fooI (n : Nat) : Nat := match n with | 0 => 0 | n + 1 => barI n
def barI (n : Nat) : Nat := match n with | 0 => 1 | n + 1 => fooI n
end

def slowId (n : Nat) : Nat := n
@[implemented_by slowId] def fastId (n : Nat) : Nat := n + 1

inductive MyNat where
  | z
  | s (n : MyNat)
def toMy : Nat → MyNat
  | 0 => .z
  | n + 1 => .s (toMy n)

deriving instance Lean.ToExpr for MyNat

-- test instances (the arguments of the `#erase` commands of the source)
def «ns"q».f_t : Nat := «ns"q».f 1
def useQ_t : Nat := useQ .«m"k»
def collide_t : Nat := colA.«a b» + colA.a_u32b
def strlit : String := "abc"
def biglit : Nat := 5000000000000000000
def viaCases_t : Nat := viaCases 3
def andElim_t : Nat := andElim True True ⟨trivial, trivial⟩
def castTo_t : Nat := castTo Nat rfl 3
def log2_t : Nat := log2 8
def rsVal_t : Nat := rsVal ⟨3, []⟩
def fooI_t : Nat := fooI 5
def fastId_t : Nat := fastId 2
def toMy_t : MyNat := toMy 4

end Defects

-- CHECK tests/corpus/Defects.lean:seven input=none
-- CHECK tests/corpus/Defects.lean:«ns"q».f input=1
-- CHECK tests/corpus/Defects.lean:useQ input=.«m"k»
-- CHECK tests/corpus/Defects.lean:colA.«a b» + colA.a_u32b input=none
-- CHECK tests/corpus/Defects.lean:"abc" input=none
-- CHECK tests/corpus/Defects.lean:(5000000000000000000 : Nat) input=none
-- CHECK tests/corpus/Defects.lean:viaCases input=3
-- CHECK tests/corpus/Defects.lean:andElim input=True True ⟨trivial, trivial⟩
-- CHECK tests/corpus/Defects.lean:castTo input=Nat rfl 3
-- CHECK tests/corpus/Defects.lean:log2 input=8 (also tests/regress/pure_unsafe_rec.lean:PUR.log2)
-- CHECK tests/corpus/Defects.lean:rsVal input=⟨3, []⟩
-- CHECK tests/corpus/Defects.lean:fooI input=5
-- CHECK tests/corpus/Defects.lean:fastId input=2
-- CHECK tests/corpus/Defects.lean:toMy input=4

end PureVeirTest.Corpus.Defects

/-! ## tests/corpus/Names.lean -/

namespace PureVeirTest.Corpus.Names

-- from tests/corpus/Names.lean
namespace Nm

def CNat : Type 1 := ∀ α : Type, (α → α) → α → α

/-- `two'` becomes `two_u39`. -/
def two' : CNat := fun _ s z => s (s z)
/-- A distinct constant whose name is the mangled name of `two'` (value one). -/
def «two_u39» : CNat := fun _ s z => s z
/-- Uses both: 2 + 1 = 3. -/
def both : CNat := fun α s z => two' α s («two_u39» α s z)

/-- Subscript digit in the last component. -/
def dbl₂ : CNat := fun α s z => two' α s (two' α s z)

end Nm

/-- `a.b.c` and `«a.b».c`: different Lean names, different kernames (as S-expressions). -/
def a.b.c : Nm.CNat := Nm.two'
def «a.b».c : Nm.CNat := Nm.dbl₂
def dotBoth : Nm.CNat := fun α s z => a.b.c α s («a.b».c α s z)

-- from tests/corpus/Names.lean (readouts `N_R_*`)
def N_R_collision : Nat := Nm.both Nat Nat.succ Nat.zero
def N_R_dotBoth : Nat := dotBoth Nat Nat.succ Nat.zero

-- CHECK tests/corpus/Names.lean:Nm.both input=Nat Nat.succ Nat.zero
-- CHECK tests/corpus/Names.lean:dotBoth input=Nat Nat.succ Nat.zero

end PureVeirTest.Corpus.Names

/-! ## tests/corpus/NearMiss.lean -/

namespace PureVeirTest.Corpus.NearMiss

-- from tests/corpus/NearMiss.lean
namespace NM

def CNat : Type 1 := ∀ α : Type, (α → α) → α → α
def two : CNat := fun _ s z => s (s z)
def three : CNat := fun _ s z => s (s (s z))

/-- OUT: a Nat literal. -/
def natLit : Nat := 3

/-- OUT: a structure projection (`Pair.fst` is defined by `Expr.proj`). -/
structure Pair (α β : Type 1) where
  fst : α
  snd : β
def pairFst : CNat := (Pair.mk two three).fst

/-- OUT: a match (compiled to a matcher over `Nat.casesOn`). -/
def isZeroNat : Nat → Bool
  | .zero => true
  | .succ _ => false
def matchEx : Bool := isZeroNat (Nat.succ Nat.zero)

/-- OUT: structural recursion on `Nat` (`Nat.rec`/`brecOn`). -/
def church : Nat → CNat
  | .zero => fun _ _ z => z
  | .succ n => fun α s z => s (church n α s z)
def church3 : CNat := church (Nat.succ (Nat.succ (Nat.succ Nat.zero)))

end NM

-- from tests/corpus/NearMiss.lean (readouts `NM_R_*`)
def NM_R_pairFst : Nat := NM.pairFst Nat Nat.succ Nat.zero
def NM_R_church3 : Nat := NM.church3 Nat Nat.succ Nat.zero

-- CHECK tests/corpus/NearMiss.lean:NM.natLit input=none
-- CHECK tests/corpus/NearMiss.lean:NM.matchEx input=none
-- CHECK tests/corpus/NearMiss.lean:NM.pairFst input=Nat Nat.succ Nat.zero
-- CHECK tests/corpus/NearMiss.lean:NM.church3 input=Nat Nat.succ Nat.zero

end PureVeirTest.Corpus.NearMiss

/-! ## tests/corpus/PortProbe.lean -/

namespace PureVeirTest.Corpus.PortProbe

-- from tests/corpus/PortProbe.lean
namespace Tiny

def double (n : Nat) : Nat := n + n

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

def predOfPos (n : Nat) (_h : 0 < n) : Nat := n - 1

def usePred (n : Nat) : Nat := if h : 0 < n then predOfPos n h else 0

def halfEven (x : {n : Nat // n % 2 = 0}) : Nat := x.val / 2

def useHalf (n : Nat) : Nat := halfEven ⟨2 * n, by omega⟩

structure Interval where
  lo : Nat
  hi : Nat
  ok : lo ≤ hi

def Interval.width (i : Interval) : Nat := i.hi - i.lo

def width (n : Nat) : Nat := (Interval.mk n (n + 3) (by omega)).width

inductive Color | red | green | blue | black

def isRed : Color → Bool
  | .red => true
  | _ => false

def colorCode (n : Nat) : Nat :=
  let c := match n % 4 with | 0 => Color.red | 1 => .green | 2 => .blue | _ => .black
  if isRed c then 1 else 0

def second : List Nat → Nat
  | _ :: y :: _ => y
  | _ => 0

def secondN (n : Nat) : Nat := second (List.range n)

def predOr0 : Nat → Nat
  | n + 1 => n
  | _ => 0

structure Pt where
  x : Nat
  y : Nat
deriving BEq

def ptEq (n : Nat) : Bool := (Pt.mk n 1) == (Pt.mk 1 n)

def ptEqN (n : Nat) : Nat := if ptEq n then 1 else 0

inductive Shape
  | circle (r : Nat)
  | rect (w h : Nat)
  | dot
deriving BEq, DecidableEq

def shapeOf (n : Nat) : Shape :=
  match n % 3 with
  | 0 => .circle n
  | 1 => .rect n (n + 1)
  | _ => .dot

def shapeEq (n : Nat) : Nat :=
  (if shapeOf n == shapeOf (n + 3) then 1 else 0)
  + (if decide (shapeOf n = shapeOf (n + 3)) then 10 else 0)
  + (if shapeOf n == shapeOf n then 100 else 0)
  + (if decide (shapeOf n = shapeOf (n + 1)) then 1000 else 0)

inductive Big
  | c0 (n : Nat)
  | c1 (a b : Nat)
  | c2 | c3 | c4 | c5 | c6 | c7 | c8
  | c9 (n : Nat)
deriving BEq, DecidableEq

def bigOf (n : Nat) : Big :=
  match n % 10 with
  | 0 => .c0 n
  | 1 => .c1 n (n + 1)
  | 2 => .c2 | 3 => .c3 | 4 => .c4 | 5 => .c5 | 6 => .c6 | 7 => .c7 | 8 => .c8
  | _ => .c9 (n / 10)

def bigEq (n : Nat) : Nat :=
  (if bigOf n == bigOf (n + 10) then 1 else 0)
  + (if decide (bigOf n = bigOf (n + 20)) then 10 else 0)
  + (if bigOf n == bigOf n then 100 else 0)
  + (if decide (bigOf n = bigOf (n + 1)) then 1000 else 0)

-- test instances (the arguments of the `.peano.ast` `#erase` commands of the source)
def double_t : Nat := double 3
def fact_t : Nat := fact 4
def usePred_t : Nat := usePred 3
def useHalf_t : Nat := useHalf 3
def width_t : Nat := width 2
def colorCode_t : Nat := colorCode 4
def secondN_t : Nat := secondN 3
def predOr0_t : Nat := predOr0 3
def ptEqN_t : Nat := ptEqN 1
def shapeEq_t : Nat := shapeEq 2
def bigEq_t : Nat := bigEq 2

end Tiny

-- CHECK tests/corpus/PortProbe.lean:Tiny.double input=3
-- CHECK tests/corpus/PortProbe.lean:Tiny.fact input=4
-- CHECK tests/corpus/PortProbe.lean:Tiny.usePred input=3
-- CHECK tests/corpus/PortProbe.lean:Tiny.useHalf input=3
-- CHECK tests/corpus/PortProbe.lean:Tiny.width input=2
-- CHECK tests/corpus/PortProbe.lean:Tiny.colorCode input=4
-- CHECK tests/corpus/PortProbe.lean:Tiny.secondN input=3
-- CHECK tests/corpus/PortProbe.lean:Tiny.predOr0 input=3 (also tests/regress/cases.lean, lcnf.lean:Cases.predOr0)
-- CHECK tests/corpus/PortProbe.lean:Tiny.ptEqN input=1
-- CHECK tests/corpus/PortProbe.lean:Tiny.shapeEq input=2
-- CHECK tests/corpus/PortProbe.lean:Tiny.bigEq input=2

end PureVeirTest.Corpus.PortProbe
