import Lean

/-!
# Differential tests on the programs of `tests/regress`

The programs of `tests/regress/*.lean` with a first-order result, copied verbatim (each source
file in its own namespace, with its own namespaces nested inside), each run by `#lcnf_check` on a
small input. The meta-level code of the regression tests (which uses `LeanToLambdaBox`), programs
that depend on an axiom, `noncomputable` programs, proofs and Church numerals without a readout are
left out; see `corpus-inventory.md` next to this file for the list of included and excluded
programs. User inductive result types get `deriving instance Lean.ToExpr` after the verbatim copy.

Each check is preceded by a line `-- CHECK <source file>:<original decl name> input=<input>`.
-/

set_option linter.unusedVariables false

/-! ## tests/regress/cases.lean (the namespace `Cases` of tests/regress/lcnf.lean is identical) -/

namespace PureVeirTest.Regress.cases

-- from tests/regress/cases.lean
namespace Cases

inductive B | f | t
inductive N | z | s (n : N)
inductive L | nil | cons (h : N) (t : L)

def and : B → B → B
  | .t, b => b
  | .f, _ => .f

def eqN : N → N → B
  | .z, .z => .t
  | .s m, .s n => eqN m n
  | _, _ => .f

def n1 : N := .s .z
def n2 : N := .s n1
def n3 : N := .s n2

inductive Color | red | green | blue | black

def isRed : Color → B
  | .red => .t
  | _ => .f

inductive Tri | a | b | c

def pick : Tri → N
  | .c => n3
  | .a => n1
  | _ => n2

inductive Tree | leaf | node (l : Tree) (v : N) (r : Tree)

def leftOr : Tree → Tree
  | .node l _ _ => l
  | t => t

def root : Tree → N
  | .node _ v _ => v
  | .leaf => .z

def second : L → N
  | .cons _ (.cons y _) => y
  | _ => .z

def colorOf : N → Color
  | .z => .red
  | .s _ => .blue

def code : Color → N
  | .red => .z
  | .green => n1
  | .blue => n2
  | .black => n3

def redCode (n : N) : N :=
  match colorOf n with
  | .red => n3
  | c => code c

def step : N → Color
  | .z => .green
  | .s n =>
    match step n with
    | .red => .blue
    | c => c

def stepN (n : N) : N :=
  match step n with
  | .green => n1
  | _ => .z

def applyTo (c : Color) (n : N) : N :=
  (match c with | .red => N.s | _ => fun m => .s (.s m)) n

inductive Big
  | c0 (n : N)
  | c1 (a b : N)
  | c2 | c3 | c4 | c5 | c6 | c7 | c8
  | c9 (n : N)

def viaElim (x : Big) (h : x.ctorIdx = 1) (k : N) : N :=
  Big.c1.elim (motive := fun _ => N → N) x h (fun _ b _ => b) k

/-- Each function applied to arguments, compared with Lean's value. -/
def check : B :=
  and (isRed .red) <| and (match isRed .blue with | .f => .t | .t => .f) <|
  and (eqN (pick .a) n1) <| and (eqN (pick .b) n2) <| and (eqN (pick .c) n3) <|
  and (eqN (root (leftOr (.node (.node .leaf n1 .leaf) n2 .leaf))) n1) <|
  and (eqN (root (leftOr .leaf)) .z) <|
  and (eqN (second (.cons n1 (.cons n2 .nil))) n2) <| and (eqN (second (.cons n1 .nil)) .z) <|
  and (eqN (redCode .z) n3) <| and (eqN (redCode n1) n2) <| and (eqN (stepN n3) n1) <|
  and (eqN (applyTo .red n1) n2) <| and (eqN (applyTo .green n1) n3) <|
  eqN (viaElim (.c1 n1 n2) rfl n3) n2

inductive Opt
  | none
  | some (n : N) (h : n = n)

def optVal : Opt → N
  | .none => .z
  | _ => n1

def isZero : Nat → Bool
  | .zero => true
  | _ => false

def sub2 (n : Nat) : Nat := n - 2

def predSub2 (n : Nat) : Nat :=
  match sub2 n with
  | k + 1 => k
  | m => m

def natCase : Nat → Nat
  | 0 => 3
  | n + 1 => n

def negPart : Int → Nat
  | .negSucc n => n
  | _ => 0

def natPart : Int → Nat
  | .ofNat n => n
  | _ => 0

def neg (n : Nat) : Int := -(n : Int)

def negOr (n : Nat) : Int :=
  match neg n with
  | .negSucc k => k
  | i => i

def intCase : Int → Nat
  | .ofNat n => n
  | .negSucc n => n

deriving instance Lean.ToExpr for B
deriving instance Lean.ToExpr for N
deriving instance Lean.ToExpr for Color
deriving instance Lean.ToExpr for Tree

def and_t : B := and .t .f
def eqN_t : B := eqN n2 n2
def isRed_t : B := isRed .blue
def pick_t : N := pick .b
def leftOr_t : Tree := leftOr (.node (.node .leaf n1 .leaf) n2 .leaf)
def root_t : N := root (.node (.node .leaf n1 .leaf) n2 .leaf)
def second_t : N := second (.cons n1 (.cons n2 .nil))
def colorOf_t : Color := colorOf n1
def code_t : N := code .black
def redCode_t : N := redCode n1
def step_t : Color := step n3
def stepN_t : N := stepN n3
def applyTo_t : N := applyTo .green n1
def viaElim_t : N := viaElim (.c1 n1 n2) rfl n3
def optVal_t : N := optVal (.some n1 rfl)
def isZero_t : Bool := isZero 0
def sub2_t : Nat := sub2 5
def predSub2_t : Nat := predSub2 5
def natCase_t : Nat := natCase 4
def negPart_t : Nat := negPart (-3)
def natPart_t : Nat := natPart 4
def neg_t : Int := neg 3
def negOr_t : Int := negOr 3
def intCase_t : Nat := intCase (-5)

end Cases

-- CHECK tests/regress/cases.lean:Cases.and input=.t .f
-- CHECK tests/regress/cases.lean:Cases.eqN input=n2 n2
-- CHECK tests/regress/cases.lean:Cases.isRed input=.blue
-- CHECK tests/regress/cases.lean:Cases.pick input=.b
-- CHECK tests/regress/cases.lean:Cases.leftOr input=(.node (.node .leaf n1 .leaf) n2 .leaf)
-- CHECK tests/regress/cases.lean:Cases.root input=(.node (.node .leaf n1 .leaf) n2 .leaf)
-- CHECK tests/regress/cases.lean:Cases.second input=(.cons n1 (.cons n2 .nil))
-- CHECK tests/regress/cases.lean:Cases.colorOf input=n1
-- CHECK tests/regress/cases.lean:Cases.code input=.black
-- CHECK tests/regress/cases.lean:Cases.redCode input=n1
-- CHECK tests/regress/cases.lean:Cases.step input=n3
-- CHECK tests/regress/cases.lean:Cases.stepN input=n3
-- CHECK tests/regress/cases.lean:Cases.applyTo input=.green n1
-- CHECK tests/regress/cases.lean:Cases.viaElim input=(.c1 n1 n2) rfl n3
-- CHECK tests/regress/cases.lean:Cases.check input=none (also lcnf.lean, #erase_lcnf target)
-- CHECK tests/regress/cases.lean:Cases.optVal input=(.some n1 rfl)
-- CHECK tests/regress/cases.lean:Cases.isZero input=0 (also lcnf.lean, #erase_lcnf mono target)
-- CHECK tests/regress/cases.lean:Cases.sub2 input=5
-- CHECK tests/regress/cases.lean:Cases.predSub2 input=5
-- CHECK tests/regress/cases.lean:Cases.natCase input=4 (also lcnf.lean, #erase_lcnf target)
-- CHECK tests/regress/cases.lean:Cases.negPart input=-3
-- CHECK tests/regress/cases.lean:Cases.natPart input=4
-- CHECK tests/regress/cases.lean:Cases.neg input=3
-- CHECK tests/regress/cases.lean:Cases.negOr input=3
-- CHECK tests/regress/cases.lean:Cases.intCase input=-5 (also lcnf.lean, #erase_lcnf target)

end PureVeirTest.Regress.cases

/-! ## tests/regress/lcnf.lean (namespace `More`; `Cases` is above) -/

namespace PureVeirTest.Regress.lcnf

-- from tests/regress/lcnf.lean
namespace More

inductive LB | f | t
inductive LN | z | s (n : LN)

def add : LN → LN → LN
  | .z, m => m
  | .s n, m => .s (add n m)

def eq : LN → LN → LB
  | .z, .z => .t
  | .s a, .s b => eq a b
  | _, _ => .f

def both : LB → LB → LB
  | .t, b => b
  | .f, _ => .f

def n1 : LN := .s .z
def n2 : LN := .s n1
def n3 : LN := .s n2

mutual
  def even : LN → LB
    | .z => .t
    | .s n => odd n
  def odd : LN → LB
    | .z => .f
    | .s n => even n
end

/-- A match in non-tail position gives a join point. -/
def joinPoint (a b : LB) : LN :=
  let x := match a, b with
    | .t, .t => n2
    | .t, .f => n1
    | _, _ => .z
  add x x

def joinShared (a b : LB) (n : LN) : LN :=
  let k := add n n1
  match a with
  | .t => match b with
    | .t => add k k
    | .f => k
  | .f => k

structure Pt where
  x : LN
  y : LN

def Pt.swap (p : Pt) : Pt := { x := p.y, y := p.x }

class Sized (α : Type) where
  size : α → LN

instance : Sized LB where
  size | .t => n1 | .f => .z

instance : Sized LN where
  size n := add n n1

def total {α} [Sized α] : List α → LN
  | [] => .z
  | a :: l => add (Sized.size a) (total l)

def localFun (n : LN) : LN :=
  let f := fun m => add m n
  add (f n1) (f n2)

def partialApp (n : LN) : LN := (add n) n1

def allT : List LB → LB
  | [] => .t
  | b :: l => both b (allT l)

def more : LB :=
  allT [ eq (joinPoint .t .t) (add n2 n2),
    eq (joinPoint .t .f) n2,
    eq (joinPoint .f .t) .z,
    eq (joinShared .t .t n1) (add n2 n2),
    eq (joinShared .f .t n1) n2,
    even n2, odd n3,
    eq (Pt.swap { x := n1, y := n3 }).x n3,
    eq (total [LB.t, LB.f, LB.t]) n2,
    eq (total [n1, n2]) (add n2 n3),
    eq (localFun n1) (add n3 n2),
    eq (partialApp n2) n3 ]

deriving instance Lean.ToExpr for LB
deriving instance Lean.ToExpr for LN
deriving instance Lean.ToExpr for Pt

def add_t : LN := add n1 n2
def eq_t : LB := eq n2 n2
def both_t : LB := both .t .f
def even_t : LB := even n3
def odd_t : LB := odd n3
def joinPoint_t : LN := joinPoint .t .f
def joinShared_t : LN := joinShared .t .t n1
def swap_t : Pt := Pt.swap { x := n1, y := n3 }
def total_t : LN := total [LB.t, LB.f, LB.t]
def localFun_t : LN := localFun n1
def partialApp_t : LN := partialApp n2
def allT_t : LB := allT [.t, .f]

end More

-- CHECK tests/regress/lcnf.lean:More.add input=n1 n2
-- CHECK tests/regress/lcnf.lean:More.eq input=n2 n2
-- CHECK tests/regress/lcnf.lean:More.both input=.t .f
-- CHECK tests/regress/lcnf.lean:More.even input=n3 (= tests/regress/mutual_block.lean:MB.useEven)
-- CHECK tests/regress/lcnf.lean:More.odd input=n3
-- CHECK tests/regress/lcnf.lean:More.joinPoint input=.t .f
-- CHECK tests/regress/lcnf.lean:More.joinShared input=.t .t n1
-- CHECK tests/regress/lcnf.lean:More.Pt.swap input={ x := n1, y := n3 }
-- CHECK tests/regress/lcnf.lean:More.total input=[LB.t, LB.f, LB.t]
-- CHECK tests/regress/lcnf.lean:More.localFun input=n1
-- CHECK tests/regress/lcnf.lean:More.partialApp input=n2
-- CHECK tests/regress/lcnf.lean:More.allT input=[.t, .f]
-- CHECK tests/regress/lcnf.lean:More.more input=none (#erase_lcnf and #erase_lcnf mono target)

end PureVeirTest.Regress.lcnf

/-! ## tests/regress/lcnf_behaviour.lean -/

namespace PureVeirTest.Regress.lcnf_behaviour

-- from tests/regress/lcnf_behaviour.lean
namespace LcnfBehaviour

def len : List Nat → Nat
  | [] => 0
  | _ :: l => len l + 1

def headOr (l : List Nat) (d : Nat) : Nat := l.head?.getD d

def firstOrPanic (l : List Nat) : Nat := l[0]!

def mapAdd (l : List Nat) : List Nat := l.map (· + 1)

def strLen (s : String) : Nat := if s == "a" then 1 else 0

def sumTo : Nat → Nat
  | 0 => 0
  | n + 1 => n + 1 + sumTo n

def len_t : Nat := len [1, 2, 3]
def headOr_t : Nat := headOr [4, 5] 7
def headOr_t2 : Nat := headOr [] 7
def firstOrPanic_t : Nat := firstOrPanic [3, 1]
def mapAdd_t : List Nat := mapAdd [1, 2, 3]
def strLen_t : Nat := strLen "a"
def strLen_t2 : Nat := strLen "b"
def sumTo_t : Nat := sumTo 10
/-- `#erase_lcnf (fun (n : Nat) => n + 2)`, applied to `5`. -/
def lam_t : Nat := (fun (n : Nat) => n + 2) 5

end LcnfBehaviour

-- CHECK tests/regress/lcnf_behaviour.lean:LcnfBehaviour.len input=[1, 2, 3] (also lcnf_pure.lean:LcnfPure.len)
-- CHECK tests/regress/lcnf_behaviour.lean:LcnfBehaviour.headOr input=[4, 5] 7
-- CHECK tests/regress/lcnf_behaviour.lean:LcnfBehaviour.headOr input=[] 7
-- CHECK tests/regress/lcnf_behaviour.lean:LcnfBehaviour.firstOrPanic input=[3, 1]
-- CHECK tests/regress/lcnf_behaviour.lean:LcnfBehaviour.mapAdd input=[1, 2, 3]
-- CHECK tests/regress/lcnf_behaviour.lean:LcnfBehaviour.strLen input="a" (also lcnf_pure.lean:LcnfPure.strLen)
-- CHECK tests/regress/lcnf_behaviour.lean:LcnfBehaviour.strLen input="b"
-- CHECK tests/regress/lcnf_behaviour.lean:LcnfBehaviour.sumTo input=10
-- CHECK tests/regress/lcnf_behaviour.lean:(fun (n : Nat) => n + 2) input=5

end PureVeirTest.Regress.lcnf_behaviour

/-! ## tests/regress/lcnf_pure.lean

The programs are those of `Cases`/`More`/`LcnfBehaviour` above, except `code`, which maps
`.black` to `.z` here. -/

namespace PureVeirTest.Regress.lcnf_pure

-- from tests/regress/lcnf_pure.lean
namespace LcnfPure

inductive N | z | s (n : N)

inductive Color | red | green | blue | black

def code : Color → N
  | .red => .z
  | .green => .s .z
  | .blue => .s (.s .z)
  | .black => .z

deriving instance Lean.ToExpr for N

def code_t : N := code .black

end LcnfPure

-- CHECK tests/regress/lcnf_pure.lean:LcnfPure.code input=.black

end PureVeirTest.Regress.lcnf_pure

/-! ## tests/regress/alt_type.lean -/

namespace PureVeirTest.Regress.alt_type

-- from tests/regress/alt_type.lean
namespace AltType

inductive B | f | t

abbrev Fn2 := B → B → B
def first : Fn2 := fun a _ => a
def viaAlias (p : B × B) : B := Prod.casesOn (motive := fun _ => B) p first

def Sel : Bool → Type
  | true => B → B
  | false => B
def idB : Sel true := fun b => b
def viaFamily (o : Option B) : B := Option.casesOn (motive := fun _ => B) o .f idB

def check : B :=
  match viaAlias (.t, .f), viaFamily (some .t) with
  | .t, .t => .t
  | _, _ => .f

deriving instance Lean.ToExpr for B

def viaAlias_t : B := viaAlias (.t, .f)
def viaFamily_t : B := viaFamily (some .t)

end AltType

-- CHECK tests/regress/alt_type.lean:AltType.check input=none
-- CHECK tests/regress/alt_type.lean:AltType.viaAlias input=(.t, .f)
-- CHECK tests/regress/alt_type.lean:AltType.viaFamily input=(some .t)

end PureVeirTest.Regress.alt_type

/-! ## tests/regress/alt_type_pure.lean -/

namespace PureVeirTest.Regress.alt_type_pure

-- from tests/regress/alt_type_pure.lean
namespace ATP
inductive B | f | t
abbrev Fn2 := B → B → B
def first : Fn2 := fun a _ => a
def aliasT : B := Prod.casesOn (motive := fun _ => B) (B.t, B.f) first
def Fam (α : Type) : Type := α → α
def idB : Fam B := fun b => b
def famT : B := Option.casesOn (motive := fun _ => B) (some B.t) B.f idB
def Sel (b : Bool) : Type := Bool.casesOn (motive := fun _ => Type) b B (B → B)
def idS : Sel true := fun b => b
def selT : B := Option.casesOn (motive := fun _ => B) (some B.t) B.f idS
deriving instance Lean.ToExpr for B
end ATP

-- CHECK tests/regress/alt_type_pure.lean:ATP.aliasT input=none
-- CHECK tests/regress/alt_type_pure.lean:ATP.famT input=none
-- CHECK tests/regress/alt_type_pure.lean:ATP.selT input=none

end PureVeirTest.Regress.alt_type_pure

/-! ## tests/regress/arity_type.lean -/

namespace PureVeirTest.Regress.arity_type

-- from tests/regress/arity_type.lean
namespace AT
def S.{u} := Sort u
set_option bootstrap.inductiveCheckResultingUniverse false in
inductive PU.{u} : S.{u} where
  | mk : PU
def t : Nat := PU.casesOn.{1, 0} (motive := fun _ => Nat) PU.mk 5
def PAlias := Prop
inductive PT : PAlias where
  | mk : PT
def usePT : Nat := PT.casesOn (motive := fun _ => Nat) PT.mk 3
end AT

-- CHECK tests/regress/arity_type.lean:AT.t input=none
-- CHECK tests/regress/arity_type.lean:AT.usePT input=none

end PureVeirTest.Regress.arity_type

/-! ## tests/regress/auto_inline.lean -/

namespace PureVeirTest.Regress.auto_inline

-- from tests/regress/auto_inline.lean
inductive N | z | s (n : N)

def dbl (n : N) : N := .s (.s n)

class C0 where f : N → N
class C1 where f : N → N
class C2 where f : N → N
class C3 where f : N → N
instance i0 : C0 := ⟨fun n => .s n⟩
instance i1 : C1 := ⟨fun n => C0.f (C0.f n)⟩
instance i2 : C2 := ⟨fun n => C1.f (C1.f n)⟩
instance i3 : C3 := ⟨fun n => C2.f (C2.f n)⟩

class Tbl where get : N → N
instance instApp : Inhabited N := ⟨dbl .z⟩
instance instLet : Tbl := let s := dbl .z; ⟨fun _i => s⟩
instance instLam : Tbl := ⟨fun i => dbl i⟩

class OpNo where op : N → N
@[noinline] instance instNo : OpNo := ⟨fun n => .s n⟩
@[noinline] def dblNo : N → N := dbl
def dblYes : N → N := dbl

class Depth (n : N) where val : N
def depthInst (n : N) : Depth n :=
  N.casesOn (motive := fun n => Depth n) n ⟨.z⟩ (fun m => ⟨.s (depthInst m).val⟩)
attribute [instance] depthInst

/-- Every candidate, combined so that each one is used. -/
def useAll (n : N) : N :=
  C3.f <| dblNo <| dblYes <| OpNo.op <| N.casesOn (motive := fun _ => N) (default : N)
    (Tbl.get (self := instLet) n) (fun _m => Tbl.get (self := instLam) (Depth.val (n := n)))

def run : N := useAll (.s .z)

deriving instance Lean.ToExpr for N

def useAll_t : N := useAll .z

-- CHECK tests/regress/auto_inline.lean:run input=none
-- CHECK tests/regress/auto_inline.lean:useAll input=.z

end PureVeirTest.Regress.auto_inline

/-! ## tests/regress/block_names.lean -/

namespace PureVeirTest.Regress.block_names

-- from tests/regress/block_names.lean
namespace BlockNames

inductive «weird ind» | a | b

def flip (x : «weird ind») : «weird ind» := «weird ind».casesOn (motive := fun _ => «weird ind») x .b .a

def pick : «weird ind» := flip .a

inductive «c.d» | p
inductive c.d | q
def pickBoth (_ : «c.d») (_ : c.d) : Nat := 0
def useBoth : Nat := pickBoth .p .q

deriving instance Lean.ToExpr for «weird ind»

end BlockNames

-- CHECK tests/regress/block_names.lean:BlockNames.pick input=none
-- CHECK tests/regress/block_names.lean:BlockNames.useBoth input=none

end PureVeirTest.Regress.block_names

/-! ## tests/regress/cases_type.lean -/

namespace PureVeirTest.Regress.cases_type

-- from tests/regress/cases_type.lean (the elaborated inductive `CT.D` only; `CT.A`, `CT.B`,
-- `CT.C` are added to the kernel by meta code)
namespace CT
inductive D where
  | f | t
def pick : D → D → D → D := @D.casesOn (fun _ => D)
def useD : D := pick D.t D.t D.f
deriving instance Lean.ToExpr for D
end CT

-- CHECK tests/regress/cases_type.lean:CT.useD input=none

end PureVeirTest.Regress.cases_type

/-! ## tests/regress/collect_deps.lean -/

namespace PureVeirTest.Regress.collect_deps

-- from tests/regress/collect_deps.lean (namespace `F` and the root-level declarations after it)
namespace F
inductive B | f | t
def B.neg (b : B) : B := B.casesOn (motive := fun _ => B) b B.t B.f
structure P2 where
  a : B
  b : B
def isZero (n : Nat) : B := Nat.casesOn (motive := fun _ => B) n B.t (fun _ => B.f)
def fastNeg (b : B) : B := b
@[implemented_by fastNeg] def slowNeg (b : B) : B := b
inductive Ix : B → B → Type | mk (b : B) : Ix B.f b
def ixVal (b : B) (x : Ix B.f b) : B := Ix.casesOn (motive := fun _ _ _ => B) x (fun c => c)
def unitArg (_ : Unit) : B := B.t
def unitCase (u : PUnit.{1}) : B := PUnit.casesOn (motive := fun _ => B) u B.t
mutual
inductive M1 | m (n : M2)
inductive M2 | z | s (m : M1)
end
def mz : M2 := M2.z
end F
inductive «F.Q» | q
def F.Q.q' : «F.Q» := .q
namespace F
inductive Q | q
def useQs : «F.Q» → Q := fun _ => .q
end F
def F_u46B : F.B := .t
def useBlk : F.B := F.B.neg F_u46B
inductive RB | x
def RB.y : RB := .x

deriving instance Lean.ToExpr for F.B
deriving instance Lean.ToExpr for F.P2
deriving instance Lean.ToExpr for F.M1, F.M2
deriving instance Lean.ToExpr for «F.Q»
deriving instance Lean.ToExpr for F.Q
deriving instance Lean.ToExpr for RB

def neg_t : F.B := F.B.neg F.B.f
def p2_t : F.B := (F.P2.mk F.B.f F.B.t).b
def isZero_t : F.B := F.isZero 2
def slowNeg_t : F.B := F.slowNeg F.B.f
def ixVal_t : F.B := F.ixVal F.B.t (.mk F.B.t)
def unitArg_t : F.B := F.unitArg ()
def unitCase_t : F.B := F.unitCase PUnit.unit
def useQs_t : F.Q := F.useQs F.Q.q'

-- CHECK tests/regress/collect_deps.lean:F.B.neg input=B.f (also entry_route.lean:ER.B.neg, pure_inductive.lean:PI.ex1)
-- CHECK tests/regress/collect_deps.lean:(.proj F.P2 1 (P2.mk B.f B.t)) input=none
-- CHECK tests/regress/collect_deps.lean:F.isZero input=2 (also pure_inductive.lean:PI.ex3)
-- CHECK tests/regress/collect_deps.lean:F.slowNeg input=B.f
-- CHECK tests/regress/collect_deps.lean:F.ixVal input=B.t (.mk B.t)
-- CHECK tests/regress/collect_deps.lean:F.unitArg input=()
-- CHECK tests/regress/collect_deps.lean:F.unitCase input=PUnit.unit
-- CHECK tests/regress/collect_deps.lean:F.mz input=none
-- CHECK tests/regress/collect_deps.lean:F.Q.q' input=none
-- CHECK tests/regress/collect_deps.lean:F.useQs input=F.Q.q'
-- CHECK tests/regress/collect_deps.lean:useBlk input=none
-- CHECK tests/regress/collect_deps.lean:RB.y input=none

end PureVeirTest.Regress.collect_deps

/-! ## tests/regress/compiler_api.lean -/

namespace PureVeirTest.Regress.compiler_api

-- from tests/regress/compiler_api.lean
namespace Api

inductive N | z | s (n : N)

structure Pt where
  x : N
  y : N

def ptSum (p : Pt) : N := .s (.s p.y)

def names (a : N) (α₁ : N) : Pt := ⟨a, α₁⟩

def slow (n : N) : N := n
def fast (n : N) : N := n
@[csimp] theorem slow_eq_fast : @slow = @fast := rfl

unsafe def useSlow (n : N) : N := slow n

def slowIf (b : Bool) (x y : N) : N := match b with | true => x | false => y
@[macro_inline] def fastIf (b : Bool) (x y : N) : N := match b with | true => x | false => y
@[csimp] theorem slowIf_eq_fastIf : @slowIf = @fastIf := rfl

unsafe def useSlowIf (b : Bool) (n : N) : N := slowIf b n .z

deriving instance Lean.ToExpr for N
deriving instance Lean.ToExpr for Pt

def ptSum_t : N := ptSum ⟨.z, .s .z⟩
def names_t : Pt := names .z (.s .z)
unsafe def useSlow_t : N := useSlow (.s .z)
def slowIf_t : N := slowIf false (.s .z) .z
unsafe def useSlowIf_t : N := useSlowIf false (.s .z)

end Api

-- CHECK tests/regress/compiler_api.lean:Api.ptSum input=⟨.z, .s .z⟩
-- CHECK tests/regress/compiler_api.lean:Api.names input=.z (.s .z)
-- CHECK tests/regress/compiler_api.lean:Api.useSlow input=(.s .z) (unsafe)
-- out of scope: `useSlow` is `unsafe`, and `#lcnf_check` evaluates the native value through a
-- safe auxiliary declaration, which the kernel rejects.
-- CHECK tests/regress/compiler_api.lean:Api.slowIf input=false (.s .z) .z
-- CHECK tests/regress/compiler_api.lean:Api.useSlowIf input=false (.s .z) (unsafe)
-- out of scope: `useSlowIf` is `unsafe`, and `#lcnf_check` evaluates the native value through a
-- safe auxiliary declaration, which the kernel rejects.

end PureVeirTest.Regress.compiler_api

/-! ## tests/regress/entry_route.lean -/

namespace PureVeirTest.Regress.entry_route

-- from tests/regress/entry_route.lean (the declarations of `ER` that use no axiom)
namespace ER
/-- The same outside the fragment (`Nat` is an inductive type). -/
@[macro_inline] def mfirstN (a _b : Nat) : Nat := a
def useMN : Nat := mfirstN Nat.zero Nat.zero

inductive B | f | t
def B.neg (b : B) : B := B.casesOn (motive := fun _ => B) b B.t B.f
theorem hEq : B.t = B.t := rfl

deriving instance Lean.ToExpr for B

/-- `#erase @Eq.casesOn ER.B ER.B.t (fun _ _ => ER.B → ER.B) ER.B.t (Eq.refl ER.B.t) (fun y => y) ER.B.t` -/
def nvp : B := @Eq.casesOn B B.t (fun _ _ => B → B) B.t (Eq.refl B.t) (fun y => y) B.t
/-- `#erase @Eq.casesOn ER.B ER.B.t (fun _ _ => ER.B → ER.B) ER.B.t ER.hEq (fun y => y) ER.B.t` -/
def nvk : B := @Eq.casesOn B B.t (fun _ _ => B → B) B.t hEq (fun y => y) B.t
end ER

-- CHECK tests/regress/entry_route.lean:ER.useMN input=none
-- CHECK tests/regress/entry_route.lean:Eq.casesOn on Eq.refl (nvp.ast) input=ER.B.t
-- CHECK tests/regress/entry_route.lean:Eq.casesOn on ER.hEq (nvk.ast) input=ER.B.t

end PureVeirTest.Regress.entry_route

/-! ## tests/regress/irreducible.lean -/

namespace PureVeirTest.Regress.irreducible

-- from tests/regress/irreducible.lean (the declarations of `Irr` that use no axiom)
namespace Irr

inductive B | f | t

def neg : B → B
  | .f => .t
  | .t => .f

def Endo : Type := B → B
def negI : Endo := neg
def useFI : B := negI .f

attribute [irreducible] Endo

deriving instance Lean.ToExpr for B

end Irr

-- CHECK tests/regress/irreducible.lean:Irr.useFI input=none

end PureVeirTest.Regress.irreducible

/-! ## tests/regress/meta_quot_rec.lean -/

namespace PureVeirTest.Regress.meta_quot_rec

set_option linter.defProp false

-- from tests/regress/meta_quot_rec.lean
namespace MQR

def r (a b : Nat) : Prop := a = b

def useLift : Nat := Quot.lift (fun n : Nat => n) (fun _ _ e => e) (Quot.mk r 7)

def liftId : Quot r → Nat := Quot.lift (fun n => n) (fun _ _ e => e)
def usePart : Nat := liftId (Quot.mk r 7)

def useOver : Nat :=
  Quot.lift (fun n (_ : Nat) => n) (fun _ _ e => congrArg (fun (x : Nat) (_ : Nat) => x) e)
    (Quot.mk r 7) 8

instance setoid : Setoid Nat := ⟨Eq, ⟨fun _ => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩⟩
def useQuotient : Nat := Quotient.lift (fun n : Nat => n) (fun _ _ e => e) (Quotient.mk setoid 7)

end MQR

-- CHECK tests/regress/meta_quot_rec.lean:MQR.useLift input=none
-- CHECK tests/regress/meta_quot_rec.lean:MQR.usePart input=none
-- CHECK tests/regress/meta_quot_rec.lean:MQR.useOver input=none
-- CHECK tests/regress/meta_quot_rec.lean:MQR.useQuotient input=none

end PureVeirTest.Regress.meta_quot_rec

/-! ## tests/regress/mli.lean -/

namespace PureVeirTest.Regress.mli

-- from tests/regress/mli.lean
def rInt (i : Int) : Int := i
def rOpt (o : Option Nat) : Option Nat := o
def rArr (a : Array Nat) : Array Nat := a
def rPair (p : Nat × Bool) : Nat × Bool := p
def rNestL (p : (Nat × Nat) × Nat) : (Nat × Nat) × Nat := p
def rNestR (p : Nat × (Nat × Nat)) : Nat × (Nat × Nat) := p
def rListPair (l : List (Nat × Nat)) : List (Nat × Nat) := l
def rStr (s : String) : String := s
def idNat (n : Nat) : Nat := n

def rInt_t : Int := rInt (-3)
def rOpt_t : Option Nat := rOpt (some 4)
def rArr_t : Array Nat := rArr #[1, 2, 3]
def rPair_t : Nat × Bool := rPair (3, true)
def rNestL_t : (Nat × Nat) × Nat := rNestL ((1, 2), 3)
def rNestR_t : Nat × (Nat × Nat) := rNestR (1, (2, 3))
def rListPair_t : List (Nat × Nat) := rListPair [(1, 2), (3, 4)]
def rStr_t : String := rStr "hi"
def idNat_t : Nat := idNat 7

-- CHECK tests/regress/mli.lean:rInt input=-3
-- CHECK tests/regress/mli.lean:rOpt input=some 4
-- CHECK tests/regress/mli.lean:rArr input=#[1, 2, 3]
-- CHECK tests/regress/mli.lean:rPair input=(3, true)
-- CHECK tests/regress/mli.lean:rNestL input=((1, 2), 3)
-- CHECK tests/regress/mli.lean:rNestR input=(1, (2, 3))
-- CHECK tests/regress/mli.lean:rListPair input=[(1, 2), (3, 4)]
-- CHECK tests/regress/mli.lean:rStr input="hi"
-- CHECK tests/regress/mli.lean:idNat input=7

end PureVeirTest.Regress.mli

/-! ## tests/regress/mutual_block.lean (`MB.even`/`MB.odd` are `More.even`/`More.odd` above) -/

namespace PureVeirTest.Regress.mutual_block

-- from tests/regress/mutual_block.lean
namespace MB
inductive LN | z | s (n : LN)
inductive LB | f | t

mutual
  theorem evT : LN → True
    | .z => trivial
    | .s n => odT n
  theorem odT : LN → True
    | .z => trivial
    | .s n => evT n
end
def withAll (_ : LN → True) : LB := .t
def usePf : LB := withAll evT

def isZ : LN → LB
  | .z => .t
  | .s n => isZ n
def useSingle : LB := isZ (.s .z)

deriving instance Lean.ToExpr for LB
end MB

-- CHECK tests/regress/mutual_block.lean:MB.usePf input=none
-- CHECK tests/regress/mutual_block.lean:MB.useSingle input=none

end PureVeirTest.Regress.mutual_block

/-! ## tests/regress/peano_literal.lean -/

namespace PureVeirTest.Regress.peano_literal

-- from tests/regress/peano_literal.lean
namespace PeanoLiteral

def small : Nat := 3

def huge : Nat := 18446744073709551616
def hugeIfZero (n : Nat) : Nat := if n = 0 then huge else n

def hugeIfZero_t1 : Nat := hugeIfZero 1
def hugeIfZero_t0 : Nat := hugeIfZero 0

end PeanoLiteral

-- CHECK tests/regress/peano_literal.lean:PeanoLiteral.small input=none
-- CHECK tests/regress/peano_literal.lean:PeanoLiteral.huge input=none
-- CHECK tests/regress/peano_literal.lean:PeanoLiteral.hugeIfZero input=1
-- CHECK tests/regress/peano_literal.lean:PeanoLiteral.hugeIfZero input=0

end PureVeirTest.Regress.peano_literal

/-! ## tests/regress/proj_large_elim.lean -/

namespace PureVeirTest.Regress.proj_large_elim

-- from tests/regress/proj_large_elim.lean (without the axiom `a4` and the Prop inductive `E4`)
namespace PLE
inductive B where
  | t | f
structure P where
  a : B
  b : B
def useSnd : B := P.b (P.mk B.t B.f)
deriving instance Lean.ToExpr for B
end PLE

-- CHECK tests/regress/proj_large_elim.lean:PLE.useSnd input=none

end PureVeirTest.Regress.proj_large_elim

/-! ## tests/regress/prop_cases.lean -/

namespace PureVeirTest.Regress.prop_cases

-- from tests/regress/prop_cases.lean
namespace PropCases

inductive B | f | t

def viaAnd (h : True ∧ True) : B := And.casesOn (motive := fun _ => B) h (fun _ _ => .t)
def viaEq (h : B.t = B.t) : B := Eq.casesOn (motive := fun _ _ => B) h .t
def viaTrue (h : True) : B := True.casesOn (motive := fun _ => B) h .t
/-- The same through a matcher. -/
def viaMatch (h : True ∧ True) : B := match h with | ⟨_, _⟩ => .t
inductive Idx : B → B → Prop | mk (b : B) : Idx .f b
def viaIdx (h : Idx .f .t) : B := Idx.casesOn (motive := fun _ _ _ => B) h (fun b => b)
def viaPUnit : B := @PUnit.casesOn.{1, 0} (fun _ => B) PUnit.unit .t
def viaPoly.{u} (x : PUnit.{u}) : B := PUnit.casesOn (motive := fun _ => B) x .t

def check : B :=
  match viaAnd ⟨trivial, trivial⟩, viaEq rfl, viaTrue trivial, viaMatch ⟨trivial, trivial⟩,
      viaIdx (.mk .t), viaPUnit, viaPoly.{0} .unit with
  | .t, .t, .t, .t, .t, .t, .t => .t
  | _, _, _, _, _, _, _ => .f

deriving instance Lean.ToExpr for B

def viaAnd_t : B := viaAnd ⟨trivial, trivial⟩
def viaEq_t : B := viaEq rfl
def viaTrue_t : B := viaTrue trivial
def viaMatch_t : B := viaMatch ⟨trivial, trivial⟩
def viaIdx_t : B := viaIdx (.mk .t)
def viaPoly_t0 : B := viaPoly.{0} .unit
def viaPoly_t1 : B := viaPoly.{1} .unit

end PropCases

-- CHECK tests/regress/prop_cases.lean:PropCases.check input=none
-- CHECK tests/regress/prop_cases.lean:PropCases.viaAnd input=⟨trivial, trivial⟩
-- CHECK tests/regress/prop_cases.lean:PropCases.viaEq input=rfl
-- CHECK tests/regress/prop_cases.lean:PropCases.viaTrue input=trivial
-- CHECK tests/regress/prop_cases.lean:PropCases.viaMatch input=⟨trivial, trivial⟩
-- CHECK tests/regress/prop_cases.lean:PropCases.viaIdx input=(.mk .t)
-- CHECK tests/regress/prop_cases.lean:PropCases.viaPUnit input=none
-- CHECK tests/regress/prop_cases.lean:PropCases.viaPoly input=.{0} .unit
-- CHECK tests/regress/prop_cases.lean:PropCases.viaPoly input=.{1} .unit

end PureVeirTest.Regress.prop_cases

/-! ## tests/regress/pure_inductive.lean -/

namespace PureVeirTest.Regress.pure_inductive

-- from tests/regress/pure_inductive.lean (`ex1 = B.neg B.f` and `ex3 = isZero 2` are tested in
-- the section of collect_deps.lean; `exEq` has the value of `eqT`)
namespace PI
inductive B | f | t
inductive T | leaf (x : B) | node (l : T) (y : B)
def T.snd (t : T) : B := T.casesOn (motive := fun _ => B) t (fun x => x) (fun _ y => y)
structure P2 where
  a : B
  b : B
def swap (p : P2) : P2 := ⟨p.b, p.a⟩
def eqT : B := Eq.casesOn (motive := fun _ _ => B) (Eq.refl B.t) B.f
end PI

namespace PI
def ex4 : B := T.snd (T.node (T.leaf B.f) B.t)
def ex2 : B := (swap ⟨B.f, B.t⟩).a
deriving instance Lean.ToExpr for B
deriving instance Lean.ToExpr for P2
def swap_t : P2 := swap ⟨B.f, B.t⟩
end PI

-- CHECK tests/regress/pure_inductive.lean:PI.ex4 input=none
-- CHECK tests/regress/pure_inductive.lean:PI.ex2 input=none
-- CHECK tests/regress/pure_inductive.lean:PI.swap input=⟨B.f, B.t⟩
-- CHECK tests/regress/pure_inductive.lean:PI.eqT input=none (also PI.exEq)

end PureVeirTest.Regress.pure_inductive

/-! ## tests/regress/pure_unsafe_rec.lean -/

namespace PureVeirTest.Regress.pure_unsafe_rec

-- from tests/regress/pure_unsafe_rec.lean (`PUR.log2` is `Defects.log2` of tests/corpus, in
-- CorpusTests.lean)
namespace PUR
partial def spin : Bool → Bool
  | true => spin false
  | false => true
end PUR

/-- `#erase PUR.spin true`. -/
def spin_t : Bool := PUR.spin true
/-- `#erase Nat.add 2 3`. -/
def add_t : Nat := Nat.add 2 3
/-- `#erase Nat.beq 2 3`. -/
def beq_t : Bool := Nat.beq 2 3
/-- `#erase [true, false, true].length`. -/
def length_t : Nat := [true, false, true].length

-- CHECK tests/regress/pure_unsafe_rec.lean:PUR.spin input=true
-- CHECK tests/regress/pure_unsafe_rec.lean:Nat.add input=2 3
-- CHECK tests/regress/pure_unsafe_rec.lean:Nat.beq input=2 3
-- CHECK tests/regress/pure_unsafe_rec.lean:List.length input=[true, false, true]

end PureVeirTest.Regress.pure_unsafe_rec

/-! ## tests/regress/quotient.lean -/

namespace PureVeirTest.Regress.quotient

set_option linter.defProp false

-- from tests/regress/quotient.lean (without the proof `indPf`)
namespace QT
inductive B | f | t

def neg : B → B
  | .f => .t
  | .t => .f

/-- Equality as the relation, so that the respect proofs need no recursor. -/
def r (a b : B) : Prop := a = b

def useLift : B := Quot.lift (fun b : B => b) (fun _ _ e => e) (Quot.mk r B.t)

def liftNeg : Quot r → B := Quot.lift neg (fun _ _ e => congrArg neg e)
def usePart : B := liftNeg (Quot.mk r B.t)

def useOver : B :=
  Quot.lift (fun b _ => b) (fun _ _ e => congrArg (fun (x : B) (_ : B) => x) e) (Quot.mk r B.t) B.f

instance setoid : Setoid B := ⟨Eq, ⟨fun _ => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩⟩
def useQuotient : B := Quotient.lift neg (fun _ _ e => congrArg neg e) (Quotient.mk setoid B.t)

deriving instance Lean.ToExpr for B
end QT

-- CHECK tests/regress/quotient.lean:QT.useLift input=none
-- CHECK tests/regress/quotient.lean:QT.usePart input=none
-- CHECK tests/regress/quotient.lean:QT.useOver input=none
-- CHECK tests/regress/quotient.lean:QT.useQuotient input=none

end PureVeirTest.Regress.quotient

/-! ## tests/regress/quotient_pair.lean -/

namespace PureVeirTest.Regress.quotient_pair

set_option linter.defProp false

-- from tests/regress/quotient_pair.lean
namespace QP

inductive B | f | t

def orB : B → B → B
  | .f, b => b
  | .t, _ => .t

/-- `(a, b)` is related to `(b, a)`, so `Quot swapR` is the type of unordered pairs. -/
def swapR (p q : B × B) : Prop := q = (p.2, p.1)

theorem orB_comm (a b : B) : orB a b = orB b a := by
  cases a <;> cases b <;> rfl

/-- `orB` on unordered pairs, well defined because `orB` is commutative. -/
def orU : Quot swapR → B :=
  Quot.lift (fun p => orB p.1 p.2) (fun p q h => by subst h; exact orB_comm p.1 p.2)

def useTF : B := orU (Quot.mk swapR (B.t, B.f))
def useFT : B := orU (Quot.mk swapR (B.f, B.t))
def useFF : B := orU (Quot.mk swapR (B.f, B.f))

deriving instance Lean.ToExpr for B
end QP

-- CHECK tests/regress/quotient_pair.lean:QP.useTF input=none
-- CHECK tests/regress/quotient_pair.lean:QP.useFT input=none
-- CHECK tests/regress/quotient_pair.lean:QP.useFF input=none

end PureVeirTest.Regress.quotient_pair

/-! ## tests/regress/recursor.lean -/

namespace PureVeirTest.Regress.recursor

-- from tests/regress/recursor.lean (the computable programs only)
namespace RT
inductive B | f | t

def cast (h : B = B) (b : B) : B := h ▸ b
def useCast : B := cast rfl B.t

deriving instance Lean.ToExpr for B
end RT

-- CHECK tests/regress/recursor.lean:RT.useCast input=none

end PureVeirTest.Regress.recursor

/-! ## tests/regress/structural.lean -/

namespace PureVeirTest.Regress.structural

-- from tests/regress/structural.lean (without the non-terminating `loop`)
namespace ST
inductive B | f | t

def neg : B → B
  | .f => .t
  | .t => .f

def add : Nat → Nat → Nat
  | n, 0 => n
  | n, m + 1 => (add n m).succ
def useAdd : Nat := add 2 3

def useLength : Nat := [B.t, B.f, B.t].length
def useMap : B := match [B.t, B.f].map neg with
  | _ :: b :: _ => b
  | _ => B.f

mutual
def isEv : Nat → Bool
  | 0 => true
  | n + 1 => isOd n
def isOd : Nat → Bool
  | 0 => false
  | n + 1 => isEv n
end
def useEv : Bool := isEv 3

def pairs : List B → Nat
  | _ :: _ :: t => (pairs t).succ
  | _ => 0
def usePairs : Nat := pairs [B.t, B.f, B.t, B.f, B.t]

def pairs2 : List B → Nat
  | [] => 0
  | [_] => 0
  | _ :: _ :: t => (pairs2 t).succ
def usePairs2 : Nat := pairs2 [B.t, B.f, B.t, B.f, B.t]

def get : (l : List B) → (i : Nat) → i < l.length → B
  | a :: _, 0, _ => a
  | _ :: t, i + 1, h => get t i (Nat.lt_of_succ_lt_succ h)
def useGet : B := get [B.f, B.t, B.f] 1 (by decide)

def wfHalf (n : Nat) : Nat := if n = 0 then 0 else (wfHalf (n / 2)).succ
termination_by n
decreasing_by omega

inductive Tree | node : List Tree → Tree
def Tree.size : Tree → Nat
  | .node ts => (sizes ts).succ
where sizes : List Tree → Nat
  | [] => 0
  | t :: ts => t.size + sizes ts

deriving instance Lean.ToExpr for B
end ST

def ST.useWf : Nat := ST.wfHalf 6
def ST.useTree : Nat := ST.Tree.size (.node [])
/-- A larger tree than the source's `.node []`. -/
def ST.useTree2 : Nat := ST.Tree.size (.node [.node [], .node [.node []]])

-- CHECK tests/regress/structural.lean:ST.useAdd input=none
-- CHECK tests/regress/structural.lean:ST.useLength input=none
-- CHECK tests/regress/structural.lean:ST.useMap input=none
-- CHECK tests/regress/structural.lean:ST.useEv input=none (also traversal_total.lean:Trav.ev)
-- CHECK tests/regress/structural.lean:ST.usePairs input=none
-- CHECK tests/regress/structural.lean:ST.usePairs2 input=none
-- CHECK tests/regress/structural.lean:ST.useGet input=none
-- CHECK tests/regress/structural.lean:ST.useWf input=none
-- CHECK tests/regress/structural.lean:ST.useTree input=none
-- CHECK tests/regress/structural.lean:ST.Tree.size input=(.node [.node [], .node [.node []]])

end PureVeirTest.Regress.structural

/-! ## tests/regress/traversal_locals.lean -/

namespace PureVeirTest.Regress.traversal_locals

-- from tests/regress/traversal_locals.lean
namespace Loc

inductive T where
  | a
  | b (n : Nat)
  | c (m k : Nat)

def g (x : Nat) : Nat := x + 1

/-- A λ with an ASCII and a non-ASCII binder, a `let`, an η-expanded constructor (`T.b`), and a
`casesOn` with an alternative that is not a λ (`g`) and one that is. -/
def names (a : Nat) (α₁ : Nat) (t : T) : List T × Nat :=
  let s := a + α₁
  (List.map T.b [s], @T.casesOn (fun _ => Nat) t 0 g (fun m k => m + k))

/-- Recursive; matches on `Nat` and, with a wildcard, on its own recursive call. -/
def step : Nat → T
  | 0 => .a
  | n + 1 =>
    match step n with
    | .b k => .b (k + 1)
    | _ => .c n n

/-- `(1 + 2) + (3 + 4) + 1 = 11`. -/
def all : Nat :=
  match names 1 2 (.c 3 4), step 2 with
  | ([.b s], v), .c m _ => s + v + m
  | _, _ => 0

deriving instance Lean.ToExpr for T

def names_t : List T × Nat := names 1 2 (.c 3 4)
def names_t2 : List T × Nat := names 1 2 (.b 5)
def step_t : T := step 2

end Loc

-- CHECK tests/regress/traversal_locals.lean:Loc.names input=1 2 (.c 3 4)
-- CHECK tests/regress/traversal_locals.lean:Loc.names input=1 2 (.b 5)
-- CHECK tests/regress/traversal_locals.lean:Loc.step input=2
-- CHECK tests/regress/traversal_locals.lean:Loc.all input=none

end PureVeirTest.Regress.traversal_locals

/-! ## tests/regress/traversal_total.lean -/

namespace PureVeirTest.Regress.traversal_total

-- from tests/regress/traversal_total.lean
namespace Trav

structure Pt where
  x : Nat
  y : Nat

inductive T where
  | a
  | b (n : Nat)

mutual
def ev : Nat → Bool
  | 0 => true
  | n + 1 => od n
def od : Nat → Bool
  | 0 => false
  | n + 1 => ev n
end

/-- A let of a literal, a projection, a match, an η-expanded constructor and mutual recursion. -/
def go (p : Pt) (t : T) : Nat :=
  let k := 2
  match t with
  | .a => p.x + k
  | .b n => if ev n then n else (List.map T.b [n]).length + k

/-- `3 + 4 + 3 = 10`. -/
def all : Nat := go ⟨1, 2⟩ .a + go ⟨0, 0⟩ (.b 4) + go ⟨0, 0⟩ (.b 3)

def go_t : Nat := go ⟨0, 0⟩ (.b 3)

end Trav

-- CHECK tests/regress/traversal_total.lean:Trav.go input=⟨0, 0⟩ (.b 3)
-- CHECK tests/regress/traversal_total.lean:Trav.all input=none

end PureVeirTest.Regress.traversal_total
