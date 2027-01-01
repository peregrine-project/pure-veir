module

public import PureVeir.Semantics.Impure
public import PureVeir.Semantics.NatCall

/-!
# Builtins of the λpure semantics

Ported from lean-to-lambdabox (Lean v4.35.0):

* `PureVeir.natPrims`, `boolV`, `decV`, `nat1`, `nat2`: from `proof/LcnfProof/Sim/Fragment.lean`
  (only these; the rest of that file concerns the λ□ translation);
* `PureVeir.Mono.monoPrims` and its parts: from `proof/LcnfProof/Mono/Semantics.lean` (the
  builtins only; the mono program `monoProgOf` and the literal normalization are not ported);
* `PureVeir.Impure.impurePrims` and its parts: `proof/LcnfProof/Impure/Builtins.lean`, unchanged.
-/

@[expose] public section

open Lean Lean.Compiler.LCNF

namespace PureVeir

/-! ## The `Nat` builtins of the pure phases (from `LcnfProof/Sim/Fragment.lean`) -/

/-! ## The builtins -/

def boolV (b : Bool) : Val := .ctor (if b then ``Bool.true else ``Bool.false) []

/-- A `Decidable` value. `Decidable` is a structure `Decidable.intro (decide : Bool) (h : _)` with
one parameter; `Decidable.isTrue` and `Decidable.isFalse` are abbreviations for it. -/
def decV (b : Bool) : Val := .ctor ``Decidable.intro [.erased, boolV b, .erased]

def nat2 (f : Nat → Nat → Val) : Nat × (List Val → Option Val) :=
  (2, fun | [.nat a, .nat b] => some (f a b) | _ => none)

def nat1 (f : Nat → Val) : Nat × (List Val → Option Val) :=
  (1, fun | [.nat a] => some (f a) | _ => none)

/-- The number in a value. -/
def Val.nat? : Val → Option Nat
  | .nat n => some n
  | _ => none

/-- The meaning of a linked primitive (`natCalls`) on values: `ar` numbers. -/
def natN (ar : Nat) (f : List Nat → Nat) : Nat × (List Val → Option Val) :=
  (ar, fun vs => if vs.length = ar then (vs.mapM Val.nat?).map fun ns => .nat (f ns) else none)

/-- The natively implemented Nat operations: arity and meaning. With `perturb`, `Nat.add` is wrong
by one (a negative control of the test harness). -/
def natPrims (perturb : Bool := false) : Name → Option (Nat × (List Val → Option Val))
  | ``Nat.add => some <| nat2 fun a b => .nat (a + b + if perturb then 1 else 0)
  | ``Nat.sub => some <| nat2 fun a b => .nat (a - b)
  | ``Nat.mul => some <| nat2 fun a b => .nat (a * b)
  | ``Nat.div => some <| nat2 fun a b => .nat (a / b)
  | ``Nat.mod => some <| nat2 fun a b => .nat (a % b)
  | ``Nat.land => some <| nat2 fun a b => .nat (a &&& b)
  | ``Nat.lor => some <| nat2 fun a b => .nat (a ||| b)
  | ``Nat.xor => some <| nat2 fun a b => .nat (a ^^^ b)
  | ``Nat.shiftRight => some <| nat2 fun a b => .nat (a >>> b)
  | ``Nat.pred => some <| nat1 fun a => .nat (a - 1)
  | ``Nat.beq => some <| nat2 fun a b => boolV (a == b)
  | ``Nat.ble => some <| nat2 fun a b => boolV (Nat.ble a b)
  | ``Nat.blt => some <| nat2 fun a b => boolV (Nat.blt a b)
  | ``Nat.decEq => some <| nat2 fun a b => decV (a == b)
  | ``Nat.decLt => some <| nat2 fun a b => decV (decide (a < b))
  | ``Nat.decLe => some <| nat2 fun a b => decV (decide (a ≤ b))
  | g => (natCall? g).map fun e => natN e.ar e.f

theorem natPrims_call : ∀ e ∈ natCalls, natPrims false e.name = some (natN e.ar e.f) := by
  simp only [natCalls, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  and_intros <;> rfl

/-- `natN` for two arguments. -/
theorem natN_two (f : List Nat → Nat) : natN 2 f = nat2 fun a b => .nat (f [a, b]) := by
  unfold natN nat2
  congr 1
  funext vs
  match vs with
  | [] | [_] | _ :: _ :: _ :: _ => simp
  | [a, b] => cases a <;> cases b <;> simp [Val.nat?]

/-- `natN` for one argument. -/
theorem natN_one (f : List Nat → Nat) : natN 1 f = nat1 fun a => .nat (f [a]) := by
  unfold natN nat1
  congr 1
  funext vs
  match vs with
  | [] | _ :: _ :: _ => simp
  | [a] => cases a <;> simp [Val.nat?]

end PureVeir

/-! ## The builtins of the mono phase (from `LcnfProof/Mono/Semantics.lean`) -/

namespace PureVeir.Mono

/-! ## Builtins -/

/-- The Nat builtins of the base phase, with `Decidable` results as `Bool`. -/
def monoNatPrims (perturb : Bool := false) (c : Name) : Option (Nat × (List Val → Option Val)) :=
  (natPrims perturb c).map fun (ar, f) => (ar, fun vs => (f vs).map fun
    | .ctor ``Decidable.intro [_, b, _] => b
    | v => v)

def u2 (w : Nat) (f : Nat → Nat → Nat) : Nat × (List Val → Option Val) :=
  (2, fun | [.nat a, .nat b] => some (.nat (f a b % 2 ^ w)) | _ => none)

def u1 (w : Nat) (f : Nat → Nat) : Nat × (List Val → Option Val) :=
  (1, fun | [.nat a] => some (.nat (f a % 2 ^ w)) | _ => none)

def ub (f : Nat → Nat → Bool) : Nat × (List Val → Option Val) :=
  (2, fun | [.nat a, .nat b] => some (boolV (f a b)) | _ => none)

/-- The fixed-width types, with their widths. -/
def uintTypes : List (Name × Nat) :=
  [(`UInt8, 8), (`UInt16, 16), (`UInt32, 32), (`UInt64, 64), (`USize, System.Platform.numBits)]

/-- The builtins of a fixed-width type of width `w`, by the last component of their name. -/
def uintOp (ty : Name) (w : Nat) : String → Option (Nat × (List Val → Option Val))
  | "add" => some <| u2 w (· + ·)
  | "sub" => some <| u2 w fun a b => a + (2 ^ w - b)
  | "mul" => some <| u2 w (· * ·)
  | "div" => some <| u2 w (· / ·)
  | "mod" => some <| u2 w (· % ·)
  | "land" => some <| u2 w (· &&& ·)
  | "lor" => some <| u2 w (· ||| ·)
  | "xor" => some <| u2 w (· ^^^ ·)
  | "shiftLeft" => some <| u2 w fun a b => a <<< (b % w)
  | "shiftRight" => some <| u2 w fun a b => a >>> (b % w)
  | "complement" => some <| u1 w fun a => 2 ^ w - 1 - a
  | "neg" => some <| u1 w fun a => 2 ^ w - a
  | "log2" => some <| u1 w Nat.log2
  | "ofNat" | "ofNatLCNF" | "ofNatTruncate" => some <| u1 w id
  | "toNat" => some <| u1 w id
  | "toUInt8" => some <| u1 8 id
  | "toUInt16" => some <| u1 16 id
  | "toUInt32" => some <| u1 32 id
  | "toUInt64" => some <| u1 64 id
  | "toUSize" => some <| u1 System.Platform.numBits id
  | "decEq" | "beq" => some <| ub (· == ·)
  | "decLt" | "blt" => some <| ub fun a b => decide (a < b)
  | "decLe" | "ble" => some <| ub fun a b => decide (a ≤ b)
  | _ => let _ := ty; none

/-- The builtins of the fixed-width types: `UInt8.add` and so on, and `Nat.toUInt8` and so on. -/
def uintPrims (c : Name) : Option (Nat × (List Val → Option Val)) :=
  match c with
  | .str (.str .anonymous "Nat") s =>
    uintTypes.findSome? fun (ty, w) => if s == "to" ++ ty.toString then some (u1 w id) else none
  | .str ty s => (uintTypes.find? (·.1 == ty)).bind fun (_, w) => uintOp ty w s
  | _ => none

/-- An array value. -/
def arrV (l : List Val) : Val := .ctor ``Array.mk [.erased, l.foldr (fun a t => .ctor ``List.cons [.erased, a, t]) (.ctor ``List.nil [.erased])]

/-- The elements of a list value. -/
def listOf? : Val → Option (List Val)
  | .ctor ``List.nil [_] => some []
  | .ctor ``List.cons [_, a, t] => (listOf? t).map (a :: ·)
  | _ => none

def arrOf? : Val → Option (List Val)
  | .ctor ``Array.mk [_, l] => listOf? l
  | _ => none

/-- The `Array` builtins that the corpus reaches. -/
def arrayPrims : Name → Option (Nat × (List Val → Option Val))
  | ``Array.size => some (2, fun | [_, a] => (arrOf? a).map (.nat ·.length) | _ => none)
  | ``Array.uget => some (4, fun | [_, a, .nat i, _] => (arrOf? a).bind (·[i]?) | _ => none)
  | ``Array.get!Internal =>
    some (4, fun | [_, d, a, .nat i] => (arrOf? a).map fun l => l[i]?.getD d | _ => none)
  | ``Array.push => some (3, fun | [_, a, x] => (arrOf? a).map fun l => arrV (l ++ [x]) | _ => none)
  | ``Array.mkEmpty | ``Array.emptyWithCapacity => some (2, fun _ => some (arrV []))
  | ``Array.mkArray0 => some (1, fun _ => some (arrV []))
  | _ => none

/-- An `Int` value: `Int.ofNat n` or `Int.negSucc n`, the constructors of `Int`. -/
def intV : Int → Val
  | .ofNat n => .ctor ``Int.ofNat [.nat n]
  | .negSucc n => .ctor ``Int.negSucc [.nat n]

def intOf? : Val → Option Int
  | .ctor ``Int.ofNat [.nat n] => some (.ofNat n)
  | .ctor ``Int.negSucc [.nat n] => some (.negSucc n)
  | _ => none

def i2 (f : Int → Int → Val) : Nat × (List Val → Option Val) :=
  (2, fun | [a, b] => do f (← intOf? a) (← intOf? b) | _ => none)

def i1 (f : Int → Val) : Nat × (List Val → Option Val) :=
  (1, fun | [a] => do f (← intOf? a) | _ => none)

/-- The natively implemented `Int` operations, with `Decidable` results as `Bool`. -/
def intPrims : Name → Option (Nat × (List Val → Option Val))
  | ``Int.add => some <| i2 fun a b => intV (a + b)
  | ``Int.sub => some <| i2 fun a b => intV (a - b)
  | ``Int.mul => some <| i2 fun a b => intV (a * b)
  | ``Int.ediv => some <| i2 fun a b => intV (a / b)
  | ``Int.emod => some <| i2 fun a b => intV (a % b)
  | ``Int.tdiv => some <| i2 fun a b => intV (a.tdiv b)
  | ``Int.tmod => some <| i2 fun a b => intV (a.tmod b)
  | ``Int.neg => some <| i1 fun a => intV (-a)
  | ``Int.natAbs => some <| i1 fun a => .nat a.natAbs
  | ``Int.toNat => some <| i1 fun a => .nat a.toNat
  | ``Int.decEq => some <| i2 fun a b => boolV (a == b)
  | ``Int.decLt => some <| i2 fun a b => boolV (decide (a < b))
  | ``Int.decLe => some <| i2 fun a b => boolV (decide (a ≤ b))
  | _ => none

/-- `Char` and bit-vector conversions of the mono phase, where `Char` and `BitVec w` are
represented as numbers. -/
def charPrims : Name → Option (Nat × (List Val → Option Val))
  | ``Char.ofNatAux => some (2, fun | [.nat n, _] => some (.nat n) | _ => none)
  | ``UInt32.ofBitVec | ``UInt8.ofBitVec | ``UInt16.ofBitVec | ``UInt64.ofBitVec
  | ``USize.ofBitVec => some (1, fun | [.nat n] => some (.nat n) | _ => none)
  | _ => none

/-- The builtins of the mono phase. -/
def monoPrims (perturb : Bool := false) (c : Name) : Option (Nat × (List Val → Option Val)) :=
  (monoNatPrims perturb c).orElse fun _ => (uintPrims c).orElse fun _ =>
    (arrayPrims c).orElse fun _ => (intPrims c).orElse fun _ => charPrims c


end PureVeir.Mono

/-! ## The builtins of the impure phase (from `LcnfProof/Impure/Builtins.lean`) -/



namespace PureVeir.Impure

/-! ## Constructor information of the builtin types -/

def nilInfo : CtorInfo := { name := ``List.nil, cidx := 0, size := 0, usize := 0, ssize := 0 }
def consInfo : CtorInfo := { name := ``List.cons, cidx := 1, size := 2, usize := 0, ssize := 0 }
def arrInfo : CtorInfo := { name := ``Array.mk, cidx := 0, size := 1, usize := 0, ssize := 0 }
def intOfNatInfo : CtorInfo := { name := ``Int.ofNat, cidx := 0, size := 1, usize := 0, ssize := 0 }
def intNegSuccInfo : CtorInfo :=
  { name := ``Int.negSucc, cidx := 1, size := 1, usize := 0, ssize := 0 }

def boolI (b : Bool) : IVal := .num (if b then 1 else 0)

def listI : List IVal → IVal
  | [] => .ctor nilInfo [] []
  | x :: xs => .ctor consInfo [x, listI xs] []

def listOfI? : IVal → Option (List IVal)
  | .ctor i [] _ => if i.name == ``List.nil then some [] else none
  | .ctor i [x, xs] _ => if i.name == ``List.cons then (x :: ·) <$> listOfI? xs else none
  | _ => none

def arrI (xs : List IVal) : IVal := .ctor arrInfo [listI xs] []

def arrOfI? : IVal → Option (List IVal)
  | .ctor i [l] _ => if i.name == ``Array.mk then listOfI? l else none
  | _ => none

def intI : Int → IVal
  | .ofNat n => .ctor intOfNatInfo [.num n] []
  | .negSucc n => .ctor intNegSuccInfo [.num n] []

/-! ## Conversion to and from the mono values, for scalar builtins -/

/-- A scalar argument as a mono value. -/
def toMono? : IVal → Option Val
  | .erased => some .erased
  | .num n => some (.nat n)
  | .str s => some (.str s)
  | .ctor i [.num n] _ =>
    if i.name == ``Int.ofNat || i.name == ``Int.negSucc then some (.ctor i.name [.nat n]) else none
  | _ => none

/-- A scalar result of a mono builtin as an impure value. -/
def ofMono? : Val → Option IVal
  | .erased => some .erased
  | .nat n => some (.num n)
  | .str s => some (.str s)
  | .ctor c [] =>
    if c == ``Bool.true then some (.num 1) else if c == ``Bool.false then some (.num 0) else none
  | .ctor c [.nat n] =>
    if c == ``Int.ofNat then some (intI (.ofNat n))
    else if c == ``Int.negSucc then some (intI (.negSucc n)) else none
  | _ => none

/-- A mono builtin on scalar arguments, as an impure builtin. -/
def ofMono (b : Nat × (List Val → Option Val)) : Nat × (List IVal → Option IVal) :=
  (b.1, fun vs => do ofMono? (← b.2 (← vs.mapM toMono?)))

/-! ## Builtins on `IVal` -/

def arrayPrimsI : Name → Option (Nat × (List IVal → Option IVal))
  | ``Array.size => some (2, fun | [_, a] => (arrOfI? a).map (.num ·.length) | _ => none)
  | ``Array.mkEmpty | ``Array.emptyWithCapacity => some (2, fun _ => some (arrI []))
  | ``Array.mkArray0 => some (1, fun _ => some (arrI []))
  | ``Array.mk => some (2, fun | [_, l] => (listOfI? l).map arrI | _ => none)
  | ``Array.push => some (3, fun | [_, a, x] => (arrOfI? a).map (arrI <| · ++ [x]) | _ => none)
  | ``Array.toList => some (2, fun | [_, a] => (arrOfI? a).map listI | _ => none)
  | ``Array.pop => some (2, fun | [_, a] => (arrOfI? a).map (arrI ·.dropLast) | _ => none)
  | ``Array.replicate => some (3, fun | [_, .num n, v] => some (arrI (List.replicate n v)) | _ => none)
  | ``Array.uget | ``Array.getInternal =>
    some (4, fun | [_, a, .num i, _] => (arrOfI? a).bind (·[i]?) | _ => none)
  | ``Array.get!Internal =>
    -- `Inhabited` is a structure with one relevant field: the instance is the default value.
    some (4, fun | [_, d, a, .num i] => (arrOfI? a).map (·[i]?.getD d) | _ => none)
  | ``Array.set | ``Array.uset =>
    some (5, fun | [_, a, .num i, v, _] => (arrOfI? a).map (arrI <| ·.set i v) | _ => none)
  | ``Array.set! | ``Array.setIfInBounds =>
    some (4, fun | [_, a, .num i, v] => (arrOfI? a).map (arrI <| ·.set i v) | _ => none)
  | ``Array.swap =>
    some (6, fun
      | [_, a, .num i, .num j, _, _] => do
        let xs ← arrOfI? a
        let x ← xs[i]?
        let y ← xs[j]?
        arrI ((xs.set i y).set j x)
      | _ => none)
  | _ => none

/-! ### Byte arrays

A `ByteArray` is a structure around an `Array UInt8`. Its value here has the bytes as the fields of the constructor
`ByteArray.mk`, as numbers. It is not the value `arrI` of an array: the two have different objects. -/

def bytesInfo : CtorInfo := { name := ``ByteArray.mk, cidx := 0, size := 0, usize := 0, ssize := 0 }

/-- The value of the byte array with the bytes `bs`. -/
def bytesI (bs : List Nat) : IVal := .ctor bytesInfo (bs.map .num) []

/-- The number in a value. -/
def numOfI? : IVal → Option Nat
  | .num n => some n
  | _ => none

/-- The bytes of a byte array. -/
def bytesOfI? : IVal → Option (List Nat)
  | .ctor i os _ => if i.name == ``ByteArray.mk then os.mapM numOfI? else none
  | _ => none

/-- The operations on byte arrays that are primitives, with bytes as numbers, for values that `dec` reads and `enc` makes.
    A byte that is written is taken modulo `256`. -/
def bytSem (dec : IVal → Option (List Nat)) (enc : List Nat → IVal) : Name → Option (Nat × (List IVal → Option IVal))
  | ``ByteArray.size => some (1, fun | [a] => (dec a).map (.num ·.length) | _ => none)
  | ``ByteArray.get! => some (2, fun | [a, .num i] => (dec a).map (.num <| ·[i]?.getD 0) | _ => none)
  | ``ByteArray.set! =>
    some (3, fun | [a, .num i, .num b] => (dec a).map (enc <| ·.set i (b % 256)) | _ => none)
  | ``ByteArray.push => some (2, fun | [a, .num b] => (dec a).map (enc <| · ++ [b % 256]) | _ => none)
  | ``ByteArray.emptyWithCapacity => some (1, fun | [.num _] => some (enc []) | _ => none)
  | ``ByteArray.append =>
    some (2, fun | [a, b] => (dec a).bind fun x => (dec b).map fun y => enc (x ++ y) | _ => none)
  | ``ByteArray.extract =>
    some (3, fun | [a, .num i, .num j] => (dec a).map fun x => enc ((x.drop i).take (j - i)) | _ => none)
  | ``ByteArray.decEq =>
    some (2, fun | [a, b] => (dec a).bind fun x => (dec b).map fun y => boolI (x == y) | _ => none)
  | _ => none

/-- The operations on the values `bytesI`. -/
def bytePrimsI : Name → Option (Nat × (List IVal → Option IVal)) := bytSem bytesOfI? bytesI

def miscPrimsI : Name → Option (Nat × (List IVal → Option IVal))
  | ``String.decEq => some (2, fun | [.str a, .str b] => some (boolI (a == b)) | _ => none)
  | ``Quot.mk => some (3, fun | [_, _, a] => some a | _ => none)
  | ``Quot.lcInv => some (3, fun | [_, _, q] => some q | _ => none)
  | ``Int.ofNat => some (1, fun | [.num n] => some (intI (.ofNat n)) | _ => none)
  | ``Int.negSucc => some (1, fun | [.num n] => some (intI (.negSucc n)) | _ => none)
  | f => bytePrimsI f

/-- Builtins that Lean v4.36 adds (not in the v4.35 table). `T.ctorIdx` of an inductive type
with more than one constructor that is not a runtime builtin type is implemented by
`getObjTagNat {α} x` (`lean_obj_tag_nat`, `Lean/Meta/Constructions/CtorIdx.lean`), which reads the
tag of `x` as a `Nat`: the `cidx` of an object, the number of a scalar, as `tagOf`. -/
def v436PrimsI : Name → Option (Nat × (List IVal → Option IVal))
  | ``getObjTagNat => some (2, fun | [_, v] => (tagOf v).map .num | _ => none)
  | _ => none

/-- The builtins of the impure semantics. With `perturb`, `Nat.add` is wrong by one. -/
def impurePrims (perturb : Bool := false) (c : Name) : Option (Nat × (List IVal → Option IVal)) :=
  (arrayPrimsI c).orElse fun _ => (miscPrimsI c).orElse fun _ => (v436PrimsI c).orElse fun _ =>
    (Mono.monoPrims perturb c).map ofMono

end PureVeir.Impure
