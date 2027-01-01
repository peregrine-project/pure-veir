module

public import PureVeir.Compiler.ArrUSize
import all Lean.Compiler.LCNF.Basic

/-!
# Strings as byte arrays

λpure has a string as a literal value and the types `UInt8`, `UInt32`, `UInt64` and `Bool` as machine words. The counted
programs have byte arrays, and every parameter is an object. The pass `strDs` turns a string into the byte array of its
UTF-8 bytes and a character or a word into a number:

* an operation on strings or words becomes an operation on byte arrays and numbers, or a function of the program (`strFns`);
* a string literal becomes a call of a function without parameters that makes the byte array (`litD`): it is made at each use;
* the result of a comparison stays a machine word where only a `cases` reads it; elsewhere it is a number, made by a
  function `boxN f`.

The added functions are written in the small language `Tm`, `Bd`; the proof about its translation `Bd.code` is made once
(`Proof/StrFront/Lang.lean`). The source program is `progStr`, the pass is proved in `Proof/StrFront/Sim.lean`.
-/

@[expose] public section

namespace PureVeir.Compiler

open Lean Lean.Compiler.LCNF PureVeir.Impure

/-! ## A language for the added functions -/

/-- A term: a variable by its level, a number, a call. -/
inductive Tm where
  | v (i : Nat)
  | n (k : Nat)
  | o1 (f : Name) (a : Tm)
  | o2 (f : Name) (a b : Tm)
  | o3 (f : Name) (a b c : Tm)

/-- A body: a result, a test by a builtin comparison, a definition of the next variable, the two cases of a list, which
    define head and tail. -/
inductive Bd where
  | ret (t : Tm)
  | ifb (f : Name) (a b : Tm) (yes no : Bd)
  | lt (t : Tm) (k : Bd)
  | lst (l : Tm) (nil cons : Bd)

def svV (i : Nat) : FVarId := ⟨.num `_sv i⟩
def strTy : Expr := .const `tobj []

def svLet (i : Nat) (v : LetValue .impure) (ty : Expr := strTy) : LetDecl .impure :=
  { fvarId := svV i, binderName := .num `_sv i, type := ty, value := v }
def svPar (i : Nat) : Param .impure := { fvarId := svV i, binderName := .num `_sv i, type := strTy, borrow := false }

/-- The code of a term, before the code `K` that gets its variable; `T` has the variables of the levels, `k` is new. -/
def Tm.code (T : List Nat) : Tm → Nat → (Nat → Nat → Code .impure) → Code .impure
  | .v i, k, K => K (T.getD i 0) k
  | .n m, k, K => .let (svLet k (.lit (.nat m))) (K k (k + 1))
  | .o1 f a, k, K => a.code T k fun x k => .let (svLet k (.fap f #[.fvar (svV x)])) (K k (k + 1))
  | .o2 f a b, k, K => a.code T k fun x k => b.code T k fun y k =>
    .let (svLet k (.fap f #[.fvar (svV x), .fvar (svV y)])) (K k (k + 1))
  | .o3 f a b c, k, K => a.code T k fun x k => b.code T k fun y k => c.code T k fun z k =>
    .let (svLet k (.fap f #[.fvar (svV x), .fvar (svV y), .fvar (svV z)])) (K k (k + 1))

/-- A test of the word `x`. -/
def svIf (x : Nat) (yes no : Code .impure) : Code .impure :=
  .cases ⟨``Bool, strTy, svV x,
    #[.ctorAlt { name := ``Bool.false, cidx := 0, size := 0, usize := 0, ssize := 0 } no,
      .ctorAlt { name := ``Bool.true, cidx := 1, size := 0, usize := 0, ssize := 0 } yes]⟩

/-- The number of variables of a term or a body. The checks of the counted program ask that no variable is bound twice, also
    in different branches. -/
def Tm.cnt : Tm → Nat
  | .v _ => 0
  | .n _ => 1
  | .o1 _ a => a.cnt + 1
  | .o2 _ a b => a.cnt + b.cnt + 1
  | .o3 _ a b c => a.cnt + b.cnt + c.cnt + 1
def Bd.cnt : Bd → Nat
  | .ret t => t.cnt
  | .ifb _ a b yes no => a.cnt + b.cnt + 1 + yes.cnt + no.cnt
  | .lt t b => t.cnt + b.cnt
  | .lst l no co => l.cnt + 2 + no.cnt + co.cnt

def Bd.code (T : List Nat) : Bd → Nat → Code .impure
  | .ret t, k => t.code T k fun x _ => .return (svV x)
  | .ifb f a b yes no, k => a.code T k fun x k => b.code T k fun y k =>
    .let (svLet k (.fap f #[.fvar (svV x), .fvar (svV y)]) (.const ``UInt8 [])) <|
      svIf k (yes.code T (k + 1)) (no.code T (k + 1 + yes.cnt))
  | .lt t b, k => t.code T k fun x k => b.code (T ++ [x]) k
  | .lst l no co, k => l.code T k fun x k =>
    .cases ⟨``List, strTy, svV x,
      #[.ctorAlt nilInfo (no.code T (k + 2 + co.cnt)),
        .ctorAlt consInfo <| .let (svLet k (.oproj 0 (svV x))) <| .let (svLet (k + 1) (.oproj 1 (svV x))) <|
          co.code (T ++ [k, k + 1]) (k + 2)]⟩

/-- The function `f` with `ar` parameters, the levels `0` to `ar - 1`. -/
def bdDecl (f : Name) (ar : Nat) (b : Bd) : Decl .impure :=
  { name := f, levelParams := [], type := strTy, params := ((List.range ar).map svPar).toArray,
    value := .code (b.code (List.range ar) ar), inlineAttr? := none }

/-! ## The added functions -/

/-- The name of the function for the operation `f`. -/
def strN (f : Name) : Name := .str f "pg_str"
/-- The name of the function that makes a comparison a number. -/
def boxN (f : Name) : Name := .str f "pg_box"
/-- The names of the loops. -/
def lenLoopN : Name := `pg_str.lenLoop
def ofListLoopN : Name := `pg_str.ofListLoop
def ltLoopN : Name := `pg_str.ltLoop
def hashLoopN : Name := `pg_str.hashLoop
def hashFinN : Name := `pg_str.hashFin

namespace Bd

abbrev v := Tm.v
abbrev n := Tm.n
def add := Tm.o2 ``Nat.add
def sub := Tm.o2 ``Nat.sub
def mul := Tm.o2 ``Nat.mul
def div := Tm.o2 ``Nat.div
def mod := Tm.o2 ``Nat.mod
def sz := Tm.o1 ``ByteArray.size
def byte := Tm.o2 ``ByteArray.get!
def push := Tm.o2 ``ByteArray.push
def slice := Tm.o3 ``ByteArray.extract
/-- The byte array of the bytes `bs`. -/
def lit (bs : List Nat) : Tm := bs.foldl (fun t b => push t (n b)) (.o1 ``ByteArray.emptyWithCapacity (n bs.length))

/-- A comparison as a number. -/
def box (f : Name) : Bd := .ifb f (v 0) (v 1) (.ret (n 1)) (.ret (n 0))

/-- `String.push`: the UTF-8 bytes of the character. -/
def strPush : Bd :=
  .ifb ``Nat.decLt (v 1) (n 128) (.ret (push (v 0) (v 1))) <|
  .ifb ``Nat.decLt (v 1) (n 2048)
    (.ret (push (push (v 0) (add (n 192) (div (v 1) (n 64)))) (add (n 128) (mod (v 1) (n 64))))) <|
  .ifb ``Nat.decLt (v 1) (n 65536)
    (.ret (push (push (push (v 0) (add (n 224) (div (v 1) (n 4096)))) (add (n 128) (mod (div (v 1) (n 64)) (n 64))))
      (add (n 128) (mod (v 1) (n 64)))))
    (.ret (push (push (push (push (v 0) (add (n 240) (div (v 1) (n 262144)))) (add (n 128) (mod (div (v 1) (n 4096)) (n 64))))
      (add (n 128) (mod (div (v 1) (n 64)) (n 64)))) (add (n 128) (mod (v 1) (n 64)))))

/-- The last six bits of the byte `i` after the position. -/
def low (i : Nat) : Tm := mod (byte (v 0) (add (v 1) (n i))) (n 64)

/-- `String.Pos.Raw.get`: the character at a position, `'A'` at a position that is not valid. The function has `l` parameters,
    so the first byte gets the level `l`. -/
def strGet (l : Nat) : Bd :=
  .ifb ``Nat.decLt (v 1) (sz (v 0))
    (.lt (byte (v 0) (v 1)) <|
      .ifb ``Nat.decLt (v l) (n 128) (.ret (v l)) <|
      .ifb ``Nat.decLt (v l) (n 192) (.ret (n 65)) <|
      .ifb ``Nat.decLt (v l) (n 224) (.ret (add (mul (mod (v l) (n 32)) (n 64)) (low 1))) <|
      .ifb ``Nat.decLt (v l) (n 240)
        (.ret (add (mul (add (mul (mod (v l) (n 16)) (n 64)) (low 1)) (n 64)) (low 2)))
        (.ret (add (mul (add (mul (add (mul (mod (v l) (n 8)) (n 64)) (low 1)) (n 64)) (low 2)) (n 64)) (low 3))))
    (.ret (n 65))

/-- `String.Pos.Raw.next`: the position after the character at a position, for `l` parameters. -/
def strNext (l : Nat) : Bd :=
  .ifb ``Nat.decLt (v 1) (sz (v 0))
    (.lt (byte (v 0) (v 1)) <|
      .ifb ``Nat.decLt (v l) (n 192) (.ret (add (v 1) (n 1))) <|
      .ifb ``Nat.decLt (v l) (n 224) (.ret (add (v 1) (n 2))) <|
      .ifb ``Nat.decLt (v l) (n 240) (.ret (add (v 1) (n 3))) (.ret (add (v 1) (n 4))))
    (.ret (add (v 1) (n 1)))

def strAtEnd : Bd := .ifb ``Nat.decLe (sz (v 0)) (v 1) (.ret (n 1)) (.ret (n 0))

/-- `String.Pos.Raw.extract`: nothing from a position that is not valid, all to an end that is not valid. -/
def strExtract : Bd :=
  .ifb ``Nat.decLe (v 2) (v 1) (.ret (lit [])) <|
  .ifb ``Nat.decEq (div (byte (v 0) (v 1)) (n 64)) (n 2) (.ret (lit [])) <|
  .ifb ``Nat.decEq (div (byte (v 0) (v 2)) (n 64)) (n 2) (.ret (slice (v 0) (v 1) (sz (v 0)))) (.ret (slice (v 0) (v 1) (v 2)))

/-- `String.length`: the number of bytes that begin a character. -/
def strLen : Bd := .ret (.o3 lenLoopN (v 0) (n 0) (n 0))
def lenLoop : Bd :=
  .ifb ``Nat.decLt (v 1) (sz (v 0))
    (.ifb ``Nat.decEq (div (byte (v 0) (v 1)) (n 64)) (n 2)
      (.ret (.o3 lenLoopN (v 0) (add (v 1) (n 1)) (v 2)))
      (.ret (.o3 lenLoopN (v 0) (add (v 1) (n 1)) (add (v 2) (n 1)))))
    (.ret (v 2))

def strOfList : Bd := .ret (.o2 ofListLoopN (v 0) (lit []))
def ofListLoop : Bd :=
  .lst (v 0) (.ret (v 1)) (.ret (.o2 ofListLoopN (v 3) (.o2 (strN ``String.push) (v 1) (v 2))))

/-- The decimal digits. -/
def natRepr : Bd :=
  .ifb ``Nat.decLt (v 0) (n 10) (.ret (push (lit []) (add (n 48) (v 0))))
    (.ret (push (.o1 (strN ``Nat.repr) (div (v 0) (n 10))) (add (n 48) (mod (v 0) (n 10)))))

/-- The order of strings is that of their bytes. -/
def strLt : Bd := .ret (.o3 ltLoopN (v 0) (v 1) (n 0))
def ltLoop : Bd :=
  .ifb ``Nat.decLt (v 2) (sz (v 1))
    (.ifb ``Nat.decLt (v 2) (sz (v 0))
      (.ifb ``Nat.decLt (byte (v 0) (v 2)) (byte (v 1) (v 2)) (.ret (n 1)) <|
        .ifb ``Nat.decLt (byte (v 1) (v 2)) (byte (v 0) (v 2)) (.ret (n 0)) (.ret (.o3 ltLoopN (v 0) (v 1) (add (v 2) (n 1)))))
      (.ret (n 1)))
    (.ret (n 0))


/-- `ByteArray.copySlice`. -/
def copySlice : Bd :=
  .lt (sub (sz (v 0)) (v 1)) <|
  .ifb ``Nat.decLe (v 4) (v 6) (.ret (join (v 4))) (.ret (join (v 6)))
where
  join (m : Tm) : Tm := .o2 ``ByteArray.append
    (.o2 ``ByteArray.append (slice (v 2) (n 0) (v 3)) (slice (v 0) (v 1) (add (v 1) (v 4))))
    (slice (v 2) (add (v 3) m) (sz (v 2)))

/-- `String.Pos.set`: in place if the old and the new character have one byte. -/
def posSet : Bd :=
  .ifb ``Nat.decLt (v 2) (n 128)
    (.ifb ``Nat.decLt (byte (v 0) (v 1)) (n 128) (.ret (.o3 ``ByteArray.set! (v 0) (v 1) (v 2))) (.ret slow)) (.ret slow)
where
  slow : Tm := .o2 ``ByteArray.append (.o2 (strN ``String.push) (slice (v 0) (n 0) (v 1)) (v 2))
    (slice (v 0) (.o2 (strN ``String.Pos.Raw.next) (v 0) (v 1)) (sz (v 0)))

/-- The comparison of two parts of the same length. -/
def memcmp : Bd := .ret (.o2 ``ByteArray.decEq (slice (v 0) (v 2) (add (v 2) (v 4))) (slice (v 1) (v 3) (add (v 3) (v 4))))

/-- `String.compare`: the number of the `Ordering`. -/
def strCompare : Bd :=
  .ifb ``Nat.decEq (.o2 (strN ``String.decidableLT) (v 0) (v 1)) (n 1) (.ret (n 0)) <|
  .ifb ``Nat.decEq (.o2 (strN ``String.decidableLT) (v 1) (v 0)) (n 1) (.ret (n 2)) (.ret (n 1))

/-! ### Words as numbers -/

/-- `2 ^ w`; a literal of a counted program is below `2 ^ 63`. -/
def pw (w : Nat) : Tm := if w ≤ 32 then n (2 ^ w) else mul (n (2 ^ (w - 2))) (n 4)

/-- The number `t` modulo `2 ^ w`, where the next level is `l`. A number below `2 ^ (w - 2)` needs no large number. -/
def wrap (w l : Nat) (t : Tm) : Bd :=
  if w ≤ 32 then .ret (mod t (pw w))
  else .lt t (.ifb ``Nat.decLt (v l) (n (2 ^ (w - 2))) (.ret (v l)) (.ret (mod (v l) (pw w))))

/-! ### The hash of a string: `hashB` -/

def xor := Tm.o2 ``Nat.xor
/-- `t * hashM` modulo `2 ^ 64`; `hashM` is not below `2 ^ 63`, so it is computed. -/
def mulT (t : Tm) : Tm := mod (mul t (add (mul (n 0x635253C9ADE8F4CA) (n 2)) (n 1))) (pw 64)
def shT (i : Nat) : Tm := xor (v i) (.o2 ``Nat.shiftRight (v i) (n 47))
/-- The number of the eight bytes from the position `v 1` on. -/
def wordT : Tm :=
  let b i := byte (v 0) (add (v 1) (n i))
  let s a t := add a (mul (n 256) t)
  s (byte (v 0) (v 1)) (s (b 1) (s (b 2) (s (b 3) (s (b 4) (s (b 5) (s (b 6) (b 7)))))))
def strHash : Bd := .ret (.o3 hashLoopN (v 0) (n 0) (xor (n 11) (mulT (sz (v 0)))))
def hashLoop : Bd :=
  .ifb ``Nat.decLe (add (v 1) (n 8)) (sz (v 0))
    (.lt (mulT wordT) <| .lt (mulT (shT 3)) <| .ret (.o3 hashLoopN (v 0) (add (v 1) (n 8)) (mulT (xor (v 2) (v 4)))))
    (.ifb ``Nat.decEq (v 1) (sz (v 0)) (.ret (.o1 hashFinN (v 2))) (.ret (.o1 hashFinN (mulT (xor (v 2) wordT)))))
def hashFin : Bd := .lt (mulT (shT 0)) (.ret (shT 1))

end Bd

/-- The word types whose operations become operations on numbers; the operations of `USize` that `uszRen` has stay. -/
def wordTys : List (Name × Nat) := [(``UInt8, 8), (``UInt32, 32), (``UInt64, 64), (``USize, System.Platform.numBits)]

open Bd in
/-- The operations of a word type of width `w`, by the last component of their name. -/
def wordOps (w : Nat) : List (String × Nat × Bd) :=
  [("add", 2, wrap w 2 (add (v 0) (v 1))), ("sub", 2, wrap w 2 (add (v 0) (sub (pw w) (v 1)))),
   ("mul", 2, wrap w 2 (mul (v 0) (v 1))), ("div", 2, wrap w 2 (div (v 0) (v 1))), ("mod", 2, wrap w 2 (mod (v 0) (v 1))),
   ("land", 2, wrap w 2 (.o2 ``Nat.land (v 0) (v 1))), ("lor", 2, wrap w 2 (.o2 ``Nat.lor (v 0) (v 1))),
   ("xor", 2, wrap w 2 (.o2 ``Nat.xor (v 0) (v 1))),
   ("shiftLeft", 2, wrap w 2 (.o2 ``Nat.shiftLeft (v 0) (mod (v 1) (n w)))),
   ("shiftRight", 2, wrap w 2 (.o2 ``Nat.shiftRight (v 0) (mod (v 1) (n w)))),
   ("ofNat", 1, wrap w 1 (v 0)), ("toNat", 1, wrap w 1 (v 0)), ("toUInt8", 1, wrap 8 1 (v 0)),
   ("toUInt32", 1, wrap 32 1 (v 0)), ("toUInt64", 1, wrap 64 1 (v 0)), ("toUSize", 1, wrap System.Platform.numBits 1 (v 0))]

/-- The operations on words. -/
def wordFns : List (Name × Nat × Bd) :=
  wordTys.flatMap fun (ty, w) => (wordOps w).map fun (op, ar, b) => (.str ty op, ar, b)

/-- The builtin comparisons with a machine word as result. The result of `ByteArray.decEq` is an object. -/
def cmpNs : List Name := [``Nat.decEq, ``Nat.decLt, ``Nat.decLe, ``Nat.beq, ``Nat.blt, ``Nat.ble]

/-- **The operations on strings and byte arrays** that become functions of the program. -/
def strOps : List (Name × Nat × Bd) :=
  [(``String.push, 2, Bd.strPush), (``String.Pos.Raw.get, 2, Bd.strGet 2), (``String.Pos.Raw.next, 2, Bd.strNext 2),
   (``String.decodeChar, 3, Bd.strGet 3), (``String.Pos.next, 3, Bd.strNext 3),
   (``String.Pos.Raw.atEnd, 2, Bd.strAtEnd), (``String.Pos.Raw.extract, 3, Bd.strExtract),
   (``String.length, 1, Bd.strLen), (``String.ofList, 1, Bd.strOfList), (``Nat.repr, 1, Bd.natRepr),
   (``String.decidableLT, 2, Bd.strLt), (``String.hash, 1, Bd.strHash),
   (``ByteArray.copySlice, 6, Bd.copySlice), (``ByteArray.get, 3, .ret (Bd.byte (.v 0) (.v 1))),
   (``ByteArray.set, 4, .ret (.o3 ``ByteArray.set! (.v 0) (.v 1) (.v 2))),
   (``Char.ofNatAux, 2, .ret (.v 0)), (``String.toByteArray, 1, .ret (.v 0)), (``UInt32.ofBitVec, 1, .ret (.v 0)),
   (``Array.propagateMark, 4, .ret (.v 3)), (``String.Pos.set, 4, Bd.posSet),
   (``String.Slice.Pattern.Internal.memcmpStr, 7, Bd.memcmp), (``String.compare, 2, Bd.strCompare),
   (``panicCore, 3, .ret (.v 1))]

/-- The loops of these functions. -/
def loopFns : List (Name × Nat × Bd) :=
  [(lenLoopN, 3, Bd.lenLoop), (ofListLoopN, 2, Bd.ofListLoop), (ltLoopN, 3, Bd.ltLoop), (hashLoopN, 3, Bd.hashLoop),
   (hashFinN, 1, Bd.hashFin)]

/-- **The added functions.** -/
def strFns : List (Name × Nat × Bd) :=
  strOps.map (fun e => (strN e.1, e.2)) ++ loopFns ++ cmpNs.map (fun f => (boxN f, 2, Bd.box f)) ++
    wordFns.map (fun e => (strN e.1, e.2))

/-! ## The names -/

/-- The comparisons of the source, with the comparison on numbers. -/
def cmpTab : List (Name × Name) :=
  cmpNs.map (fun f => (f, f)) ++ wordTys.flatMap fun (ty, _) =>
    [(.str ty "decEq", ``Nat.decEq), (.str ty "decLt", ``Nat.decLt), (.str ty "decLe", ``Nat.decLe)]

/-- The names that become another name, whatever reads the result. -/
def opTab : List (Name × Name) :=
  [(``String.utf8ByteSize, ``ByteArray.size), (``String.append, ``ByteArray.append), (``String.decEq, ``ByteArray.decEq),
   (``Nat.reprFast, strN ``Nat.repr), (``USize.repr, strN ``Nat.repr),
   (``USize.ofNatLT, strN ``Char.ofNatAux), (``UInt8.ofNatLT, strN ``Char.ofNatAux),
   (``UInt32.ofNatLT, strN ``Char.ofNatAux), (``UInt64.ofNatLT, strN ``Char.ofNatAux),
   (``UInt8.ofBitVec, strN ``UInt32.ofBitVec), (``UInt64.ofBitVec, strN ``UInt32.ofBitVec),
   (``USize.ofBitVec, strN ``UInt32.ofBitVec), (``String.extract, ``ByteArray.extract),
   (``String.getUTF8Byte, strN ``ByteArray.get), (``String.Internal.append, ``ByteArray.append)] ++
  (strOps ++ wordFns).map fun e => (e.1, strN e.1)

/-- **The name after the pass.** `box`: the result is used as a value, not only by a `cases`. -/
def strRen (box : Bool) (f : Name) : Name :=
  match cmpTab.find? (·.1 == f) with
  | some e => if box then boxN e.2 else e.2
  | none => match opTab.find? (·.1 == f) with
    | some e => e.2
    | none => f

/-! ## The pass -/

/-- The word types. A `Bool` has the type `UInt8`. -/
def strT (t : Expr) : Expr :=
  if t.isConstOf ``UInt8 || t.isConstOf ``UInt32 || t.isConstOf ``UInt64 || t.isConstOf ``USize then strTy else t

/-- A name with the numbers `bs`. The printed form is injective, which it is not for names with arbitrary strings:
    `a b` and `«a b»` are printed the same. -/
def numsN : List Nat → Name
  | [] => `pg_lit
  | b :: bs => .num (numsN bs) b
/-- The name of the function that makes the literal `s`: the bytes of `s`, the last one first. -/
def litN (s : String) : Name := numsN (s.toByteArray.data.toList.map (·.toNat))
def litD (s : String) : Decl .impure := bdDecl (litN s) 0 (.ret (Bd.lit (s.toByteArray.data.toList.map (·.toNat))))

/-- What a string literal becomes. -/
abbrev LitMap := String → LetValue .impure
def litCall : LitMap := fun s => .fap (litN s) #[]

/-- The code uses `x` other than as the subject of a `cases`. -/
def valUse (x : FVarId) : Code .impure → Bool
  | .let d k => (RC.letVars d.value).contains x || valUse x k
  | .jp d k => valUse x d.value || valUse x k
  | .cases cs => cs.alts.attach.toList.any fun ⟨a, _⟩ => valUse x a.getCode
  | .return y => y == x
  | .jmp _ args => (RC.argsVars args).contains x
  | .unreach _ => false
  | _ => true
termination_by c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (cases d; simp [FunDecl.value]; omega)
    | (rename_i h; have := Array.sizeOf_lt_of_mem h; have := Alt.sizeOf_getCode_lt a
       have := Cases.sizeOf_alts_lt cs; omega)

def strLV (π : LitMap) (box : Bool) : LetValue .impure → LetValue .impure
  | .lit (.str s) => π s
  | .lit (.uint8 n) => .lit (.nat n.toNat)
  | .lit (.uint16 n) => .lit (.nat n.toNat)
  | .lit (.uint32 n) => .lit (.nat n.toNat)
  | .lit (.uint64 n) => .lit (.nat n.toNat)
  | .lit (.usize n) => .lit (.nat n.toNat)
  | .fap f args h => .fap (strRen box f) args h
  | .pap f args h => .pap (strRen true f) args h
  | v => v

/-- The value is a comparison. -/
def isCmp : LetValue .impure → Bool
  | .fap f _ _ => (cmpTab.find? (·.1 == f)).isSome
  | _ => false

def strL (π : LitMap) (d : LetDecl .impure) (k : Code .impure) : LetDecl .impure :=
  let box := valUse d.fvarId k
  { d with type := if isCmp d.value && !box then d.type else strT d.type, value := strLV π box d.value }

def strP (p : Param .impure) : Param .impure := { p with type := strT p.type }
def strF (d : FunDecl .impure) (c : Code .impure) : FunDecl .impure :=
  .mk d.fvarId d.binderName (d.params.map strP) (strT d.type) c

/-- **The pass on code.** -/
def strK (π : LitMap) : Code .impure → Code .impure
  | .let d k => .let (strL π d k) (strK π k)
  | .jp d k => .jp (strF d (strK π d.value)) (strK π k)
  | .cases cs => .cases (cs.updateAlts (cs.alts.attach.map fun ⟨a, _⟩ => RC.altWith a (strK π a.getCode)))
  | .uset x i y k h => .uset x i y (strK π k) h
  | .sset x i off y ty k h => .sset x i off y ty (strK π k) h
  | .inc x n c p k h => .inc x n c p (strK π k) h
  | .dec x n c p o k h => .dec x n c p o (strK π k) h
  | c => c
termination_by c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (cases d; simp [FunDecl.value]; omega)
    | (rename_i h; have := Array.sizeOf_lt_of_mem h; have := Alt.sizeOf_getCode_lt a
       have := Cases.sizeOf_alts_lt cs; omega)

def strD (π : LitMap) (d : Decl .impure) : Decl .impure :=
  { d with type := strT d.type, params := d.params.map strP, value := match d.value with | .code b => .code (strK π b) | v => v }

/-- The string literals of a code. -/
def litsOf : Code .impure → List String
  | .let d k => (match d.value with | .lit (.str s) => [s] | _ => []) ++ litsOf k
  | .jp d k => litsOf d.value ++ litsOf k
  | .cases cs => cs.alts.attach.toList.flatMap fun ⟨a, _⟩ => litsOf a.getCode
  | .uset _ _ _ k _ => litsOf k
  | .sset _ _ _ _ _ k _ => litsOf k
  | .inc _ _ _ _ k _ => litsOf k
  | .dec _ _ _ _ _ k _ => litsOf k
  | _ => []
termination_by c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (cases d; simp [FunDecl.value]; omega)
    | (rename_i h; have := Array.sizeOf_lt_of_mem h; have := Alt.sizeOf_getCode_lt a
       have := Cases.sizeOf_alts_lt cs; omega)

def litsD (ds : List (Decl .impure)) : List String :=
  (ds.flatMap fun d => match d.value with | .code b => litsOf b | _ => []).eraseDups

/-! ## The source -/

/-- The characters of a list value. -/
def charsOfI? : IVal → Option (List Char)
  | .ctor i [] _ => if i.name = ``List.nil ∧ i.cidx = 0 then some [] else none
  | .ctor i [.num c, l] _ =>
    if i.name = ``List.cons ∧ i.cidx = 1 ∧ c.isValidChar then (Char.ofNat c :: ·) <$> charsOfI? l else none
  | _ => none

/-! ### The hash of a string

The function of Lean's runtime, a variant of MurmurHash64A with the seed 11, on the numbers of the bytes. `String.hash` is `opaque`
in Lean, so no theorem relates the two; `PureVeirTest/StrFront/HashEq.lean` compares them on strings. -/

def hashM : Nat := 0xc6a4a7935bd1e995
def hMul (x : Nat) : Nat := x * hashM % 2 ^ 64
def hShr (x : Nat) : Nat := x ^^^ (x >>> 47)
/-- The number of the eight bytes from the position `i` on; a byte after the end is `0`. -/
def hWord (bs : List Nat) (i : Nat) : Nat :=
  let b j := bs[j]?.getD 0
  b i + 256 * (b (i + 1) + 256 * (b (i + 2) + 256 * (b (i + 3) + 256 * (b (i + 4) + 256 * (b (i + 5) + 256 * (b (i + 6) +
    256 * b (i + 7)))))))
/-- The last bytes, from the position `i` on, and the end. -/
def hRest (bs : List Nat) (i h : Nat) : Nat := hShr (hMul (hShr (if i = bs.length then h else hMul (h ^^^ hWord bs i))))
def hStep (bs : List Nat) (h k : Nat) : Nat := hMul (h ^^^ hMul (hShr (hMul (hWord bs (8 * k)))))
/-- **The hash of the bytes `bs`.** -/
def hashB (bs : List Nat) : Nat :=
  hRest bs (bs.length / 8 * 8) ((List.range' 0 (bs.length / 8)).foldl (hStep bs) (11 ^^^ hMul bs.length))

/-- The value of a byte array of Lean. -/
def baI (b : ByteArray) : IVal := bytesI (b.data.toList.map (·.toNat))

/-- `ByteArray.copySlice` on lists of bytes; `copyN_eq` in `Proof/StrFront/Utf8.lean` compares it with Lean's definition. -/
def copyN (a : List Nat) (i : Nat) (b : List Nat) (j n : Nat) : List Nat :=
  b.take j ++ (a.drop i).take n ++ b.drop (j + min n (a.length - i))

/-- **The meaning of the operations on strings: Lean's own definitions.** An operation that Lean defines for a valid position
    only has no value at another position. `String.hash` is `opaque` in Lean, so its meaning here is the function `hashB`; no
    theorem relates it to the function of Lean's runtime, only tests. `rd` reads the bytes of a byte array, `mk` makes one. -/
def strPrimsG (rd : IVal → Option (List Nat)) (mk : List Nat → IVal) : Name → Option (Nat × (List IVal → Option IVal))
  | ``String.utf8ByteSize => some (1, fun | [.str s] => some (.num s.utf8ByteSize) | _ => none)
  | ``String.append => some (2, fun | [.str s, .str t] => some (.str (s ++ t)) | _ => none)
  | ``String.push =>
    some (2, fun | [.str s, .num c] => if c.isValidChar then some (.str (s.push (Char.ofNat c))) else none | _ => none)
  | ``String.Pos.Raw.get => some (2, fun | [.str s, .num p] => some (.num (String.Pos.Raw.get s ⟨p⟩).toNat) | _ => none)
  | ``String.Pos.Raw.next => some (2, fun | [.str s, .num p] => some (.num (String.Pos.Raw.next s ⟨p⟩).byteIdx) | _ => none)
  | ``String.Pos.Raw.atEnd => some (2, fun | [.str s, .num p] => some (boolI (String.Pos.Raw.atEnd s ⟨p⟩)) | _ => none)
  | ``String.Pos.Raw.extract =>
    some (3, fun | [.str s, .num b, .num e] => some (.str (String.Pos.Raw.extract s ⟨b⟩ ⟨e⟩)) | _ => none)
  | ``String.decodeChar =>
    some (3, fun
      | [.str s, .num p, _] =>
        if h : (s.toByteArray.utf8DecodeChar? p).isSome then some (.num (String.decodeChar s p h).toNat) else none
      | _ => none)
  | ``String.Pos.next =>
    some (3, fun
      | [.str s, .num p, _] =>
        if h : (⟨p⟩ : String.Pos.Raw).IsValid s then
          if h' : (⟨⟨p⟩, h⟩ : s.Pos) ≠ s.endPos then some (.num (String.Pos.next ⟨⟨p⟩, h⟩ h').offset.byteIdx) else none
        else none
      | _ => none)
  | ``String.extract =>
    some (3, fun
      | [.str s, .num b, .num e] =>
        if hb : (⟨b⟩ : String.Pos.Raw).IsValid s then
          if he : (⟨e⟩ : String.Pos.Raw).IsValid s then some (.str (String.extract (s := s) ⟨⟨b⟩, hb⟩ ⟨⟨e⟩, he⟩)) else none
        else none
      | _ => none)
  | ``String.getUTF8Byte =>
    some (3, fun
      | [.str s, .num p, _] =>
        if h : (⟨p⟩ : String.Pos.Raw) < s.rawEndPos then some (.num (s.getUTF8Byte ⟨p⟩ h).toNat) else none
      | _ => none)
  | ``String.Pos.set =>
    some (4, fun
      | [.str s, .num p, .num c, _] =>
        if h : (⟨p⟩ : String.Pos.Raw).IsValid s then
          if h' : (⟨⟨p⟩, h⟩ : s.Pos) ≠ s.endPos then
            if c.isValidChar then some (.str (String.Pos.set ⟨⟨p⟩, h⟩ (Char.ofNat c) h')) else none
          else none
        else none
      | _ => none)
  | ``String.Slice.Pattern.Internal.memcmpStr =>
    some (7, fun
      | [.str l, .str r, .num a, .num b, .num n, _, _] =>
        if h1 : (⟨a⟩ : String.Pos.Raw).increaseBy n ≤ l.rawEndPos then
          if h2 : (⟨b⟩ : String.Pos.Raw).increaseBy n ≤ r.rawEndPos then
            some (boolI (String.Slice.Pattern.Internal.memcmpStr l r ⟨a⟩ ⟨b⟩ n h1 h2))
          else none
        else none
      | _ => none)
  | ``String.compare =>
    some (2, fun | [.str s, .str t] => some (.num (match String.compare s t with | .lt => 0 | .eq => 1 | .gt => 2)) | _ => none)
  | ``String.length => some (1, fun | [.str s] => some (.num s.length) | _ => none)
  | ``String.ofList => some (1, fun | [l] => (charsOfI? l).map fun cs => .str (String.ofList cs) | _ => none)
  | ``Nat.repr | ``Nat.reprFast => some (1, fun | [.num n] => some (.str (Nat.repr n)) | _ => none)
  | ``USize.repr => some (1, fun | [.num n] => some (.str (Nat.repr n)) | _ => none)
  | ``String.decidableLT => some (2, fun | [.str s, .str t] => some (boolI (decide (s < t))) | _ => none)
  | ``String.hash => some (1, fun | [.str s] => some (.num (hashB (s.toByteArray.data.toList.map (·.toNat)))) | _ => none)
  | ``String.toByteArray => some (1, fun | [.str s] => some (mk (s.toByteArray.data.toList.map (·.toNat))) | _ => none)
  | ``ByteArray.copySlice =>
    some (6, fun
      | [a, .num i, b, .num j, .num n, _] => (rd a).bind fun a => (rd b).map fun b => mk (copyN a i b j n)
      | _ => none)
  | ``ByteArray.get => some (3, fun | [a, .num i, _] => (rd a).bind fun bs => bs[i]?.map .num | _ => none)
  | ``ByteArray.set =>
    some (4, fun
      | [a, .num i, .num b, _] => (rd a).bind fun bs => if i < bs.length then some (mk (bs.set i (b % 256))) else none
      | _ => none)
  -- the default value, as Lean defines it; the emitted program prints no message
  | ``panicCore => some (3, fun | [_, d, _] => some d | _ => none)
  -- makes the text of a panic; `opaque` in Lean, so this meaning is a choice
  | ``String.Internal.append => some (2, fun | [.str s, .str t] => some (.str (s ++ t)) | _ => none)
  -- the second array: a hint for the runtime, called when a `Std.HashMap` grows
  | ``Array.propagateMark => some (4, fun | [_, _, _, a] => some a | _ => none)
  | ``USize.ofNatLT | ``UInt8.ofNatLT | ``UInt32.ofNatLT | ``UInt64.ofNatLT => some (2, fun | [.num n, _] => some (.num n) | _ => none)
  | _ => none

/-- The operations on strings where a byte array is a constructor on its bytes, as in λpure. -/
def strPrims : Name → Option (Nat × (List IVal → Option IVal)) := strPrimsG bytesOfI? bytesI

/-- The builtins of the source with strings. -/
def srcPrimsS (f : Name) : Option (Nat × (List IVal → Option IVal)) := (strPrims f).orElse fun _ => srcPrims f

/-- **The source program**: a name with a builtin has no declaration. -/
def progStr (ds : List (Decl .impure)) : IProg where
  decl? f := if (srcPrimsS f).isSome then none else ds.find? (·.name == f)
  prim? := srcPrimsS

/-- The declarations that the pass keeps. -/
def strKeep (ds : List (Decl .impure)) : List (Decl .impure) := ds.filter fun d => (srcPrimsS d.name).isNone

/-- **The program without strings.** -/
def strDs (ds : List (Decl .impure)) : List (Decl .impure) :=
  (strKeep ds).map (strD litCall) ++ strFns.map (fun e => bdDecl e.1 e.2.1 e.2.2) ++ (litsD (strKeep ds)).map litD

/-- The names of the added functions are new. -/
def strOK (ds : List (Decl .impure)) : Bool :=
  (strFns.map (·.1) ++ (litsD (strKeep ds)).map litN).all fun h => (srcPrimsS h).isNone && ds.all fun d => d.name != h

end PureVeir.Compiler
