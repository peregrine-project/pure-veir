import PureVeirTest.StrFront.ModRuns

/-!
# Random operations on strings and byte arrays

`randS k x`: `k` runs from the seeds `x, x + 1, …`, each of 24 random operations on two strings and two byte arrays; each result is
read back into one number. The operands are used again after an operation, so that an operation in place on a shared object would be
seen. The characters have one to four bytes, the positions are arbitrary: also inside a character and past the end.
The expected number is computed by Lean's compiled code. `String.hash` is not among the operations; `HashEq.lean` and
`HashModsC.lean` test it.

`str_ctl`: negative controls. A wrong added function must change the result.
-/

open Lean Meta Elab Command Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.ArrFront
open PureVeirTest.RcNumR.ModRuns PureVeirTest.ArrFront

namespace PureVeirTest.StrFront

set_option compiler.extract_closed false

/-- A character with one to four bytes. -/
@[noinline] def chN (y : Nat) : Char :=
  if y % 4 = 0 then Char.ofNat (32 + y) else if y % 4 = 1 then Char.ofNat (200 + y * 7)
  else if y % 4 = 2 then Char.ofNat (8300 + y * 101) else Char.ofNat (128512 + y)

@[noinline] def readS (s : String) : Nat := s.foldl (fun r c => (r * 7 + c.toNat) % 1000003) s.utf8ByteSize
@[noinline] def readB (a : ByteArray) : Nat → Nat → Nat
  | 0, r => (r * 7 + a.size) % 1000003
  | n + 1, r => readB a n ((r * 7 + (a.get! n).toNat) % 1000003)

@[noinline] def numB (b : Bool) : Nat := if b then 1 else 2

@[noinline] def goS : Nat → Nat → String → String → ByteArray → ByteArray → Nat → Nat
  | 0, _, s, t, a, b, r => (r * 49 + readS s * 21 + readS t * 7 + readB a a.size 1 + readB b b.size 2) % 1000003
  | n + 1, x, s, t, a, b, r =>
    let x := (x * 1103515245 + 12345) % 2147483648
    let c := x / 65536 % 20
    let y := x / 7 % 23
    let z := x / 1024 % 31
    let r := (r * 7 + readS s + readB a a.size 0) % 1000003
    if c < 3 then goS n x (s.push (chN y)) s a b r
    else if c = 3 then goS n x (if s.utf8ByteSize < 60 then s ++ t else t) s a b r
    else if c = 4 then goS n x (String.Pos.Raw.extract s ⟨y⟩ ⟨z⟩) s a b r
    else if c = 5 then goS n x s t a b (r + (String.Pos.Raw.get s ⟨y⟩).toNat * 3 + (String.Pos.Raw.next s ⟨y⟩).byteIdx)
    else if c = 6 then goS n x s t a b (r * 5 + numB (s < t) + numB (s = t) * 3 + numB (t < s) * 9 + s.length)
    else if c = 7 then goS n x (s ++ toString (x * y)) t a b r
    else if c = 8 then goS n x t s a b (r + ((toString y ++ toString z).toNat?).getD 0)
    else if c = 9 then goS n x s t a b (r + numB (String.Pos.Raw.atEnd s ⟨y⟩) + (s.toNat?).getD 5)
    else if c = 10 then goS n x (if s.utf8ByteSize < 60 then s else "é\"") (t ++ "ab") s.toUTF8 b r
    else if c < 13 then goS n x s t (a.push (UInt8.ofNat x)) a r
    else if c = 13 then goS n x s t (a.set! y (UInt8.ofNat z)) a r
    else if c = 14 then goS n x s t (if a.size < 60 then a ++ b else b) a r
    else if c = 15 then goS n x s t (a.extract y z) a r
    else if c = 16 then goS n x s t (b.copySlice y a z (y + z)) b r
    else if c = 17 then goS n x s t a b (r + numB (a = b) + (a.get! y).toNat)
    else if c = 18 then goS n x s t b a (r + (UInt8.ofNat x + UInt8.ofNat y * 3 - UInt8.ofNat z).toNat)
    else goS n x s t a b (r + (UInt32.ofNat x ^^^ (UInt32.ofNat y <<< 9) ||| UInt32.ofNat z >>> 2).toNat % 1000 +
      (UInt64.ofNat x * 4294967311 + UInt64.ofNat z).toNat % 1000)

@[noinline] def randS : Nat → Nat → Nat → Nat
  | 0, _, r => r
  | k + 1, x, r => randS k (x + 1) ((r * 31 + goS 24 x "" "" .empty .empty 1) % 1000003)

def randSmall : Nat := randS 1 5 0

/-- The program with the number `k` instead of the literal `k₀`, which must be there once, before any branch. -/
def withLit (k₀ k : Nat) (ds : List (Decl .impure)) : List (Decl .impure) :=
  let rec go : Code .impure → Code .impure
    | .let d c => .let (match d.value with | .lit (.nat m) => { d with value := .lit (.nat (if m = k₀ then k else m)) } | _ => d) (go c)
    | c => c
  let rec has : Code .impure → Nat
    | .let d c => (match d.value with | .lit (.nat m) => if m = k₀ then 1 else 0 | _ => 0) + has c
    | _ => 0
  if (ds.map fun d => match d.value with | .code c => has c | _ => 0).sum = 1 then
    ds.map fun d => { d with value := match d.value with | .code c => .code (go c) | v => v }
  else []

/-- Wrong versions of added functions. -/
def ctls : List (String × Name × Nat × Bd) := open Bd in
  [("get ignores the third byte", strN ``String.Pos.Raw.get, 2, .ret (byte (v 0) (v 1))),
   ("next is one", strN ``String.Pos.Raw.next, 2, .ret (add (v 1) (n 1))),
   ("push of one byte", strN ``String.push, 2, .ret (push (v 0) (v 1))),
   ("extract at any position", strN ``String.Pos.Raw.extract, 3, .ret (slice (v 0) (v 1) (v 2))),
   ("length counts bytes", strN ``String.length, 1, .ret (sz (v 0))),
   ("atEnd at the end only", strN ``String.Pos.Raw.atEnd, 2, .ifb ``Nat.decEq (sz (v 0)) (v 1) (.ret (n 1)) (.ret (n 0))),
   ("order by the size", strN ``String.decidableLT, 2, .ifb ``Nat.decLt (sz (v 0)) (sz (v 1)) (.ret (n 1)) (.ret (n 0))),
   ("copySlice without the end", strN ``ByteArray.copySlice, 6, .ret (.o2 ``ByteArray.append
      (.o2 ``ByteArray.append (slice (v 2) (n 0) (v 3)) (slice (v 0) (v 1) (add (v 1) (v 4)))) (slice (v 2) (add (v 3) (v 4)) (sz (v 2))))),
   ("sub without wrap", strN ``UInt8.sub, 2, .ret (sub (v 0) (v 1)))]

unsafe def evalNNImp (g : Name) : TermElabM (Nat → Nat) := evalConst (Nat → Nat) g
/-- Lean's compiled function `g`. -/
@[implemented_by evalNNImp] opaque evalNN (g : Name) : TermElabM (Nat → Nat)

/-- `str_rand f k₀ lo hi`: the runs of the source and of the program without strings give Lean's value for the seeds from `lo`
    to `hi - 1`, where `f` is `randS k k₀ 0`. -/
elab "str_rand " n:ident g:ident k₀:num lo:num hi:num : command => liftTermElabM do
  let f ← realizeGlobalConstNoOverload n
  let g ← realizeGlobalConstNoOverload g
  let h ← evalNN g
  let ds ← allDecls f
  for x in [lo.getNat:hi.getNat] do
    let l := badSrc (withLit k₀.getNat x ds) f (h x)
    unless l.isEmpty do throwError "{f} at {x}: {l}"

/-- Each wrong function changes the result for some seed below `hi`. -/
elab "str_ctl " n:ident g:ident k₀:num hi:num : command => liftTermElabM do
  let f ← realizeGlobalConstNoOverload n
  let g ← realizeGlobalConstNoOverload g
  let h ← evalNN g
  let ds ← allDecls f
  for (s, h', ar, b) in ctls do
    let found := (List.range hi.getNat).any fun x =>
      let es := strDs (withLit k₀.getNat x ds)
      !srcIs (progSrc (es.map fun d => if d.name = h' then bdDecl h' ar b else d)) f (h x)
    unless found do throwError "not found: {s}"

def randOne (x : Nat) : Nat := randS 1 x 0
def randRoot : Nat := randS 1 987654 0

end PureVeirTest.StrFront
