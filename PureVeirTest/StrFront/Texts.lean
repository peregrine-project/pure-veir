import PureVeirTest.StrFront.RandProgs

/-!
# Texts, joins and literals

`join k`: a join of `k` pieces; `joinSh k`: the same, where each step uses the old string again. `wordsT`: the number of times
each word is in a text; `parseT`: the sum of the numbers in a text, written again. `litsT`: literals with quotes, control
characters, a zero byte, names that look like the names of the compiler, characters of four bytes, and the empty string.
`str_randM`: random operations (`RandProgs.lean`) through the whole route, with all computed premises of the theorem.
-/

open Lean Meta Elab Command Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.ArrFront
open PureVeir.Proof.RcRlink PureVeirTest.RcNumR.ModRuns PureVeirTest.ArrFront

namespace PureVeirTest.StrFront

set_option compiler.extract_closed false

/-! ## Joins -/

@[noinline] def join (k : Nat) : Nat := (joinN "ab€" k "").utf8ByteSize
def join10 : Nat := join 10
def join1000 : Nat := join 1000
/-- The old string is used after each join, so each join copies. -/
@[noinline] def joinShN (p : String) : Nat → String → Nat → Nat
  | 0, s, r => r + s.utf8ByteSize
  | n + 1, s, r => let t := s ++ p; joinShN p n t (r + (if s < t then 1 else 0))
def joinSh10 : Nat := joinShN "ab€" 10 "" 0
def joinSh100 : Nat := joinShN "ab€" 100 "" 0

/-! ## Words and numbers -/

/-- One more of the word `w`. -/
@[noinline] def addW (w : String) : List (String × Nat) → List (String × Nat)
  | [] => [(w, 1)]
  | (v, n) :: l => if v = w then (v, n + 1) :: l else (v, n) :: addW w l
@[noinline] def countW : List String → List (String × Nat) → List (String × Nat)
  | [], r => r
  | w :: l, r => countW l (addW w r)
@[noinline] def sumW : List (String × Nat) → Nat
  | [] => 0
  | (w, n) :: l => (sumW l * 101 + readS w * 7 + n) % 1000003
def wordsT : Nat := sumW (countW ("der Hund und der Bär und  das Öl der Straße 😀 der".splitOn " ") [])
@[noinline] def sumP : List String → Nat
  | [] => 0
  | w :: l => sumP l + (w.toNat?).getD 1000000
def parseT : Nat := readS (toString (sumP ("12 7 98765 x 0".splitOn " ")))

/-! ## Literals -/

@[noinline] def two (s t : String) : Nat := readS s * 1000 + readS t + (if s = t then 1 else 0)
def litsT : Nat := two "\"" "\\" + two "\n\t" "a\x00b" * 3 + two "" "pg_str" * 5 + two "a b" "«a b»" * 7 + two "$20$" " " * 11 +
  two "😀😀" "é" * 13 + two "%0 {" "} // }" * 17 + two "lit.pg" "lit" * 19

/-- `str_randM f g k₀ lo hi`: all premises and the runs of the module for the seeds from `lo` to `hi - 1`, each in one setting. -/
elab "str_randM " n:ident g:ident k₀:num lo:num hi:num : command => liftTermElabM do
  let f ← realizeGlobalConstNoOverload n
  let g ← realizeGlobalConstNoOverload g
  let h ← evalNN g
  let ds ← allDecls f
  for x in [lo.getNat:hi.getNat] do
    let ds := withLit k₀.getNat x ds
    let es := uszDs (strDs ds)
    let (K, lp, on) := [(Kd.br, true, true), (.brn, false, true), (.brd, true, false)].getD (x % 3) (.br, true, true)
    let l := badSrc ds f (h x) ++ bad (.ok [("new names", uszOK (strDs ds))]) ++ bad (premA es f K lp on (h x))
    unless l.isEmpty do throwError "{f} at {x}: {l}"

end PureVeirTest.StrFront
