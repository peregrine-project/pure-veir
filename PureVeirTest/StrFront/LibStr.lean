import PureVeirTest.StrFront.Texts

/-!
# Functions of Lean's library on strings

Each program calls one or two functions of `Init`; their compiled code runs in the module. `libStrX.lean` run them.
-/

namespace PureVeirTest.StrFront

set_option compiler.extract_closed false

@[noinline] def idS (s : String) : String := s

def upperT : Nat := readS ((idS "aé€z").toUpper)
def trimT : Nat := readS ((idS "  a b ").trimAscii.toString)
def startsT : Nat := numB ((idS "héllo").startsWith "hé") + numB ((idS "héllo").endsWith "lo") * 3 + numB ((idS "h").startsWith "hé") * 9
def interT : Nat := readS (", ".intercalate ["a", "b", idS "é"])
def dropT : Nat := readS (((idS "héllo").drop 2).toString) * 7 + readS (((idS "héllo").take 2).toString)
def anyT : Nat := numB ((idS "héllo").any (· == 'l')) + numB ((idS "héllo").contains 'x') * 3
def mapT : Nat := readS ((idS "héllo").map fun c => if c == 'l' then '€' else if c == 'é' then 'e' else c)
def replT : Nat := readS ((idS "a-b-c").replace "-" "+")
@[noinline] def forC (s : String) : Nat := Id.run do
  let mut r := 0
  for c in s.toList do r := r * 3 + c.toNat
  return r
def forT : Nat := forC "aé€😀"
def interpT : Nat := readS s!"x = {numS "3"}, y = {idS "z"}"
def splitCT : Nat := ((idS "a b c").split (· == ' ')).toList.length
def showListT : Nat := readS (toString [1, numS "20", 3])
def cmpT : Nat := numB (compare (idS "ab") "b" == .lt) + numB (compare (idS "b") "ab" == .gt) * 3 + numB (compare (idS "é") "é" == .eq) * 9

end PureVeirTest.StrFront
