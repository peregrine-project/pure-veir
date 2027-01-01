import PureVeir.Compiler.StrSrc

/-!
# The hash of strings is that of Lean's runtime, on examples

`String.hash` is `opaque`, so its value is not known to a proof. These are evaluations: 1200 strings of 0 to 59 characters with
one to four bytes.
-/

open PureVeir.Compiler

def hashStrs (a : Nat) : List String := (List.range 60).map fun n => String.ofList <| (List.range n).map fun i =>
  let x := (a * 7919 + i * i * 31 + n * 13) % 1000
  Char.ofNat (if x < 700 then x % 128 else if x < 900 then x else if x < 950 then 8000 + x else 128000 + x)

#guard (List.range 20).all fun a => (hashStrs a).all fun s => hashB (s.toByteArray.data.toList.map (·.toNat)) == s.hash.toNat
-- the strings are different from each other
#guard ((List.range 20).flatMap hashStrs).eraseDups.length ≥ 1100
