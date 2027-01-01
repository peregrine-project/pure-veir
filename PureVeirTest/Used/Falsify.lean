import PureVeirTest.Used.Harness

/-!
# Attempts to refute the statement

* `closM`: `hid` is called only through a pointer that `pick` makes at run time and that goes through the heap.
* `recM`: a recursive function, and two functions that call each other.
* `dupM`: a name defined twice; both functions are kept, with what each of them calls.
* `addrM`: a function that returns the address of a function as a number. From their own start memories the module and its
  part return different numbers, as the part has fewer symbols. So the statement must speak of the runs from one memory.
* `miss`: parts that miss a callee or a function whose address is taken, that change a constant, that have a function too
  many, or that miss the root: the check refuses each.
-/

open PureVeir.Compiler PureVeir.Proof Veir Veir.Data PureVeirTest.VeirCheck PureVeir.Proof.Mpn.BigCheck
open PureVeir.Proof.Used

namespace PureVeirTest.Used

def fn1 (name : String) (ps : List MArg) (ops : Array MOp) (r : MArg) : MFunc :=
  { name, params := ps.map (·.2), ret := r.2, blocks := [{ label := "entry", args := ps, ops, term := .ret r }] }

/-- A function without use, with a text of its own. -/
def junk : MFunc := fn1 "junk" [("x", .i 64)] #[.call "r" (.i 64) "junk2" [("x", .i 64)]] ("r", .i 64)
def junk2 : MFunc := { name := "junk2", params := [.i 64], ret := .i 64, blocks := [] }
def allocD : MFunc := { name := "pg_alloc", params := [.i 64], ret := .ptr, blocks := [] }

def hid : MFunc := fn1 "hid" [("x", .i 64)] #[.const "k" (.i 64) 5, .binop "r" "add" (.i 64) "x" "k"] ("r", .i 64)
def pick : MFunc := fn1 "pick" [("x", .i 64)] #[.addressof "p" "hid"] ("p", .ptr)

def closM : MModule :=
  { funcs := [junk, junk2, allocD, hid, pick, fn1 "main" []
      #[.const "z" (.i 64) 37, .call "p" .ptr "pick" [("z", .i 64)], .const "e" (.i 64) 8,
        .call "s" .ptr "pg_alloc" [("e", .i 64)], .store "p" .ptr "s", .load "q" .ptr "s",
        .callInd "r" (.i 64) "q" [("z", .i 64)]] ("r", .i 64)] }

/-- `f x = if x = 0 then 9 else g (x - 1)` -/
def down (f g : String) : MFunc :=
  { name := f, params := [.i 64], ret := .i 64, blocks :=
    [{ label := "entry", args := [("x", .i 64)], ops := #[.const "z" (.i 64) 0, .icmp "c" 0 (.i 64) "x" "z"],
       term := .condBr "c" "stop" [] "more" [] },
     { label := "stop", args := [], ops := #[.const "n" (.i 64) 9], term := .ret ("n", .i 64) },
     { label := "more", args := [], ops := #[.const "o" (.i 64) 1, .binop "y" "sub" (.i 64) "x" "o",
         .call "r" (.i 64) g [("y", .i 64)]], term := .ret ("r", .i 64) }] }

def recM : MModule :=
  { funcs := [down "self" "self", junk, down "ev" "od", junk2, down "od" "ev", fn1 "main" []
      #[.const "a" (.i 64) 20, .call "b" (.i 64) "self" [("a", .i 64)], .call "r" (.i 64) "ev" [("b", .i 64)]] ("r", .i 64)] }

def dupM : MModule :=
  { funcs := [fn1 "twice" [] #[.const "a" (.i 64) 3, .call "r" (.i 64) "self" [("a", .i 64)]] ("r", .i 64),
      down "self" "self", junk, junk2, hid,
      fn1 "twice" [] #[.const "a" (.i 64) 6, .call "r" (.i 64) "hid" [("a", .i 64)]] ("r", .i 64),
      fn1 "main" [] #[.call "r" (.i 64) "twice" []] ("r", .i 64)] }

def addrM : MModule :=
  { funcs := (List.range 20).map (fun i => fn1 s!"u{i}" [("x", .i 64)] #[] ("x", .i 64)) ++ [hid, fn1 "main" [] #[.addressof "p" "hid", .cast "a" "ptrtoint" .ptr (.i 64) "p", .addressof "q" "main",
      .cast "b" "ptrtoint" .ptr (.i 64) "q", .binop "r" "add" (.i 64) "a" "b"] ("r", .i 64)] }

def rdW (_ : MemoryState) (r : Array RuntimeValue) : Except String Nat :=
  match r.toList with | [.int 64 (.val b)] => .ok b.toNat | _ => .error "no word"

def names (P : MModule) : List String := (pruneMod ["main"] P).funcs.map (·.name)

#guard names closM == ["pg_alloc", "hid", "pick", "main"]
#guard names recM == ["self", "ev", "od", "main"]
#guard names dupM == ["twice", "self", "hid", "twice", "main"]
#guard names addrM == ["hid", "main"]

#guard good (cmp closM "main" moduleEnv startU rdW) 42 ((4, 3), (2, 1), (1758, 1386))
#guard good (cmp recM "main" moduleEnv startU rdW) 9 ((5, 4), (1, 0), (2887, 2515))
-- VeIR's parser accepts the name twice; the environment of the tests runs the last function
#guard good (cmp dupM "main" moduleEnv startU rdW) 11 ((6, 5), (1, 0), (2235, 1863))
-- the checks hold, and the two modules return different numbers, each from its own start memory
#guard match cmp addrM "main" moduleEnv startU rdW with
  | .ok r => r.checks == (true, true, true) && r.val.1 != r.val.2
  | .error _ => false

/-- `partB` for the module `P` and a part `P'` with the names `K`. -/
def chk (P P' : MModule) (K : List String) : Except String Bool := do
  let (ctx, op) ← parseModule P.print
  let (ctx', op') ← parseModule P'.print
  return partB (K.map sym) bnd (moduleEnv ctx op) (moduleEnv ctx' op') (sym "main")

def without (P : MModule) (n : String) : MModule := { P with funcs := P.funcs.filter (·.name != n) }
/-- The part of `closM` with `g` in place of `hid`. -/
def put (g : MFunc) : MModule :=
  { funcs := (pruneMod ["main"] closM).funcs.map fun f => if f.name == "hid" then g else f }
def isB (b : Bool) (x : Except String Bool) : Bool := match x with | .ok c => c == b | .error _ => false

def allOf (P : MModule) : List String := usedNames ["main"] P

#guard isB true (chk closM (pruneMod ["main"] closM) (allOf closM))
-- a function whose address is taken is missing: in the names, in the part, in both
#guard isB false (chk closM (pruneMod ["main"] closM) ["pg_alloc", "pick", "main"])
#guard isB false (chk closM (put { hid with blocks := [] }) (allOf closM))
#guard isB false (chk closM (put { hid with blocks := [] }) ["pg_alloc", "pick", "main"])
-- without the declaration VeIR does not accept the text
#guard match chk closM (without (pruneMod ["main"] closM) "hid") (allOf closM) with | .error _ => true | .ok _ => false
-- a function that is called is missing
#guard isB false (chk recM (without (pruneMod ["main"] recM) "od") (allOf recM))
#guard isB false (chk recM (without (pruneMod ["main"] recM) "od") ["self", "ev", "main"])
-- another body
#guard isB false (chk closM (put (fn1 "hid" [("x", .i 64)]
  #[.const "k" (.i 64) 6, .binop "r" "add" (.i 64) "x" "k"] ("r", .i 64))) (allOf closM))
-- the same operations with two operands exchanged
#guard isB false (chk closM (put (fn1 "hid" [("x", .i 64)]
  #[.const "k" (.i 64) 5, .binop "r" "add" (.i 64) "k" "x"] ("r", .i 64))) (allOf closM))
-- control of `put`: the function itself
#guard isB true (chk closM (put hid) (allOf closM))
-- a function too many in the part, and a missing root
#guard isB false (chk closM closM (allOf closM))
#guard isB false (chk closM (without (pruneMod ["main"] closM) "main") ["pg_alloc", "pick", "hid"])

end PureVeirTest.Used
