module

public import PureVeir.Proof.Mpn.Runtime
public import PureVeir.Compiler.EmitRC
import all Veir.Interpreter.Memory

/-!
# The number runtime with counts, as VeIR functions

The convention of `compileProgRCN`: an entry point borrows its arguments and returns one owned result. A new
number has count 1, and no work array stays allocated. The functions of the addition development to the division development give numbers
of count 0 and free nothing; those below take their place under the same symbols, so a module contains one
of the two runtimes.

* `natFnC`, `pg_limbs_nat(d, n)`: takes over the heap object that starts at `d`. It becomes the digits of a
  new number of count 1, or it is freed when the result is a box. So the digits of every number are the
  start of a heap object, as `pg_free` needs.
* `freeBigFn`, `pg_free_big(p)`: frees the digits and the object.
* `numDropFn`, `pg_num_drop(p, x)`: frees the number `p`, unless it is a box or the borrowed `x`.
* `subFnC`, `mulFnC`, `ovfMulFnC`, `divModFnC`, `powFnC`: free their work arrays and intermediate numbers.
  Long division copies its result out of the work array. `a % 0`, and `a % b` for an `a` with fewer limbs,
  increment the count of `a`.
* `shiftrFnC`: moves its result to the start of its array. `gcdFnC`: owns both numbers of its loop and drops each
  dividend.
* `addFn`, `shiftlFn`, `landFn`, `lorFn`, `xorFn`, `log2Fn`, `limbsMulFn`, the comparisons, the functions on limb
  arrays: the code of `Proof/Mpn`, over the new `pg_limbs_nat`.

`cntRuntime W T F K` is the runtime, over the kernels of `K`, `pg_alloc` and `pg_free`.
-/

@[expose] public section

-- below `Mpn`: names such as `natEntry` and `addFn` also exist in `PureVeir.Proof`
namespace PureVeir.Proof.Mpn.Cnt

open Veir Veir.Data PureVeir.Compiler PureVeir.Proof

/-! ## Numbers -/

/-- The header word of a new number object: tag 250, count 1. -/
def hdr1 : Nat := headerWord 250 0 + 1

/-- `pg_free(d)` before the box is returned. -/
def natBoxC : MBlock :=
  { label := "box", args := [],
    ops := #[.call "fr" .ptr "pg_free" [("d", .ptr)], .binop "v2" "add" (.i 64) "v" "v",
      .const "o2" (.i 64) 1, .binop "w" "add" (.i 64) "v2" "o2", .cast "pb" "inttoptr" (.i 64) .ptr "w"],
    term := .ret ("pb", .ptr) }
def natZeroC : MBlock :=
  { label := "zero", args := [],
    ops := #[.call "fz" .ptr "pg_free" [("d", .ptr)], .const "o3" (.i 64) 1,
      .cast "pz" "inttoptr" (.i 64) .ptr "o3"],
    term := .ret ("pz", .ptr) }
def natObjC : MBlock :=
  { label := "obj", args := [],
    ops := #[.const "s" (.i 64) mpzBytes, .call "p" .ptr "pg_alloc" [("s", .i 64)],
      .const "h" (.i 64) hdr1, .store "h" (.i 64) "p", .const "z3" (.i 64) 0,
      .gep "a1" "p" signOff, .store "z3" (.i 64) "a1", .gep "a2" "p" sizeOff,
      .store "k" (.i 64) "a2", .gep "a3" "p" digitsOff, .store "d" .ptr "a3"],
    term := .ret ("p", .ptr) }

/-- `pg_limbs_nat(d, n)`: the owned number with the limbs `d[0..n]`; the object at `d` is taken over. -/
def natFnC : MFunc :=
  { name := "pg_limbs_nat", params := [.ptr, .i 64], ret := .ptr,
    blocks := [natEntry, natHead, natTest, hopBlock "next" "head" [("j", .i 64)], natTop, natSmall,
      natBoxC, natZeroC, natObjC] }

/-- `pg_free_big(p)`: the number object `p` and its digits are freed. -/
def freeBigFn : MFunc :=
  { name := "pg_free_big", params := [.ptr], ret := .ptr,
    blocks := [
      { label := "entry", args := [("p", .ptr)],
        ops := #[.gep "a" "p" digitsOff, .load "d" .ptr "a", .call "r1" .ptr "pg_free" [("d", .ptr)],
          .call "r2" .ptr "pg_free" [("p", .ptr)]],
        term := .ret ("p", .ptr) }] }

def dropEntry : MBlock :=
  { label := "entry", args := [("p", .ptr), ("x", .ptr)],
    ops := #[.cast "wp" "ptrtoint" .ptr (.i 64) "p", .cast "wx" "ptrtoint" .ptr (.i 64) "x",
      .icmp "c" 0 (.i 64) "wp" "wx"],
    term := .condBr "c" "keep" [] "test" [] }
def dropTest : MBlock :=
  { label := "test", args := [], ops := (isObjOps "p" "w" "o" "b" "z" "e").toArray,
    term := .condBr "e" "free" [] "keep" [] }
def dropFree : MBlock :=
  { label := "free", args := [], ops := #[.call "r" .ptr "pg_free_big" [("p", .ptr)]],
    term := .ret ("p", .ptr) }
def dropKeep : MBlock := { label := "keep", args := [], ops := #[], term := .ret ("p", .ptr) }

/-- `pg_num_drop(p, x)`: the owned number `p` is freed, unless it is a box or `x`. -/
def numDropFn : MFunc :=
  { name := "pg_num_drop", params := [.ptr, .ptr], ret := .ptr,
    blocks := [dropEntry, dropTest, dropFree, dropKeep] }

/-- `lean_big_usize_to_nat(x)`. -/
def ofWordFnC : MFunc :=
  { name := "lean_big_usize_to_nat", params := [.i 64], ret := .ptr,
    blocks := [
      { label := "entry", args := [("x", .i 64)],
        ops := #[.const "c8" (.i 64) 8, .call "d" .ptr "pg_alloc" [("c8", .i 64)],
          .store "x" (.i 64) "d", .const "c1" (.i 64) 1,
          .call "res" .ptr "pg_limbs_nat" [("d", .ptr), ("c1", .i 64)]],
        term := .ret ("res", .ptr) }] }

/-! ## Subtraction and multiplication -/

def subGoC : MBlock := { subGo with term := .condBr "e" "fin" [] "lost" [] }
/-- The last borrow is 1: the array is freed, the result is 0. -/
def subLost : MBlock :=
  { label := "lost", args := [], ops := #[.call "fr" .ptr "pg_free" [("rp", .ptr)]], term := .br "zero" [] }

/-- `lean_nat_big_sub(a, b)`. -/
def subFnC : MFunc :=
  { name := "lean_nat_big_sub", params := [.ptr, .ptr], ret := .ptr,
    blocks := [subEntry, subGoC, subFin, subLost, natZero] }

/-- The array for the limbs of boxes is freed. -/
def freeBuf : MOp := .call "fr" .ptr "pg_free" [("buf", .ptr)]

/-- `lean_nat_big_mul(x, y)`. -/
def mulFnC : MFunc :=
  { name := "lean_nat_big_mul", params := [.ptr, .ptr], ret := .ptr,
    blocks := [{ mulEntry with ops := mulEntry.ops.push freeBuf }] }

/-- `lean_nat_overflow_mul(x, y)`. -/
def ovfMulFnC : MFunc :=
  { name := "lean_nat_overflow_mul", params := [.i 64, .i 64], ret := .ptr,
    blocks := [{ ovfEntry with ops := ovfEntry.ops.push freeBuf }] }

/-! ## Division -/

/-- The remainder `a` is a borrowed argument: its count is incremented. -/
def dmInc : MBlock :=
  { label := "inc", args := [],
    ops := #[.load "rc" (.i 32) "a", .const "i1" (.i 32) 1, .binop "rc1" "add" (.i 32) "rc" "i1",
      .store "rc1" (.i 32) "a"],
    term := .br "same" [] }
def dmSame : MBlock := { label := "same", args := [], ops := #[], term := .ret ("a", .ptr) }

/-- The quotient 0, or the test whether the remainder `a` has a count. -/
def dmSmallC : Bool → MBlock
  | true => dmSmall true
  | false =>
    { label := "small", args := [], ops := (isObjOps "a" "w" "oo" "bb" "zz" "ee").toArray,
      term := .condBr "ee" "inc" [] "same" [] }

/-- The digits `src[0..len]` get an array of their own, and the work array is freed. -/
def dmOwn : MBlock :=
  { label := "own", args := [("src", .ptr), ("len", .i 64)],
    ops := #[.binop "so" "mul" (.i 64) "d8" "len", .call "q" .ptr "pg_alloc" [("so", .i 64)],
      .call "cz" (.i 64) "pg_limbs_incr" [("q", .ptr), ("src", .ptr), ("len", .i 64), ("z", .i 64)],
      .call "fr" .ptr "pg_free" [("vp", .ptr)],
      .call "ro" .ptr "pg_limbs_nat" [("q", .ptr), ("len", .i 64)]],
    term := .ret ("ro", .ptr) }

def dmFinC : Bool → MBlock
  | true => hopBlock "fin" "own" [("qp", .ptr), ("k", .i 64)]
  | false => dmFin false
def dmWholeC : MBlock := hopBlock "whole" "own" [("up", .ptr), ("bn", .i 64)]
def dmBitsC : MBlock :=
  { label := "bits", args := [],
    ops := #[.store "z" (.i 64) "tp", .const "c64" (.i 64) 64, .binop "s5" "sub" (.i 64) "c64" "sh",
      .call "kv" (.i 64) shiftName [("tp", .ptr), ("up", .ptr), ("bn", .i 64), ("s5", .i 64)],
      .gepDyn "t1" "tp" "d8"],
    term := .br "own" [("t1", .ptr), ("bn", .i 64)] }

/-- The blocks that only the remainder has. -/
def dmRemC : Bool → List MBlock
  | true => []
  | false => [dmWholeC, dmBitsC, dmInc, dmSame]

/-- The quotient (`w = true`) or the remainder of `a` by `b`. -/
def divModFnC (name : String) (w : Bool) : MFunc :=
  { name := name, params := [.ptr, .ptr], ret := .ptr,
    blocks := [dmEntry, dmOne, dmSmallC w, dmShort w, dmMany, dmSize, dmLong, dmRun, dmFinC w, dmOwn,
      oomB] ++ dmRemC w }

/-- `lean_nat_big_div(a, b)`. -/
def bigDivFnC : MFunc := divModFnC "lean_nat_big_div" true
/-- `lean_nat_big_mod(a, b)`. -/
def bigModFnC : MFunc := divModFnC "lean_nat_big_mod" false

/-! ## The power -/

/-- The old result is dropped after the product. -/
def powMulC : MBlock :=
  { label := "mul", args := [],
    ops := #[.call "r1" .ptr "lean_nat_big_mul" [("r", .ptr), ("b", .ptr)],
      .call "d1" .ptr "pg_num_drop" [("r", .ptr), ("x", .ptr)]],
    term := .br "next" [("r1", .ptr)] }
/-- The old square is dropped after the next one. -/
def powSqrC : MBlock :=
  { label := "sqr", args := [],
    ops := #[.call "b2" .ptr "lean_nat_big_mul" [("b", .ptr), ("b", .ptr)],
      .call "d2" .ptr "pg_num_drop" [("b", .ptr), ("x", .ptr)]],
    term := .br "head" [("r2", .ptr), ("b2", .ptr), ("e2", .i 64)] }
def powFinC : MBlock :=
  { label := "fin", args := [], ops := #[.call "d3" .ptr "pg_num_drop" [("b", .ptr), ("x", .ptr)]],
    term := .ret ("r2", .ptr) }

/-- `lean_nat_pow(x, y)`. The block `done` is reached for the exponent 0 only, when `b` is still `x`. -/
def powFnC : MFunc :=
  { name := "lean_nat_pow", params := [.ptr, .ptr], ret := .ptr,
    blocks := [powEntry, powOne, powHead, powBody, powMulC, hopBlock "keep" "next" [("r", .ptr)],
      powNext, powSqrC, powFinC, powDone, oomB] }

/-! ## The right shift -/

/-- The kernel leaves the result above the lowest word of the array; `pg_limbs_nat` takes over an array from its
    start, so the words move down by one place. -/
def srBitsC : MBlock :=
  { label := "bits", args := [],
    ops := #[.store "z" (.i 64) "rp", .const "c64" (.i 64) 64, .binop "sh" "sub" (.i 64) "c64" "r",
      .call "kv" (.i 64) shiftName [("rp", .ptr), ("up", .ptr), ("hn", .i 64), ("sh", .i 64)],
      .call "cd" (.i 64) "pg_limbs_incr" [("rp", .ptr), ("b1", .ptr), ("hn", .i 64), ("z", .i 64)],
      .call "res2" .ptr "pg_limbs_nat" [("rp", .ptr), ("hn", .i 64)]],
    term := .ret ("res2", .ptr) }

/-- `lean_nat_big_shiftr(a, b)`. -/
def shiftrFnC : MFunc :=
  { name := "lean_nat_big_shiftr", params := [.ptr, .ptr], ret := .ptr,
    blocks := [srEntry, srBig, srOne, srGo, srWhole, srBitsC, natZero, oomB] }

/-! ## The greatest common divisor -/

/-- Two boxes go to the loop on words `gcWHead`, which allocates nothing. -/
def gcEntryC : MBlock :=
  { label := "entry", args := [("x0", .ptr), ("y0", .ptr)],
    ops := #[.const "o1" (.i 64) 1, .const "z" (.i 64) 0, .cast "wx0" "ptrtoint" .ptr (.i 64) "x0",
      .binop "bx0" "and" (.i 64) "wx0" "o1", .icmp "ex0" 0 (.i 64) "bx0" "z"],
    term := .condBr "ex0" "init" [] "entryb" [] }
def gcEntryYC : MBlock :=
  { label := "entryb", args := [],
    ops := #[.cast "wy0" "ptrtoint" .ptr (.i 64) "y0", .binop "by0" "and" (.i 64) "wy0" "o1",
      .icmp "ey0" 0 (.i 64) "by0" "z"],
    term := .condBr "ey0" "init" [] "words" [] }
def gcWordsC : MBlock :=
  { label := "words", args := [],
    ops := #[.binop "u1" "lshr" (.i 64) "wx0" "o1", .binop "v1" "lshr" (.i 64) "wy0" "o1"],
    term := .br "whead" [("u1", .i 64), ("v1", .i 64)] }
/-- The loop on numbers starts at `x0 + y0` and a copy of `y0`. Both are owned, and the first is not smaller, so
    no remainder of the loop is its own dividend. `c1` is the box of 0. -/
def gcInitC : MBlock :=
  { label := "init", args := [],
    ops := #[.cast "c1" "inttoptr" (.i 64) .ptr "o1",
      .call "s" .ptr "lean_nat_big_add" [("x0", .ptr), ("y0", .ptr)],
      .call "t" .ptr "lean_nat_shiftl" [("y0", .ptr), ("c1", .ptr)]],
    term := .br "head" [("s", .ptr), ("t", .ptr)] }
def gcHeadC : MBlock :=
  { label := "head", args := [("x", .ptr), ("y", .ptr)],
    ops := #[.cast "wy" "ptrtoint" .ptr (.i 64) "y", .icmp "e" 0 (.i 64) "wy" "o1"],
    term := .condBr "e" "done" [] "test" [] }
def gcTestC : MBlock :=
  { label := "test", args := [],
    ops := #[.cast "wx" "ptrtoint" .ptr (.i 64) "x", .binop "bx" "and" (.i 64) "wx" "o1",
      .icmp "ex" 0 (.i 64) "bx" "z"],
    term := .condBr "ex" "big" [] "testy" [] }
/-- The dividend is dropped after the remainder. -/
def gcBigC : MBlock :=
  { label := "big", args := [],
    ops := #[.call "r" .ptr "lean_nat_big_mod" [("x", .ptr), ("y", .ptr)],
      .call "d1" .ptr "pg_num_drop" [("x", .ptr), ("c1", .ptr)]],
    term := .br "head" [("y", .ptr), ("r", .ptr)] }

/-- `lean_nat_gcd(x0, y0)`. -/
def gcdFnC : MFunc :=
  { name := "lean_nat_gcd", params := [.ptr, .ptr], ret := .ptr,
    blocks := [gcEntryC, gcEntryYC, gcWordsC, gcInitC, gcHeadC, gcDone, gcTestC, gcTestY, gcBigC, gcSmall,
      gcWHead, gcWBody, gcWDone] }

/-! ## The runtime -/

/-- `pg_free`,`pg_alloc` and the kernels of `K`; a failure elsewhere. -/
def baseOracleC (K : CallOracle) : CallOracle := fun s =>
  if s = sym "pg_free" then pgFreeModel else baseOracle K s

def limbFnsC : List MFunc :=
  [lenFn, limbsFn, natFnC, incrFn, decrFn, cmpWordsFn, zeroFn, lowFn, div2Fn, clzFn, freeBigFn]
def midFnsC : List MFunc := [natCmpFn, limbsMulFn, shl1Fn, divWordFn, digitFn, numDropFn]
def mulFnsC : List MFunc := [mulFnC, divLoopFn]
def bigFnsC : List MFunc :=
  [addFn, subFnC, eqFn, ltFn, leFn, ofWordFnC, ovfMulFnC, powFnC, shiftlFn, bigDivFnC, bigModFnC, shiftrFnC,
    landFn, lorFn, xorFn, log2Fn]

/-- The entry points that call entry points of `bigFnsC`. -/
def glFnsC : List MFunc := [gcdFnC]

/-- The functions of the runtime. -/
def cntFns : List MFunc := limbFnsC ++ (midFnsC ++ (mulFnsC ++ (bigFnsC ++ glFnsC)))

def limbRuntimeC (W : Wrapper) (T : MTy → TypeAttr) (F : Nat) (K : CallOracle) : CallOracle :=
  layer W T F (baseOracleC K) limbFnsC
def midRuntimeC (W : Wrapper) (T : MTy → TypeAttr) (F : Nat) (K : CallOracle) : CallOracle :=
  layer W T F (limbRuntimeC W T F K) midFnsC
def lowRuntimeC (W : Wrapper) (T : MTy → TypeAttr) (F : Nat) (K : CallOracle) : CallOracle :=
  layer W T F (midRuntimeC W T F K) mulFnsC

/-- The levels below `lean_nat_gcd`. -/
def bigRuntimeC (W : Wrapper) (T : MTy → TypeAttr) (F : Nat) (K : CallOracle) : CallOracle :=
  layer W T F (lowRuntimeC W T F K) bigFnsC

/-- **The runtime with counted numbers**: the entry points of `RtCnt`, and `pg_free_big`. -/
def cntRuntime (W : Wrapper) (T : MTy → TypeAttr) (F : Nat) (K : CallOracle) : CallOracle :=
  layer W T F (bigRuntimeC W T F K) glFnsC

theorem limbFnsC_names : limbFnsC.Pairwise (fun f g => f.name ≠ g.name) := by decide
theorem midFnsC_names : midFnsC.Pairwise (fun f g => f.name ≠ g.name) := by decide
theorem mulFnsC_names : mulFnsC.Pairwise (fun f g => f.name ≠ g.name) := by decide
theorem bigFnsC_names : bigFnsC.Pairwise (fun f g => f.name ≠ g.name) := by decide
theorem glFnsC_names : glFnsC.Pairwise (fun f g => f.name ≠ g.name) := by decide

end PureVeir.Proof.Mpn.Cnt
