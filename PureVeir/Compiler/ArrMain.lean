module

public import PureVeir.Compiler.EmitRCN

/-!
# The array functions of the counted route, as code of the module

`memCalls` is the table of the primitives that read or change the memory. An entry has the Lean function `name` that it
replaces, the types `ps` and `rt` of its parameters and result (erased types and proofs included, as λpure passes them),
the ownership flags `fl` (`true`: the function consumes the argument) and the code `fn`. The meaning of an entry is that of
the λpure builtin with its name (`impurePrims`), so the table has none of its own.

The layout is that of `lean.h`: tag 246, the number of elements at 8, the capacity at 16, the elements from 24.

* `exclFn`: **`pg_arr_excl(a, k)`** consumes the array `a` and returns an array with the same elements, the count 1 and a
  capacity of at least `k`. It returns `a` when `a` is so already. An array of count 1 without room moves: its elements move
  with their references, and `a` goes to `pg_free`. A shared array is copied, with one more reference to each element, and
  `a` loses one reference. All updates call it first and then write in place.
* An array has at most `arrMax = 2 ^ 31` elements: for more, the run stops as at a count that `pg_inc` cannot raise
  (`pg_alloc(2^64 - 1)`, which fails), so the proof needs no premise on another function. `exclFn` tests this before the capacity, because the capacity can be up to `2 * arrMax`.
* An index is a number of any size: one that is not a box is out of bounds. `Array.get!Internal` returns the default out of
  bounds, `Array.set!` the array; Lean also writes a message to stderr, which this code does not.
* An update stores the new element and then releases the old one, so the array is whole when `pg_dec` runs.

`decFnNA` is `decFnN` (`EmitRCN.lean`) with branches for the tags 246 (arrays) and 248 (byte arrays).

The emitter does not call these functions yet.
-/

@[expose] public section

namespace PureVeir.Compiler

open Lean Lean.Compiler.LCNF PureVeir.Impure Veir

/-- The constructors whose values have an object of their own kind: arrays and byte arrays. No program builds them by a
    constructor application; Lean's compiler emits builtins. -/
def seqCtor (n : Name) : Bool := n == ``Array.mk || n == ``ByteArray.mk

/-- The largest number of elements of an array. -/
def arrMax : Nat := 2 ^ 31

/-- The header of a new array: count 1, tag 246. -/
def arrHdr1 : Nat := headerWord 246 0 + 1

namespace ArrFn

/-- A block. -/
abbrev blk (label : String) (args : List MArg) (ops : List MOp) (term : MTerm) : MBlock :=
  { label, args, ops := ops.toArray, term }

/-- The parameters `x0 …` of the types `ps`. -/
def params (ps : List MTy) : List MArg := ps.zipIdx.map fun (t, j) => (realArgName j, t)

/-- A function from its first block and the others. -/
abbrev fn (name : String) (ps : List MTy) (rt : MTy) (ops : List MOp) (term : MTerm) (rest : List MBlock) : MFunc :=
  { name, params := ps, ret := rt, blocks := blk "entry" (params ps) ops term :: rest }

/-- The size of the array `a` in `n`. -/
def size (a : String) : List MOp := [.gep "ps" a 8, .load "n" (.i 64) "ps"]

/-- The address `p` of the element `i` of the array `a`; `t` is the prefix of the other registers. -/
def slot (t p a i : String) : List MOp :=
  [.gep (t ++ "d") a 24, .const (t ++ "e") (.i 64) 8, .binop (t ++ "o") "mul" (.i 64) i (t ++ "e"),
    .gepDyn p (t ++ "d") (t ++ "o")]

/-- Is the object `x` a box? The answer is in `isb`, the word in `xi`. -/
def boxTest (x : String) : List MOp :=
  [.cast "xi" "ptrtoint" .ptr (.i 64) x, .const "one0" (.i 64) 1, .binop "lo" "and" (.i 64) "xi" "one0",
    .icmp "isb" 0 (.i 64) "lo" "one0"]

/-- A new array `b` of the size `n` and the capacity `c`, with its elements not yet written. -/
def newOps (n c : String) : List MOp :=
  [.const "k8" (.i 64) 8, .binop "s8" "mul" (.i 64) c "k8", .const "k24" (.i 64) 24, .binop "sz" "add" (.i 64) "s8" "k24",
    .call "b" .ptr "pg_alloc" [("sz", .i 64)], .const "hd" (.i 64) arrHdr1, .store "hd" (.i 64) "b", .gep "b8" "b" 8,
    .store n (.i 64) "b8", .gep "b16" "b" 16, .store c (.i 64) "b16", .const "z" (.i 64) 0]

/-- The next index of a loop. -/
def nextOps : List MOp := [.const "one" (.i 64) 1, .binop "i1" "add" (.i 64) "i" "one"]

/-- The block that stops the run at a size that is not supported: a request that every allocator refuses, as in `pg_inc`. -/
def big : MBlock :=
  blk "big" [] [.const "mx" (.i 64) (2 ^ 64 - 1), .call "u" .ptr "pg_alloc" [("mx", .i 64)]] (.ret ("u", .ptr))

/-- `pg_arr_excl(a, k)`. -/
def exclFn : MFunc :=
  fn "pg_arr_excl" [.ptr, .i 64] .ptr
    (.load "rc" (.i 32) "x0" :: size "x0" ++ [.gep "pc" "x0" 16, .load "c" (.i 64) "pc", .const "o32" (.i 32) 1,
      .icmp "un" 0 (.i 32) "rc" "o32", .icmp "fits" 7 (.i 64) "x1" "c", .const "lim" (.i 64) arrMax,
      .icmp "ok" 7 (.i 64) "x1" "lim"])
    (.condBr "ok" "room" [] "big" [])
    [big,
      blk "room" [] [] (.condBr "fits" "fit" [] "grow" []),
      blk "fit" [] [] (.condBr "un" "same" [] "copy" []),
      blk "same" [] [] (.ret ("x0", .ptr)),
      blk "copy" [] [] (.br "new" [("c", .i 64)]),
      blk "grow" [] [.const "two" (.i 64) 2, .binop "c2" "mul" (.i 64) "x1" "two"] (.br "new" [("c2", .i 64)]),
      blk "new" [("cn", .i 64)] (newOps "n" "cn") (.br "cp" [("z", .i 64)]),
      blk "cp" [("i", .i 64)] [.icmp "t" 6 (.i 64) "i" "n"] (.condBr "t" "body" [] "fin" []),
      blk "body" [] (slot "f" "fp" "x0" "i" ++ [.load "w" .ptr "fp"] ++ slot "g" "gp" "b" "i" ++ [.store "w" .ptr "gp"])
        (.condBr "un" "next" [] "incr" []),
      blk "incr" [] [.call "w1" .ptr "pg_inc" [("w", .ptr)]] (.br "next" []),
      blk "next" [] nextOps (.br "cp" [("i1", .i 64)]),
      blk "fin" [] [] (.condBr "un" "move" [] "drop" []),
      blk "move" [] [.call "r1" .ptr "pg_free" [("x0", .ptr)]] (.ret ("b", .ptr)),
      blk "drop" [] [.call "r2" .ptr "pg_dec" [("x0", .ptr)]] (.ret ("b", .ptr))]

/-- `Array.size □ a`. -/
def sizeFn (name : String) : MFunc :=
  fn name [.ptr, .ptr] .ptr (size "x1" ++ [.const "one" (.i 64) 1, .binop "s" "shl" (.i 64) "n" "one",
    .binop "o" "or" (.i 64) "s" "one", .cast "r" "inttoptr" (.i 64) .ptr "o"]) (.ret ("r", .ptr)) []

/-- `Array.usize □ a`. -/
def usizeFn (name : String) : MFunc := fn name [.ptr, .ptr] (.i 64) (size "x1") (.ret ("n", .i 64)) []

/-- The element `i` of `a`, with one more reference. -/
def loadInc (a i : String) : List MOp :=
  slot "f" "fp" a i ++ [.load "w" .ptr "fp", .call "w1" .ptr "pg_inc" [("w", .ptr)]]

/-- `Array.getInternal □ a i □`, for an index in bounds. -/
def getFn (name : String) : MFunc :=
  fn name [.ptr, .ptr, .ptr, .ptr] .ptr ([.cast "xi" "ptrtoint" .ptr (.i 64) "x2", .const "one" (.i 64) 1,
    .binop "i" "lshr" (.i 64) "xi" "one"] ++ loadInc "x1" "i") (.ret ("w", .ptr)) []

/-- `Array.uget □ a i □`: the index is an `i64`, in bounds. -/
def ugetFn (name : String) : MFunc := fn name [.ptr, .ptr, .i 64, .ptr] .ptr (loadInc "x1" "x2") (.ret ("w", .ptr)) []

/-- `Array.get!Internal □ d a i`: the element, or `d` when the index is out of bounds. -/
def getBFn (name : String) : MFunc :=
  fn name [.ptr, .ptr, .ptr, .ptr] .ptr (size "x2" ++ boxTest "x3") (.condBr "isb" "box" [] "out" [])
    [blk "out" [] [.call "d1" .ptr "pg_inc" [("x1", .ptr)]] (.ret ("x1", .ptr)),
      blk "box" [] [.binop "i" "lshr" (.i 64) "xi" "one0", .icmp "l" 6 (.i 64) "i" "n"] (.condBr "l" "go" [] "out" []),
      blk "go" [] (loadInc "x2" "i") (.ret ("w", .ptr))]

/-- The write of `v` at the index `j` of `a`, which is in bounds. -/
def writeOps (a j v : String) : List MOp :=
  [.const "z0" (.i 64) 0, .call "a1" .ptr "pg_arr_excl" [(a, .ptr), ("z0", .i 64)]] ++ slot "f" "fp" "a1" j ++
    [.load "old" .ptr "fp", .store v .ptr "fp", .call "r1" .ptr "pg_dec" [("old", .ptr)]]

/-- Out of bounds the value `v` is released and the array `a` returned. -/
def keep (a v : String) : MBlock := blk "out" [] [.call "r0" .ptr "pg_dec" [(v, .ptr)]] (.ret (a, .ptr))

/-- `Array.set □ a i v □` and `Array.set! □ a i v`; `ar` is the number of parameters. -/
def setFn (ar : Nat) (name : String) : MFunc :=
  fn name (List.replicate ar .ptr) .ptr (size "x1" ++ boxTest "x2") (.condBr "isb" "box" [] "out" [])
    [keep "x1" "x3",
      blk "box" [] [.binop "j" "lshr" (.i 64) "xi" "one0", .icmp "l" 6 (.i 64) "j" "n"] (.condBr "l" "go" [] "out" []),
      blk "go" [] (writeOps "x1" "j" "x3") (.ret ("a1", .ptr))]

/-- `Array.uset □ a i v □`. -/
def usetFn (name : String) : MFunc :=
  fn name [.ptr, .ptr, .i 64, .ptr, .ptr] .ptr (size "x1" ++ [.icmp "l" 6 (.i 64) "x2" "n"]) (.condBr "l" "go" [] "out" [])
    [keep "x1" "x3", blk "go" [] (writeOps "x1" "x2" "x3") (.ret ("a1", .ptr))]

/-- `Array.push □ a v`. -/
def pushFn (name : String) : MFunc :=
  fn name [.ptr, .ptr, .ptr] .ptr (size "x1" ++ [.const "one" (.i 64) 1, .binop "n1" "add" (.i 64) "n" "one",
    .call "a1" .ptr "pg_arr_excl" [("x1", .ptr), ("n1", .i 64)]] ++ slot "f" "fp" "a1" "n" ++
    [.store "x2" .ptr "fp", .gep "p8" "a1" 8, .store "n1" (.i 64) "p8"]) (.ret ("a1", .ptr)) []

/-- `Array.pop □ a`. -/
def popFn (name : String) : MFunc :=
  fn name [.ptr, .ptr] .ptr (size "x1" ++ [.const "z0" (.i 64) 0, .icmp "e" 0 (.i 64) "n" "z0"])
    (.condBr "e" "same" [] "less" [])
    [blk "same" [] [] (.ret ("x1", .ptr)),
      blk "less" [] ([.call "a1" .ptr "pg_arr_excl" [("x1", .ptr), ("z0", .i 64)], .const "one" (.i 64) 1,
        .binop "n1" "sub" (.i 64) "n" "one"] ++ slot "f" "fp" "a1" "n1" ++ [.load "old" .ptr "fp", .gep "p8" "a1" 8,
        .store "n1" (.i 64) "p8", .call "r1" .ptr "pg_dec" [("old", .ptr)]]) (.ret ("a1", .ptr))]

/-- `Array.replicate □ n v`. -/
def replFn (name : String) : MFunc :=
  fn name [.ptr, .ptr, .ptr] .ptr (boxTest "x1") (.condBr "isb" "box" [] "big" [])
    [big,
      blk "box" [] [.binop "n" "lshr" (.i 64) "xi" "one0", .const "lim" (.i 64) arrMax, .icmp "l" 7 (.i 64) "n" "lim"]
        (.condBr "l" "new" [] "big" []),
      blk "new" [] (newOps "n" "n") (.br "cp" [("z", .i 64)]),
      blk "cp" [("i", .i 64)] [.icmp "t" 6 (.i 64) "i" "n"] (.condBr "t" "body" [] "fin" []),
      blk "body" [] (slot "g" "gp" "b" "i" ++ [.store "x2" .ptr "gp", .call "w1" .ptr "pg_inc" [("x2", .ptr)]] ++ nextOps)
        (.br "cp" [("i1", .i 64)]),
      blk "fin" [] [.call "r1" .ptr "pg_dec" [("x2", .ptr)]] (.ret ("b", .ptr))]

/-- `Array.mkEmpty □ c` and `Array.emptyWithCapacity □ c`: the capacity is a hint; one above `arrMax` is taken as 0. -/
def emptyFn (name : String) : MFunc :=
  fn name [.ptr, .ptr] .ptr (boxTest "x1" ++ [.const "z0" (.i 64) 0]) (.condBr "isb" "box" [] "none" [])
    [blk "none" [] [] (.br "new" [("z0", .i 64)]),
      blk "box" [] [.binop "c" "lshr" (.i 64) "xi" "one0", .const "lim" (.i 64) arrMax, .icmp "l" 7 (.i 64) "c" "lim"]
        (.condBr "l" "some" [] "none" []),
      blk "some" [] [] (.br "new" [("c", .i 64)]),
      blk "new" [("cn", .i 64)] (newOps "z0" "cn") (.ret ("b", .ptr))]

end ArrFn

/-- A primitive that reads or changes the memory. -/
structure MemCall where
  /-- The Lean function it replaces; its meaning is `impurePrims name`. -/
  name : Name
  /-- The types of the parameters and of the result. -/
  ps : List RTy
  rt : RTy
  /-- The parameters that the function consumes. -/
  fl : List Bool
  /-- The code, for the symbol of the function. -/
  fn : String → MFunc

/-- The names of the operations on byte arrays that the table can have (`bytSem`). -/
def bytNames : List Name :=
  [``ByteArray.size, ``ByteArray.get!, ``ByteArray.set!, ``ByteArray.push, ``ByteArray.emptyWithCapacity, ``ByteArray.append,
   ``ByteArray.extract, ``ByteArray.decEq]

/-! ### The code for byte arrays

A byte array has the header of tag 248, its length at 8, its capacity in bytes at 16 and its bytes from 24. It owns no
reference, so a copy is one `memcpy`. A byte is passed as a number; the code stores it modulo 256. A number object (`2 ^ 63`
or more) as a byte stops the run, since no program passes one. -/

/-- The header of a new byte array: count 1, tag 248. -/
def bytHdr1 : Nat := headerWord 248 0 + 1

namespace BytFn

open ArrFn

/-- A new byte array `b` of the length `n` and the capacity `c`, with its bytes not yet written. -/
def newOps (n c : String) : List MOp :=
  [.const "k24" (.i 64) 24, .binop "sz" "add" (.i 64) c "k24", .call "b" .ptr "pg_alloc" [("sz", .i 64)],
    .const "hd" (.i 64) bytHdr1, .store "hd" (.i 64) "b", .gep "b8" "b" 8, .store n (.i 64) "b8", .gep "b16" "b" 16,
    .store c (.i 64) "b16"]

/-- The byte in the number `v`: `isv` tells whether it is a box, and `v8` is the byte. -/
def byteOf (v : String) : List MOp :=
  [.cast "vi" "ptrtoint" .ptr (.i 64) v, .const "vo" (.i 64) 1, .binop "vl" "and" (.i 64) "vi" "vo",
    .icmp "isv" 0 (.i 64) "vl" "vo", .binop "vh" "lshr" (.i 64) "vi" "vo", .cast "v8" "trunc" (.i 64) (.i 8) "vh"]

/-- The number `n` (an `i64` below `2 ^ 63`) as a box `r`. -/
def boxOps (n : String) : List MOp :=
  [.const "one" (.i 64) 1, .binop "s" "shl" (.i 64) n "one", .binop "o" "or" (.i 64) "s" "one",
    .cast "r" "inttoptr" (.i 64) .ptr "o"]

/-- A block that returns the box with the word `w`. -/
def retBox (l : String) (w : Nat) : MBlock :=
  blk l [] [.const (l ++ "c") (.i 64) w, .cast (l ++ "r") "inttoptr" (.i 64) .ptr (l ++ "c")] (.ret (l ++ "r", .ptr))

/-- `pg_bytes_excl(a, k)`: as `pg_arr_excl`, for a byte array. -/
def exclFn : MFunc :=
  fn "pg_bytes_excl" [.ptr, .i 64] .ptr
    (.load "rc" (.i 32) "x0" :: size "x0" ++ [.gep "pc" "x0" 16, .load "c" (.i 64) "pc", .const "o32" (.i 32) 1,
      .icmp "un" 0 (.i 32) "rc" "o32", .icmp "fits" 7 (.i 64) "x1" "c", .const "lim" (.i 64) arrMax,
      .icmp "ok" 7 (.i 64) "x1" "lim"])
    (.condBr "ok" "room" [] "big" [])
    [big,
      blk "room" [] [] (.condBr "fits" "fit" [] "grow" []),
      blk "fit" [] [] (.condBr "un" "same" [] "copy" []),
      blk "same" [] [] (.ret ("x0", .ptr)),
      blk "copy" [] [] (.br "new" [("c", .i 64)]),
      blk "grow" [] [.const "two" (.i 64) 2, .binop "c2" "mul" (.i 64) "x1" "two"] (.br "new" [("c2", .i 64)]),
      blk "new" [("cn", .i 64)] (newOps "n" "cn" ++ [.gep "sp" "x0" 24, .gep "dp" "b" 24, .memcpy "dp" "sp" "n"])
        (.condBr "un" "move" [] "drop" []),
      blk "move" [] [.call "r1" .ptr "pg_free" [("x0", .ptr)]] (.ret ("b", .ptr)),
      blk "drop" [] [.call "r2" .ptr "pg_dec" [("x0", .ptr)]] (.ret ("b", .ptr))]

/-- `ByteArray.size a`. -/
def sizeFn (name : String) : MFunc := fn name [.ptr] .ptr (size "x0" ++ boxOps "n") (.ret ("r", .ptr)) []

/-- `ByteArray.get! a i`: 0 when the index is out of bounds. -/
def getFn (name : String) : MFunc :=
  fn name [.ptr, .ptr] .ptr (size "x0" ++ boxTest "x1") (.condBr "isb" "box" [] "out" [])
    [retBox "out" 1,
      blk "box" [] [.binop "i" "lshr" (.i 64) "xi" "one0", .icmp "l" 6 (.i 64) "i" "n"] (.condBr "l" "go" [] "out" []),
      blk "go" [] ([.gep "fd" "x0" 24, .gepDyn "fp" "fd" "i", .load "w8" (.i 8) "fp", .cast "w" "zext" (.i 8) (.i 64) "w8"] ++
        boxOps "w") (.ret ("r", .ptr))]

/-- `ByteArray.set! a i v`. -/
def setFn (name : String) : MFunc :=
  fn name [.ptr, .ptr, .ptr] .ptr (size "x0" ++ boxTest "x1") (.condBr "isb" "box" [] "out" [])
    [big,
      blk "out" [] [] (.ret ("x0", .ptr)),
      blk "box" [] [.binop "i" "lshr" (.i 64) "xi" "one0", .icmp "l" 6 (.i 64) "i" "n"] (.condBr "l" "go" [] "out" []),
      blk "go" [] (byteOf "x2") (.condBr "isv" "wr" [] "big" []),
      blk "wr" [] [.const "z0" (.i 64) 0, .call "a1" .ptr "pg_bytes_excl" [("x0", .ptr), ("z0", .i 64)], .gep "fd" "a1" 24,
        .gepDyn "fp" "fd" "i", .store "v8" (.i 8) "fp"] (.ret ("a1", .ptr))]

/-- `ByteArray.push a v`. -/
def pushFn (name : String) : MFunc :=
  fn name [.ptr, .ptr] .ptr (byteOf "x1") (.condBr "isv" "go" [] "big" [])
    [big,
      blk "go" [] (size "x0" ++ [.const "one" (.i 64) 1, .binop "n1" "add" (.i 64) "n" "one",
        .call "a1" .ptr "pg_bytes_excl" [("x0", .ptr), ("n1", .i 64)], .gep "fd" "a1" 24, .gepDyn "fp" "fd" "n",
        .store "v8" (.i 8) "fp", .gep "p8" "a1" 8, .store "n1" (.i 64) "p8"]) (.ret ("a1", .ptr))]

/-- `ByteArray.emptyWithCapacity c`: the capacity is a hint; one above `arrMax` is taken as 0. -/
def emptyFn (name : String) : MFunc :=
  fn name [.ptr] .ptr (boxTest "x0" ++ [.const "z0" (.i 64) 0]) (.condBr "isb" "box" [] "none" [])
    [blk "none" [] [] (.br "new" [("z0", .i 64)]),
      blk "box" [] [.binop "c" "lshr" (.i 64) "xi" "one0", .const "lim" (.i 64) arrMax, .icmp "l" 7 (.i 64) "c" "lim"]
        (.condBr "l" "some" [] "none" []),
      blk "some" [] [] (.br "new" [("c", .i 64)]),
      blk "new" [("cn", .i 64)] (newOps "z0" "cn") (.ret ("b", .ptr))]

/-- `ByteArray.append a b` consumes `a`, which grows in place when it can, and borrows `b`. -/
def appendFn (name : String) : MFunc :=
  fn name [.ptr, .ptr] .ptr (size "x0" ++ [.gep "qs" "x1" 8, .load "k" (.i 64) "qs", .binop "n1" "add" (.i 64) "n" "k",
    .call "a1" .ptr "pg_bytes_excl" [("x0", .ptr), ("n1", .i 64)], .gep "fd" "a1" 24, .gepDyn "dp" "fd" "n",
    .gep "sp" "x1" 24, .memcpy "dp" "sp" "k", .gep "p8" "a1" 8, .store "n1" (.i 64) "p8"]) (.ret ("a1", .ptr)) []

/-- `ByteArray.extract a i j`: a new byte array with the bytes from `i` to before `j`. -/
def extractFn (name : String) : MFunc :=
  fn name [.ptr, .ptr, .ptr] .ptr (size "x0" ++ boxTest "x1" ++ [.const "z0" (.i 64) 0]) (.condBr "isb" "ib" [] "none" [])
    [blk "none" [] [] (.br "new" [("z0", .i 64), ("z0", .i 64)]),
      blk "ib" [] [.binop "i" "lshr" (.i 64) "xi" "one0", .icmp "l" 6 (.i 64) "i" "n"] (.condBr "l" "in" [] "none" []),
      blk "in" [] [.cast "yi" "ptrtoint" .ptr (.i 64) "x2", .binop "yl" "and" (.i 64) "yi" "one0",
        .icmp "isj" 0 (.i 64) "yl" "one0"] (.condBr "isj" "jb" [] "top" []),
      blk "jb" [] [.binop "j" "lshr" (.i 64) "yi" "one0", .icmp "l2" 6 (.i 64) "j" "n"] (.condBr "l2" "cut" [] "top" []),
      blk "top" [] [.binop "m0" "sub" (.i 64) "n" "i"] (.br "new" [("i", .i 64), ("m0", .i 64)]),
      blk "cut" [] [.icmp "l3" 6 (.i 64) "i" "j"] (.condBr "l3" "some" [] "none" []),
      blk "some" [] [.binop "m1" "sub" (.i 64) "j" "i"] (.br "new" [("i", .i 64), ("m1", .i 64)]),
      blk "new" [("from", .i 64), ("len", .i 64)] (newOps "len" "len" ++ [.gep "sd" "x0" 24, .gepDyn "sp" "sd" "from",
        .gep "dp" "b" 24, .memcpy "dp" "sp" "len"]) (.ret ("b", .ptr))]

/-- `ByteArray.decEq a b`: the lengths, then the bytes. -/
def decEqFn (name : String) : MFunc :=
  fn name [.ptr, .ptr] .ptr (size "x0" ++ [.gep "qs" "x1" 8, .load "k" (.i 64) "qs", .const "z0" (.i 64) 0,
    .icmp "e" 0 (.i 64) "n" "k"]) (.condBr "e" "start" [] "no" [])
    [retBox "yes" 3, retBox "no" 1,
      blk "start" [] [.gep "fd" "x0" 24, .gep "gd" "x1" 24] (.br "cp" [("z0", .i 64)]),
      blk "cp" [("i", .i 64)] [.icmp "t" 6 (.i 64) "i" "n"] (.condBr "t" "body" [] "yes" []),
      blk "body" [] [.gepDyn "fp" "fd" "i", .load "v" (.i 8) "fp", .gepDyn "gp" "gd" "i", .load "w" (.i 8) "gp",
        .icmp "q" 0 (.i 8) "v" "w"] (.condBr "q" "next" [] "no" []),
      blk "next" [] nextOps (.br "cp" [("i1", .i 64)])]

end BytFn

/-- **The operations on byte arrays.** -/
def bytCalls : List MemCall :=
  [⟨``ByteArray.size, [.obj], .obj, [false], BytFn.sizeFn⟩,
   ⟨``ByteArray.get!, [.obj, .obj], .obj, [false, false], BytFn.getFn⟩,
   ⟨``ByteArray.set!, [.obj, .obj, .obj], .obj, [true, false, false], BytFn.setFn⟩,
   ⟨``ByteArray.push, [.obj, .obj], .obj, [true, false], BytFn.pushFn⟩,
   ⟨``ByteArray.emptyWithCapacity, [.obj], .obj, [false], BytFn.emptyFn⟩,
   ⟨``ByteArray.append, [.obj, .obj], .obj, [true, false], BytFn.appendFn⟩,
   ⟨``ByteArray.extract, [.obj, .obj, .obj], .obj, [false, false, false], BytFn.extractFn⟩,
   ⟨``ByteArray.decEq, [.obj, .obj], .obj, [false, false], BytFn.decEqFn⟩]

/-- The operations on arrays. -/
def arrMCalls : List MemCall :=
  [⟨``Array.size, [.obj, .obj], .obj, [false, false], ArrFn.sizeFn⟩,
   ⟨``Array.getInternal, [.obj, .obj, .obj, .obj], .obj, [false, false, false, false], ArrFn.getFn⟩,
   ⟨``Array.get!Internal, [.obj, .obj, .obj, .obj], .obj, [false, false, false, false], ArrFn.getBFn⟩,
   ⟨``Array.uget, [.obj, .obj, .u 64, .obj], .obj, [false, false, false, false], ArrFn.ugetFn⟩,
   ⟨``Array.set, [.obj, .obj, .obj, .obj, .obj], .obj, [false, true, false, true, false], ArrFn.setFn 5⟩,
   ⟨``Array.set!, [.obj, .obj, .obj, .obj], .obj, [false, true, false, true], ArrFn.setFn 4⟩,
   ⟨``Array.uset, [.obj, .obj, .u 64, .obj, .obj], .obj, [false, true, false, true, false], ArrFn.usetFn⟩,
   ⟨``Array.push, [.obj, .obj, .obj], .obj, [false, true, true], ArrFn.pushFn⟩,
   ⟨``Array.pop, [.obj, .obj], .obj, [false, true], ArrFn.popFn⟩,
   ⟨``Array.replicate, [.obj, .obj, .obj], .obj, [false, false, true], ArrFn.replFn⟩,
   ⟨``Array.mkEmpty, [.obj, .obj], .obj, [false, false], ArrFn.emptyFn⟩,
   ⟨``Array.emptyWithCapacity, [.obj, .obj], .obj, [false, false], ArrFn.emptyFn⟩]

/-- **The table of the primitives on memory.** -/
def memCalls : List MemCall := arrMCalls ++ bytCalls

/-- The emitted function of an entry. -/
def MemCall.code (e : MemCall) : MFunc := e.fn (mangle (nameStr e.name))

/-- The functions that the table adds to a module; `pruneMod` leaves those that the program can reach. -/
def memFns : List MFunc := ArrFn.exclFn :: BytFn.exclFn :: memCalls.map MemCall.code

/-- `decFnN` with a branch for arrays (tag 246): the elements are released in a loop, and the array goes to `pg_free`.
    A byte array (tag 248) goes to `pg_free` at once.
    The size is loaded as a pointer word and converted, so that the theorems on `pg_dec` need nothing of the type `i64`:
    those of the programs without arrays have no such premise. -/
def decFnNA (P : IProg) : Except CompileError MFunc := do
  let g : GenM Unit := do
    let x ← fresh "x"
    terminate (.br "top" [(x, .ptr)])
    let o ← fresh "o"
    startBlock "top" [(o, .ptr)]
    let isS ← isBoxCond o
    terminate (.condBr isS "done" [] "obj" [])
    startBlock "obj" []
    let rc ← loadAt (.i 32) o 0
    let z32 ← constI 32 0
    let z ← fresh; emit (.icmp z 0 (.i 32) rc z32)
    terminate (.condBr z "done" [] "chk" [])
    startBlock "chk" []
    let one32 ← constI 32 1
    let u ← fresh; emit (.icmp u 0 (.i 32) rc one32)
    terminate (.condBr u "free" [] "decr" [])
    startBlock "decr" []
    let rc1 ← fresh; emit (.binop rc1 "sub" (.i 32) rc one32)
    emit (.store rc1 (.i 32) o)
    terminate (.br "done" [])
    startBlock "free" []
    let t8 ← loadAt (.i 8) o 7
    let t ← fresh; emit (.cast t "zext" (.i 8) (.i 64) t8)
    let c245 ← constI 64 cloTag
    let isC ← fresh; emit (.icmp isC 6 (.i 64) t c245)
    terminate (.condBr isC "ctor" [] "nctor" [])
    startBlock "ctor" []
    let n8 ← loadAt (.i 8) o 6
    let n ← fresh; emit (.cast n "zext" (.i 8) (.i 64) n8)
    let z64 ← constI 64 0
    let nz ← fresh; emit (.icmp nz 0 (.i 64) n z64)
    terminate (.condBr nz "free0" [] "fields" [])
    startBlock "free0" []
    let r0 ← fresh; emit (.call r0 .ptr "pg_free" [(o, .ptr)])
    terminate (.br "done" [])
    startBlock "fields" []
    let one64 ← constI 64 1
    let last ← fresh; emit (.binop last "sub" (.i 64) n one64)
    let base ← at_ o (ctorObjOff 0)
    wordLoop "cl" base last "pg_dec" "clast"
    startBlock "clast" []
    let eight ← constI 64 8
    let off ← fresh; emit (.binop off "mul" (.i 64) last eight)
    let a ← fresh "a"; emit (.gepDyn a base off)
    let w ← fresh; emit (.load w .ptr a)
    let r1 ← fresh; emit (.call r1 .ptr "pg_free" [(o, .ptr)])
    terminate (.br "top" [(w, .ptr)])
    startBlock "nctor" []
    let isClo ← fresh; emit (.icmp isClo 0 (.i 64) t c245)
    terminate (.condBr isClo "clo" [] "big" [])
    startBlock "big" []
    let c250 ← constI 64 250
    let isB ← fresh; emit (.icmp isB 0 (.i 64) t c250)
    terminate (.condBr isB "bigf" [] "arr" [])
    startBlock "bigf" []
    let r3 ← fresh; emit (.call r3 .ptr "pg_free_big" [(o, .ptr)])
    terminate (.br "done" [])
    startBlock "clo" []
    let nf16 ← loadAt (.i 16) o cloNumFixedOff
    let nf ← fresh; emit (.cast nf "zext" (.i 16) (.i 64) nf16)
    let cbase ← at_ o (cloObjOff 0)
    wordLoop "kl" cbase nf "pg_dec" "kdone"
    startBlock "kdone" []
    let r2 ← fresh; emit (.call r2 .ptr "pg_free" [(o, .ptr)])
    terminate (.br "done" [])
    -- an array: its elements, then the array itself
    startBlock "arr" []
    let c246 ← constI 64 246
    let isA ← fresh; emit (.icmp isA 0 (.i 64) t c246)
    terminate (.condBr isA "arrf" [] "byt" [])
    startBlock "arrf" []
    let szp ← loadAt .ptr o 8
    let sz ← fresh; emit (.cast sz "ptrtoint" .ptr (.i 64) szp)
    let abase ← at_ o 24
    wordLoop "al" abase sz "pg_dec" "adone"
    startBlock "adone" []
    let r4 ← fresh; emit (.call r4 .ptr "pg_free" [(o, .ptr)])
    terminate (.br "done" [])
    -- a byte array owns nothing: it goes to `pg_free`
    startBlock "byt" []
    let c248 ← constI 64 248
    let isY ← fresh; emit (.icmp isY 0 (.i 64) t c248)
    terminate (.condBr isY "adone" [] "done" [])
    startBlock "done" []
    terminate (.ret (x, .ptr))
  let (blocks, _) ← runFn (dummyCtx P `pg_dec) {} [("x0", .ptr)] g
  return { name := "pg_dec", params := [.ptr], ret := .ptr, blocks }

end PureVeir.Compiler
