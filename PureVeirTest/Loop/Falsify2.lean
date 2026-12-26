import PureVeir.Compiler.AllocInline
import PureVeir.Proof.Loop.Check
import PureVeir.Proof.InlineDec.Split
import PureVeirTest.VeirHarness

/-! Searches for counterexamples of S1 to S4 on small random functions, for the pass that follows join points. -/

namespace PureVeirTest.Loop.Falsify2

open Veir Veir.Data PureVeir.Compiler PureVeir.Proof PureVeir.Proof.Loop

abbrev R := StateM Nat
def nxt (n : Nat) : R Nat := modifyGet fun s =>
  let s' := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64
  ((s' / 2 ^ 33) % n, s')
def pick {α} [Inhabited α] (l : List α) : R α := return l[← nxt l.length]!
def listOf {α} (n : Nat) (g : R α) : R (List α) := do
  let k ← nxt (n + 1)
  (List.range k).mapM fun _ => g
def reg : R String := pick ["x", "y", "z", "ls0", "ls1"]

/-! ## `S2` -/

def op2 (self : String) : R MOp := do
  let r ← reg
  let a ← reg
  match ← nxt 7 with
  | 0 | 1 | 2 => return .call r .ptr "pg_dec" [(a, .ptr)]
  | 3 => return .call r .ptr "pg_dec" []
  | 4 => return .call r (.i 64) "pg_dec" [(a, .ptr)]
  | 5 => return .const (← pick ["x", "rcd0_i", "ls0"]) (.i 64) 8
  | _ => return .call r .ptr self [(a, .ptr)]

/-- Join points without operations, cyclic chains, duplicate labels, the label `start`; `cl`: labels of the
    form `rcd<k>_…` too. -/
def fun2 (cl : Bool) : R MFunc := do
  let self ← pick ["f", "f", "f", "pg_dec", "pg_inc", "pg_apply_1", "pg_alloc", "pg_free", ""]
  let lab := pick (["entry", "start", "a", "b"] ++ if cl then ["rcd0_done", "rcd1_done", "rcd0_slow"] else [])
  let bs ← listOf 5 (do
    let r ← reg
    let a ← reg
    let l ← lab
    let t ← lab
    let term := if (← nxt 2) = 0 then MTerm.br t [(r, .ptr)] else MTerm.ret (r, .ptr)
    if (← nxt 2) = 0 then
      let r' ← if (← nxt 6) = 0 then reg else pure r
      return { label := l, args := [(r', .ptr)], ops := #[], term }
    let ops ← listOf 4 (op2 self)
    let ops := if (← nxt 3) = 0 then ops else ops ++ [.call r .ptr self [(a, .ptr)]]
    return { label := l, args := [], ops := ops.toArray, term } : R MBlock)
  return { name := self, params := [], ret := .ptr, blocks := bs }

/-- Functions changed by both passes, through a join point, failures. -/
def s2 (cl : Bool) (n : Nat) : Nat × Nat × List MFunc := Id.run do
  let mut s := 7
  let mut both := 0
  let mut js := 0
  let mut bad := []
  for _ in List.range n do
    let (f, s') := (fun2 cl).run s
    s := s'
    if loopFn f != f && inlineDec f != f then
      both := both + 1
      if f.blocks.any fun b => (tailArgs f.name f.blocks b).isSome && (termTargets b.term).length = 1 then
        js := js + 1
    if loopFn (inlineDec f) != inlineDec (loopFn f) then bad := f :: bad
  return (both, js, bad)

#eval let r := s2 false 60000; (r.1, r.2.1, r.2.2.length)
#eval let r := s2 true 60000; (r.1, r.2.1, r.2.2.length)

/-- Functions that pass `inlOK` and are changed by both passes; those that loop through a join point; failures. -/
def s2ok (n : Nat) : Nat × Nat × Nat := Id.run do
  let mut s := 23
  let mut both := 0
  let mut js := 0
  let mut bad := 0
  for i in List.range n do
    let (f, s') := (fun2 (i % 2 = 0)).run s
    s := s'
    -- distinct labels, in half of the runs
    let bs := (f.blocks.zip ["entry", "a", "b", "start", "c"]).map fun (b, l) => { b with label := l }
    let f := if i % 4 < 2 then f else { f with blocks := bs }
    if inlOK f then
      if loopFn f != f && inlineDec f != f then
        both := both + 1
        if f.blocks.any fun b => (tailArgs f.name f.blocks b).isSome && (termTargets b.term).length = 1 then
          js := js + 1
      if loopFn (inlineDec f) != inlineDec (loopFn f) then bad := bad + 1
  return (both, js, bad)
#eval s2ok 400000

/-- A join point with a label of `inlineDec`: the call is a tail call before `inlineDec` and none after. -/
def sh : MFunc :=
  { name := "f", params := [.ptr], ret := .ptr,
    blocks := [
      { label := "entry", args := [("x", .ptr)],
        ops := #[.call "u" .ptr "pg_dec" [("x", .ptr)], .call "r" .ptr "f" [("x", .ptr)]],
        term := .br "rcd0_done" [("r", .ptr)] },
      { label := "rcd0_done", args := [("p", .ptr)], ops := #[], term := .ret ("p", .ptr) }] }
#guard loopFn (inlineDec sh) != inlineDec (loopFn sh)
#guard loopOK sh && !inlOK sh

/-- The claim for `inlineAlloc` fails for a function named `pg_alloc`. -/
def al : MFunc :=
  { name := "pg_alloc", params := [.i 64], ret := .ptr,
    blocks := [{ label := "entry", args := [("n", .i 64)],
                 ops := #[.const "c" (.i 64) 8, .call "r" .ptr "pg_alloc" [("c", .i 64)]], term := .ret ("r", .ptr) }] }
#guard loopFn (inlineAlloc al) != inlineAlloc (loopFn al)
#guard loopOK al

/-! ## Functions to run -/

/-- A name of the scope, seldom any name. -/
def rd (sc : List String) : R String := do
  if (← nxt 25) = 0 || sc.isEmpty then reg else return sc[← nxt sc.length]!
/-- `n` operands, seldom another number. -/
def ars (sc : List String) (n : Nat) : R (List MArg) := do
  let n ← if (← nxt 25) = 0 then nxt 3 else pure n
  (List.range n).mapM fun _ => return (← rd sc, .i 1)

/-- Operations that read the scope and add to it; `ne`: the number of arguments of `f`. -/
def ops3 (ne : Nat) : Nat → List String → R (List MOp × List String)
  | 0, sc => return ([], sc)
  | k + 1, sc => do
    let r ← reg
    let a ← rd sc
    let b ← rd sc
    let o ← match ← nxt 9 with
      | 0 | 1 => pure (MOp.const r (.i 1) (← nxt 2))
      | 2 | 3 | 4 => pure (MOp.binop r (← pick ["xor", "and"]) (.i 1) a b)
      | 5 | 6 | 7 => pure (MOp.call r (.i 1) "g" (← ars sc 1))
      | _ => pure (MOp.call r (.i 1) "f" (← ars sc ne))
    let (os, sc) ← ops3 ne k (r :: sc)
    return (o :: os, sc)

/-- Duplicate labels and argument names, `switch`, wrong numbers of arguments, calls returned through `j1`,
    `j2`. The scope of a block is guessed: the arguments of the entry block and its own. -/
def fun3 : R MFunc := do
  let ne := 1 + (← nxt 2)
  let arg : R MArg := return (← reg, .i 1)
  let eas ← (List.range ne).mapM fun _ => arg
  let labs := ["a", "b", "c"]
  let nas ← labs.mapM fun _ => nxt 2
  let na := fun l => (((labs.zip nas).find? (·.1 == l)).map (·.2)).getD 0
  let tgt : R String := do if (← nxt 40) = 0 then pick ["entry", "start"] else pick labs
  let cond (sc : List String) : R MTerm := do
    let t ← tgt
    let e ← tgt
    return .condBr (← rd sc) t (← ars sc (na t)) e (← ars sc (na e))
  let mk (l : String) (as : List MArg) : R MBlock := do
    let (ops, sc) ← ops3 ne (← nxt 4) ((as ++ eas).map (·.1))
    let r ← reg
    let v ← rd sc
    let t ← tgt
    let e ← tgt
    let j ← pick ["j1", "j2"]
    let (ops, term) ← match ← nxt 12 with
      | 0 | 1 | 2 => pure (ops ++ [MOp.call r (.i 1) "f" (← ars sc ne)], MTerm.ret (r, .i 1))
      | 3 | 4 | 5 => pure (ops ++ [MOp.call r (.i 1) "f" (← ars sc ne)], MTerm.br j [(r, .i 1)])
      | 6 | 7 => pure (ops, .ret (v, .i 1))
      | 8 => pure (ops, .br t (← ars sc (na t)))
      | 9 | 10 => pure (ops, ← cond sc)
      | _ => pure (ops, .switch v (.i 1) t [(← nxt 2, e)])
    return { label := l, args := as, ops := ops.toArray, term }
  let b0 ← mk "entry" eas
  let ct ← cond (eas.map (·.1))
  let b0 := { b0 with ops := #[], term := ct }
  let ls := labs ++ (← listOf 2 (pick ["entry", "start", "a", "b", "c"]))
  let bs ← ls.mapM fun l => do
    let as ← (List.range (na l)).mapM fun _ => arg
    mk l as
  let p ← reg
  let q ← reg
  let q' ← if (← nxt 6) = 0 then reg else pure q
  let js : List MBlock := [{ label := "j1", args := [(p, .i 1)], ops := #[], term := .br "j2" [(p, .i 1)] },
    { label := "j2", args := [(q, .i 1)], ops := #[],
      term := if (← nxt 8) = 0 then .br "j1" [(q', .i 1)] else .ret (q', .i 1) }]
  -- seldom a second block with the label of a join point, before or after it
  let d : MBlock := { label := ← pick ["j1", "j2"], args := [(q, .i 1)], ops := #[], term := .ret (← reg, .i 1) }
  let js := match ← nxt 8 with | 0 => d :: js | 1 => js ++ [d] | _ => js
  return { name := "f", params := [], ret := .i 1, blocks := b0 :: bs ++ js }

/-- `g` allocates a heap object, in its own frame. -/
def gM : AllocFn := fun a m =>
  .ok (({ m with depth := m.depth + 1, objects := m.objects.push { base := 0, size := 8 } } :
    MemoryState).popFrame m.depth, a)
/-- `n` nested calls of `f`. -/
def orc (T : MTy → TypeAttr) (fuel : Nat) (f : MFunc) : Nat → CallOracle
  | 0 => fun _ _ _ => .fail none
  | n + 1 => fun s a m =>
    if s = sym "f" then runFuncCFG T (orc T fuel f n) fuel f a m
    else if s = sym "g" then gM a m else .fail none

/-- Depth 3, a live heap object at 16, a live object of frame `fr` at 32. -/
def mF (fr : Nat) : MemoryState :=
  { bytes := {}, depth := 3, objects := #[{ base := 16, size := 8 }, { base := 32, size := 8, frame := some fr }] }

inductive Out where
  | fail | ub | ok (v : Option Nat) (d : Nat) (o : List (UInt64 × Nat × Bool × Bool))
  deriving BEq, Repr
def out : Interp (MemoryState × Array RuntimeValue) → Out
  | .fail _ => .fail
  | .ub _ => .ub
  | .ok (m, r) => .ok (match r with | #[.int 1 (.val b)] => some b.toNat | _ => none) m.depth
      (m.objects.toList.map fun o => (o.base, o.size, o.live, o.frame.isNone))
def bit (b : Nat) : RuntimeValue := .int 1 (.val (BitVec.ofNat 1 b))
def T0 : MTy → TypeAttr := fun _ => default

/-- Changed functions with `chk`; runs with jumps that do not fail and that call `f` again without jumps;
    violations of S1 (S3 is among them), where the run with calls has the fuel `12 + ex`. -/
def s1 (chk : MFunc → Bool) (fr ex n : Nat) : Nat × Nat × List MFunc := Id.run do
  let mut s := 5
  let mut ch := 0
  let mut oks := 0
  let mut bad := []
  for _ in List.range n do
    let (f, s') := fun3.run s
    s := s'
    let g := loopFn f
    if g != f && chk f then
      ch := ch + 1
      let k := match f.blocks with | b :: _ => b.args.length | _ => 0
      for v in List.range (2 ^ k) do
        let as := ((List.range k).map fun i => bit (v / 2 ^ i % 2)).toArray
        let x := out (orc T0 12 g 3 (sym "f") as (mF fr))
        if x != .fail then
          let y := out (orc T0 (12 + ex) f 40 (sym "f") as (mF fr))
          if out (orc T0 (12 + ex) f 1 (sym "f") as (mF fr)) == .fail then oks := oks + 1
          if y != .ub && x != y then bad := f :: bad
  return (ch, oks, bad)

def sh3 (r : Nat × Nat × List MFunc) := (r.1, r.2.1, r.2.2.length)
-- the check, frames `depth`, `depth + 1`, `depth + 2`, more fuel for the calls
#eval [3, 4, 5].map fun fr => sh3 (s1 loopOK fr 12 20000)
/-- The bounds of S1 exactly: every fuel `F` in `2 … 11`, `n = 2`, `N = n * (F + 1)`, and the fuel `F + ex` for the
    calls, with `ex` the number of blocks if `more`, else `0`. Runs with jumps that do not fail; violations. -/
def tight (chk : MFunc → Bool) (more : Bool) (n : Nat) : Nat × Nat := Id.run do
  let mut s := 99
  let mut oks := 0
  let mut bad := 0
  for _ in List.range n do
    let (f, s') := fun3.run s
    s := s'
    let g := loopFn f
    if g != f && chk f then
      let k := match f.blocks with | b :: _ => b.args.length | _ => 0
      for v in List.range (2 ^ k) do
        let as := ((List.range k).map fun i => bit (v / 2 ^ i % 2)).toArray
        for F in List.range' 2 10 do
          let x := out (orc T0 F g 2 (sym "f") as (mF 4))
          if x != .fail then
            oks := oks + 1
            let y := out (orc T0 (F + if more then f.blocks.length else 0) f (2 * (F + 1)) (sym "f") as (mF 4))
            if y != .ub && x != y then bad := bad + 1
  return (oks, bad)
-- the runs of `tight` and those with weaker checks are in `Falsify3.lean`

/-- One step, then a call of `g` and a store: the run with jumps kills the object of frame `depth + 2` in `g`. -/
def fu : MFunc :=
  { name := "f", params := [.i 1, .ptr], ret := .i 1,
    blocks := [
      { label := "entry", args := [("a", .i 1), ("p", .ptr)], ops := #[], term := .condBr "a" "go" [] "stop" [] },
      { label := "go", args := [], ops := #[.const "c" (.i 1) 0, .call "r" (.i 1) "f" [("c", .i 1), ("p", .ptr)]],
        term := .ret ("r", .i 1) },
      { label := "stop", args := [], ops := #[.call "u" (.i 1) "g" [("a", .i 1)], .store "a" (.i 1) "p"],
        term := .ret ("a", .i 1) }] }
def tag : Out → Nat | .fail => 0 | .ub => 1 | .ok .. => 2
def ru (f : MFunc) (n fr : Nat) : Nat := tag (out (orc T0 6 f n (sym "f") #[bit 1, .addr (.val ⟨32⟩)] (mF fr)))
#guard loopOK fu
-- frame `depth + 2`: undefined behaviour with jumps, a value with calls; frame `depth + 1`: a value in both
#guard ru (loopFn fu) 3 5 == 1 && ru fu 9 5 == 2
#guard ru (loopFn fu) 3 4 == 2 && ru fu 9 4 == 2

/-! ## `S4` -/

/-- `f` with a register `nm`. -/
def cl (nm : String) : MFunc :=
  { name := "f", params := [.i 1], ret := .i 1,
    blocks := [
      { label := "entry", args := [("a", .i 1)], ops := #[.const nm (.i 1) 0], term := .condBr "a" "go" [] "stop" [] },
      { label := "go", args := [], ops := #[.call "r" (.i 1) "f" [(nm, .i 1)]], term := .ret ("r", .i 1) },
      { label := "stop", args := [], ops := #[], term := .ret ("a", .i 1) }] }
def defs (f : MFunc) : List String :=
  f.blocks.flatMap fun b => b.args.map (·.1) ++ b.ops.toList.flatMap fun o => (opWrites o).toList
def nodup (l : List String) : Bool := l.eraseDups.length == l.length
def parses (f : MFunc) : Bool :=
  match PureVeirTest.VeirCheck.parseModule (MModule.print { funcs := [f] }) with
  | .ok _ => true
  | .error _ => false

-- the check rejects the name `ls0` since this counterexample was found
#guard !loopOK (cl "ls0") && loopOK (cl "c")
#guard nodup (defs (cl "ls0")) && nodup (defs (loopFn (cl "c"))) && !nodup (defs (loopFn (cl "ls0")))
#guard parses (cl "ls0") && !parses (loopFn (cl "ls0")) && parses (loopFn (cl "c"))

/-- A call returned through a join point, which is not reached after the pass: the text parses. -/
def cj : MFunc := { cl "c" with blocks := ((cl "c").blocks.map fun b =>
  if b.label == "go" then { b with term := .br "j" [("r", .i 1)] } else b) ++
  [{ label := "j", args := [("p", .i 1)], ops := #[], term := .ret ("p", .i 1) }] }
#guard loopFn cj != cj && loopOK cj && parses cj && parses (loopFn cj)

/-- A label `start` is caught. -/
def st : MFunc := { cl "c" with blocks := (cl "c").blocks.map fun b =>
  { b with label := if b.label == "stop" then "start" else b.label,
           term := match b.term with | .condBr c t a _ e => .condBr c t a "start" e | x => x } }
#guard loopFn st != st && !loopOK st

end PureVeirTest.Loop.Falsify2
