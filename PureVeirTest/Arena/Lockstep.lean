import PureVeirTest.RcReuse.ModelRun
import PureVeir.Proof.Arena.Defs

/-!
# The arena relation on runs

Programs that reuse cells and programs of the counted fragment, compiled by `compileProgRCBR`, run at the same time in
several worlds of the model (`pgAlloc`, `pgFreeModel`, with a gap at different places) and in the arena
(`raAlloc`, `raFree`), operation by operation. The ghost state is the list of the cells that ever
existed. Checked:

* after every operation: the value of the register that it sets is equal in all runs (or poison in the
  model), or it is the same offset in the same cell;
* at every call: every word of every live cell is of the equal kind or holds the base of one cell; the
  live objects of the model are the live cells; every heap cell whose header is complete has the size
  field of its size;
* at the end: the blocks on the free lists have exactly the length of the used region.
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain
open Veir Veir.Data PureVeir.Proof.Arena

namespace PureVeirTest.Arena

open PureVeirTest.RcMain PureVeirTest.RcLive PureVeirTest.RcReuse.ModelRun
open PureVeirTest.SimNonVacuity (Tm)

/-- A cell: the size, whether it is a heap cell, the bases in the worlds, the base in the arena. -/
structure Cell where
  size : Nat
  heap : Bool
  bases : List Nat
  y : Nat

structure St where
  ms : List MemoryState
  mc : MemoryState
  hist : List Cell := []
  ops : Nat := 0
  calls : Nat := 0
  reused : Nat := 0

abbrev Ws := List (Nat × Nat)

def lo : Nat := 0x100000
def hi : Nat := lo + 0x10000

def poke (m : MemoryState) (a w : Nat) : MemoryState :=
  { m with bytes := (List.range 8).foldl (fun b i =>
      b.insert (UInt64.ofNat (a + i)) ⟨UInt8.ofNat (w / 2 ^ (8 * i)), 0⟩) m.bytes }

/-- The arena's start memory: the symbols, the allocator's state, the arena. -/
def startC (syms : List ByteArray) : MemoryState :=
  let m := syms.foldl (fun m s => m.addSymbol s 1) MemoryState.empty
  let arena : MemoryObject := { base := UInt64.ofNat lo, size := hi - lo }
  let state : MemoryObject := { base := UInt64.ofNat allocState, size := 16 + 8 * allocClasses }
  let m := { m with objects := (m.objects.push arena).push state }
  let m := (List.range 64).foldl (fun m k => poke m (freeSlot k) 0) m
  poke (poke m allocState lo) (allocState + 8) hi

/-- The cell and offset of an address: the same difference in every world and in the arena. -/
def sameCell (h : List Cell) (as : List Nat) (y : Nat) : Bool :=
  h.any fun c => c.bases.head! ≤ as.head! && as.head! ≤ c.bases.head! + c.size &&
    (c.bases.zip as).all (fun (b, a) => a + c.bases.head! == b + as.head!) &&
    y + c.bases.head! == c.y + as.head!

def natOf : RuntimeValue → Option (Option Nat)
  | .addr (.val p) => some (some p.address.toNat)
  | .int _ (.val v) => some (some v.toNat)
  | .addr .poison | .int _ .poison => some none
  | _ => none

/-- The relation on values; an integer may be the address of a cell (`ptrtoint`). -/
def relV (h : List Cell) (vs : List RuntimeValue) (y : RuntimeValue) : Bool :=
  match vs.mapM natOf, natOf y with
  | some ns, some ny =>
    if ns.all (·.isNone) then true else
      match ns.mapM id, ny with
      | some as, some y => as.all (· == y) || sameCell h as y
      | _, _ => false
  | _, _ => false

def rdB (m : MemoryState) (a k : Nat) : Option Nat :=
  if (List.range k).any fun j => (m.byte (UInt64.ofNat (a + j))).poison != 0 then none
  else some (rd m a k)

def liveIn (m : MemoryState) (heap : Bool) (a : Nat) : Bool :=
  m.objects.any fun o => o.live && o.base.toNat == a && o.frame.isNone == heap

/-- The relation on the memories; the first violation. -/
def relM (s : St) : Option String := Id.run do
  let m0 := s.ms.head!
  let live := s.hist.filter fun c => liveIn m0 c.heap c.bases.head!
  if (m0.objects.filter fun o => o.live).size != live.length then return some "live objects"
  for c in live do
    unless (c.bases.zip s.ms).all fun (b, m) => liveIn m c.heap b do return some "worlds: live"
    for j in List.range (c.size / 8) do
      let ws := (c.bases.zip s.ms).map fun (b, m) => rdB m (b + 8 * j) 8
      let y := rdB s.mc (c.y + 8 * j) 8
      let eqW := (List.range 8).all fun i =>
        let bs := (c.bases.zip s.ms).map fun (b, m) => rdB m (b + 8 * j + i) 1
        let yb := rdB s.mc (c.y + 8 * j + i) 1
        bs.all (· == bs.head!) && (bs.head!.isNone || bs.head! == yb)
      let ptr := match ws.mapM id, y with
        | some as, some y => sameCell s.hist as y | _, _ => false
      unless eqW || ptr do return some s!"word {j} of a cell of size {c.size}"
    if c.heap then
      let sz := rdB m0 (c.bases.head! + 4) 2
      unless sz == some c.size do return some s!"size field {sz} of a cell of size {c.size}"
  return none

def chk (b : Bool) (e : String) : Except String Unit := if b then .ok () else .error e

def ofI {α} (e : String) : Interp α → Except String α
  | .ok a => .ok a
  | .ub _ => .error s!"{e}: ub"
  | .fail _ => .error s!"{e}: fail"

def noCall : CallOracle := fun _ _ _ => .fail none

def outReg : MOp → Option String
  | .const r .. | .binop r .. | .cast r .. | .gep r .. | .load r .. | .call r .. | .addressof r ..
  | .icmp r .. | .gepDyn r .. | .alloca r .. | .callInd r .. => some r
  | _ => none

mutual
/-- Run one function in all runs. -/
partial def runL (ws : Ws) (tbl : List (ByteArray × MFunc)) (f : ByteArray) (as : List (Array RuntimeValue))
    (ac : Array RuntimeValue) (s : St) : Except String (List RuntimeValue × RuntimeValue × St) := do
  let s := { s with calls := s.calls + 1 }
  if f == sym "pg_alloc" then
    let rs ← (ws.zip (as.zip s.ms)).mapM fun ((c, q), a, m) => ofI "alloc" (padAlloc c q a m)
    let (mc, rc) ← ofI "raAlloc" (raAlloc Tm slowFail ac s.mc)
    let n := (natOf ac[0]!).join.getD 0
    let bs := rs.map fun r => ((natOf r.2[0]!).join.getD 0)
    let y := (natOf rc[0]!).join.getD 0
    return (rs.map (·.2[0]!), rc[0]!, { s with
      ms := rs.map (·.1), mc := mc, hist := { size := n, heap := true, bases := bs, y := y } :: s.hist,
      reused := s.reused + if s.hist.any (·.y == y) then 1 else 0 })
  if let some e := relM s then throw s!"at the call {s.calls} of {String.fromUTF8! f}: {e}"
  if f == sym "pg_free" then
    let rs ← (as.zip s.ms).mapM fun (a, m) => ofI "free" (pgFreeModel a m)
    let (mc, rc) ← ofI "raFree" (raFree Tm ac s.mc)
    return (rs.map (·.2[0]!), rc[0]!, { s with ms := rs.map (·.1), mc := mc })
  match tbl.find? (·.1 == f) with
  | none => throw s!"no function {String.fromUTF8! f}"
  | some (_, fn) =>
    let some b := fn.blocks.head? | throw s!"extern {String.fromUTF8! f}"
    let ms := (ws.zip s.ms).map fun ((c, q), m) => let m := padMem c q m; { m with depth := m.depth + 1 }
    let d := s.mc.depth
    let some rs := as.mapM fun a => bindArgs b.args a.toList | throw "bind"
    let some rc := bindArgs b.args ac.toList | throw "bind"
    let (vs, v, s) ← runB ws tbl fn b rs rc { s with ms := ms, mc := { s.mc with depth := d + 1 } }
    chk (relV s.hist vs v) s!"result of {String.fromUTF8! f}"
    return (vs, v, { s with ms := s.ms.map (·.popFrame d), mc := s.mc.popFrame d })

/-- Run a block and those after it. -/
partial def runB (ws : Ws) (tbl : List (ByteArray × MFunc)) (fn : MFunc) (b : MBlock) (rs : List Regs)
    (rc : Regs) (s : St) : Except String (List RuntimeValue × RuntimeValue × St) := do
  let mut rs := rs
  let mut rc := rc
  let mut s := s
  for op in b.ops do
    s := { s with ops := s.ops + 1 }
    let callee : Option (ByteArray × List MArg) := match op with
      | .call _ _ f args => some (sym f, args)
      | .callInd _ _ fp args => match rc fp with
        | some (.addr (.val q)) => (s.mc.globalAt? q).map (·, args)
        | _ => none
      | _ => none
    match callee, outReg op with
    | some (f, args), some r =>
      let some as := rs.mapM fun rg => (args.mapM fun a => rg a.1).map List.toArray | throw "args"
      let some ac := (args.mapM fun a => rc a.1).map List.toArray | throw "args"
      let (vs, v, s') ← runL ws tbl f as ac s
      s := s'
      rs := (rs.zip vs).map fun (rg, v) => rg.set r v
      rc := rc.set r v
    | _, _ =>
      let xs ← (rs.zip s.ms).mapM fun (rg, m) => ofI s!"{fn.name}/{b.label}" (execOp Tm noCall op (rg, m))
      let (rc', mc) ← ofI s!"{fn.name}/{b.label} (arena)" (execOp Tm noCall op (rc, s.mc))
      rs := xs.map (·.1)
      rc := rc'
      s := { s with ms := xs.map (·.2), mc := mc }
      if let .alloca r _ := op then
        let bs := rs.map fun rg => ((rg r).bind natOf).join.getD 0
        s := { s with hist := { size := (mc.objects.back?.map (·.size)).getD 0, heap := false, bases := bs,
                                y := (((rc r).bind natOf).join.getD 0) } :: s.hist }
    if let some r := outReg op then
      match rs.mapM fun rg => rg r, rc r with
      | some vs, some v => chk (relV s.hist vs v) s!"{fn.name}/{b.label}: register {r}"
      | _, _ => throw "register"
  let e ← ofI "term" (termExit rc b.term)
  let jump (l : String) (args : List MArg) : Except String (List RuntimeValue × RuntimeValue × St) := do
    let some b' := blockOf fn.blocks l | throw s!"label {l}"
    let some rs' := rs.mapM fun rg => (args.mapM fun a => rg a.1).bind (bindInto rg b'.args) | throw "bind"
    let some rc' := (args.mapM fun a => rc a.1).bind (bindInto rc b'.args) | throw "bind"
    runB ws tbl fn b' rs' rc' s
  match e with
  | .inl v =>
    let vs ← rs.mapM fun rg => do match ← ofI "term" (termExit rg b.term) with
      | .inl v => pure v | .inr _ => throw "exit"
    return (vs, v, s)
  | .inr (l, args) =>
    for rg in rs do
      match ← ofI "term" (termExit rg b.term) with
      | .inr (l', _) => chk (l' == l) s!"{fn.name}/{b.label}: branches differ"
      | .inl _ => throw "exit"
    jump l args
end

/-- The blocks of the free lists: address and length of the class. -/
partial def freeBlocks (m : MemoryState) : List (Nat × Nat) :=
  let rec go (k a : Nat) (n : Nat) : List (Nat × Nat) :=
    if a == 0 || n == 0 then [] else (a, 8 * k) :: go k (rd m a 8) (n - 1)
  (List.range 64).flatMap fun k => go k (rd m (freeSlot k) 8) 10000

def report (fns : List MFunc) (syms : List ByteArray) (f : Name) : String :=
  let tbl := (fns.filter (!·.blocks.isEmpty)).map fun g => (sym g.name, g)
  let mc := startC syms
  let n0 := mc.objects.size
  -- the gap at no place, at the first object, and at several later indices
  let ws : Ws := (0 :: (List.range 12).map fun i => n0 + 7 * i).map (·, 2 ^ 40)
  let ms := ws.map fun _ => modelMem (2 ^ 64) mc
  match runL ws tbl (sym (mangle (nameStr f))) (ms.map fun _ => #[]) #[] { ms := ms, mc := mc } with
  | .error e => s!"VIOLATION: {e}"
  | .ok (_, v, s) =>
    let fb := freeBlocks s.mc
    let used := rd s.mc allocState 8 - lo
    let k := (natOf v).join.getD 0
    s!"number {k / 2 * (k % 2)}, {s.ops} operations, {s.calls} calls, {s.hist.length} cells, {s.reused} at an old address; end: relation {(relM s).isNone}, used {used} bytes, on free lists {(fb.map (·.2)).sum} bytes in {fb.length} blocks, distinct {(fb.map (·.1)).eraseDups.length == fb.length}, live cells {(s.ms.head!.objects.filter (·.live)).size}"

def go (ds : List (Decl .impure)) (f : Name) (md : Option Mode) : String :=
  let C := match md with
    | none => compileProgRCBR (progC ds) [f] false false false
    | some md => emit ds f md
  match C with
  | .error _ => "not emitted"
  | .ok C =>
    let fns := C.module.funcs ++ fibBs.filterMap fun g =>
      if C.module.funcs.any (·.name == mangle (nameStr g)) then none else primLit g
    report fns (fns.map fun g => sym g.name) f

-- the two programs that write a cell again
#eval go revP mainRN (some .br)
#eval go shP mainSN (some .br)
-- the other kinds, and a program with closures (`pg_apply_1`, `alloca`, `memcpy`)
#eval go revP mainRN (some .brn)
#eval go revP mainRN (some .brd)
#eval go shP mainSN (some .brd)
#eval go fibCloDs mainCN none
#eval go treeDs mainTN none

/-! ## The test finds violations

Four functions by hand: the first returns an address as a number shifted right, the second reads the
word after its object, the third frees an object whose size field is wrong, the fourth is correct. -/

def hand (ops : List MOp) (r : String) : List MFunc :=
  let pre : List MOp := [.const "n" (.i 64) 16, .call "p" .ptr "pg_alloc" [("n", .i 64)]]
  let b : MBlock := ⟨"entry", [], (pre ++ ops).toArray, .ret (r, .i 64)⟩
  [⟨"t", [], .i 64, [b]⟩]

/-- The header with the size `s`. -/
def hdr (s : Nat) : List MOp := [.const "h" (.i 64) (s * 2 ^ 32 + 1), .store "h" (.i 64) "p"]

def runHand (ops : List MOp) (r : String) : String :=
  let mc := startC [sym "t"]
  let n0 := mc.objects.size
  let ws : Ws := [(0, 2 ^ 40), (n0, 2 ^ 40), (n0 + 1, 2 ^ 40), (n0 + 2, 2 ^ 40), (n0 + 3, 2 ^ 40)]
  let ms := ws.map fun _ => modelMem (2 ^ 64) mc
  match runL ws ((hand ops r).map fun g => (sym g.name, g)) (sym "t") (ms.map fun _ => #[]) #[]
      { ms := ms, mc := mc } with
  | .error e => s!"VIOLATION: {e}"
  | .ok (_, _, s) => s!"no violation, end {(relM s).isNone}"

-- an address shifted right is not equal and is no address of a cell
#eval runHand (hdr 16 ++ [.cast "i" "ptrtoint" .ptr (.i 64) "p", .const "c" (.i 64) 1,
  .binop "r" "lshr" (.i 64) "i" "c"]) "r"
-- the word after the object is that of the next object in one world only
#eval runHand (hdr 16 ++ [.call "q" .ptr "pg_alloc" [("n", .i 64)], .store "h" (.i 64) "q",
  .gep "a" "p" 16, .load "r" (.i 64) "a"]) "r"
-- a wrong size field
#eval runHand (hdr 24 ++ [.call "r" .ptr "pg_free" [("p", .ptr)]]) "n"
#eval runHand (hdr 16 ++ [.call "r" .ptr "pg_free" [("p", .ptr)]]) "n"

end PureVeirTest.Arena
