import PureVeir.Compiler.ArrMain
import PureVeir.Proof.ArrMain.Contract
import PureVeirTest.RcNumRt.Entry

/-!
# The array functions of the module in VeIR's interpreter

The module has the functions of `memFns`, the emitted `pg_inc`, the `pg_dec` with arrays (`decFnNA`) and the number runtime
with counts. It is printed, parsed and verified by VeIR and run by `interpretSym`.

`run seed n`: `n` random steps on a list of values, each of which owns one reference. A step makes a number (of any size), a
constructor object, a closure or an array, takes or releases a reference, or calls an entry of `memCalls` on random
arguments. The arguments that the entry consumes leave the list. The result is compared with `primRes`, the λpure builtin.
After every step:

* every value of the list, read from the memory, is the λpure value: so an update has changed no other value;
* the count of each live object is the number of references to it, and no other object is live.

At the end all values are released, and no object is left. These are evaluations, not proofs.
-/

open Lean Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof PureVeir.Proof.Mpn
open PureVeirTest.VeirCheck PureVeir.Proof.Mpn.BigCheck PureVeirTest.RcFree PureVeirTest.RcNumRt
open PureVeir.Proof.RcMain PureVeir.Proof.RcMain.Free
open PureVeirTest.RcMain PureVeirTest.RcBig PureVeirTest.SimNonVacuity

namespace PureVeirTest.ArrMain

#guard PureVeir.Proof.RcMain.Free.Arr.namesOK

def noProg : IProg := { decl? := fun _ => none, prim? := fun _ => none }

/-- The module; `dec` is the emitted `pg_dec`, `fs` the functions of the table. -/
def modA (dec : IProg → Except CompileError MFunc) (fs : List MFunc) : Except String MModule :=
  match incFn noProg, dec noProg with
  | .ok i, .ok d => .ok { funcs := cntMod.funcs ++ [i, d] ++ fs }
  | _, _ => .error "emitter"

/-! ## Values as text, from λpure and from the memory -/

partial def showI (v : IVal) : String :=
  match arrOfI? v, bytesOfI? v with
  | some xs, _ => s!"#{xs.map showI}"
  | _, some bs => s!"b{bs}"
  | none, none => match v with
    | .erased => "0"
    | .num n => toString n
    | .ctor i os _ => s!"c{i.cidx}{os.map showI}"
    | .pap _ os => s!"f{os.map showI}"
    | _ => "?"

/-- The words of the fields, slots or captured arguments. -/
def kidsA (m : MemoryState) (a : Nat) : List Nat :=
  if tagN m a = 246 then (List.range (rd m (a + 8) 8)).map fun k => rd m (a + 24 + 8 * k) 8
  else if tagN m a = 248 then [] else kidsN m a

partial def showM (m : MemoryState) (p : Nat) : String :=
  if p % 2 = 1 then toString (p / 2)
  else
    let t := tagN m p
    if t = 250 then toString (valN m p)
    else if t = 246 then s!"#{(kidsA m p).map (showM m)}"
    else if t = 248 then s!"b{(List.range (rd m (p + 8) 8)).map fun k => rd m (p + 24 + k) 1}"
    else if t = 245 then s!"f{(kidsA m p).map (showM m)}"
    else s!"c{t}{(kidsA m p).map (showM m)}"

/-! ## The state -/

abbrev Var := IVal × Nat

structure St where
  m : MemoryState
  vars : List Var
  gen : StdGen
  /-- The calls: the entry, was the array it consumed the only reference, did it return the same object. -/
  cov : List (Name × Bool × Bool) := []

abbrev TM := StateT St (Except String)

def rnd (n : Nat) : TM Nat := modifyGet fun s => let (k, g) := randNat s.gen 0 (n - 1); (k, { s with gen := g })

/-- The check of the memory: `b` objects are older than the run. -/
def check (b : Nat) (what : String) : TM Unit := do
  let s ← get
  for (v, p) in s.vars do
    unless showI v == showM s.m p do throw s!"{what}: {showI v} ≠ {showM s.m p}"
  let L := liveO b s.m
  let A := arrs L s.m
  let O := L.filter fun e => !(A.any fun d => decide (e.1 ≤ d ∧ d < e.1 + e.2))
  let refs := s.vars.map (·.2) ++ O.flatMap fun e => kidsA s.m e.1
  for e in O do
    unless rd s.m e.1 4 == refs.count e.1 do throw s!"{what}: count {rd s.m e.1 4}, references {refs.count e.1}"
    unless 0 < rd s.m e.1 4 do throw s!"{what}: a live object without reference"

variable {ctx : WfIRContext OpCode} (M : ModuleEnv ctx)

def callT (f : String) (args : List RuntimeValue) : TM (Array RuntimeValue) := do
  let s ← get
  let (m, r) ← (okOf f (interpretSym M (sym f) args.toArray s.m) : Except String _)
  set { s with m := m }
  return r

def ptr (a : Nat) : RuntimeValue := .addr (.val ⟨UInt64.ofNat a⟩)

/-- Takes a variable out of the list. -/
def take : TM (Option Var) := do
  let s ← get
  if s.vars.isEmpty then return none
  let k ← rnd s.vars.length
  modify fun s => { s with vars := s.vars.eraseIdx k }
  return s.vars[k]?

def look (p : Var → Bool := fun _ => true) : TM (Option Var) := do
  let l := (← get).vars.filter p
  if l.isEmpty then return none
  return l[← rnd l.length]?

def give (v : Var) : TM Unit := modify fun s => { s with vars := v :: s.vars }

/-- A new variable for a value that is held already. -/
def dup (v : Var) : TM Var := do
  discard <| callT M "pg_inc" [ptr v.2]
  return v

/-- A number: a box or a number object with count 1. -/
def number (n : Nat) : TM Var := do
  let s ← get
  let (m, x) ← (mkNat s.m n : Except String _)
  let p := adr x
  let m ← if p % 2 = 1 then pure m else (okOf "count" (setCnt m p 1) : Except String _)
  set { s with m := m }
  return (.num n, p)

def st (ty : Nat) (p v : Nat) : TM Unit := do
  let s ← get
  let m ← (okOf "store" (s.m.llvmStore ⟨UInt64.ofNat p⟩ (.int ty (.val (BitVec.ofNat ty v)))) : Except String _)
  set { s with m := m }

/-- A constructor object or a closure with the fields `fs`, which it owns. -/
def object (clo : Bool) (fs : List Var) : TM Var := do
  let off := if clo then 24 else 8
  let r ← callT M "pg_alloc" [.int 64 (.val (BitVec.ofNat 64 (off + 8 * fs.length)))]
  let p := adr (r.toList.headD (ptr 1))
  st 64 p (if clo then headerWord 245 0 + 1 else headerWord 3 fs.length + 1)
  if clo then st 64 (p + 8) 0; st 64 (p + 16) (9 + fs.length * 2 ^ 16)
  for (f, k) in fs.zipIdx do
    let s ← get
    let m ← (okOf "store" (s.m.llvmStore ⟨UInt64.ofNat (p + off + 8 * k)⟩ (ptr f.2)) : Except String _)
    set { s with m := m }
  let vs := fs.map (·.1)
  return (if clo then .pap `f vs else .ctor { name := `T.c, cidx := 3, size := fs.length, usize := 0, ssize := 0 } vs [], p)

def isArr (v : Var) : Bool := (arrOfI? v.1).isSome

/-- An index for an array of `n` elements: mostly in bounds, sometimes just outside, sometimes a number object. -/
def index (n : Nat) : TM Nat := do
  match ← rnd 8 with
  | 0 => return n
  | 1 => return 2 ^ 63 + (← rnd 3)
  | _ => rnd (max n 1)

def isByt (v : Var) : Bool := (bytesOfI? v.1).isSome

/-- The arguments of an entry on byte arrays; `none`: there is no byte array. -/
def argsB (e : MemCall) (own : Var → TM Var) : TM (Option (List (Var × RTy × Bool))) := do
  let num (n : Nat) : TM (Var × RTy × Bool) := do let v ← number n; give v; return (v, .obj, false)
  if e.name == ``ByteArray.emptyWithCapacity then return some [← num (← index 6)]
  let some a ← look isByt | return none
  let n := ((bytesOfI? a.1).map List.length).getD 0
  -- a borrowed byte array stays in the list; the consumed one is taken last
  let bor : TM Var := return (← look isByt).getD a
  match e.name with
  | ``ByteArray.size => return some [(a, .obj, false)]
  | ``ByteArray.get! => let i ← num (← index n); return some [(a, .obj, false), i]
  | ``ByteArray.set! =>
    let i ← num (← index n)
    let b ← num (← rnd 600)
    return some [(← own a, .obj, true), i, b]
  | ``ByteArray.push => let b ← num (← rnd 600); return some [(← own a, .obj, true), b]
  | ``ByteArray.append =>
    let b ← bor
    let b ← dup M b
    give b
    return some [(← own a, .obj, true), (b, .obj, false)]
  | ``ByteArray.extract => let i ← num (← index n); let j ← num (← index n); return some [(a, .obj, false), i, j]
  | ``ByteArray.decEq =>
    -- mostly another object of the same length, so that the bytes decide
    let same ← look fun v => (bytesOfI? v.1).any (·.length == n) && v.2 != a.2
    let any ← bor
    let b := if (← rnd 4) == 0 then any else same.getD any
    return some [(a, .obj, false), (b, .obj, false)]
  | _ => return none

/-- The arguments of an entry, each with the value; `none`: there is no array. An argument that is consumed has a reference
    of its own. An owned array is taken from the list half of the time, so that its count can be 1. -/
def args (e : MemCall) : TM (Option (List (Var × RTy × Bool))) := do
  let own (v : Var) : TM Var := do
    if (← rnd 2) == 0 then
      let s ← get
      if let some k := s.vars.findIdx? fun w => w.2 == v.2 then set { s with vars := s.vars.eraseIdx k }; return v
    dup M v
  if bytNames.contains e.name then return ← argsB M e own
  let er : Var × RTy × Bool := ((.erased, 1), .obj, false)
  let some a ← look isArr | if e.fl.contains true && e.name != ``Array.replicate then return none
                            else if e.name == ``Array.replicate || e.name == ``Array.mkEmpty then pure () else return none
                            return ← rest er none own
  rest er (some a) own
where
  rest (er : Var × RTy × Bool) (a : Option Var) (own : Var → TM Var) : TM (Option (List (Var × RTy × Bool))) := do
    let n := ((a.bind fun a => arrOfI? a.1).map List.length).getD 0
    let arr (o : Bool) : TM (Var × RTy × Bool) := do
      let a := a.getD (.erased, 1)
      let a ← if o then own a else pure a
      return (a, .obj, o)
    let val (o : Bool) : TM (Option (Var × RTy × Bool)) := do
      let some v ← look | return none
      let v ← if o then own v else pure v
      return some (v, .obj, o)
    let idx : TM (Var × RTy × Bool) := do
      let v ← number (← index n); give v; return (v, .obj, false)
    let idxU : TM (Var × RTy × Bool) := do let i ← rnd (max n 1); return ((.num i, i), .u 64, false)
    -- the array is taken last, so that a value taken before can be the array itself
    match e.name with
    | ``Array.size => return some [er, ← arr false]
    | ``Array.getInternal => return some [er, ← arr false, ← idx, er]
    | ``Array.uget => return some [er, ← arr false, ← idxU, er]
    | ``Array.get!Internal =>
      let some d ← val false | return none
      return some [er, d, ← arr false, ← idx]
    | ``Array.set =>
      let i ← idx
      let some v ← val true | return none
      return some [er, ← arr true, i, v, er]
    | ``Array.set! =>
      let i ← idx
      let some v ← val true | return none
      return some [er, ← arr true, i, v]
    | ``Array.uset =>
      let i ← idxU
      let some v ← val true | return none
      return some [er, ← arr true, i, v, er]
    | ``Array.push =>
      let some v ← val true | return none
      return some [er, ← arr true, v]
    | ``Array.pop => return some [er, ← arr true]
    | ``Array.replicate =>
      let n ← number (← rnd 5)
      let some v ← val true | return none
      return some [er, (n, .obj, false), v]
    | _ => let c ← number (← index 4); give c; return some [er, (c, .obj, false)]

/-- One call of a random entry of the table `tab`. -/
def callEntry (tab : List MemCall) : TM Unit := do
  let some e := tab[← rnd tab.length]? | return
  let some as ← args M e | return
  let arrs := as.filter fun a => a.2.2 && (isArr a.1 || isByt a.1)
  let m := (← get).m
  let excl := match arrs.head? with | some a => rd m a.1.2 4 == 1 | none => false
  match primRes e.name (as.map (·.1.1)) with
  | none => -- no meaning (an index outside in `getInternal`): release what was taken
    for a in as do if a.2.2 then discard <| callT M "pg_dec" [ptr a.1.2]
  | some w =>
    let r ← callT M (mangle (nameStr e.name)) (as.map fun a => match a.2.1 with
      | .u k => .int k (.val (BitVec.ofNat k a.1.2)) | .obj => ptr a.1.2)
    let p := adr (r.toList.headD (ptr 1))
    give (w, p)
    modify fun s => { s with cov := (e.name, excl, arrs.head?.any (·.1.2 == p)) :: s.cov }

def step (tab : List MemCall) : TM Unit := do
  match ← rnd 16 with
  | 0 => give (← number (← rnd 100))
  | 1 => give (← number (2 ^ 63 + (← rnd 1000)))
  | 2 | 3 => let n ← rnd 4
             let fs := (← (List.range n).mapM fun _ => take).filterMap id
             give (← object M ((← rnd 2) == 0) fs)
  | 4 => if let some v ← look then give (← dup M v)
  | 5 | 6 => if let some v ← take then discard <| callT M "pg_dec" [ptr v.2]
  | _ => callEntry M tab

def loop (tab : List MemCall) (b n : Nat) : TM Unit := do
  for k in [0:n] do
    step M tab
    check b s!"step {k}"
  for (_, p) in (← get).vars do discard <| callT M "pg_dec" [ptr p]
  modify fun s => { s with vars := [] }
  let l := (liveO b (← get).m).length
  unless l == 0 do throw s!"{l} objects are left"

/-- `runs dec fs seeds n`: for each seed `n` steps with calls of the entries `tab`; the calls that were made. -/
def runs (dec : IProg → Except CompileError MFunc) (fs : List MFunc) (seeds : List Nat) (n : Nat)
    (tab : List MemCall := arrMCalls) : Except String (List (Name × Bool × Bool)) := do
  let (ctx, op) ← parseModule (← modA dec fs).print
  let M := envC ctx op
  let m := MemoryState.ofModule M heapLimit
  let mut t := []
  for s in seeds do
    match (loop M tab m.objects.size n).run { m := m, vars := [], gen := mkStdGen s } with
    | .ok (_, s) => t := s.cov ++ t
    | .error e => throw s!"seed {s}: {e}"
  return t

/-- The number of calls for each entry: all, with the only reference and in place, with it and a new object, shared. -/
def table (r : Except String (List (Name × Bool × Bool))) (tab : List MemCall := arrMCalls) :
    Except String (List (Name × List Nat)) :=
  r.map fun l => tab.map fun e => (e.name, [l.countP (·.1 == e.name), l.count (e.name, true, true),
    l.count (e.name, true, false), l.countP fun x => x.1 == e.name && !x.2.1])

/-- Every entry is called at least 15 times; the updates run in place and on shared arrays, and `push` also moves. -/
def covered (r : Except String (List (Name × List Nat))) : Bool :=
  match r with
  | .error _ => false
  | .ok l => l.all (fun x => 15 ≤ x.2.headD 0) &&
    l.all fun x => !([``Array.set, ``Array.set!, ``Array.uset, ``Array.push, ``Array.pop].contains x.1) ||
      (0 < x.2.getD 1 0 && 0 < x.2.getD 3 0 && (x.1 != ``Array.push || 0 < x.2.getD 2 0))

-- 1257 calls in 3200 steps
#guard covered (table (runs decFnNA memFns (List.range 40) 80))

/-! ## Negative controls: a wrong function is found -/

/-- `memFns` with the block `l` of the function `f` changed. -/
def mutate (f l : String) (g : MBlock → MBlock) : List MFunc :=
  memFns.map fun F => if F.name == f then { F with blocks := F.blocks.map fun b => if b.label == l then g b else b } else F

/-- The run stops with the message `e`. -/
def found (r : Except String (List (Name × Bool × Bool))) (e : String) : Bool :=
  match r with | .ok _ => false | .error e' => e == e'

-- the old `pg_dec` does not release arrays
#guard found (runs decFnN memFns [0] 80) "seed 0: step 34: count 1, references 0"
-- a shared array is written in place
#guard found (runs decFnNA (mutate "pg_arr_excl" "copy" fun b => { b with term := .br "same" [] }) [0] 80)
  "seed 0: step 23: #[9223372036854775918, 9223372036854775918] ≠ #[9223372036854775918]"
-- the copy takes no reference to the elements
#guard found (runs decFnNA (mutate "pg_arr_excl" "incr" fun b => { b with ops := #[] }) [0] 80)
  "seed 0: step 23: count 4, references 6"
-- the array that moved is not freed
#guard found (runs decFnNA (mutate "pg_arr_excl" "move" fun b => { b with ops := #[] }) [1] 80)
  "seed 1: step 1: count 1, references 0"
-- the value is not released when the index is out of bounds
#guard found (runs decFnNA (mutate (mangle (nameStr ``Array.set!)) "out" fun b => { b with ops := #[] }) [1] 80)
  "seed 1: step 32: count 2, references 1"

/-! ## The bound on the size -/

/-- The result of `f` on an array of count 1 whose size and capacity words are `n` and `c` (its slots are not there, so `f`
    must not touch them): the same object, a stop with the error, or another object. -/
def atSize (f : String) (n c : Nat) (as : Nat → List RuntimeValue) : Except String String := do
  let (ctx, op) ← parseModule (← modA decFnNA memFns).print
  let M := envC ctx op
  let go : TM Bool := do
    let r ← callT M "pg_alloc" [.int 64 (.val (BitVec.ofNat 64 24))]
    let p := adr (r.toList.headD (ptr 1))
    st 64 p arrHdr1; st 64 (p + 8) n; st 64 (p + 16) c
    let r ← callT M f (as p)
    return adr (r.toList.headD (ptr 1)) == p
  match go.run { m := MemoryState.ofModule M heapLimit, vars := [], gen := mkStdGen 0 } with
  | .ok (b, _) => return if b then "same" else "other"
  | .error e => return e

def i64 (n : Nat) : RuntimeValue := .int 64 (.val (BitVec.ofNat 64 n))

def isRes (r : Except String String) (e : String) : Bool := match r with | .ok s => s == e | .error _ => false

#guard isRes (atSize "pg_arr_excl" (2 ^ 31 - 1) (2 ^ 32) fun p => [ptr p, i64 (2 ^ 31)]) "same"
#guard isRes (atSize "pg_arr_excl" (2 ^ 31) (2 ^ 32) fun p => [ptr p, i64 (2 ^ 31 + 1)]) "pg_arr_excl: fail"
#guard isRes (atSize (mangle (nameStr ``Array.push)) (2 ^ 31) (2 ^ 32) fun p => [ptr 1, ptr p, ptr 1])
  "Array.push: fail"
#guard isRes (atSize (mangle (nameStr ``Array.replicate)) 0 0 fun _ => [ptr 1, ptr (2 * (2 ^ 31 + 1) + 1), ptr 1])
  "Array.replicate: fail"
#guard isRes (atSize (mangle (nameStr ``Array.mkEmpty)) 0 0 fun _ => [ptr 1, ptr (2 * (2 ^ 31 + 1) + 1)]) "other"

end PureVeirTest.ArrMain
