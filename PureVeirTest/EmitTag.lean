import PureVeirTest.RCHarness
import PureVeir.Compiler.RCReuse

/-!
# The constructor test by the low bit: a comparison loop before and after

`U.leb` is the comparison of unary numbers (the hot loop of `Sort` in the memory benchmark). `#emit_tag f t`
compiles the program of the closed term `t` twice, without and with `bitTag`, by the route without
counts, the counted route `compileProgRC`, and the route with borrowing and reuse
`compileProgRCBR`, and reports for the function `f` the numbers of blocks, instructions, loads,
shifts and switches of the emitted text. `#veir_check` and `#veir_check_rc` with `veirCheck.bitTag`
run the modules in VeIR's interpreter and compare with the λpure value.
-/

open Lean Lean.Compiler.LCNF Lean.Elab Lean.Elab.Command Lean.Meta
open PureVeir.Compiler PureVeir.Impure

namespace PureVeirTest.EmitTag

/-! ## The programs -/

/-- Unary numbers: one constructor without fields, one with. -/
inductive U where
  | z
  | s (n : U)

/-- The comparison loop. -/
def U.leb : U → U → Bool
  | .z, _ => true
  | .s _, .z => false
  | .s a, .s b => U.leb a b

def U.add : U → U → U
  | .z, b => b
  | .s a, b => .s (U.add a b)

/-- Two constructors without fields, one with. -/
inductive T3 where
  | a
  | b
  | c (l r : T3)

def T3.size : T3 → U
  | .a => .z
  | .b => .s .z
  | .c l r => .s (U.add (T3.size l) (T3.size r))

/-- Two constructors with fields: the tag is read. -/
inductive E2 where
  | l (n : U)
  | r (n : U)
  | n

def E2.val : E2 → U
  | .l x => x
  | .r x => .s x
  | .n => .z

/-- A default that hides the constructor with fields. -/
def T3.isA : T3 → Bool
  | .a => true
  | _ => false

def ins (x : U) : List U → List U
  | [] => [x]
  | y :: ys => bif U.leb x y then x :: y :: ys else y :: ins x ys

def sort : List U → List U
  | [] => []
  | x :: xs => ins x (sort xs)

def u1 : U := .s .z
def u2 : U := .s u1
def u3 : U := .s u2
def u5 : U := U.add u3 u2

def cmpLt : Bool := U.leb u3 u5
def cmpGt : Bool := U.leb u5 u3
def cmpEq : Bool := U.leb u5 u5
def cmpZ : Bool := U.leb .z .z
def sorted : List U := sort [u5, u1, .z, u3, u2, u1]
def size3 : U := T3.size (.c (.c .a .b) (.c .b .b))
def isA1 : Bool := T3.isA .a
def isA2 : Bool := T3.isA .b
def isA3 : Bool := T3.isA (.c .a .a)
def eL : U := E2.val (.l u2)
def eR : U := E2.val (.r u2)
def eN : U := E2.val .n
def optS : U := match (some u2 : Option U) with | some x => .s x | none => .z

/-! ## The counts -/

/-- Blocks, instructions (terminators included), loads, shifts and switches of a function. -/
def shape (f : MFunc) : String := Id.run do
  let mut ops := 0; let mut lds := 0; let mut shs := 0; let mut sws := 0
  for b in f.blocks do
    ops := ops + b.ops.size + 1
    if let .switch .. := b.term then sws := sws + 1
    for o in b.ops do
      match o with
      | .load .. => lds := lds + 1
      | .binop _ "lshr" .. => shs := shs + 1
      | _ => pure ()
  return s!"blocks {f.blocks.length}, instructions {ops}, loads {lds}, shifts {shs}, switches {sws}"

/-- The path of one step of the comparison loop: from the block `l`, at a low-bit test to the object
side, at a test of a reference count (`…_gt`) to the shared side, at a `switch` to the last case;
until a return or the block `stop`. Result: instructions, loads, branches of any kind. -/
def hotPath (f : MFunc) (stop : String) : Nat → String → Nat × Nat × Nat
  | 0, _ => (0, 0, 0)
  | n + 1, l =>
    match f.blocks.find? (fun b => b.label == l) with
    | none => (0, 0, 0)
    | some b =>
      let lds := (b.ops.toList.filter fun | .load .. => true | _ => false).length
      let next : Option String := match b.term with
        | .ret _ => none
        | .br d _ => some d
        | .condBr c t _ e _ => some (if c.endsWith "_gt" then t else e)
        | .switch _ _ d cs => some ((cs.getLast?.map (·.2)).getD d)
        | .unreachable => none
      let brs := match b.term with
        | .ret _ => 0
        | .br .. | .condBr .. | .switch .. | .unreachable => 1
      let (i, m, k) := match next with
        | some d => if d == stop then (0, 0, 0) else hotPath f stop n d
        | none => (0, 0, 0)
      (b.ops.size + 1 + i, lds + m, brs + k)

/-- `hotPath` from the loop header, or from the entry when the function has no loop. -/
def hot (f : MFunc) : String :=
  let start := if f.blocks.any (fun b => b.label == "loop") then "loop"
    else (f.blocks.head?.map (·.label)).getD ""
  let (i, m, k) := hotPath f start 100 start
  s!"; one step from ^{start}: instructions {i}, loads {m}, branches {k}"

/-- The three routes. -/
def routes (P : IProg) (n : Name) (bit : Bool) : List (String × Except CompileError Compiled) :=
  [("plain", compileProg P [n] (bitTag := bit)),
   ("counted", compileProgRC P [n] bit),
   ("reuse", compileProgRCBR P [n] true true false (bitTag := bit))]

/-- `#emit_tag f t`: the shape of `f` in the program of `t`, without and with the flag. -/
elab "#emit_tag " f:ident t:ident : command => liftTermElabM do
  let n ← realizeGlobalConstNoOverloadWithInfo t
  let g ← realizeGlobalConstNoOverloadWithInfo f
  let (decls, env) ← replayImpure n
  let (m, _) ← closeProgram env decls
  let P := progOfMap m
  let mut lines : List String := []
  for bit in [false, true] do
    for (r, C) in routes P n bit do
      let s := match C with
        | .error e => toString e
        | .ok C => match C.module.funcs.find? (fun (h : MFunc) => h.name == mangle (nameStr g)) with
          | some fn => shape fn ++ (if g == ``U.leb then hot fn else "")
          | none => "no such function"
      lines := lines ++ [s!"{r}, bitTag {bit}: {s}"]
  logInfo ("\n".intercalate lines)

/-- `#emit_tag_print f t`: the text of `f` in the program of `t`, without and with the flag. -/
elab "#emit_tag_print " f:ident t:ident : command => liftTermElabM do
  let n ← realizeGlobalConstNoOverloadWithInfo t
  let g ← realizeGlobalConstNoOverloadWithInfo f
  let (decls, env) ← replayImpure n
  let (m, _) ← closeProgram env decls
  let P := progOfMap m
  let mut lines : List String := []
  for bit in [false, true] do
    for (r, C) in routes P n bit do
      if let .ok C := C then
        let fs := C.module.funcs.filter (·.name == mangle (nameStr g))
        lines := lines ++ [s!"// {r}, bitTag {bit}", ({ funcs := fs } : MModule).print]
  logInfo ("\n".intercalate lines)

/--
info: plain, bitTag false: blocks 14, instructions 36, loads 4, shifts 2, switches 2; one step from ^loop: instructions 25, loads 4, branches 7
counted, bitTag false: blocks 13, instructions 44, loads 4, shifts 2, switches 2; one step from ^entry: instructions 30, loads 4, branches 6
reuse, bitTag false: blocks 43, instructions 134, loads 10, shifts 2, switches 2; one step from ^entry: instructions 52, loads 6, branches 12
plain, bitTag true: blocks 8, instructions 22, loads 2, shifts 0, switches 0; one step from ^loop: instructions 15, loads 2, branches 3
counted, bitTag true: blocks 7, instructions 30, loads 2, shifts 0, switches 0; one step from ^entry: instructions 20, loads 2, branches 2
reuse, bitTag true: blocks 37, instructions 120, loads 8, shifts 0, switches 0; one step from ^entry: instructions 42, loads 4, branches 8
-/
#guard_msgs in
#emit_tag U.leb cmpLt

/-! In the program of `sort` the call of `leb` is no tail call and the borrow inference lets `leb`
borrow both arguments: on the route with reuse the loop has no counts, as in the memory benchmark. -/

/--
info: plain, bitTag false: blocks 14, instructions 36, loads 4, shifts 2, switches 2; one step from ^loop: instructions 25, loads 4, branches 7
counted, bitTag false: blocks 13, instructions 44, loads 4, shifts 2, switches 2; one step from ^entry: instructions 30, loads 4, branches 6
reuse, bitTag false: blocks 14, instructions 36, loads 4, shifts 2, switches 2; one step from ^loop: instructions 25, loads 4, branches 7
plain, bitTag true: blocks 8, instructions 22, loads 2, shifts 0, switches 0; one step from ^loop: instructions 15, loads 2, branches 3
counted, bitTag true: blocks 7, instructions 30, loads 2, shifts 0, switches 0; one step from ^entry: instructions 20, loads 2, branches 2
reuse, bitTag true: blocks 8, instructions 22, loads 2, shifts 0, switches 0; one step from ^loop: instructions 15, loads 2, branches 3
-/
#guard_msgs in
#emit_tag U.leb sorted

#emit_tag ins sorted
#emit_tag T3.size size3
#emit_tag T3.isA isA3
#emit_tag E2.val eL

/-! ## The runs in VeIR's interpreter -/

/--
info: cmpLt: agree: 1
cmpGt: agree: 0
cmpEq: agree: 1
cmpZ: agree: 1
sorted: agree: (List.cons PureVeirTest.EmitTag.U.z (List.cons (PureVeirTest.EmitTag.U.s PureVei …
size3: agree: (PureVeirTest.EmitTag.U.s (PureVeirTest.EmitTag.U.s (PureVeirTest.EmitTag.U.s (P …
isA1: agree: 1
isA2: agree: 0
isA3: agree: 0
eL: agree: (PureVeirTest.EmitTag.U.s (PureVeirTest.EmitTag.U.s PureVeirTest.EmitTag.U.z))
eR: agree: (PureVeirTest.EmitTag.U.s (PureVeirTest.EmitTag.U.s (PureVeirTest.EmitTag.U.s Pu …
eN: agree: PureVeirTest.EmitTag.U.z
optS: agree: (PureVeirTest.EmitTag.U.s (PureVeirTest.EmitTag.U.s (PureVeirTest.EmitTag.U.s Pu …
total 13: agree 13
-/
#guard_msgs in
#veir_check cmpLt cmpGt cmpEq cmpZ sorted size3 isA1 isA2 isA3 eL eR eN optS

/--
info: cmpLt: agree: 1 [live 0/11, reach 0]
cmpGt: agree: 0 [live 0/11, reach 0]
cmpEq: agree: 1 [live 0/16, reach 0]
cmpZ: agree: 1 [live 0/0, reach 0]
sorted: agree: (List.cons PureVeirTest.EmitTag.U.z (List.cons (PureVeirTest … [live 18/36, reach 18]
size3: agree: (PureVeirTest.EmitTag.U.s (PureVeirTest.EmitTag.U.s (PureVei … [live 6/12, reach 6]
isA1: agree: 1 [live 0/0, reach 0]
isA2: agree: 0 [live 0/0, reach 0]
isA3: agree: 0 [live 0/1, reach 0]
eL: agree: (PureVeirTest.EmitTag.U.s (PureVeirTest.EmitTag.U.s PureVeir … [live 2/3, reach 2]
eR: agree: (PureVeirTest.EmitTag.U.s (PureVeirTest.EmitTag.U.s (PureVei … [live 3/4, reach 3]
eN: agree: PureVeirTest.EmitTag.U.z [live 0/0, reach 0]
optS: agree: (PureVeirTest.EmitTag.U.s (PureVeirTest.EmitTag.U.s (PureVei … [live 3/5, reach 3]
total 13: agree 13
-/
#guard_msgs in
#veir_check_rc cmpLt cmpGt cmpEq cmpZ sorted size3 isA1 isA2 isA3 eL eR eN optS

/-! The same values, and in the counted route the same numbers of cells, with the flag. -/

/--
info: cmpLt: agree: 1
cmpGt: agree: 0
cmpEq: agree: 1
cmpZ: agree: 1
sorted: agree: (List.cons PureVeirTest.EmitTag.U.z (List.cons (PureVeirTest.EmitTag.U.s PureVei …
size3: agree: (PureVeirTest.EmitTag.U.s (PureVeirTest.EmitTag.U.s (PureVeirTest.EmitTag.U.s (P …
isA1: agree: 1
isA2: agree: 0
isA3: agree: 0
eL: agree: (PureVeirTest.EmitTag.U.s (PureVeirTest.EmitTag.U.s PureVeirTest.EmitTag.U.z))
eR: agree: (PureVeirTest.EmitTag.U.s (PureVeirTest.EmitTag.U.s (PureVeirTest.EmitTag.U.s Pu …
eN: agree: PureVeirTest.EmitTag.U.z
optS: agree: (PureVeirTest.EmitTag.U.s (PureVeirTest.EmitTag.U.s (PureVeirTest.EmitTag.U.s Pu …
total 13: agree 13
-/
#guard_msgs in
set_option veirCheck.bitTag true in
#veir_check cmpLt cmpGt cmpEq cmpZ sorted size3 isA1 isA2 isA3 eL eR eN optS

/--
info: cmpLt: agree: 1 [live 0/11, reach 0]
cmpGt: agree: 0 [live 0/11, reach 0]
cmpEq: agree: 1 [live 0/16, reach 0]
cmpZ: agree: 1 [live 0/0, reach 0]
sorted: agree: (List.cons PureVeirTest.EmitTag.U.z (List.cons (PureVeirTest … [live 18/36, reach 18]
size3: agree: (PureVeirTest.EmitTag.U.s (PureVeirTest.EmitTag.U.s (PureVei … [live 6/12, reach 6]
isA1: agree: 1 [live 0/0, reach 0]
isA2: agree: 0 [live 0/0, reach 0]
isA3: agree: 0 [live 0/1, reach 0]
eL: agree: (PureVeirTest.EmitTag.U.s (PureVeirTest.EmitTag.U.s PureVeir … [live 2/3, reach 2]
eR: agree: (PureVeirTest.EmitTag.U.s (PureVeirTest.EmitTag.U.s (PureVei … [live 3/4, reach 3]
eN: agree: PureVeirTest.EmitTag.U.z [live 0/0, reach 0]
optS: agree: (PureVeirTest.EmitTag.U.s (PureVeirTest.EmitTag.U.s (PureVei … [live 3/5, reach 3]
total 13: agree 13
-/
#guard_msgs in
set_option veirCheck.bitTag true in
#veir_check_rc cmpLt cmpGt cmpEq cmpZ sorted size3 isA1 isA2 isA3 eL eR eN optS

end PureVeirTest.EmitTag
