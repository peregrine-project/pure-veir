module

public import PureVeir.Compiler.RCFast
import all PureVeir.Compiler.RCReuse
import all PureVeir.Compiler.RCFast

/-!
# The emitters with the fast counting passes

`compileProgRCF`, `compileProgRCNExtF`, `compileProgRCBF`, `compileProgRCBRF`: the emitters
`compileProgRC`, `compileProgRCNExt`, `compileProgRCB`, `compileProgRCBR` with the passes of `RCFast.lean`
and with the program after each pass computed once (`memoP`). Each is proved equal to its original,
as a function, and the equation is a `csimp` rule: **in a module that imports this one, compiled code
that names the original runs the fast one**, and every theorem about the original applies to it. Code
compiled in a module that does not import this one is not affected.
-/

@[expose] public section

namespace PureVeir.Compiler.RCB

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Compiler.RC

/-- `rrProg` with `rrCodeF`, each declaration computed once. -/
def rrProgF (P : IProg) (roots : List Name) (chk : Bool := false) (rrd : RMode := false) :
    IProg × List (Nat × Option Nat) :=
  let fs := reach P roots
  let tr (d : Decl .impure) : Decl .impure :=
    match d.value with
    | .code b => { d with value := .code (rrCodeF chk (declCtx P d).isObj (fun _ => []) rrd b) }
    | .extern _ => d
  let dec1 (f : Name) : Option (Decl .impure) :=
    (P.decl? f).map fun d => if fs.contains f then tr d else d
  let P1 : IProg := memoP { P with decl? := dec1 } fs
  let shapes := (fs.flatMap fun f => match bodyOf P1 f with
    | some (_, b) => rrShapes b
    | none => []).eraseDups
  let extra := shapes.map fun
    | (n, none) => if chk then ctorDeclRR (resetTName n) (tokenCI n) n else rrDecl (resetName n) 1
    | (n, some t) =>
      if chk || rrd.d then ctorDeclRR (reuseName t n) (reuseCI t n) n
      else rrDecl (reuseName t n) (n + 1)
  let dec2 (f : Name) : Option (Decl .impure) :=
    match P1.decl? f with
    | some d => some d
    | none => extra.find? (·.name == f)
  ({ P with decl? := dec2 }, shapes)

/-- **`rrProgF` is `rrProg`.** -/
theorem rrProgF_eq (P : IProg) (roots : List Name) (chk : Bool) (rrd : RMode) :
    rrProgF P roots chk rrd = rrProg P roots chk rrd := by
  have h : ∀ (io : FVarId → Bool) (c : Code .impure),
      rrCodeF chk io (fun _ => []) rrd c = rrCode chk io (fun _ => []) rrd c :=
    fun io c => rrCodeF_eq chk io rrd c fun _ _ => Iff.rfl
  unfold rrProgF rrProg
  simp only [memoP_eq, h]
  rfl

/-- `rmProg`, each declaration computed once. -/
def rmProgF (P : IProg) (fs : List Name) : IProg × List (Nat × Nat) :=
  let tr (d : Decl .impure) : Decl .impure :=
    match d.value with
    | .code b => { d with value := .code (rmCode [] b) }
    | .extern _ => d
  let dec1 (f : Name) : Option (Decl .impure) :=
    (P.decl? f).map fun d => if fs.contains f then tr d else d
  let P1 : IProg := memoP { P with decl? := dec1 } fs
  let shapes := (fs.flatMap fun f => match bodyOf P1 f with
    | some (_, b) => rmShapes b
    | none => []).eraseDups
  let extra := shapes.map fun (n, M) => rrDecl (resetMName n M) 1
  let dec2 (f : Name) : Option (Decl .impure) :=
    match P1.decl? f with
    | some d => some d
    | none => extra.find? (·.name == f)
  ({ P with decl? := dec2 }, shapes)

/-- **`rmProgF` is `rmProg`.** -/
theorem rmProgF_eq (P : IProg) (fs : List Name) : rmProgF P fs = rmProg P fs := by
  unfold rmProgF rmProg
  simp only [memoP_eq]
  rfl

@[csimp] theorem rrProg_csimp : @rrProg = @rrProgF := by
  funext P roots chk rrd; exact (rrProgF_eq P roots chk rrd).symm

@[csimp] theorem rmProg_csimp : @rmProg = @rmProgF := by
  funext P fs; exact (rmProgF_eq P fs).symm

@[csimp] theorem rcDeclB_csimp : @rcDeclB = @rcDeclBF := by
  funext P S d init projB; exact (rcDeclBF_eq P S d init projB).symm

@[csimp] theorem rcProgB_csimp : @rcProgB = @rcProgBF := by
  funext P S init projB; exact (rcProgBF_eq P S init projB).symm

end PureVeir.Compiler.RCB

namespace PureVeir.Compiler.RC

@[csimp] theorem rcDecl_csimp : @rcDecl = @rcDeclF := by
  funext P d init; exact (rcDeclF_eq P d init).symm

@[csimp] theorem rcProg_csimp : @rcProg = @rcProgF := by
  funext P init; exact (rcProgF_eq P init).symm

end PureVeir.Compiler.RC

namespace PureVeir.Compiler

open Lean Lean.Compiler.LCNF PureVeir.Impure
open RC (memoP memoP_eq rcProgF rcProgF_eq)

/-- `compileProgRC` with the fast pass, each declaration counted once. -/
def compileProgRCF (P : IProg) (roots : List Name) (bitTag : Bool := false) :
    Except CompileError Compiled := do
  let C ← compileProg (memoP (rcProgF P true) (RCB.reach P roots)) roots false (bitTag := bitTag)
  let m := C.module
  let apply ← applyFnRC P
  let funcs := m.funcs.map fun f => if f.name == "pg_apply_1" then apply else f
  return { C with module := { funcs := funcs ++ [← incFn P, ← decFn P, freeExtern] } }

/-- **`compileProgRCF` is `compileProgRC`.** -/
theorem compileProgRCF_eq (P : IProg) (roots : List Name) (bitTag : Bool) :
    compileProgRCF P roots bitTag = compileProgRC P roots bitTag := by
  unfold compileProgRCF compileProgRC; rw [memoP_eq, rcProgF_eq]

/-- `compileProgRCNExt` with the fast pass, each declaration counted once. -/
def compileProgRCNExtF (P : IProg) (roots : List Name) : Except CompileError Compiled := do
  let C ← compileProg (memoP (rcProgF P true) (RCB.reach P roots)) roots false
  let m := C.module
  let apply ← applyFnRC P
  let funcs := m.funcs.map fun f => if f.name == "pg_apply_1" then apply else f
  return { C with module := { funcs := funcs ++ [← incFn P, ← decFnN P, freeExtern, freeBigExtern] } }

/-- **`compileProgRCNExtF` is `compileProgRCNExt`.** -/
theorem compileProgRCNExtF_eq (P : IProg) (roots : List Name) :
    compileProgRCNExtF P roots = compileProgRCNExt P roots := by
  unfold compileProgRCNExtF compileProgRCNExt; rw [memoP_eq, rcProgF_eq]

/-- `compileProgRCB` with the fast pass, each declaration counted once. -/
def compileProgRCBF (P : IProg) (roots : List Name) (projB : Bool := true) (bitTag : Bool := false) :
    Except CompileError Compiled := do
  let S := RCB.inferBorrow P roots projB
  let C ← compileProg (memoP (RCB.rcProgBF P S true projB) (RCB.reach P roots)) roots false
    (bitTag := bitTag)
  let m := C.module
  let apply ← applyFnRC P
  let funcs := m.funcs.map fun f => if f.name == "pg_apply_1" then apply else f
  let funcs := funcs ++ [← incFn P, ← decFnN P, freeExtern, freeBigExtern]
  return { C with module := { funcs := funcs.map inlineDec } }

/-- **`compileProgRCBF` is `compileProgRCB`.** -/
theorem compileProgRCBF_eq (P : IProg) (roots : List Name) (projB bitTag : Bool) :
    compileProgRCBF P roots projB bitTag = compileProgRCB P roots projB bitTag := by
  unfold compileProgRCBF compileProgRCB; simp only [memoP_eq, RCB.rcProgBF_eq]

/-- `compileProgRCBR` with the fast passes, each declaration computed once per pass. -/
def compileProgRCBRF (P : IProg) (roots : List Name) (rr alloc count : Bool) (projB : Bool := true)
    (mask : Bool := true) (chk : Bool := false) (rrd : RCB.RMode := false) (bitTag : Bool := false)
    (tail : Bool := false) :
    Except CompileError Compiled := do
  let chk := chk && !count
  let rrd : RCB.RMode := { rrd with d := rrd.d && !count && !chk }
  let (P1, shapes) := if rr then RCB.rrProgF P roots chk rrd else (P, [])
  let keep := shapes.map fun
    | (n, none) => if chk then RCB.resetTName n else RCB.resetName n
    | (n, some t) => RCB.reuseName t n
  let S := RCB.inferBorrow P1 (roots ++ keep) projB
  let P2 := memoP (RCB.rcProgBF P1 S true projB) (RCB.reach P1 (roots ++ keep))
  let (P3, mshapes) :=
    if rr && mask && !chk && !rrd.d then RCB.rmProgF P2 (RCB.reach P1 (roots ++ keep)) else (P2, [])
  let C ← compileProg (if tail then RCB.tailProg P3 else P3) roots false (bitTag := bitTag)
  let m := C.module
  let apply ← applyFnRC P1
  let mut mine : List MFunc := []
  for sh in shapes do
    match sh with
    | (n, none) => mine := (← if chk then resetFnT P1 n else resetFn P1 n) :: mine
    | (n, some t) =>
      mine := (← if rrd.d then reuseFnD P1 t n else if chk then reuseFnC P1 t n
        else reuseFn P1 t n count) :: mine
  for (n, M) in mshapes do
    mine := (← resetMFn P1 n M) :: mine
  let funcs := m.funcs.map fun f =>
    if f.name == "pg_apply_1" then apply
    else match mine.find? (·.name == f.name) with
      | some g => g
      | none => f
  let funcs := funcs ++ [← incFn P1, ← decFnN P1, freeExtern, freeBigExtern] ++
    (if count && rr then [cntReuseExtern] else [])
  let funcs := if count then funcs.map countCalls ++ cntExterns
    else if alloc then funcs.map (fun f => inlineAlloc (inlineDec f)) else funcs.map inlineDec
  return { C with module := { funcs } }

/-- **`compileProgRCBRF` is `compileProgRCBR`.** -/
theorem compileProgRCBRF_eq (P : IProg) (roots : List Name)
    (rr alloc count projB mask chk : Bool) (rrd : RCB.RMode) (bitTag tail : Bool) :
    compileProgRCBRF P roots rr alloc count projB mask chk rrd bitTag tail =
      compileProgRCBR P roots rr alloc count projB mask chk rrd bitTag tail := by
  unfold compileProgRCBRF compileProgRCBR
  simp only [memoP_eq, RCB.rcProgBF_eq, RCB.rrProgF_eq, RCB.rmProgF_eq]
  rfl

/-! ## The rules for compiled code -/

@[csimp] theorem compileProgRC_csimp : @compileProgRC = @compileProgRCF := by
  funext P roots bitTag; exact (compileProgRCF_eq P roots bitTag).symm

@[csimp] theorem compileProgRCNExt_csimp : @compileProgRCNExt = @compileProgRCNExtF := by
  funext P roots; exact (compileProgRCNExtF_eq P roots).symm

@[csimp] theorem compileProgRCB_csimp : @compileProgRCB = @compileProgRCBF := by
  funext P roots projB bitTag; exact (compileProgRCBF_eq P roots projB bitTag).symm

@[csimp] theorem compileProgRCBR_csimp : @compileProgRCBR = @compileProgRCBRF := by
  funext P roots rr alloc count projB mask chk rrd bitTag tail
  exact (compileProgRCBRF_eq P roots rr alloc count projB mask chk rrd bitTag tail).symm

/-- `compileProgRCBA`, compiled with the rules above. -/
def compileProgRCBAF (P : IProg) (roots : List Name) (projB : Bool := true) :
    Except CompileError Compiled := do
  let C ← compileProgRCB P roots projB
  return { C with module := { funcs := C.module.funcs.map inlineAlloc } }

@[csimp] theorem compileProgRCBA_csimp : @compileProgRCBA = @compileProgRCBAF := rfl

end PureVeir.Compiler
