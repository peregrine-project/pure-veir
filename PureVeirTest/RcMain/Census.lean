import PureVeirTest.RcMain.FibProg
import PureVeir.Proof.RcMain.ErasedP

/-!
# Coverage of the proved counted fragment on the λpure dumps

Reads `perf/reuse-alloc/out/suite/*.k.is.lpure` (dumps of the K front, not in this repository, with
specialisation; **not** the output of `compileK4E`), restricts each program to the declarations
reachable from `passB.main`, and runs `rcFragB` (`ProgCheckP.lean`), `compB` and `rcLinkB` on it.
For a program outside, it prints the first obstacle of each kind.

`raw`: the dump as it is. `subD`: after the pass of `ErasedP.lean` that binds the erased argument
(`callDecl_subD`: no result changes); `domain`: the program is in the pass's domain (`okD`).
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain

namespace PureVeirTest.RcMain.Census

def toName (s : String) : Name :=
  (s.splitOn ".").foldl (fun n c => match c.toNat? with
    | some k => Name.mkNum n k | none => Name.mkStr n c) .anonymous
def fv (s : String) : FVarId := ⟨Name.mkSimple s⟩
def arg (s : String) : Arg .impure := if s == "◾" then .erased else .fvar (fv s)
def words (s : String) : List String := (s.splitOn " ").filter (· ≠ "")
def tyOf (s : String) : Lean.Expr := .const (toName s) []

/-- `C.c1[1;2,0,0]`. -/
def ctorOf (s : String) : Except String CtorInfo := do
  let [n, r] := s.splitOn "[" | throw s!"ctor {s}"
  let ns := ((r.replace "]" "").replace ";" ",").splitOn ","
  let [a, b, c, d] := ns.filterMap String.toNat? | throw s!"ctor {s}"
  return { name := toName n, cidx := a, size := b, usize := c, ssize := d }

def valueOf (s : String) : Except String (LetValue .impure) := do
  match words s with
  | ["◾"] => return .erased
  | ["lit", n] => match n.toNat? with
    | some k => return .lit (.nat k) | none => throw s!"lit {n}"
  | "ctor" :: c :: as => return .ctor (← ctorOf c) (as.map arg).toArray
  | "pap" :: f :: as => return .pap (toName f) (as.map arg).toArray
  | "ap" :: f :: as => return .fvar (fv f) (as.map arg).toArray
  | [p, x] =>
    match ((p.replace "proj[" "").replace "]" "").toNat? with
    | some i => return .oproj i (fv x)
    | none => return .fap (toName p) #[arg x]
  | f :: as => return .fap (toName f) (as.map arg).toArray
  | [] => throw "empty value"

def paramsOf (s : String) : List (Param .impure) :=
  let s := (((s.replace "[" "").replace "]" "").replace "(" "").replace ")" ""
  (s.splitOn ",").filterMap fun p => match words p with
    | x :: _ => some { fvarId := fv x, binderName := `x, type := tobj, borrow := false }
    | [] => none

abbrev Ls := List (Nat × String)

mutual
partial def code : Ls → Except String (Code .impure × Ls)
  | [] => throw "end of file"
  | (i, l) :: ls => do
    if l.startsWith "let " then
      let [h, r] := l.splitOn " := " | throw s!"let {l}"
      let ["let", x, ":", t] := words h | throw s!"let {l}"
      let v ← valueOf (r.dropEnd 1).toString
      let (k, ls) ← code ls
      return (.let { fvarId := fv x, binderName := `v, type := tyOf t, value := v } k, ls)
    else if l.startsWith "jp " then
      let _ :: j :: ps := words (l.replace ":=" "") | throw s!"jp {l}"
      let (b, ls) ← code ls
      let (k, ls) ← code ls
      return (.jp (.mk (fv j) `j (paramsOf (" ".intercalate ps)).toArray tobj b) k, ls)
    else if l.startsWith "return " then return (.return (fv ((l.drop 7).toString)), ls)
    else if l.startsWith "jmp " then
      let _ :: j :: as := words l | throw s!"jmp {l}"
      return (.jmp (fv j) (as.map arg).toArray, ls)
    else if l.startsWith "cases " then
      let _ :: x :: _ := words l | throw s!"cases {l}"
      let (as, ls) ← alts i ls
      return (.cases (.mk `T tobj (fv x) as.toArray), ls)
    else throw s!"line {l}"
partial def alts (i : Nat) : Ls → Except String (List (Alt .impure) × Ls)
  | (j, l) :: ls =>
    if i == j && l.startsWith "| " then do
      let _ :: c :: _ := words l | throw s!"alt {l}"
      let ci ← ctorOf c
      let (b, ls) ← code ls
      let (as, ls) ← alts i ls
      return (.ctorAlt ci b rfl :: as, ls)
    else return ([], (j, l) :: ls)
  | [] => return ([], [])
end

partial def decls : Ls → Except String (List (Decl .impure))
  | [] => return []
  | (_, l) :: ls => do
    let [h, r] := l.splitOn " [" | throw s!"def {l}"
    let ["def", f] := words h | throw s!"def {l}"
    let [ps, _] := r.splitOn "] : " | throw s!"def {l}"
    let (b, ls) ← code ls
    return { decl (toName f) [] b with params := (paramsOf ps).toArray } :: (← decls ls)

def lines (s : String) : Ls :=
  (s.splitOn "\n").filterMap fun l =>
    let t := l.trimAsciiStart.toString
    if t.isEmpty then none else some (l.length - t.length, t.trimAsciiEnd.toString)

partial def vals : Code .impure → List (LetValue .impure)
  | .let d k => d.value :: vals k
  | .jp d k => vals d.value ++ vals k
  | .cases cs => cs.alts.toList.flatMap fun a => vals a.getCode
  | _ => []

def refsOf (d : Decl .impure) : List Name := match d.value with
  | .code b => (vals b).filterMap fun
    | .fap f _ _ => some f | .pap f _ _ => some f | _ => none
  | _ => []

partial def reach (ds : List (Decl .impure)) : List Name → List Name → List Name
  | [], done => done
  | f :: fs, done => if done.contains f then reach ds fs done else
    match ds.find? (·.name == f) with
    | some d => reach ds (refsOf d ++ fs) (f :: done)
    | none => reach ds fs done

def isE (as : Array (Arg .impure)) : Bool := as.any fun | .erased => true | _ => false

/-- The kind of the obstacle at a value outside the fragment. -/
def kind (P : IProg) : LetValue .impure → String
  | .fap f as => if isE as then "erased argument" else
      if (P.decl? f).isSome then "call" else s!"builtin {f}"
  | .pap g as => if isE as then "erased argument" else
      if (P.decl? g).isSome then "pap" else s!"pap of builtin {g}"
  | .ctor c as => if isE as then "erased argument" else s!"ctor {c.name}"
  | .fvar _ as => if isE as then "erased argument" else s!"application to {as.size} arguments"
  | .lit _ => "literal" | .oproj .. => "projection" | _ => "other"

/-- The obstacles of a body, first first. -/
partial def why (P : IProg) (io : FVarId → Bool) (pf : Name → Option (List Bool)) (Cs Bs : List Name) :
    TEnv → Code .impure → List String
  | Γ, .let d k => match letT P pf Cs Bs Γ d.value with
    | some t => why P io pf Cs Bs ((d.fvarId, t) :: Γ) k
    | none => kind P d.value :: why P io pf Cs Bs ((d.fvarId, .obj) :: Γ) k
  | Γ, .jp d k => why P io pf Cs Bs (tParams Γ (jpParams d)) d.value ++ why P io pf Cs Bs Γ k
  | Γ, .cases cs => cs.alts.toList.flatMap fun a => why P io pf Cs Bs Γ a.getCode
  | _, .jmp _ as => if isE as then ["erased argument"] else []
  | _, .return _ => []
  | _, _ => ["other code"]

def uniq (l : List String) : List String := l.foldl (fun a s => if a.contains s then a else a ++ [s]) []

def mainNm : Name := `passB.main

/-- Test one program: declarations reachable, inside, the obstacles, the check, the emitter. -/
def test (ds : List (Decl .impure)) : String :=
  let r := reach ds [mainNm] []
  let ds := ds.filter fun d => r.contains d.name
  let P := progC ds
  let vs := ds.flatMap fun d => match d.value with | .code b => vals b | _ => []
  let Cs := (vs.filterMap fun | .pap f _ _ => some f | _ => none).eraseDups
  let used := (vs.filterMap fun | .fap f _ _ => some f | _ => none).eraseDups.filter fun f =>
    (P.decl? f).isNone
  let Bs := used.filter (natPrimsC.contains ·)
  let per := ds.map fun d => match d.value with
    | .code b =>
      let C := RC.declCtx P d true
      (declC P Cs Bs d,
        why (RC.rcProg P true) C.isObj (RC.paramFlags P) Cs Bs (tParams [] (declParams d)) b ++
        (if hasSelfTail d.name (altTail C (declParams d) b) then ["self tail call"] else []))
    | _ => (false, ["extern"])
  let inn := (per.filter (·.1)).length
  let ok := rcFragB ds Cs Bs
  let em := if ok then s!" emitter {compB ds} linked {rcLinkB ds mainNm Cs Bs}" else ""
  let slow := if used.contains ``Nat.pow || used.contains ``Nat.shiftLeft then
    " [uses Nat.pow/shiftLeft]" else ""
  s!"{inn}/{ds.length} closures {Cs.length} check {ok}{em}{slow} {uniq (per.flatMap (·.2))}"

def suite : List String := ["unit", "demo0", "demo1", "demo1_tc", "demo2", "demo2_r", "demo2b", "cube",
  "list_sum_foldl", "list_sum_foldr", "list_sum_rev", "triangle_foldl", "triangle_acc", "triangle_rec",
  "P1Arith", "P1BinaryTrees", "P1Quicksort", "P1Sieve", "P1Fannkuch", "binarytrees", "binarytrees_r",
  "boolc", "const_fold", "even", "iflazy", "rbmap_beans", "rbmap_beans_r", "rbmap_mono", "rbmap_raw",
  "rbmap_std"]

/-- The dump of the program `p`. The package is checked out inside the repository with the dumps, or next to it;
in any other place, the file `.lake/dumps` holds the path of the repository. -/
def readDump (p : String) : IO String := do
  let f := s!"perf/reuse-alloc/out/suite/{p}.k.is.lpure"
  let here : System.FilePath := ".lake/dumps"
  if ← here.pathExists then
    return ← IO.FS.readFile s!"{(← IO.FS.readFile here).trimAscii}/{f}"
  let a : System.FilePath := "../../../" ++ f
  if ← a.pathExists then IO.FS.readFile a else IO.FS.readFile ("../../../lean-to-lambdabox/" ++ f)

def run (p : String) : IO Unit := do
  let s ← readDump p
  match decls (lines s) with
  | .error e => IO.println s!"{p}: parse error: {e}"
  | .ok ds =>
    let e : FVarId := ⟨`rcErased⟩
    IO.println s!"{p}\n  raw : {test ds}\n  subD: domain {ds.all (okD e)} {test (ds.map (subD e))}"

#eval suite.forM run

end PureVeirTest.RcMain.Census
