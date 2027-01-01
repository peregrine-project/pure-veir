import PureVeirTest.RcMain.FibProg
import PureVeir.Proof.RcRlink.FrontS
import PureVeir.Proof.ArrFront.EmitA
import PureVeir.Proof.ArrFront.Src

/-!
# Typed λpure programs by the grammar, and which part of a check refuses them

`prog seed`: a program of some functions with random signatures over numbers, lists, pairs, trees, options, lists of lists and
functions `Nat → Nat`, and a main function. Each production of the grammar of λpure has a case in `code`: a `let` with a
literal, an erased value, a builtin, a constructor, a projection, a call, a partial application and an application; a `cases`
on an object (with and without a default) and on the result of a comparison; a join point; a jump; a return. Variables may stay unused, and
functions may be recursive. A program is typed by construction. It need not terminate: the checks do not run it.

`why K ds root`: the names of the parts of the checks that refuse the program, for the kind `K` of the emitter.
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain
open PureVeir.Proof.RcRlink PureVeirTest.RcMain

namespace PureVeirTest.Gate

/-! ## Types -/

inductive Ty | nat | lst | pair | tree | opt | lls | fn | arr | byt
  deriving DecidableEq, Repr, Inhabited

def Ty.all : List Ty := [.nat, .lst, .pair, .tree, .opt, .lls, .fn]
/-- With arrays of lists and byte arrays. -/
def Ty.allA : List Ty := Ty.all ++ [.arr, .byt]

/-- The types of the fields of each constructor. -/
def Ty.ctors : Ty → List (List Ty)
  | .lst => [[], [.nat, .lst]]
  | .pair => [[.nat, .lst]]
  | .tree => [[], [.tree, .nat, .tree]]
  | .opt => [[], [.lst]]
  | .lls => [[], [.lst, .lls]]
  | .nat | .fn | .arr | .byt => []

def Ty.info (t : Ty) (c : Nat) : CtorInfo :=
  { name := .mkNum (.mkSimple (reprStr t)) c, cidx := c, size := (t.ctors[c]?.getD []).length, usize := 0, ssize := 0 }

/-! ## The generator -/

structure Fn where
  name : Name
  ps : List Ty
  res : Ty
  deriving Inhabited

structure G where
  s : Nat
  next : Nat := 0
  /-- The types of the program. -/
  tys : List Ty := Ty.all

abbrev M := StateM G
def types : M (List Ty) := return (← get).tys
def arrays : M Bool := return (← types).contains .arr

def rnd (n : Nat) : M Nat := modifyGet fun g =>
  let s := (g.s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64
  (s / 2 ^ 33 % n, { g with s := s })
def fresh : M Nat := modifyGet fun g => (g.next, { g with next := g.next + 1 })
def pickL {α : Type} [Inhabited α] (l : List α) : M α := do return l[← rnd l.length]?.getD default

abbrev Env := List (Nat × Ty)
/-- The `let`s of a block, last first. -/
abbrev Lets := List (LetDecl .impure)
def Lets.wrap (l : Lets) (k : Code .impure) : Code .impure := l.foldl (fun k d => .let d k) k

def fvs (xs : List Nat) : Array (Arg .impure) := (xs.map fun x => .fvar (v x)).toArray

/-- A variable of the type `t`: one of the environment, or a new value. -/
def value (fs : List Fn) : Nat → Env → Ty → Lets → M (Nat × Lets)
  | 0, _, _, ls => do let x ← fresh; return (x, lt x .erased :: ls)
  | n + 1, env, t, ls => do
    let have_ := env.filter (·.2 == t)
    if !have_.isEmpty && (← rnd 4) != 0 then return ((← pickL (have_.take 4)).1, ls)
    match t with
    | .nat => do let x ← fresh; return (x, lt x (nat (← rnd 9)) :: ls)
    | .fn => do
      let f ← pickL (fs.filter fun f => f.res == .nat && f.ps.getLast? == some .nat)
      let (as, ls) ← args n env f.ps.dropLast ls
      let x ← fresh; return (x, lt x (.pap f.name (fvs as)) :: ls)
    | .arr => do
      let (c, ls) ← value fs n env .nat ls; let x ← fresh
      return (x, lt x (.fap ``Array.mkEmpty #[.erased, .fvar (v c)]) :: ls)
    | .byt => do
      let (c, ls) ← value fs n env .nat ls; let x ← fresh
      return (x, lt x (.fap ``ByteArray.emptyWithCapacity (fvs [c])) :: ls)
    | t => do
      let c ← if n < 2 then pure 0 else rnd t.ctors.length
      let (as, ls) ← args n env (t.ctors[c]?.getD []) ls
      let x ← fresh; return (x, lt x (.ctor (t.info c) (fvs as)) :: ls)
where
  args (n : Nat) (env : Env) : List Ty → Lets → M (List Nat × Lets)
  | [], ls => return ([], ls)
  | t :: ts, ls => do
    let (x, ls) ← value fs n env t ls
    let (xs, ls) ← args n env ts ls
    return (x :: xs, ls)

def Alts (t : Ty) (cs : List (Option Nat × Code .impure)) : Array (Alt .impure) :=
  (cs.map fun (c, k) => match c with | some c => .ctorAlt (t.info c) k rfl | none => .default k).toArray

/-- An operation on arrays: its name, whether its first argument is an erased type, the types of its arguments (`none`: an
    erased proof) and of its result. -/
def arrOps : List (Name × Bool × List (Option Ty) × Ty) :=
  [(``Array.size, true, [some .arr], .nat), (``Array.getInternal, true, [some .arr, some .nat, none], .lst),
   (``Array.get!Internal, true, [some .lst, some .arr, some .nat], .lst),
   (``Array.set, true, [some .arr, some .nat, some .lst, none], .arr), (``Array.set!, true, [some .arr, some .nat, some .lst], .arr),
   (``Array.push, true, [some .arr, some .lst], .arr), (``Array.push, true, [some .arr, some .lst], .arr),
   (``Array.pop, true, [some .arr], .arr), (``Array.replicate, true, [some .nat, some .lst], .arr),
   (``Array.emptyWithCapacity, true, [some .nat], .arr),
   (``ByteArray.size, false, [some .byt], .nat), (``ByteArray.get!, false, [some .byt, some .nat], .nat),
   (``ByteArray.set!, false, [some .byt, some .nat, some .nat], .byt), (``ByteArray.push, false, [some .byt, some .nat], .byt),
   (``ByteArray.append, false, [some .byt, some .byt], .byt), (``ByteArray.extract, false, [some .byt, some .nat, some .nat], .byt)]

def arrCall (fs : List Fn) (env : Env) : M (Nat × Ty × Lets) := do
  let (f, er, ps, r) ← pickL arrOps
  let mut ls : Lets := []; let mut as : Array (Arg .impure) := if er then #[.erased] else #[]
  for p in ps do
    match p with
    | some t => let (a, ls') ← value fs 3 env t ls; ls := ls'; as := as.push (.fvar (v a))
    | none => as := as.push .erased
  let x ← fresh
  return (x, r, lt x (.fap f as) :: ls)

/-- Code with the result `res`; `js`: the join points in scope. -/
def code (fs : List Fn) (res : Ty) : Nat → Env → List (Nat × List Ty) → M (Code .impure)
  | 0, env, js => leaf env js
  | n + 1, env, js => do
    if ← arrays then
      if (← rnd 4) = 0 then
        let (x, t, ls) ← arrCall fs env
        return ls.wrap (← code fs res n ((x, t) :: env) js)
    match ← rnd 16 with
    | 0 => let (a, ls) ← value fs 4 env .nat []; let (b, ls) ← value fs 4 env .nat ls; let x ← fresh
           let f ← pickL [``Nat.add, ``Nat.sub, ``Nat.mul]
           return ls.wrap (.let (lt x (app2 f a b)) (← code fs res n ((x, .nat) :: env) js))
    | 1 | 2 => let t ← pickL (← types); let (x, ls) ← value fs 4 env t []
               return ls.wrap (← code fs res n ((x, t) :: env) js)
    | 3 | 4 => let f ← pickL fs; let (as, ls) ← value.args fs 3 env f.ps []; let x ← fresh
               return ls.wrap (.let (lt x (.fap f.name (fvs as))) (← code fs res n ((x, f.res) :: env) js))
    | 5 => let (h, ls) ← value fs 4 env .fn []; let (a, ls) ← value fs 4 env .nat ls; let x ← fresh
           return ls.wrap (.let (lt x (.fvar (v h) (fvs [a]))) (← code fs res n ((x, .nat) :: env) js))
    | 6 | 7 =>
      let j ← fresh
      let mut ps := []
      for _ in List.range (← pickL [0, 1, 1, 1, 2]) do ps := (← fresh, ← pickL (res :: (← types))) :: ps
      let b ← code fs res (n / 2) (ps ++ env) js
      let k ← code fs res n env ((j, ps.map (·.2)) :: js)
      return if usesJ (v j) k then .jp (.mk (v j) `j (ps.map fun p => par p.1).toArray tobj b) k else k
    | 8 =>
      let (a, ls) ← value fs 4 env .nat []; let (b, ls) ← value fs 4 env .nat ls; let x ← fresh
      let f ← pickL [``Nat.beq, ``Nat.decLt, ``Nat.decEq]
      return ls.wrap (.let (lt x (app2 f a b) u8) (ite' x (← code fs res n env js) (← code fs res n env js)))
    | 9 =>
      let ps := env.filter fun q => q.2 == .pair
      if ps.isEmpty then leaf env js else
        let (x, _) ← pickL ps; let i ← rnd 2; let z ← fresh
        return .let (lt z (.oproj i (v x))) (← code fs res n ((z, if i = 0 then .nat else .lst) :: env) js)
    | 10 => if (← rnd 3) = 0 then leaf env js else code fs res n env js
    | 14 | 15 => -- a polymorphic function at a type of the program
      let t ← pickL (← types); let (a, ls) ← value fs 4 env t []; let (b, ls) ← value fs 4 env t ls
      let (c, ls) ← value fs 4 env .lst ls; let x ← fresh
      return ls.wrap (.let (lt x (.fap `Gate.sel #[.erased, .fvar (v c), .fvar (v a), .fvar (v b)]))
        (← code fs res n ((x, t) :: env) js))
    | _ =>
      let os := env.filter fun q => !q.2.ctors.isEmpty
      if os.isEmpty then code fs res n env js else
        let (x, t) ← pickL (os.take 5)
        let mut as := []
        for c in List.range t.ctors.length do
          let mut ls : Lets := []; let mut env' := env
          for (ft, i) in (t.ctors[c]?.getD []).zipIdx do
            if (← rnd 5) != 0 then
              let z ← fresh; ls := lt z (.oproj i (v x)) :: ls; env' := (z, ft) :: env'
          as := (some c, ls.wrap (← code fs res n env' js)) :: as
        if (← rnd 3) = 0 then as := (none, ← code fs res n env js) :: as.drop 1
        return .cases (.mk (.mkSimple (reprStr t)) tobj (v x) (Alts t as.reverse))
where
  /-- A return, a tail call or a jump. -/
  leaf (env : Env) (js : List (Nat × List Ty)) : M (Code .impure) := do
    let c ← rnd 4
    if c < 2 && !js.isEmpty then
      let (j, ts) ← pickL js; let (xs, ls) ← value.args fs 3 env ts []
      return ls.wrap (.jmp (v j) (fvs xs))
    let gs := fs.filter (·.res == res)
    if c == 2 && !gs.isEmpty then
      let f ← pickL gs; let (as, ls) ← value.args fs 3 env f.ps []; let x ← fresh
      return ls.wrap (.let (lt x (.fap f.name (fvs as))) (.return (v x)))
    let (x, ls) ← value fs 3 env res []
    return ls.wrap (.return (v x))

/-- `sel α c a b`: `a` or `b`, for any type; the argument `α` is erased. -/
def selD : Decl .impure :=
  decl `Gate.sel [90000, 90001, 90002, 90003] (.cases (.mk `lst tobj (v 90001)
    (Alts .lst [(some 0, .return (v 90002)), (some 1, .return (v 90003))])))

def mainN : Name := `Gate.main

/-- The program of a seed: `k` functions of size `n`, over the types `tys`. -/
def prog (k n seed : Nat) (tys : List Ty := Ty.all) : List (Decl .impure) := (go.run { s := seed * 7919 + 13, tys }).1
where go : M (List (Decl .impure)) := do
  let mut fs : List Fn := [⟨`Gate.f0, [.nat], .nat⟩]
  for i in List.range k do
    let mut ps := []
    for _ in List.range (1 + (← rnd 3)) do ps := (← pickL (← types)) :: ps
    fs := ⟨.mkSimple s!"Gate.f{i + 1}", ps, ← pickL (← types)⟩ :: fs
  let mut ds := []
  for f in fs do
    let ps ← f.ps.mapM fun _ => fresh
    ds := decl f.name ps (← code fs f.res n (ps.zip f.ps) []) :: ds
  -- the main function calls every function, so that all are reached
  let mut env : Env := []
  let mut ls : Lets := []
  for f in fs do
    let (as, ls') ← value.args fs 3 env f.ps ls
    let x ← fresh
    ls := lt x (.fap f.name (fvs as)) :: ls'
    env := (x, f.res) :: env
  return decl mainN [] (ls.wrap (← code fs .nat n env [])) :: selD :: ds

/-! ## Printing -/

def sv (x : FVarId) : String := match x.name with | .num _ n => s!"x{n}" | n => toString n
def sa (as : Array (Arg .impure)) : String :=
  " ".intercalate (as.toList.map fun | .fvar x => sv x | _ => "_")
def sl : LetValue .impure → String
  | .lit (.nat n) => s!"{n}"
  | .erased => "erased"
  | .ctor i as _ => s!"ctor{i.cidx}/{i.size} {sa as}"
  | .oproj i x _ => s!"{sv x}.{i}"
  | .fap f as _ => s!"{f} {sa as}"
  | .pap f as _ => s!"pap {f} {sa as}"
  | .fvar f as => s!"app {sv f} {sa as}"
  | _ => "?"
partial def sc (i : String) : Code .impure → String
  | .let d k => s!"{i}let {sv d.fvarId} := {sl d.value}\n{sc i k}"
  | .jp d k => s!"{i}jp {sv d.fvarId} {d.params.toList.map fun p => sv p.fvarId}\n{sc (i ++ "    ") d.value}{sc i k}"
  | .jmp j as => s!"{i}jmp {sv j} {sa as}\n"
  | .return x => s!"{i}ret {sv x}\n"
  | .cases cs => s!"{i}cases {sv cs.discr}\n" ++ String.join (cs.alts.toList.map fun a =>
      (match a with | .ctorAlt c .. => s!"{i}| {c.cidx}/{c.size}\n" | _ => s!"{i}| _\n") ++ sc (i ++ "  ") a.getCode)
  | .inc x n _ _ k _ => s!"{i}inc {sv x} {n}\n{sc i k}"
  | .dec x n _ _ _ k _ => s!"{i}dec {sv x} {n}\n{sc i k}"
  | _ => s!"{i}?\n"
def sd (d : Decl .impure) : String :=
  s!"def {d.name} {d.params.toList.map fun p => sv p.fvarId}\n" ++ match d.value with | .code b => sc "  " b | _ => "extern\n"

/-! ## The parts of the checks -/

def eN : FVarId := ⟨`rcErased⟩

/-- **The class**: every reached declaration is code of the fragment `DSynP`, with object parameters and an object result. -/
def inClass (ds : List (Decl .impure)) (root : Name) : Bool :=
  let D := srcD eN root ds
  let P := progC D
  let Cs := csOf (reachD root D) D
  let Bs := bsOf (reachD root D) D
  srcB eN root ds && D.all fun d => match d.value, d.params.toList.mapM (fun p => rtyOf p.type), rtyOf d.type with
    | .code b, .ok tys, .ok .obj => tys.all (fun t => decide (t = .obj)) && nodupB (declParams d) &&
        dsynB P (RC.declCtx P d true).isObj (RC.paramFlags P) Cs Bs (tParams [] (declParams d)) b
    | _, _, _ => false

def part (s : String) (b : Bool) : List String := if b then [] else [s]

open PureVeir.Proof.RcMain.Live.Reu in
/-- What fails of `rcCheckR`, by name; for a declaration also its name. -/
def why (K : Kd) (ds : List (Decl .impure)) (root : Name) : List String :=
  let X := cntOf eN root ds K
  let D := srcD eN root ds
  let P := progR X.dr X.ss
  let R := X.R root
  let decls := X.dr.flatMap fun d => match d.value with
    | .code b =>
      part s!"self tail call: {d.name}" (!hasSelfTail d.name b) ++ part s!"distinct alternatives: {d.name}" (distC b) ++
      part s!"flags: {d.name}" (decide ((X.F d.name).length = d.params.size)) ++
      part s!"borrowed parameters: {d.name}" ((X.Yv d.name).all fun y =>
        !(declParams d).contains y || (selF (X.F d.name) (declParams d)).contains y) ++
      part s!"ownership: {d.name}" (ownB P X.F (X.Cs root) (X.Bs root) (spR X.ss) (X.Yv d.name) [] (tParams [] (declParams d))
        (selT (X.F d.name) (declParams d)) [] [] [] 0 0 b)
    | _ => [s!"no code: {d.name}"]
  let a := part "class" (inClass ds root) ++ part "source" (srcB eN root ds) ++
    part "closed" (closedB root R X.all) ++ part "reached" (X.all.all fun d => R.contains d.name) ++ decls ++
    part "reset and reuse functions" (X.ss.all fun s => semOK X.dr X.ss s && skOK X.F s) ++
    part "closures" ((X.Cs root).all fun g => decide (0 < arR X.dr X.ss g) && decide (arR X.dr X.ss g < 8190) &&
      decide (X.F g = List.replicate (arR X.dr X.ss g) true)) ++
    part "names" (nodupS (namesR X.dr X.ss (X.Cs root) (X.Bs root)))
  let a := if a.isEmpty then part "another part of cntGate" (cntGate root X) else a
  a ++ part "follows" (fwdB 1000 D X.dr X.ss)

/-- The declaration with this name in the counted program. -/
def showR (K : Kd) (ds : List (Decl .impure)) (root f : Name) : String :=
  let X := cntOf eN root ds K
  String.join ((ds.filter (·.name == f)).map sd) ++ s!"flags {X.F f}, borrowed {(X.Yv f).map sv}\n" ++
    String.join ((X.dr.filter (·.name == f)).map sd)

/-- The part without the name of the declaration. -/
def partOf (s : String) : String := (s.splitOn ":").headD ""

def kd (i : Nat) : Kd := [Kd.br, .brn, .brd][i % 3]?.getD .br

/-- The seeds of `n, n + 1, …` that a part refuses, with the kind, without the parts `skip`. -/
def scan (k size n seeds : Nat) (skip : List String := []) : List (Nat × Nat × List String) :=
  (List.range seeds).filterMap fun i =>
    let w := (why (kd (n + i)) (prog k size (n + i)) mainN).filter fun p => !skip.contains (partOf p)
    if w.isEmpty then none else some (n + i, (n + i) % 3, w)

/-- How many of the seeds `n, n + 1, …` each part refuses. -/
def tally (k size n seeds : Nat) : List (String × Nat) :=
  let l := (List.range seeds).flatMap fun i =>
    let K := [Kd.br, .brn, .brd][i % 3]?.getD .br
    ((why K (prog k size (n + i)) mainN).map partOf).eraseDups
  l.eraseDups.map fun s => (s, l.count s)

end PureVeirTest.Gate
