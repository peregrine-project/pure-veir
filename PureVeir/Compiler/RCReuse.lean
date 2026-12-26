module

public import PureVeir.Compiler.AllocInline
import all Lean.Compiler.LCNF.Basic

/-!
# Reset and reuse

Ullrich and de Moura's `reset`/`reuse` ("Counting Immutable Beans", IFL 2019, §3; Lean's
`ResetReuse` and `ExpandResetReuse`), on λpure before borrow inference and the insertion of
`inc`/`dec`:

* `rrCode`: in the alternative of a `cases x` for a constructor with `n > 0` object fields (no
  scalar fields), at the first point of each path where `x` is dead, `let w := reset x` is
  inserted if a constructor with `n` object fields follows on that path; the first such
  constructor of each path becomes `reuse w` (`rrS`, Lean's `S`; `rrD`, Lean's `D`).
* Both are lowered to calls of functions of the module: `reset x` is `_rcb_reset.n x` and
  `reuse w in ctor_t ys` is `_rcb_reuse.t.n w ys`, declarations with owned parameters
  (`rrDecls`) whose emitted bodies are replaced (`resetFn`, `reuseFn`):
  - `_rcb_reset.n(x)`: if `m_rc = 1` (the object is unique), the `n` fields are decremented,
    `m_other` is set to `0` (a later `pg_dec` of the token frees the memory without touching the
    fields) and `x` is returned as the token; otherwise `x` is decremented and the token is the
    box `0`;
  - `_rcb_reuse.t.n(w, ys)`: if `w` is a box, a new object (`pg_alloc`); otherwise the memory of
    `w` (same byte size); the counted header (`m_rc = 1`, tag `t`, `n` fields) and the fields
    are stored. With `count`, an in-place reuse calls the external `pg_cnt_reuse()`.
* `reset` consumes `x` (borrow inference makes `x` owned), `reuse` consumes `w` and `ys`.

After the RC pass, `rmCode` removes the increments of the projections of `x` that precede
`reset x` and calls the masked reset `_rcb_resetm.n.M` (`resetMFn`), which increments them only
when the object is shared and decrements only the other fields when it is unique (Lean's
`ExpandResetReuse`, `eraseProjIncFor`, `mkFastPath`, `mkSlowPath`).

`reuseFnC` is `_rcb_reuse.t.n` with a check of the count: an object of count `1` is reused in
place, an object of another count is released (`pg_dec`) and a new object is allocated.
`resetFnT` is the reset to a token `_rcb_resett.n(x, b₁, …, bₙ)`: on count `1` the fields of `x`
are released and `x` is refilled with the boxes `b₁ … bₙ` as an object of tag `0` (a token); on
another count `pg_dec(x)` and a new token. With `chk`, `rrProg` inserts
`let b₁ := ◾; …; let bₙ := ◾; let w := _rcb_resett.n x b₁ … bₙ` and declares both functions with
the constructor of their fields (`ctorDeclRR`).

`compileProgRCBR P roots rr alloc count` is `compileProgRCB` with this transformation first
(`rr`), the inline allocation fast path of `PureVeir.Compiler.AllocInline` (`alloc`), or the
counting build (`count`: the calls of `pg_inc`/`pg_dec` counted, the in-place reuses counted by
`pg_cnt_reuse`, no inline paths); `chk` selects the reset to a token and the checked reuse;
`rrd` selects no reset and the reuse that releases the old fields of its object (`reuseFnD`). The
proofs are in `PureVeir.Proof.ReuseInv` (`reuseFnC_eq`, `resetFnT_eq`, `RCFragLV.reuse`,
`RCFragLV.reset`, and for `rrd` `reuseFnD_eq`, `RCFragLV.reuseD`).
-/

@[expose] public section

namespace PureVeir.Compiler.RCB

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Compiler.RC

def resetName (n : Nat) : Name := .num `_rcb_reset n
def reuseName (t n : Nat) : Name := .num (.num `_rcb_reuse t) n

def objTy : Expr := .const `obj []

/-- Replace the first constructor with `n` object fields on each path by `reuse w`; whether one
    was replaced (join-point bodies are not entered). -/
def rrS (w : FVarId) (n : Nat) : Code .impure → Code .impure × Bool
  | .let d k =>
    match d.value with
    | .ctor ci args _ =>
      if ci.size == n && ci.usize == 0 && ci.ssize == 0 && ci.cidx < 245 then
        (.let { d with value := .fap (reuseName ci.cidx n) (#[.fvar w] ++ args) } k, true)
      else let r := rrS w n k; (.let d r.1, r.2)
    | _ => let r := rrS w n k; (.let d r.1, r.2)
  | .jp d k => let r := rrS w n k; (.jp d r.1, r.2)
  | .cases cs =>
    let rs := cs.alts.attach.map fun ⟨a, _⟩ => (altWith a (rrS w n a.getCode).1, (rrS w n a.getCode).2)
    (.cases (cs.updateAlts (rs.map (·.1))), rs.any (·.2))
  | c => (c, false)
termination_by c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (rename_i h; have := Array.sizeOf_lt_of_mem h; have := Alt.sizeOf_getCode_lt a
       have := Cases.sizeOf_alts_lt cs; omega)

/-- The name of the reset to a token of `n` fields (`chk`). -/
def resetTName (n : Nat) : Name := .num `_rcb_resett n

/-- `let w := reset x` before `c` if a constructor of `n` object fields follows; with `chk`, the
    reset to a token `let b₁ := ◾; …; let bₙ := ◾; let w := _rcb_resett.n x b₁ … bₙ`; with `rrd`,
    no reset: the first constructor of each path becomes `reuse x` with `x` itself (dead from this
    point; the reuse releases its fields). -/
def tryReset (chk : Bool) (z : FVarId) (n : Nat) (c : Code .impure) (rrd : Bool := false) :
    Code .impure :=
  if rrd then (rrS z n c).1 else
  let w : FVarId := ⟨.str z.name "rcbw"⟩
  let (c', found) := rrS w n c
  if found then
    if chk then
      let bs : List FVarId := (List.range n).map fun i => ⟨.num (.str z.name "rcbb") i⟩
      let args : Array (Arg .impure) := #[.fvar z] ++ (bs.map Arg.fvar).toArray
      let dw : LetDecl .impure :=
        { fvarId := w, binderName := `w, type := objTy, value := LetValue.fap (resetTName n) args }
      let erasedDecl (b : FVarId) : LetDecl .impure :=
        { fvarId := b, binderName := `b, type := objTy, value := LetValue.erased }
      bs.foldr (fun b k => .let (erasedDecl b) k) (.let dw c')
    else
      .let { fvarId := w, binderName := `w, type := objTy, value := .fap (resetName n) #[.fvar z] } c'
  else c

/-- Insert `reset z` at the first point of each path where `z` is dead (`J`: the free variables of
    the bodies of the join points in scope). -/
def rrD (chk : Bool) (z : FVarId) (n : Nat) (J : FVarId → List FVarId) (rrd : Bool := false) :
    Code .impure → Code .impure
  | .let d k =>
    if (letVars d.value).contains z || (fv J k).contains z then .let d (rrD chk z n J rrd k)
    else tryReset chk z n (.let d k) rrd
  | .jp d k =>
    let b := (fv J d.value).filter fun x => !(d.params.toList.any (·.fvarId == x))
    if b.contains z then .jp d k
    else .jp d (rrD chk z n (fun j => if j == d.fvarId then b else J j) rrd k)
  | .cases cs =>
    .cases (cs.updateAlts (cs.alts.attach.map fun ⟨a, _⟩ => altWith a (rrD chk z n J rrd a.getCode)))
  | c => if (fv J c).contains z then c else tryReset chk z n c rrd
termination_by c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (rename_i h; have := Array.sizeOf_lt_of_mem h; have := Alt.sizeOf_getCode_lt a
       have := Cases.sizeOf_alts_lt cs; omega)

/-- The constructor of an alternative with object fields only. -/
def altObjSize : Alt .impure → Option Nat
  | .ctorAlt i _ _ => if 0 < i.size && i.usize == 0 && i.ssize == 0 then some i.size else none
  | _ => none

/-- Insert reset/reuse in code: at every `cases` on an object variable `isObj`. -/
def rrCode (chk : Bool) (isObj : FVarId → Bool) (J : FVarId → List FVarId)
    (rrd : Bool := false) : Code .impure → Code .impure
  | .let d k => .let d (rrCode chk isObj J rrd k)
  | .jp d k =>
    let b := (fv J d.value).filter fun x => !(d.params.toList.any (·.fvarId == x))
    .jp (funWith d (rrCode chk isObj J rrd d.value))
      (rrCode chk isObj (fun j => if j == d.fvarId then b else J j) rrd k)
  | .cases cs =>
    .cases (cs.updateAlts (cs.alts.attach.map fun ⟨a, _⟩ =>
      let c := rrCode chk isObj J rrd a.getCode
      altWith a (match altObjSize a with
        | some n => if isObj cs.discr then rrD chk cs.discr n J rrd c else c
        | none => c)))
  | .uset x i y k h => .uset x i y (rrCode chk isObj J rrd k) h
  | .sset x i off y ty k h => .sset x i off y ty (rrCode chk isObj J rrd k) h
  | c => c
termination_by c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (cases d; simp [FunDecl.value]; omega)
    | (rename_i h; have := Array.sizeOf_lt_of_mem h; have := Alt.sizeOf_getCode_lt a
       have := Cases.sizeOf_alts_lt cs; omega)

/-- The names of the reset and reuse functions called in code (`(n, none)` for `reset n`,
    `(n, some t)` for `reuse t n`). -/
partial def rrShapes : Code .impure → List (Nat × Option Nat)
  | .let d k =>
    (match d.value with
     | .fap (.num `_rcb_reset n) _ _ => [(n, none)]
     | .fap (.num `_rcb_resett n) _ _ => [(n, none)]
     | .fap (.num (.num `_rcb_reuse t) n) _ _ => [(n, some t)]
     | _ => []) ++ rrShapes k
  | .jp d k => rrShapes d.value ++ rrShapes k
  | .cases cs => cs.alts.attach.toList.flatMap fun ⟨a, _⟩ => rrShapes a.getCode
  | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _ => rrShapes k
  | _ => []

/-- The declaration of a reset or reuse function: `k` object parameters, body `return x0` (the
    emitted body is replaced). -/
def rrDecl (f : Name) (k : Nat) : Decl .impure :=
  let ps : Array (Param .impure) := (Array.range k).map fun i =>
    { fvarId := ⟨.num (f ++ `p) i⟩, binderName := `p, type := objTy, borrow := false }
  { name := f, levelParams := [], type := objTy, params := ps, safe := true, inlineAttr? := none,
    value := .code (.return ⟨.num (f ++ `p) 0⟩) }

/-- The declaration `f` with `n + 1` object parameters `p0 … pn` and the body
    `let r := ctor_ci p1 … pn; return r` (`chk`: the λpure meaning of the checked reuse and of the
    reset to a token, whose `p0` is not read). -/
def ctorDeclRR (f : Name) (ci : CtorInfo) (n : Nat) : Decl .impure :=
  let pn (i : Nat) : FVarId := ⟨.num (reuseName ci.cidx n ++ `p) i⟩
  let ps : Array (Param .impure) := ((List.range (n + 1)).map fun i =>
    ({ fvarId := pn i, binderName := `p, type := objTy, borrow := false } : Param .impure)).toArray
  let r : FVarId := ⟨Name.mkStr (reuseName ci.cidx n) "r"⟩
  let args : Array (Arg .impure) :=
    (((List.range n).map fun i => pn (i + 1)).map fun q => Arg.fvar q).toArray
  let ld : LetDecl .impure :=
    { fvarId := r, binderName := `r, type := objTy, value := LetValue.ctor ci args }
  { name := f, levelParams := [], type := objTy, params := ps, safe := true,
    inlineAttr? := none, value := .code (.let ld (.return r)) }

/-- The constructor of the checked reuse `_rcb_reuse.t.n`. -/
def reuseCI (t n : Nat) : CtorInfo :=
  { name := reuseName t n, cidx := t, size := n, usize := 0, ssize := 0 }

/-- The token of `n` fields: tag `0`, `n` erased fields. -/
def tokenCI (n : Nat) : CtorInfo :=
  { name := `_rcb_token, cidx := 0, size := n, usize := 0, ssize := 0 }

/-- The program with reset/reuse inserted, the declarations of the functions it calls, and the
    shapes used; `chk`: the reset to a token and declarations with constructor bodies. -/
def rrProg (P : IProg) (roots : List Name) (chk : Bool := false) (rrd : Bool := false) :
    IProg × List (Nat × Option Nat) :=
  let fs := reach P roots
  let tr (d : Decl .impure) : Decl .impure :=
    match d.value with
    | .code b => { d with value := .code (rrCode chk (declCtx P d).isObj (fun _ => []) rrd b) }
    | .extern _ => d
  let dec1 (f : Name) : Option (Decl .impure) :=
    (P.decl? f).map fun d => if fs.contains f then tr d else d
  let P1 : IProg := { P with decl? := dec1 }
  let shapes := (fs.flatMap fun f => match bodyOf P1 f with
    | some (_, b) => rrShapes b
    | none => []).eraseDups
  let extra := shapes.map fun
    | (n, none) => if chk then ctorDeclRR (resetTName n) (tokenCI n) n else rrDecl (resetName n) 1
    | (n, some t) =>
      if chk || rrd then ctorDeclRR (reuseName t n) (reuseCI t n) n
      else rrDecl (reuseName t n) (n + 1)
  let dec2 (f : Name) : Option (Decl .impure) :=
    match dec1 f with
    | some d => some d
    | none => extra.find? (·.name == f)
  ({ P with decl? := dec2 }, shapes)

/-! ## The increments of projections before a reset (Lean's `eraseProjIncFor`) -/

/-- The masked reset `_rcb_resetm.n.M`: the fields of the bit mask `M` were projected and their
    increments removed. -/
def resetMName (n M : Nat) : Name := .num (.num `_rcb_resetm n) M

/-- Remove, at the end of the declarations `ds` before `reset x`, the pairs
    `let z := proj[i] x; inc z 1` (Lean's `eraseProjIncFor`), as long as they follow each other;
    the mask of the fields whose increment was removed. A field already in the mask stops the scan. -/
partial def eraseProjInc (x : FVarId) (ds : Array (CodeDecl .impure)) (M : Nat) :
    Array (CodeDecl .impure) × Array (CodeDecl .impure) × Nat :=
  if ds.size < 2 then (ds, #[], M) else
  match ds.back!, ds[ds.size - 2]! with
  | .inc z 1 _ _ _, .let d =>
    match d.value with
    | .oproj i y _ =>
      if d.fvarId == z && y == x && !M.testBit i then
        let (ds', keep, M') := eraseProjInc x ds.pop.pop (M ||| (1 <<< i))
        (ds', keep.push (.let d), M')
      else (ds, #[], M)
    | _ => (ds, #[], M)
  | _, _ => (ds, #[], M)

/-- The masked resets in code: `reset x` after the increments of projections of `x` becomes
    `_rcb_resetm.n.M x` without those increments. -/
partial def rmCode (ds : Array (CodeDecl .impure)) : Code .impure → Code .impure
  | .let d k =>
    match d.value with
    | .fap (.num `_rcb_reset n) args _ =>
      match args.toList with
      | [.fvar x] =>
        let (ds', keep, M) := eraseProjInc x ds 0
        if M == 0 then rmCode (ds.push (.let d)) k
        else attachCodeDecls (ds' ++ keep)
          (.let { d with value := .fap (resetMName n M) args } (rmCode #[] k))
      | _ => rmCode (ds.push (.let d)) k
    | _ => rmCode (ds.push (.let d)) k
  | .inc x n cc pp k _ => rmCode (ds.push (.inc x n cc pp)) k
  | .dec x n cc pp o k _ => rmCode (ds.push (.dec x n cc pp o)) k
  | .jp d k => rmCode (ds.push (.jp (funWith d (rmCode #[] d.value)))) k
  | .cases cs =>
    attachCodeDecls ds (.cases (cs.updateAlts (cs.alts.attach.map fun ⟨a, _⟩ => altWith a (rmCode #[] a.getCode))))
  | .uset x i y k _ => rmCode (ds.push (.uset x i y)) k
  | .sset x i off y ty k _ => rmCode (ds.push (.sset x i off y ty)) k
  | c => attachCodeDecls ds c

/-- The masked resets that code calls. -/
partial def rmShapes : Code .impure → List (Nat × Nat)
  | .let d k =>
    (match d.value with
     | .fap (.num (.num `_rcb_resetm n) M) _ _ => [(n, M)]
     | _ => []) ++ rmShapes k
  | .jp d k => rmShapes d.value ++ rmShapes k
  | .cases cs => cs.alts.attach.toList.flatMap fun ⟨a, _⟩ => rmShapes a.getCode
  | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _ => rmShapes k
  | _ => []

/-- The program after the RC pass with the masked resets, and their shapes. -/
def rmProg (P : IProg) (fs : List Name) : IProg × List (Nat × Nat) :=
  let tr (d : Decl .impure) : Decl .impure :=
    match d.value with
    | .code b => { d with value := .code (rmCode #[] b) }
    | .extern _ => d
  let dec1 (f : Name) : Option (Decl .impure) :=
    (P.decl? f).map fun d => if fs.contains f then tr d else d
  let P1 : IProg := { P with decl? := dec1 }
  let shapes := (fs.flatMap fun f => match bodyOf P1 f with
    | some (_, b) => rmShapes b
    | none => []).eraseDups
  let extra := shapes.map fun (n, M) => rrDecl (resetMName n M) 1
  let dec2 (f : Name) : Option (Decl .impure) :=
    match dec1 f with
    | some d => some d
    | none => extra.find? (·.name == f)
  ({ P with decl? := dec2 }, shapes)

end PureVeir.Compiler.RCB

namespace PureVeir.Compiler

open Lean Lean.Compiler.LCNF PureVeir.Impure

/-- `_rcb_reset.n(x)`: see the module docstring. -/
def resetFn (P : IProg) (n : Nat) : Except CompileError MFunc := do
  let g : GenM Unit := do
    let x ← fresh "x"
    let rc ← loadAt (.i 32) x 0
    let one32 ← constI 32 1
    let u ← fresh; emit (.icmp u 0 (.i 32) rc one32)
    terminate (.condBr u "uniq" [] "shared" [])
    startBlock "uniq" []
    for k in [0:n] do
      let w ← loadAt .ptr x (ctorObjOff k)
      let r ← fresh; emit (.call r .ptr "pg_dec" [(w, .ptr)])
    let z8 ← constI 8 0
    storeAt z8 (.i 8) x 6
    terminate (.ret (x, .ptr))
    startBlock "shared" []
    let r ← fresh; emit (.call r .ptr "pg_dec" [(x, .ptr)])
    let b ← boxConst 0
    terminate (.ret (b, .ptr))
  let (blocks, _) ← runFn (dummyCtx P (RCB.resetName n)) {} [("x0", .ptr)] g
  return { name := mangle (nameStr (RCB.resetName n)), params := [.ptr], ret := .ptr, blocks }

/-- `_rcb_resetm.n.M(x)`: if `m_rc = 1`, the fields outside `M` are decremented (the references of
    the fields in `M` pass to their projections, whose increments were removed), `m_other := 0`,
    and `x` is the token; otherwise the fields in `M` are incremented (the removed increments),
    `x` is decremented, and the token is the box `0` (Lean's `ExpandResetReuse`, fast and slow
    path). -/
def resetMFn (P : IProg) (n M : Nat) : Except CompileError MFunc := do
  let g : GenM Unit := do
    let x ← fresh "x"
    let rc ← loadAt (.i 32) x 0
    let one32 ← constI 32 1
    let u ← fresh; emit (.icmp u 0 (.i 32) rc one32)
    terminate (.condBr u "uniq" [] "shared" [])
    startBlock "uniq" []
    for k in [0:n] do
      if !M.testBit k then
        let w ← loadAt .ptr x (ctorObjOff k)
        let r ← fresh; emit (.call r .ptr "pg_dec" [(w, .ptr)])
    let z8 ← constI 8 0
    storeAt z8 (.i 8) x 6
    terminate (.ret (x, .ptr))
    startBlock "shared" []
    for k in [0:n] do
      if M.testBit k then
        let w ← loadAt .ptr x (ctorObjOff k)
        let r ← fresh; emit (.call r .ptr "pg_inc" [(w, .ptr)])
    let r ← fresh; emit (.call r .ptr "pg_dec" [(x, .ptr)])
    let b ← boxConst 0
    terminate (.ret (b, .ptr))
  let (blocks, _) ← runFn (dummyCtx P (RCB.resetMName n M)) {} [("x0", .ptr)] g
  return { name := mangle (nameStr (RCB.resetMName n M)), params := [.ptr], ret := .ptr, blocks }

/-- `_rcb_reuse.t.n(w, ys)`: see the module docstring. -/
def reuseFn (P : IProg) (t n : Nat) (count : Bool) : Except CompileError MFunc := do
  let bytes := ctorBytes n 0 0
  let g : GenM Unit := do
    let w ← fresh "x"
    let ys ← (List.range n).mapM fun _ => fresh "x"
    let fill (o : String) : GenM Unit := do
      let h ← constI 64 (RC.initWord t n bytes)
      emit (.store h (.i 64) o)
      for (y, k) in ys.zipIdx do
        storeAt y .ptr o (ctorObjOff k)
    let i ← fresh; emit (.cast i "ptrtoint" .ptr (.i 64) w)
    let one ← constI 64 1
    let lo ← fresh; emit (.binop lo "and" (.i 64) i one)
    let isB ← fresh; emit (.icmp isB 0 (.i 64) lo one)
    terminate (.condBr isB "fresh" [] "inplace" [])
    startBlock "inplace" []
    if count then
      let r ← fresh; emit (.call r .ptr "pg_cnt_reuse" [])
    fill w
    terminate (.ret (w, .ptr))
    startBlock "fresh" []
    let c ← constI 64 bytes
    let o ← fresh "o"; emit (.call o .ptr "pg_alloc" [(c, .i 64)])
    fill o
    terminate (.ret (o, .ptr))
  let ps := (List.range (n + 1)).map fun k => (s!"x{k}", MTy.ptr)
  let (blocks, _) ← runFn (dummyCtx P (RCB.reuseName t n)) {} ps g
  return { name := mangle (nameStr (RCB.reuseName t n)), params := ps.map (·.2), ret := .ptr, blocks }

/-- `_rcb_reuse.t.n(w, ys)` with the count check: on a box, a new object (`pg_alloc`); on an
    object of count `1` (`m_rc`, the 32-bit word at offset `0`), the memory of `w`; on an object of
    another count, `pg_dec(w)` and a new object. The counted header and the fields are stored as
    in `reuseFn`. -/
def reuseFnC (P : IProg) (t n : Nat) : Except CompileError MFunc := do
  let bytes := ctorBytes n 0 0
  let g : GenM Unit := do
    let w ← fresh "x"
    let ys ← (List.range n).mapM fun _ => fresh "x"
    let fill (o : String) : GenM Unit := do
      let h ← constI 64 (RC.initWord t n bytes)
      emit (.store h (.i 64) o)
      for (y, k) in ys.zipIdx do
        storeAt y .ptr o (ctorObjOff k)
    let i ← fresh; emit (.cast i "ptrtoint" .ptr (.i 64) w)
    let one ← constI 64 1
    let lo ← fresh; emit (.binop lo "and" (.i 64) i one)
    let isB ← fresh; emit (.icmp isB 0 (.i 64) lo one)
    terminate (.condBr isB "fresh" [] "chk" [])
    startBlock "chk" []
    emit (.load "k1" (.i 32) w)
    emit (.const "k2" (.i 32) 1)
    emit (.icmp "k3" 0 (.i 32) "k1" "k2")
    terminate (.condBr "k3" "inplace" [] "decf" [])
    startBlock "inplace" []
    fill w
    terminate (.ret (w, .ptr))
    startBlock "decf" []
    emit (.call "k4" .ptr "pg_dec" [(w, .ptr)])
    terminate (.br "fresh" [])
    startBlock "fresh" []
    let c ← constI 64 bytes
    let o ← fresh "o"; emit (.call o .ptr "pg_alloc" [(c, .i 64)])
    fill o
    terminate (.ret (o, .ptr))
  let ps := (List.range (n + 1)).map fun k => (s!"x{k}", MTy.ptr)
  let (blocks, _) ← runFn (dummyCtx P (RCB.reuseName t n)) {} ps g
  return { name := mangle (nameStr (RCB.reuseName t n)), params := ps.map (·.2), ret := .ptr, blocks }

/-- The decrements of the fields `ks` of the object `x`: `a{c} = x + 8 + 8 k`, `v{c+1} = load a{c}`,
    `pg_dec(v{c+1})`, with `c` advancing by `3` from `c₀`. -/
def decFieldsOps (x : String) : List Nat → Nat → List MOp
  | [], _ => []
  | k :: ks, c =>
    [MOp.gep s!"a{c}" x ((8 + 8 * k : Nat) : Int), MOp.load s!"v{c + 1}" MTy.ptr s!"a{c}",
     MOp.call s!"v{c + 2}" MTy.ptr "pg_dec" [(s!"v{c + 1}", MTy.ptr)]] ++ decFieldsOps x ks (c + 3)

/-- `_rcb_resett.n(x, b₁, …, bₙ)`, the reset to a token, called with boxes `b₁ … bₙ`: `reuseFnC`
    for the tag `0` with the fields `b₁ … bₙ` and, at the start of the in-place path, the
    decrements of the `n` fields of `x` (registers `a`/`v` from `4 n + 10`, distinct from the
    other names of the function). On an object of count `1` its fields are released and it is
    refilled as a token in place; otherwise `pg_dec(x)` and a new token. -/
def resetFnT (P : IProg) (n : Nat) : Except CompileError MFunc := do
  let bytes := ctorBytes n 0 0
  let g : GenM Unit := do
    let w ← fresh "x"
    let ys ← (List.range n).mapM fun _ => fresh "x"
    let fill (o : String) : GenM Unit := do
      let h ← constI 64 (RC.initWord 0 n bytes)
      emit (.store h (.i 64) o)
      for (y, k) in ys.zipIdx do
        storeAt y .ptr o (ctorObjOff k)
    let i ← fresh; emit (.cast i "ptrtoint" .ptr (.i 64) w)
    let one ← constI 64 1
    let lo ← fresh; emit (.binop lo "and" (.i 64) i one)
    let isB ← fresh; emit (.icmp isB 0 (.i 64) lo one)
    terminate (.condBr isB "fresh" [] "chk" [])
    startBlock "chk" []
    emit (.load "k1" (.i 32) w)
    emit (.const "k2" (.i 32) 1)
    emit (.icmp "k3" 0 (.i 32) "k1" "k2")
    terminate (.condBr "k3" "inplace" [] "decf" [])
    startBlock "inplace" []
    modify fun s => { s with ops := s.ops ++ (decFieldsOps w (List.range n) (4 * n + 10)).toArray }
    fill w
    terminate (.ret (w, .ptr))
    startBlock "decf" []
    emit (.call "k4" .ptr "pg_dec" [(w, .ptr)])
    terminate (.br "fresh" [])
    startBlock "fresh" []
    let c ← constI 64 bytes
    let o ← fresh "o"; emit (.call o .ptr "pg_alloc" [(c, .i 64)])
    fill o
    terminate (.ret (o, .ptr))
  let ps := (List.range (n + 1)).map fun k => (s!"x{k}", MTy.ptr)
  let (blocks, _) ← runFn (dummyCtx P (RCB.resetTName n)) {} ps g
  return { name := mangle (nameStr (RCB.resetTName n)), params := ps.map (·.2), ret := .ptr, blocks }

/-- `_rcb_reuse.t.n(x, y₁, …, yₙ)` that releases the old fields (`rrd`): `resetFnT` for the tag `t`
    with the new fields `y₁ … yₙ`. On an object of count `1` its `n` fields are decremented and it is
    refilled in place; on another count `pg_dec(x)` and a new object. -/
def reuseFnD (P : IProg) (t n : Nat) : Except CompileError MFunc := do
  let bytes := ctorBytes n 0 0
  let g : GenM Unit := do
    let w ← fresh "x"
    let ys ← (List.range n).mapM fun _ => fresh "x"
    let fill (o : String) : GenM Unit := do
      let h ← constI 64 (RC.initWord t n bytes)
      emit (.store h (.i 64) o)
      for (y, k) in ys.zipIdx do
        storeAt y .ptr o (ctorObjOff k)
    let i ← fresh; emit (.cast i "ptrtoint" .ptr (.i 64) w)
    let one ← constI 64 1
    let lo ← fresh; emit (.binop lo "and" (.i 64) i one)
    let isB ← fresh; emit (.icmp isB 0 (.i 64) lo one)
    terminate (.condBr isB "fresh" [] "chk" [])
    startBlock "chk" []
    emit (.load "k1" (.i 32) w)
    emit (.const "k2" (.i 32) 1)
    emit (.icmp "k3" 0 (.i 32) "k1" "k2")
    terminate (.condBr "k3" "inplace" [] "decf" [])
    startBlock "inplace" []
    modify fun s => { s with ops := s.ops ++ (decFieldsOps w (List.range n) (4 * n + 10)).toArray }
    fill w
    terminate (.ret (w, .ptr))
    startBlock "decf" []
    emit (.call "k4" .ptr "pg_dec" [(w, .ptr)])
    terminate (.br "fresh" [])
    startBlock "fresh" []
    let c ← constI 64 bytes
    let o ← fresh "o"; emit (.call o .ptr "pg_alloc" [(c, .i 64)])
    fill o
    terminate (.ret (o, .ptr))
  let ps := (List.range (n + 1)).map fun k => (s!"x{k}", MTy.ptr)
  let (blocks, _) ← runFn (dummyCtx P (RCB.reuseName t n)) {} ps g
  return { name := mangle (nameStr (RCB.reuseName t n)), params := ps.map (·.2), ret := .ptr, blocks }

/-- The external `pg_cnt_reuse() -> ptr` (the counting build). -/
def cntReuseExtern : MFunc := { name := "pg_cnt_reuse", params := [], ret := .ptr, blocks := [] }

/-- **The route with borrowing and reset/reuse** (`rr`), or with borrowing only; `alloc`: the inline
    allocation fast path; `count`: the counting build (calls of `pg_inc`/`pg_dec` counted by the
    runtime, in-place reuses counted, no inline fast paths); `chk` (outside the counting build):
    the reset to a token (`resetFnT`) and the reuse with the count check (`reuseFnC`), declared with
    constructor bodies (`ctorDeclRR`), without the masked reset; `rrd` (outside the counting build,
    without `chk`): no reset, the reuse that releases the old fields (`reuseFnD`); `bitTag` (row
    the bit-tag development): a `cases` that passes `bitPlan` tests the low bit of the pointer. -/
def compileProgRCBR (P : IProg) (roots : List Name) (rr alloc count : Bool) (projB : Bool := true)
    (mask : Bool := true) (chk : Bool := false) (rrd : Bool := false) (bitTag : Bool := false) :
    Except CompileError Compiled := do
  let chk := chk && !count
  let rrd := rrd && !count && !chk
  let (P1, shapes) := if rr then RCB.rrProg P roots chk rrd else (P, [])
  let keep := shapes.map fun
    | (n, none) => if chk then RCB.resetTName n else RCB.resetName n
    | (n, some t) => RCB.reuseName t n
  let S := RCB.inferBorrow P1 (roots ++ keep) projB
  let P2 := RCB.rcProgB P1 S true projB
  let (P3, mshapes) :=
    if rr && mask && !chk && !rrd then RCB.rmProg P2 (RCB.reach P1 (roots ++ keep)) else (P2, [])
  let C ← compileProg P3 roots false (bitTag := bitTag)
  let m := C.module
  let apply ← applyFnRC P1
  let mut mine : List MFunc := []
  for sh in shapes do
    match sh with
    | (n, none) => mine := (← if chk then resetFnT P1 n else resetFn P1 n) :: mine
    | (n, some t) =>
      mine := (← if rrd then reuseFnD P1 t n else if chk then reuseFnC P1 t n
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

end PureVeir.Compiler
