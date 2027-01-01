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
* Join points: the token `w` may be a free variable of the body of a join point. A path that can jump to
  such a join point keeps `w` for the body; a path that cannot may use `w` itself (Lean's `S` leaves the
  paths after the declaration alone once the body has a reuse). A path that neither uses `w` nor reaches
  the body releases it: the RC pass inserts the `dec` of the owned variable `w`. A join point that also
  gets jumps from outside the scope of `w` has no reuse, since `w` would not be bound at its declaration.
  A body never jumps to its own join point, so there is no loop to treat.
* Both are lowered to calls of functions of the module: `reset x` is `_rcb_reset.n x` and
  `reuse w in ctor_t ys` is `_rcb_reuse.t.n w ys`, declarations with owned parameters
  (`rrDecls`) whose emitted bodies are replaced (`resetFn`, `reuseFn`):
  - `_rcb_reset.n(x)`: if `x` is an object with `m_rc = 1` (it is unique) whose header states `n`
    fields (`hdrOps`), the fields are decremented, `m_other` is set to `0` (a later `pg_dec` of the
    token frees the memory without touching the fields) and `x` is returned as the token; otherwise
    `x` is decremented and the token is the box `0`;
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

/-- The mode of the pass. `d`: no reset, the constructor takes the object itself (`reuseFnD`). `jp`: tokens cross
    join points; with `jp := false` the pass is the one before that rule: the bodies of join points get no token
    from outside, and a reset stands behind the join points and in the alternatives. A `Bool` is the mode
    with this `d` and `jp := true`. -/
structure RMode where
  d : Bool
  jp : Bool := true
  deriving DecidableEq, Repr

instance : Coe Bool RMode := ⟨fun b => { d := b }⟩
instance : CoeOut RMode Bool := ⟨RMode.d⟩

/-- Whether code jumps to one of the join points `B`. -/
def jmpsTo (B : List FVarId) : Code .impure → Bool
  | .let _ k => jmpsTo B k
  | .jp d k => jmpsTo B d.value || jmpsTo B k
  | .jmp j _ => B.contains j
  | .cases cs => cs.alts.attach.any fun ⟨a, _⟩ => jmpsTo B a.getCode
  | _ => false
termination_by c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (cases d; simp [FunDecl.value]; omega)
    | (rename_i h; have := Array.sizeOf_lt_of_mem h; have := Alt.sizeOf_getCode_lt a
       have := Cases.sizeOf_alts_lt cs; omega)

theorem jmpsTo_nil : ∀ c : Code .impure, jmpsTo [] c = false
  | .let d k => by rw [jmpsTo]; exact jmpsTo_nil k
  | .jp d k => by rw [jmpsTo, jmpsTo_nil d.value, jmpsTo_nil k]; rfl
  | .jmp j _ => by rw [jmpsTo]; rfl
  | .cases cs => by
    rw [jmpsTo, Array.any_eq_false']
    intro a _
    rw [Bool.not_eq_true]
    exact jmpsTo_nil a.1.getCode
  | .return .. | .unreach .. | .uset .. | .sset .. | .inc .. | .dec .. | .oset ..
  | .setTag .. | .del .. | .fun .. => by rw [jmpsTo] <;> intros <;> contradiction
termination_by c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (cases d; simp [FunDecl.value]; omega)
    | (have := Array.sizeOf_lt_of_mem a.2; have := Alt.sizeOf_getCode_lt a.1
       have := Cases.sizeOf_alts_lt cs; omega)

/-- The join points that need the token after the declaration of `j` (`b`: the body of `j` needs it). -/
def needJ (b : Bool) (j : FVarId) (B : List FVarId) : List FVarId :=
  if b then j :: B else B.filter (· != j)

/-- Replace the first constructor with `n` object fields on each path by `reuse w`; whether one was replaced.
    `B`: the join points whose bodies need `w`. A constructor before a possible jump to one of them stays as
    it is: that path keeps the token for the body. The body of a join point is entered, and it needs `w` if a
    constructor was replaced in it or if it jumps to a join point of `B`. Without `jr` no body is entered. -/
def rrS (jr : Bool) (w : FVarId) (n : Nat) (B : List FVarId) : Code .impure → Code .impure × Bool
  | .let d k =>
    match d.value with
    | .ctor ci args _ =>
      if ci.size == n && ci.usize == 0 && ci.ssize == 0 && ci.cidx < 245 && !jmpsTo B k then
        (.let { d with value := .fap (reuseName ci.cidx n) (#[.fvar w] ++ args) } k, true)
      else let r := rrS jr w n B k; (.let d r.1, r.2)
    | _ => let r := rrS jr w n B k; (.let d r.1, r.2)
  | .jp d k =>
    let b := if jr then rrS jr w n B d.value else (d.value, false)
    let r := rrS jr w n (needJ (b.2 || jmpsTo B d.value) d.fvarId B) k
    (.jp (funWith d b.1) r.1, b.2 || r.2)
  | .cases cs =>
    let rs := cs.alts.attach.map fun ⟨a, _⟩ => (altWith a (rrS jr w n B a.getCode).1, (rrS jr w n B a.getCode).2)
    (.cases (cs.updateAlts (rs.map (·.1))), rs.any (·.2))
  | c => (c, false)
termination_by c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (cases d; simp [FunDecl.value]; omega)
    | (rename_i h; have := Array.sizeOf_lt_of_mem h; have := Alt.sizeOf_getCode_lt a
       have := Cases.sizeOf_alts_lt cs; omega)

/-- The name of the reset to a token of `n` fields (`chk`). -/
def resetTName (n : Nat) : Name := .num `_rcb_resett n

/-- `let w := reset x` before `c` if a constructor of `n` object fields follows; with `chk`, the
    reset to a token `let b₁ := ◾; …; let bₙ := ◾; let w := _rcb_resett.n x b₁ … bₙ`; with `rrd`,
    no reset: the first constructor of each path becomes `reuse x` with `x` itself (dead from this
    point; the reuse releases its fields). -/
def tryReset (chk : Bool) (z : FVarId) (n : Nat) (c : Code .impure) (rrd : RMode := false) :
    Code .impure :=
  if rrd.d then (rrS rrd.jp z n [] c).1 else
  let w : FVarId := ⟨.str z.name "rcbw"⟩
  let (c', found) := rrS rrd.jp w n [] c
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

/-- Whether a value takes the memory of `z`: a reset or a reuse with first argument `z`. -/
def takes (z : FVarId) : LetValue .impure → Bool
  | .fap (.num `_rcb_reset _) args _ => args[0]? == some (.fvar z)
  | .fap (.num `_rcb_resett _) args _ => args[0]? == some (.fvar z)
  | .fap (.num (.num `_rcb_reuse _) _) args _ => args[0]? == some (.fvar z)
  | _ => false

/-- Insert `reset z` at the first point of each path where `z` is dead (`J`: the free variables of
    the bodies of the join points in scope). A path on which an inner `cases z` has already inserted
    the reset (or the reuse of `z`) stays as it is: the memory of `z` is taken once. A join point or a
    `cases` where `z` is dead gets the reset in front of it, so that `rrS` sees the body of the join
    point; if `z` is free in the body of a join point, its last uses are in that body and on the paths
    that do not jump to it. Without `rrd.jp` the pass goes past the join point and into the `cases`, and
    does nothing behind a join point whose body has `z`. -/
def rrD (chk : Bool) (z : FVarId) (n : Nat) (J : FVarId → List FVarId) (rrd : RMode := false) :
    Code .impure → Code .impure
  | .let d k =>
    if takes z d.value then .let d k
    else if (letVars d.value).contains z || (fv J k).contains z then .let d (rrD chk z n J rrd k)
    else tryReset chk z n (.let d k) rrd
  | .jp d k =>
    let b := (fv J d.value).filter fun x => !(d.params.toList.any (·.fvarId == x))
    let J' : FVarId → List FVarId := fun j => if j == d.fvarId then b else J j
    if b.contains z then
      if rrd.jp then .jp (funWith d (rrD chk z n J rrd d.value)) (rrD chk z n J' rrd k) else .jp d k
    else if !rrd.jp || (fv J' k).contains z then .jp d (rrD chk z n J' rrd k)
    else tryReset chk z n (.jp d k) rrd
  | .cases cs =>
    if !rrd.jp || (fv J (.cases cs)).contains z then
      .cases (cs.updateAlts (cs.alts.attach.map fun ⟨a, _⟩ => altWith a (rrD chk z n J rrd a.getCode)))
    else tryReset chk z n (.cases cs) rrd
  | c => if (fv J c).contains z then c else tryReset chk z n c rrd
termination_by c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (cases d; simp [FunDecl.value]; omega)
    | (rename_i h; have := Array.sizeOf_lt_of_mem h; have := Alt.sizeOf_getCode_lt a
       have := Cases.sizeOf_alts_lt cs; omega)

/-- The size of an alternative whose objects have object fields only. The tags from 245 on belong
    to the objects of the runtime (closures, arrays, strings), which are not reset. -/
def altObjSize : Alt .impure → Option Nat
  | .ctorAlt i _ _ =>
    if 0 < i.size && i.usize == 0 && i.ssize == 0 && decide (i.cidx < 245) then some i.size else none
  | _ => none

/-- Insert reset/reuse in code: at every `cases` on an object variable `isObj`. -/
def rrCode (chk : Bool) (isObj : FVarId → Bool) (J : FVarId → List FVarId)
    (rrd : RMode := false) : Code .impure → Code .impure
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
def rrShapes : Code .impure → List (Nat × Option Nat)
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
termination_by c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (cases d; simp [FunDecl.value]; omega)
    | (rename_i h; have := Array.sizeOf_lt_of_mem h; have := Alt.sizeOf_getCode_lt a
       have := Cases.sizeOf_alts_lt cs; omega)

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
def rrProg (P : IProg) (roots : List Name) (chk : Bool := false) (rrd : RMode := false) :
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
      if chk || rrd.d then ctorDeclRR (reuseName t n) (reuseCI t n) n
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

/-- An instruction before the code `k` (`rmCode` collects only the instructions named here). -/
def attach1 (e : CodeDecl .impure) (k : Code .impure) : Code .impure :=
  match e with
  | .let d => .let d k
  | .jp d => .jp d k
  | .inc x n cc pp _ => .inc x n cc pp k rfl
  | .dec x n cc pp o _ => .dec x n cc pp o k rfl
  | .uset x i y _ => .uset x i y k rfl
  | .sset x i off y ty _ => .sset x i off y ty k rfl
  | _ => k

/-- The instructions `ds`, the last one first, before the code `k`. -/
def attachD : List (CodeDecl .impure) → Code .impure → Code .impure
  | [], k => k
  | e :: ds, k => attachD ds (attach1 e k)

/-- Remove, at the end of the declarations `ds` (the last one first) before `reset x` of `n` fields, the
    pairs `let z := proj[i] x; inc z 1` (Lean's `eraseProjIncFor`), as long as they follow each other;
    the projections kept and the mask of the fields whose increment was removed. A field already in the
    mask stops the scan, and so does a field that the reset does not treat (`n ≤ i`). -/
def eraseProjInc (x : FVarId) (n : Nat) (ds : List (CodeDecl .impure)) (M : Nat) :
    List (CodeDecl .impure) × List (CodeDecl .impure) × Nat :=
  match ds with
  | .inc z 1 _ _ _ :: .let d :: ds₀ =>
    match d.value with
    | .oproj i y _ =>
      if d.fvarId == z && y == x && decide (i < n) && !M.testBit i then
        let (ds', keep, M') := eraseProjInc x n ds₀ (M ||| (1 <<< i))
        (ds', .let d :: keep, M')
      else (ds, [], M)
    | _ => (ds, [], M)
  | _ => (ds, [], M)
termination_by ds.length

/-- The masked resets in code: `reset x` after the increments of projections of `x` becomes
    `_rcb_resetm.n.M x` without those increments (`ds`: the instructions before the code, the last one
    first). -/
def rmCode (ds : List (CodeDecl .impure)) : Code .impure → Code .impure
  | .let d k =>
    match d.value with
    | .fap (.num `_rcb_reset n) args _ =>
      match args.toList with
      | [.fvar x] =>
        let (ds', keep, M) := eraseProjInc x n ds 0
        if M == 0 then rmCode (.let d :: ds) k
        else attachD (keep ++ ds')
          (.let { d with value := .fap (resetMName n M) args } (rmCode [] k))
      | _ => rmCode (.let d :: ds) k
    | _ => rmCode (.let d :: ds) k
  | .inc x n cc pp k _ => rmCode (.inc x n cc pp :: ds) k
  | .dec x n cc pp o k _ => rmCode (.dec x n cc pp o :: ds) k
  | .jp d k => rmCode (.jp (funWith d (rmCode [] d.value)) :: ds) k
  | .cases cs =>
    attachD ds (.cases (cs.updateAlts (cs.alts.attach.map fun ⟨a, _⟩ => altWith a (rmCode [] a.getCode))))
  | .uset x i y k _ => rmCode (.uset x i y :: ds) k
  | .sset x i off y ty k _ => rmCode (.sset x i off y ty :: ds) k
  | c => attachD ds c
termination_by c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (cases d; simp [FunDecl.value]; omega)
    | (rename_i h; have := Array.sizeOf_lt_of_mem h; have := Alt.sizeOf_getCode_lt a
       have := Cases.sizeOf_alts_lt cs; omega)

/-- The masked resets that code calls. -/
def rmShapes : Code .impure → List (Nat × Nat)
  | .let d k =>
    (match d.value with
     | .fap (.num (.num `_rcb_resetm n) M) _ _ => [(n, M)]
     | _ => []) ++ rmShapes k
  | .jp d k => rmShapes d.value ++ rmShapes k
  | .cases cs => cs.alts.attach.toList.flatMap fun ⟨a, _⟩ => rmShapes a.getCode
  | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _ => rmShapes k
  | _ => []
termination_by c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (cases d; simp [FunDecl.value]; omega)
    | (rename_i h; have := Array.sizeOf_lt_of_mem h; have := Alt.sizeOf_getCode_lt a
       have := Cases.sizeOf_alts_lt cs; omega)

/-- The program after the RC pass with the masked resets, and their shapes. -/
def rmProg (P : IProg) (fs : List Name) : IProg × List (Nat × Nat) :=
  let tr (d : Decl .impure) : Decl .impure :=
    match d.value with
    | .code b => { d with value := .code (rmCode [] b) }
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

/-! ## Self tail calls for the loop pass -/

/-- A self tail call `let z := self ys; return z` becomes `let z := self ys; inc z 0; return z`. The
    `inc` by `0` emits nothing, so the emitted block is the call and the return; `compileDecl` then
    does not emit its own loop (`hasSelfTail`), and the loop pass (`PureVeir.Compiler.LoopTail`)
    turns the block into the jump. -/
def markTail (self : Name) : Code .impure → Code .impure
  | .let d k =>
    if (match d.value, k with
      | .fap f _ _, .return x => f == self && x == d.fvarId
      | _, _ => false) then .let d (RC.mkInc d.fvarId 0 k)
    else .let d (markTail self k)
  | .jp d k => .jp (funWith d (markTail self d.value)) (markTail self k)
  | .cases cs =>
    .cases (cs.updateAlts (cs.alts.attach.map fun ⟨a, _⟩ => altWith a (markTail self a.getCode)))
  | .uset x i y k h => .uset x i y (markTail self k) h
  | .sset x i off y ty k h => .sset x i off y ty (markTail self k) h
  | c => c
termination_by c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (cases d; simp [FunDecl.value]; omega)
    | (rename_i h; have := Array.sizeOf_lt_of_mem h; have := Alt.sizeOf_getCode_lt a
       have := Cases.sizeOf_alts_lt cs; omega)

/-- `markTail` in a declaration. -/
def markTailD (d : Decl .impure) : Decl .impure :=
  match d.value with
  | .code b => { d with value := .code (markTail d.name b) }
  | .extern _ => d

/-- `markTail` in every declaration. -/
def tailProg (P : IProg) : IProg := { P with decl? := fun f => (P.decl? f).map markTailD }

end PureVeir.Compiler.RCB

namespace PureVeir.Compiler

open Lean Lean.Compiler.LCNF PureVeir.Impure

/-- **The check of the header** of the object `x0` before its memory is taken: `k9` is true if the
    count is `1` and the header states `n` fields. So a program need not show the size of the object:
    one of another size takes the path of a shared object. -/
def hdrOps (n : Nat) : List MOp :=
  [MOp.load "k1" (MTy.i 32) "x0", MOp.const "k2" (MTy.i 32) 1, MOp.icmp "k3" 0 (MTy.i 32) "k1" "k2",
   MOp.gep "k5" "x0" 6, MOp.load "k6" (MTy.i 8) "k5", MOp.const "k7" (MTy.i 8) (n : Nat),
   MOp.icmp "k8" 0 (MTy.i 8) "k6" "k7", MOp.binop "k9" "and" (MTy.i 1) "k3" "k8"]

/-- The reset named `f` of `n` fields with the mask `M`. A box is no object and gives the token box
    `0`. If `m_rc = 1` and the header states `n` fields (`hdrOps`), the fields outside `M` are
    decremented (the references of the fields in `M` pass to their projections, whose increments were
    removed), `m_other := 0`, and `x` is the token; otherwise the fields in `M` are incremented (the
    removed increments), `x` is decremented, and the token is the box `0` (Lean's `ExpandResetReuse`,
    fast and slow path). -/
def resetGen (P : IProg) (f : Name) (n M : Nat) : Except CompileError MFunc := do
  let g : GenM Unit := do
    let x ← fresh "x"
    let i ← fresh; emit (.cast i "ptrtoint" .ptr (.i 64) x)
    let one ← constI 64 1
    emit (.binop "k10" "and" (.i 64) i one)
    let isB ← fresh; emit (.icmp isB 0 (.i 64) "k10" one)
    terminate (.condBr isB "box" [] "chk" [])
    startBlock "box" []
    emit (.cast "k11" "inttoptr" (.i 64) .ptr one)
    terminate (.ret ("k11", .ptr))
    startBlock "chk" []
    modify fun s => { s with ops := s.ops ++ (hdrOps n).toArray }
    terminate (.condBr "k9" "uniq" [] "shared" [])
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
  let (blocks, _) ← runFn (dummyCtx P f) {} [("x0", .ptr)] g
  return { name := mangle (nameStr f), params := [.ptr], ret := .ptr, blocks }

/-- `_rcb_reset.n(x)`: the reset without a mask. -/
def resetFn (P : IProg) (n : Nat) : Except CompileError MFunc := resetGen P (RCB.resetName n) n 0

/-- `_rcb_resetm.n.M(x)`: the reset with the mask `M`. -/
def resetMFn (P : IProg) (n M : Nat) : Except CompileError MFunc := resetGen P (RCB.resetMName n M) n M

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
    with the new fields `y₁ … yₙ` and the check of the header (`hdrOps`). An object of count `1` with
    `n` fields is refilled in place after the decrements of its fields; on any other object `pg_dec(x)`
    and a new object. -/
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
    modify fun s => { s with ops := s.ops ++ (hdrOps n).toArray }
    terminate (.condBr "k9" "inplace" [] "decf" [])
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
    without `chk`): no reset, the reuse that releases the old fields (`reuseFnD`); `rrd.jp := false`:
    no tokens across join points (the old rule); `bitTag` (for
    the bit tags): a `cases` that passes `bitPlan` tests the low bit of the pointer;
    `tail`: self tail calls are left to the loop pass (`tailProg`). -/
def compileProgRCBR (P : IProg) (roots : List Name) (rr alloc count : Bool) (projB : Bool := true)
    (mask : Bool := true) (chk : Bool := false) (rrd : RCB.RMode := false) (bitTag : Bool := false)
    (tail : Bool := false) :
    Except CompileError Compiled := do
  let chk := chk && !count
  let rrd : RCB.RMode := { rrd with d := rrd.d && !count && !chk }
  let (P1, shapes) := if rr then RCB.rrProg P roots chk rrd else (P, [])
  let keep := shapes.map fun
    | (n, none) => if chk then RCB.resetTName n else RCB.resetName n
    | (n, some t) => RCB.reuseName t n
  let S := RCB.inferBorrow P1 (roots ++ keep) projB
  let P2 := RCB.rcProgB P1 S true projB
  let (P3, mshapes) :=
    if rr && mask && !chk && !rrd.d then RCB.rmProg P2 (RCB.reach P1 (roots ++ keep)) else (P2, [])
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

end PureVeir.Compiler
