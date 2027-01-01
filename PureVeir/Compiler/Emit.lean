module

public import PureVeir.Compiler.Mlir
public import PureVeir.Semantics.Impure
public import PureVeir.Semantics.NatCall
public import Std.Data.HashMap
import all Lean.Compiler.LCNF.Basic

/-!
# The emitter: λpure to VeIR's LLVM dialect

`compileProg P roots` translates the declarations of the λpure program `P` reachable from `roots`
to an `MModule` (design §2–§3.5). The value representation is Lean's (v4.36.0, `lean.h`), with
`rc = 0` in every header written:

* an object (`obj`, `tobj`, `tagged`, erased and void types) is an `!llvm.ptr`; a scalar
  (`UInt8`, `UInt16`, `UInt32`, `UInt64`, `USize`) is an `iN` value (`USize` is `i64`);
* a constructor with fields is a `pg_alloc`ed object `[header; objs; usize fields; scalar bytes]`
  with the header `tag << 56 | size << 48` (as an `i64`: `m_rc = 0` in bytes 0–3, `m_cs_sz = 0`,
  `m_other = size` at byte 6, `m_tag = cidx` at byte 7);
* a constructor without fields, an erased value and a small number `n` are `inttoptr (2n+1)`;
* a closure is `[header tag 245, other 0; m_fun; arity:u16; num_fixed:u16; pad; objs]`, with
  `m_fun = addressof @f._clo` (`lean_alloc_closure` writes `m_other = 0`);
* a scalar enters an object slot boxed (`lean_box`, or a ctor object with tag 0 and 8 scalar bytes
  for `UInt64`/`USize`, as `lean_box_uint64`), and is unboxed when read into a scalar binder.

Every construct outside the fragment is an error that names it (`CompileError.unsupported`).
The builtins of the fragment are `Nat` arithmetic and comparisons and fixed-width operations
(`builtinSig`), emitted as functions of the module. Their fast path computes on boxed numbers
inline; their slow path calls the entry point of Lean's runtime that Lean's own emitter calls
(`lean.h`): a `Nat` argument that is not a box goes to `lean_nat_big_*` (`natBigFn?`), a result of
`2^63` or more to `lean_big_usize_to_nat` (`Nat.add`), `lean_nat_overflow_mul` (`Nat.mul`),
`lean_big_uint64_to_nat`/`lean_big_usize_to_nat` (`toNat` of 64-bit numbers), and a big argument of
`UIntN.ofNat` to `lean_uintN_of_big_nat`. The external `pg_unsupported`, whose
interpretation fails, remains for what the runtime does not provide: `getObjTagNat` of an object
with the tag of a runtime number (`LeanMPZ`, 250), whose λpure meaning (the number) is not the
runtime's (250); `ofNatTruncate` and `Char.ofNatAux` of a big argument.
-/

@[expose] public section

namespace PureVeir.Compiler

open Lean Lean.Compiler.LCNF PureVeir.Impure

inductive CompileError where
  /-- A construct outside the fragment, named. -/
  | unsupported (what : String)
  /-- An inconsistency of the input (arity, unknown variable). -/
  | malformed (what : String)
  deriving Inhabited, Repr

instance : ToString CompileError where
  toString
    | .unsupported w => s!"unsupported: {w}"
    | .malformed w => s!"malformed: {w}"

/-- The representation of a λpure type. -/
inductive RTy where
  | obj
  /-- A scalar of `w` bits. -/
  | u (w : Nat)
  deriving BEq, Inhabited, Repr, DecidableEq

def RTy.mty : RTy → MTy
  | .obj => .ptr
  | .u w => .i w

def rtyOf (ty : Expr) : Except CompileError RTy :=
  match ty with
  | .const ``UInt8 [] => .ok (.u 8)
  | .const ``UInt16 [] => .ok (.u 16)
  | .const ``UInt32 [] => .ok (.u 32)
  | .const ``UInt64 [] => .ok (.u 64)
  | .const ``USize [] => .ok (.u 64)
  | .const `obj [] | .const `tobj [] | .const `tagged [] => .ok .obj
  | .const ``lcErased [] | .const ``lcVoid [] => .ok .obj
  | .const ``Float [] | .const ``Float32 [] => .error (.unsupported "type Float")
  | ty => .error (.unsupported s!"type {ty}")

/-! ## The layout (Lean v4.36.0, `lean.h`, 64 bits) -/

/-- The header word `m_rc = 0, m_cs_sz = 0, m_other = other, m_tag = tag` as an `i64`
    (little-endian: `m_other` is byte 6, `m_tag` byte 7). -/
def headerWord (tag other : Nat) : Nat := tag * 2 ^ 56 + other * 2 ^ 48
/-- The byte offset of object field `k` of a constructor (`lean_ctor_get`). -/
def ctorObjOff (k : Nat) : Nat := 8 + 8 * k
/-- The byte offset of a scalar field (`lean_ctor_set_uint*` with offset `8 n + off`, and
    `lean_ctor_set_usize` with `n = i`, `off = 0`). -/
def ctorScalarOff (n off : Nat) : Nat := 8 + 8 * n + off
/-- The size of a constructor object (`lean_alloc_ctor`): header, object fields, `usize`
    fields, scalar bytes. -/
def ctorBytes (size usize ssize : Nat) : Nat := 8 + 8 * size + 8 * usize + ssize
/-- Offsets in a closure (`lean_closure_object`). -/
def cloFunOff : Nat := 8
def cloArityOff : Nat := 16
def cloNumFixedOff : Nat := 18
def cloObjOff (k : Nat) : Nat := 24 + 8 * k
/-- `LeanClosure`, the tag of a closure. -/
def cloTag : Nat := 245
/-- `lean_box n`. -/
def boxWord (n : Nat) : Nat := 2 * n + 1

/-! ## Builtins of the fragment -/

/-- The fixed-width types with their widths (`USize` is 64 bits). -/
def uintWidth? : Name → Option Nat
  | `UInt8 => some 8 | `UInt16 => some 16 | `UInt32 => some 32 | `UInt64 => some 64
  | `USize => some 64 | _ => none

/-- A builtin of a fixed-width type: `UIntN.op` with the width, or `Nat.toUIntN` (op `ofNat`). -/
def uintOp? : Name → Option (Nat × String)
  | .str (.str .anonymous "Nat") s =>
    if s.startsWith "to" then (uintWidth? (Name.mkSimple (s.drop 2).toString)).map (·, "ofNat")
    else none
  | .str ty s => (uintWidth? ty).map (·, s)
  | _ => none

/-- The signature of a fixed-width builtin of width `w`, by operation (as `uintOp` of
    `PureVeir.Mono`, without `log2`). -/
def uintSig (w : Nat) : String → Option (List RTy × RTy)
  | "add" | "sub" | "mul" | "div" | "mod" | "land" | "lor" | "xor" | "shiftLeft"
  | "shiftRight" => some ([.u w, .u w], .u w)
  | "complement" | "neg" => some ([.u w], .u w)
  | "ofNat" | "ofNatLCNF" | "ofNatTruncate" => some ([.obj], .u w)
  | "toNat" => some ([.u w], .obj)
  | "toUInt8" => some ([.u w], .u 8)
  | "toUInt16" => some ([.u w], .u 16)
  | "toUInt32" => some ([.u w], .u 32)
  | "toUInt64" | "toUSize" => some ([.u w], .u 64)
  | "decEq" | "beq" | "decLt" | "blt" | "decLe" | "ble" => some ([.u w, .u w], .u 8)
  | _ => none

/-- The builtins of the fragment: parameter and result representations. -/
def builtinSig (f : Name) : Option (List RTy × RTy) :=
  match f with
  | ``Nat.add | ``Nat.sub | ``Nat.mul | ``Nat.div | ``Nat.mod
  | ``Nat.land | ``Nat.lor | ``Nat.xor | ``Nat.shiftRight => some ([.obj, .obj], .obj)
  | ``Nat.decEq | ``Nat.decLt | ``Nat.decLe | ``Nat.beq | ``Nat.blt | ``Nat.ble =>
    some ([.obj, .obj], .u 8)
  | ``Nat.pred => some ([.obj], .obj)
  | ``getObjTagNat => some ([.obj, .obj], .obj)
  | ``Char.ofNatAux => some ([.obj, .obj], .u 32)
  | f => match natCall? f with
    | some e => some (List.replicate e.ar .obj, .obj)
    | none => (uintOp? f).bind fun (w, op) => uintSig w op

/-- The signature of a realised builtin of pass B's table (`realCall?`): objects. -/
def realSig? (f : Name) : Option (List RTy × RTy) :=
  match f with
  | ``Array.size | ``Array.pop | ``Array.emptyWithCapacity | ``Array.mkEmpty => some ([.obj, .obj], .obj)
  | ``Array.push | ``Array.replicate => some ([.obj, .obj, .obj], .obj)
  | ``Array.getInternal | ``Array.set! | ``Array.swapIfInBounds =>
    some ([.obj, .obj, .obj, .obj], .obj)
  | ``Array.set => some ([.obj, .obj, .obj, .obj, .obj], .obj)
  | ``Array.swap => some ([.obj, .obj, .obj, .obj, .obj, .obj], .obj)
  | ``Int.ofNat | ``Int.negSucc | ``Int.neg | ``Int.natAbs => some ([.obj], .obj)
  | ``Int.add | ``Int.sub | ``Int.mul | ``Int.ediv | ``Int.emod | ``Int.tdiv | ``Int.tmod =>
    some ([.obj, .obj], .obj)
  | ``Int.divExact => some ([.obj, .obj, .obj], .obj)
  | _ => none

/-! ## The generation monad -/

structure FnState where
  next : Nat := 0
  blocks : Array MBlock := #[]
  cur : String := "entry"
  curArgs : List MArg := []
  ops : Array MOp := #[]

structure ModState where
  /-- Global names referenced by `fap` or `pap`, to be compiled. -/
  refs : Array Name := #[]
  /-- Names whose `._clo` companion is needed. -/
  clos : Array Name := #[]
  /-- The byte width of a scalar field, by constructor name and semantic key `n + off`. -/
  widths : Array ((Name × Nat) × Nat) := #[]

structure FnCtx where
  prog : IProg
  self : Name
  selfParams : List RTy
  selfRet : RTy
  /-- The loop header for self tail calls, if the function has one. -/
  loop : Option String
  /-- The application protocol of `fvar`: `false`, a chain of `pg_apply_1` calls (one argument
      each); `true`, one call of the wrapper `pg_apply_w<k>` of the number `k` of arguments, which
      calls `pg_apply_n`. -/
  applyN : Bool := false

abbrev GenM := ReaderT FnCtx (StateT FnState (StateT ModState (Except CompileError)))

def throwU {α} (w : String) : GenM α := throw (.unsupported w)
def throwM {α} (w : String) : GenM α := throw (.malformed w)

def fresh (pfx : String := "v") : GenM String :=
  modifyGet fun s => (s!"{pfx}{s.next}", { s with next := s.next + 1 })

def emit (o : MOp) : GenM Unit := modify fun s => { s with ops := s.ops.push o }

def terminate (t : MTerm) : GenM Unit := modify fun s =>
  { s with blocks := s.blocks.push { label := s.cur, args := s.curArgs, ops := s.ops, term := t },
           ops := #[], cur := "dead", curArgs := [] }

def startBlock (l : String) (args : List MArg) : GenM Unit := modify fun s =>
  { s with cur := l, curArgs := args, ops := #[] }

def addRef (f : Name) : GenM Unit := modifyThe ModState fun s =>
  if s.refs.contains f then s else { s with refs := s.refs.push f }

def addClo (f : Name) : GenM Unit := modifyThe ModState fun s =>
  if s.clos.contains f then s else { s with clos := s.clos.push f }

def addWidth (c : Name) (key w : Nat) : GenM Unit := modifyThe ModState fun s =>
  if s.widths.any (·.1 == (c, key)) then s else { s with widths := s.widths.push ((c, key), w) }

def constI (w : Nat) (v : Int) : GenM String := do
  let r ← fresh "c"; emit (.const r (.i w) v); return r

/-- `inttoptr (2k+1)`: `lean_box k`. -/
def boxConst (k : Nat) : GenM String := do
  let c ← constI 64 (boxWord k)
  let r ← fresh; emit (.cast r "inttoptr" (.i 64) .ptr c); return r

/-- `pg_alloc(bytes)` and the header `tag << 56 | other << 48`. -/
def allocObj (bytes tag other : Nat) : GenM String := do
  let n ← constI 64 bytes
  let p ← fresh "o"
  emit (.call p .ptr "pg_alloc" [(n, .i 64)])
  let h ← constI 64 (headerWord tag other)
  emit (.store h (.i 64) p)
  return p

/-- The address `p + off`. -/
def at_ (p : String) (off : Nat) : GenM String := do
  if off == 0 then return p
  let r ← fresh "a"; emit (.gep r p off); return r

def storeAt (v : String) (ty : MTy) (p : String) (off : Nat) : GenM Unit := do
  emit (.store v ty (← at_ p off))

def loadAt (ty : MTy) (p : String) (off : Nat) : GenM String := do
  let q ← at_ p off
  let r ← fresh; emit (.load r ty q); return r

/-- Convert a value between representations: box, unbox, or change the width. -/
def coerce (v : String) (src dst : RTy) : GenM String := do
  match src, dst with
  | .obj, .obj => return v
  | .u a, .u b =>
    if a == b then return v
    let r ← fresh
    emit (.cast r (if a < b then "zext" else "trunc") (.i a) (.i b) v)
    return r
  | .u w, .obj =>
    if w ≤ 32 then
      let z ← if w == 64 then pure v else do
        let z ← fresh; emit (.cast z "zext" (.i w) (.i 64) v); pure z
      let one ← constI 64 1
      let s ← fresh; emit (.binop s "shl" (.i 64) z one)
      let o ← fresh; emit (.binop o "or" (.i 64) s one)
      let r ← fresh; emit (.cast r "inttoptr" (.i 64) .ptr o)
      return r
    else
      -- `lean_box_uint64`: `lean_alloc_ctor(0, 0, 8)` and the value at offset 8
      let p ← allocObj (ctorBytes 0 0 8) 0 0
      storeAt v (.i 64) p (ctorScalarOff 0 0)
      return p
  | .obj, .u w =>
    if w ≤ 32 then
      let i ← fresh; emit (.cast i "ptrtoint" .ptr (.i 64) v)
      let one ← constI 64 1
      let s ← fresh; emit (.binop s "lshr" (.i 64) i one)
      let r ← fresh; emit (.cast r "trunc" (.i 64) (.i w) s)
      return r
    else loadAt (.i 64) v 8

/-! ## Environments -/

structure Env where
  vars : Std.HashMap FVarId (String × RTy) := {}
  jps : Std.HashMap FVarId (String × List RTy) := {}
  /-- The constructor a variable was bound to, for the widths of its scalar fields. -/
  ctors : Std.HashMap FVarId Name := {}

def Env.var (env : Env) (x : FVarId) : GenM (String × RTy) :=
  match env.vars[x]? with
  | some v => pure v
  | none => throwM s!"unknown variable {x.name}"

def argOf (env : Env) : Arg .impure → GenM (String × RTy)
  | .fvar x => env.var x
  | _ => return (← boxConst 0, .obj)

def argAs (env : Env) (a : Arg .impure) (t : RTy) : GenM String := do
  let (v, s) ← argOf env a
  coerce v s t

/-- The signature of a global name: of its declaration, or of a builtin of the fragment. -/
def sigOf (f : Name) : GenM (List RTy × RTy) := do
  let P := (← read).prog
  match P.decl? f with
  | some d =>
    match d.value with
    | .code _ =>
      let ps ← d.params.toList.mapM fun p => liftExcept (rtyOf p.type)
      let r ← liftExcept (rtyOf d.type)
      return (ps, r)
    | .extern _ => throwU s!"extern declaration {f}"
  | none =>
    match builtinSig f with
    | some s => return s
    | none =>
      match realSig? f with
      | some s => return s
      | none =>
        if (P.prim? f).isSome then throwU s!"builtin {f}" else throwM s!"unknown function {f}"
where liftExcept {α} : Except CompileError α → GenM α
  | .ok a => pure a
  | .error e => throw e

def rty (ty : Expr) : GenM RTy :=
  match rtyOf ty with
  | .ok t => pure t
  | .error e => throw e

/-! ## Values and code -/

def litOf (l : LitValue) (bt : RTy) : GenM String := do
  let (k, t) : Nat × RTy := match l with
    | .nat n => (n, .obj)
    | .uint8 v => (v.toNat, .u 8)
    | .uint16 v => (v.toNat, .u 16)
    | .uint32 v => (v.toNat, .u 32)
    | .uint64 v => (v.toNat, .u 64)
    | .usize v => (v.toNat, .u 64)
    | .str _ => (0, .obj)
  if let .str _ := l then throwU "string literal"
  match t, bt with
  | .obj, .obj => if k < 2 ^ 63 then boxConst k else throwU s!"Nat literal {k} ≥ 2^63"
  | .obj, .u w => constI w k
  | .u w, _ => do let c ← constI w k; coerce c (.u w) bt

/-- The name of the wrapper `pg_apply_w<k>(c, x₁, …, xₖ)`. -/
def applyWrapName (k : Nat) : String := s!"pg_apply_w{k}"

/-- `fvar f args` as a chain of `pg_apply_1` calls, one per argument. -/
def genFvarChain (env : Env) (f : FVarId) (args : Array (Arg .impure)) (bt : RTy) :
    GenM String := do
  let (c, t) ← env.var f
  let mut c ← coerce c t .obj
  for a in args do
    let x ← argAs env a .obj
    let r ← fresh
    emit (.call r .ptr "pg_apply_1" [(c, .ptr), (x, .ptr)])
    c := r
  coerce c .obj bt

/-- One argument of `pg_apply_w<k>`: the argument as an object, appended. -/
def applyArgStep (env : Env) (a : Arg .impure) (xs : Array MArg) : GenM (ForInStep (Array MArg)) :=
  argAs env a .obj >>= fun x => pure (.yield (xs.push (x, .ptr)))

/-- `fvar f args` with `k ≥ 1` arguments as one call `pg_apply_w<k>(c, x₁, …, xₖ)`. -/
def genFvarN (env : Env) (f : FVarId) (args : Array (Arg .impure)) (bt : RTy) :
    GenM String :=
  env.var f >>= fun (c, t) => coerce c t .obj >>= fun c =>
    if args.isEmpty then coerce c .obj bt
    else
      forIn args.toList #[(c, .ptr)] (applyArgStep env) >>= fun xs =>
        fresh >>= fun r =>
          emit (.call r .ptr (applyWrapName args.size) xs.toList) >>= fun _ => coerce r .obj bt

/-- `fvar f args` by the protocol of the context (`FnCtx.applyN`). -/
def genFvar (env : Env) (f : FVarId) (args : Array (Arg .impure)) (bt : RTy) : GenM String :=
  fun ctx => (if ctx.applyN then genFvarN env f args bt else genFvarChain env f args bt) ctx

def genLet (env : Env) (v : LetValue .impure) (bt : RTy) : GenM String := do
  match v with
  | .lit l => litOf l bt
  | .erased => if bt == .obj then boxConst 0 else constI (match bt with | .u w => w | _ => 64) 0
  | .ctor i args _ =>
    if args.size != i.size then throwM s!"constructor {i.name}: {args.size} fields, size {i.size}"
    if i.size == 0 && i.usize == 0 && i.ssize == 0 then
      match bt with
      | .obj => boxConst i.cidx
      | .u w => constI w i.cidx
    else
      let p ← allocObj (ctorBytes i.size i.usize i.ssize) i.cidx i.size
      for h : k in [0:args.size] do
        let a ← argAs env args[k] .obj
        storeAt a .ptr p (ctorObjOff k)
      coerce p .obj bt
  | .oproj i x _ =>
    let (p, _) ← env.var x
    let r ← loadAt .ptr p (ctorObjOff i)
    coerce r .obj bt
  | .uproj i x _ =>
    let (p, _) ← env.var x
    let r ← loadAt (.i 64) p (ctorScalarOff i 0)
    coerce r (.u 64) bt
  | .sproj n off x _ =>
    let (p, _) ← env.var x
    let .u w := bt | throwU "sproj into an object binder"
    if let some c := env.ctors[x]? then addWidth c (n + off) (w / 8)
    loadAt (.i w) p (ctorScalarOff n off)
  | .fap f args _ =>
    let (ps, r) ← sigOf f
    if ps.length != args.size then throwM s!"fap {f}: {args.size} arguments, arity {ps.length}"
    let vs ← (args.toList.zip ps).mapM fun (a, t) => do return (← argAs env a t, t.mty)
    addRef f
    let x ← fresh
    emit (.call x r.mty (mangle (nameStr f)) vs)
    coerce x r bt
  | .pap f args _ =>
    let (ps, _) ← sigOf f
    if args.size ≥ ps.length then throwM s!"pap {f}: {args.size} arguments, arity {ps.length}"
    addRef f; addClo f
    let p ← allocObj (cloObjOff args.size) cloTag 0
    let fn ← fresh "f"; emit (.addressof fn (mangle (nameStr f) ++ "._clo"))
    storeAt fn .ptr p cloFunOff
    storeAt (← constI 16 ps.length) (.i 16) p cloArityOff
    storeAt (← constI 16 args.size) (.i 16) p cloNumFixedOff
    for h : k in [0:args.size] do
      storeAt (← argAs env args[k] .obj) .ptr p (cloObjOff k)
    coerce p .obj bt
  | .fvar f args => genFvar env f args bt
  | .const .. => throwU "let value const"
  | .proj .. => throwU "let value proj"
  | .reset .. => throwU "reset"
  | .reuse .. => throwU "reuse"
  | .box .. => throwU "box"
  | .unbox .. => throwU "unbox"
  | .isShared .. => throwU "isShared"

theorem Alt.sizeOf_getCode_lt (a : Alt .impure) : sizeOf a.getCode < sizeOf a := by
  cases a <;> simp [Alt.getCode] <;> omega

theorem Cases.sizeOf_alts_lt (cs : Cases .impure) : sizeOf cs.alts < sizeOf cs := by
  cases cs; simp only [Cases.alts]; simp; omega

/-- Whether code contains a self tail call `let x := fap self ys; return x`. -/
def hasSelfTail (self : Name) : Code .impure → Bool
  | .let d k =>
    (match d.value, k with
     | .fap f _ _, .return x => f == self && x == d.fvarId
     | _, _ => false) || hasSelfTail self k
  | .jp d k => hasSelfTail self d.value || hasSelfTail self k
  | .cases cs => cs.alts.attach.any fun ⟨a, _⟩ =>
    (match a with | .alt .. => false | .ctorAlt .. => true | .default .. => true) && hasSelfTail self a.getCode
  | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ => hasSelfTail self k
  | _ => false
termination_by c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (cases d; simp [FunDecl.value]; omega)
    | (rename_i h; have := Array.sizeOf_lt_of_mem h; have := Alt.sizeOf_getCode_lt a
       have := Cases.sizeOf_alts_lt cs; omega)

/-- The tag of an object as an `i64`: `n` for `lean_box n`, else the tag byte. Ends the current
    block and starts the block that receives the tag. -/
def objTag (p : String) : GenM String := do
  let i ← fresh; emit (.cast i "ptrtoint" .ptr (.i 64) p)
  let one ← constI 64 1
  let lo ← fresh; emit (.binop lo "and" (.i 64) i one)
  let isS ← fresh; emit (.icmp isS 0 (.i 64) lo one)
  let lS ← fresh "sc"; let lO ← fresh "ob"; let lT ← fresh "tag"
  terminate (.condBr isS lS [] lO [])
  startBlock lS []
  let t1 ← fresh; emit (.binop t1 "lshr" (.i 64) i one)
  terminate (.br lT [(t1, .i 64)])
  startBlock lO []
  let b ← loadAt (.i 8) p 7
  let t2 ← fresh; emit (.cast t2 "zext" (.i 8) (.i 64) b)
  terminate (.br lT [(t2, .i 64)])
  let t ← fresh "t"
  startBlock lT [(t, .i 64)]
  return t

/-! ## The constructor test by the pointer alone

A constructor without fields is a box (low bit 1), a constructor with fields an object (low bit 0).
When all objects that a `cases` can meet take one alternative, the low bit selects that alternative
and the tag byte of the header is not read. `bitPlan` is the check on the alternatives of one
`cases`; it uses the `CtorInfo` of the alternatives only. That an object with the tag of an
alternative has fields exactly when the alternative's constructor has is a typing fact of the source
(`WellTagged`, `PureVeir.Proof.SimCfg`): the semantics of `cases` compares tags and does not state it. -/

/-- The constructor has fields: it is an object at run time, not a box. -/
def ctorHasFields (i : CtorInfo) : Bool := !(i.size == 0 && i.usize == 0 && i.ssize == 0)

/-- The constructor of an alternative, if it has one. -/
def altCtor? : Alt .impure → Option CtorInfo
  | .ctorAlt i _ _ => some i
  | .default _ => none
  | .alt _ _ _ _ => none

/-- The alternative is the default. -/
def altIsDefault : Alt .impure → Bool
  | .ctorAlt _ _ _ => false
  | .default _ => true
  | .alt _ _ _ _ => false

/-- **The check for the bit form** of a `cases` on an object. `some (some K)`: no default, `K` is the
    tag of the alternatives with fields, and some alternative has none: every object takes the
    alternative `K`. `some none`: a default, and no alternative has fields: every object takes the
    default. `none`: the tag is read as before (two constructors with fields; a constructor with
    fields next to a default, which may hide another one; a structure). -/
def bitPlan (cs : Cases .impure) : Option (Option Nat) :=
  let is := cs.alts.toList.filterMap altCtor?
  let dflt := cs.alts.toList.any altIsDefault
  match is.find? ctorHasFields with
  | none => if dflt && !is.isEmpty then some none else none
  | some i =>
    if !dflt && is.all (fun j => ctorHasFields j == (j.cidx == i.cidx)) &&
        is.any (fun j => !ctorHasFields j) then some (some i.cidx) else none

/-- `bitPlan` when the flag is set (`bitTag`) and the discriminant is an object. -/
def bitPlanIf : Bool → RTy → Cases .impure → Option (Option Nat)
  | false, _, _ => none
  | true, .obj, cs => bitPlan cs
  | true, .u _, _ => none

/-- The low bit of `p`: the registers of the address, of the constant 1 and of "is a box". -/
def bitTest (p : String) : GenM (String × String × String) := do
  let i ← fresh; emit (.cast i "ptrtoint" .ptr (.i 64) p)
  let one ← constI 64 1
  let lo ← fresh; emit (.binop lo "and" (.i 64) i one)
  let isS ← fresh; emit (.icmp isS 0 (.i 64) lo one)
  return (i, one, isS)

/-- The label that objects take: the alternative of the tag `K`, or the default. -/
def bitObjLabel (K : Option Nat) (alts : List (Nat × String × Nat)) (ld : String) : String :=
  ((alts.find? fun e => some e.1 == K).map (·.2.1)).getD ld

/-- The alternatives that boxes take. -/
def bitBoxAlts (K : Option Nat) (alts : List (Nat × String × Nat)) : List (Nat × String × Nat) :=
  alts.filter fun e => !(some e.1 == K)

/-- The branch of the bit form; returns the label of the default block. With one alternative for
    the boxes and no default (two constructors in all) the bit selects the alternative and nothing
    is shifted; otherwise a box is shifted and switched on in a block of its own. -/
def bitDispatch (r : String × String × String) (K : Option Nat)
    (alts : List (Nat × String × Nat)) (dflt : Option Nat) : GenM String := do
  let ld ← fresh "dflt"
  let lO := bitObjLabel K alts ld
  match bitBoxAlts K alts, dflt with
  | [e], none => terminate (.condBr r.2.2 e.2.1 [] lO [])
  | S, _ =>
    let lS ← fresh "sc"
    terminate (.condBr r.2.2 lS [] lO [])
    startBlock lS []
    let t ← fresh; emit (.binop t "lshr" (.i 64) r.1 r.2.1)
    terminate (.switch t (.i 64) ld (S.map fun (k, l, _) => (k, l)))
  return ld

/-- The generator of code. `bitTag` lets a `cases` on an object that
    passes `bitPlan` test the low bit of the pointer instead of reading the tag. -/
def genCode (env : Env) : (c : Code .impure) → (bitTag : Bool := false) → GenM Unit
  | .let d k, bitTag => do
    let ctx ← read
    -- a self tail call: a branch to the loop header
    if let (.fap f args _, .return x, some loop) := (d.value, k, ctx.loop) then
      if f == ctx.self && x == d.fvarId && args.size == ctx.selfParams.length then
        let vs ← (args.toList.zip ctx.selfParams).mapM fun (a, t) => do
          return (← argAs env a t, t.mty)
        terminate (.br loop vs)
        return
    let bt ← rty d.type
    let v ← genLet env d.value bt
    let env := { env with vars := env.vars.insert d.fvarId (v, bt) }
    let env := match d.value with
      | .ctor i _ _ => { env with ctors := env.ctors.insert d.fvarId i.name }
      | _ => env
    genCode env k bitTag
  | .jp d k, bitTag => do
    let l ← fresh "jp"
    let ps ← d.params.toList.mapM fun p => rty p.type
    genCode { env with jps := env.jps.insert d.fvarId (l, ps) } k bitTag
    let names ← d.params.toList.mapM fun _ => fresh "p"
    startBlock l (names.zip (ps.map RTy.mty))
    let vars := (d.params.toList.zip (names.zip ps)).foldl
      (fun m (p, v) => m.insert p.fvarId v) env.vars
    genCode { env with vars } d.value bitTag
  | .jmp j args, _ => do
    let some (l, ps) := env.jps[j]? | throwM s!"unknown join point {j.name}"
    if ps.length != args.size then throwM s!"jmp {j.name}: {args.size} arguments, {ps.length} parameters"
    let vs ← (args.toList.zip ps).mapM fun (a, t) => do return (← argAs env a t, t.mty)
    terminate (.br l vs)
  | .cases cs, bitTag => do
    let (x, t) ← env.var cs.discr
    -- the tag and its width, or the low bit when that decides (`bitPlan`)
    let r : (String × Nat) ⊕ ((String × String × String) × Option Nat) ← match t with
      | .u w => pure (.inl (x, w))
      | .obj => match bitPlanIf bitTag .obj cs with
        | none => do pure (.inl (← objTag x, 64))
        | some K => do pure (.inr (← bitTest x, K))
    let mut seen : Array Nat := #[]
    -- the alternatives by index into `cs.alts`, so that the recursion is well founded
    let mut alts : Array (Nat × String × Nat) := #[]
    let mut dflt : Option Nat := none
    for h : j in [0:cs.alts.size] do
      match cs.alts[j] with
      | .ctorAlt i _ _ =>
        if !seen.contains i.cidx then
          seen := seen.push i.cidx
          alts := alts.push (i.cidx, ← fresh "alt", j)
      | .default _ => if dflt.isNone then dflt := some j
      | .alt .. => throwU "cases alternative `alt` (pure phase)"
    let ld ← match r with
      | .inl (tag, w) => do
        let ld ← fresh "dflt"
        terminate (.switch tag (.i w) ld (alts.toList.map fun (k, l, _) => (k, l)))
        pure ld
      | .inr (r, K) => bitDispatch r K alts.toList dflt
    for (_, l, j) in alts do
      startBlock l []
      if h : j < cs.alts.size then genCode env cs.alts[j].getCode bitTag
    startBlock ld []
    match dflt with
    | some j => if h : j < cs.alts.size then genCode env cs.alts[j].getCode bitTag
    | none => terminate .unreachable
  | .return x, _ => do
    let (v, t) ← env.var x
    let r := (← read).selfRet
    terminate (.ret (← coerce v t r, r.mty))
  | .unreach _, _ => terminate .unreachable
  | .uset x i y k _, bitTag => do
    let (p, _) ← env.var x
    let (v, t) ← env.var y
    storeAt (← coerce v t (.u 64)) (.i 64) p (ctorScalarOff i 0)
    genCode env k bitTag
  | .sset x n off y ty k _, bitTag => do
    let (p, _) ← env.var x
    let (v, t) ← env.var y
    let .u w ← rty ty | throwU "sset of an object type"
    if let some c := env.ctors[x]? then addWidth c (n + off) (w / 8)
    storeAt (← coerce v t (.u w)) (.i w) p (ctorScalarOff n off)
    genCode env k bitTag
  | .fun .., _ => throwU "local function"
  | .oset .., _ => throwU "oset"
  | .setTag .., _ => throwU "setTag"
  | .inc x n cc pp k _, bitTag => do
    -- `n` calls `pg_inc(x)` on an object (nothing on a scalar). The marked form
    -- (`check = false`, `persistent = true`, inserted by the pass after an allocation) initialises
    -- the header of the new object: `n` is the counted header word (`m_rc = 1`, `m_cs_sz`,
    -- `m_other`, `m_tag`), stored over the persistent header that `allocObj` wrote.
    let (p, t) ← env.var x
    if t == .obj then
      if !cc && pp then
        let h ← constI 64 n
        emit (.store h (.i 64) p)
      else
        for _ in [0:n] do
          let r ← fresh; emit (.call r .ptr "pg_inc" [(p, .ptr)])
    genCode env k bitTag
  | .dec x n _ _ _ k _, bitTag => do
    -- `n` calls `pg_dec(x)` on an object (nothing on a scalar)
    let (p, t) ← env.var x
    if t == .obj then
      for _ in [0:n] do
        let r ← fresh; emit (.call r .ptr "pg_dec" [(p, .ptr)])
    genCode env k bitTag
  | .del .., _ => throwU "del"
termination_by c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (cases d; simp [FunDecl.value]; omega)
    | (have h1 := Array.sizeOf_getElem cs.alts j h
       have h2 := Alt.sizeOf_getCode_lt cs.alts[j]
       have h3 := Cases.sizeOf_alts_lt cs
       omega)

/-- Run a generator for one function body: entry block with `params`. -/
def runFn (ctx : FnCtx) (ms : ModState) (params : List MArg) (g : GenM Unit) :
    Except CompileError (List MBlock × ModState) := do
  let ((_, fs), ms) ← ((g.run ctx).run { curArgs := params }).run ms
  return (fs.blocks.toList, ms)

/-- The function of a declaration. -/
def compileDecl (P : IProg) (ms : ModState) (d : Decl .impure) (applyN : Bool := false)
    (bitTag : Bool := false) :
    Except CompileError (MFunc × ModState) := do
  let .code body := d.value | throw (.unsupported s!"extern declaration {d.name}")
  let ps ← d.params.toList.mapM fun p => rtyOf p.type
  let r ← rtyOf d.type
  let loop := if hasSelfTail d.name body then some "loop" else none
  let ctx : FnCtx := { prog := P, self := d.name, selfParams := ps, selfRet := r, loop, applyN }
  let g : GenM Unit := do
    let names ← ps.mapM fun _ => fresh "x"
    let env0 := fun (names : List String) =>
      ({ vars := (d.params.toList.zip (names.zip ps)).foldl
          (fun m (p, v) => m.insert p.fvarId v) {} } : Env)
    match loop with
    | some l =>
      let lnames ← ps.mapM fun _ => fresh "l"
      terminate (.br l (names.zip (ps.map RTy.mty)))
      startBlock l (lnames.zip (ps.map RTy.mty))
      genCode (env0 lnames) body bitTag
    | none => genCode (env0 names) body bitTag
  -- the parameter names of the entry block are `x0, x1, ...` (the first fresh names)
  let params := (List.range ps.length).map (fun k => s!"x{k}") |>.zip (ps.map RTy.mty)
  let (blocks, ms) ← runFn ctx ms params g
  return ({ name := mangle (nameStr d.name), params := ps.map RTy.mty, ret := r.mty, blocks }, ms)

def dummyCtx (P : IProg) (n : Name) : FnCtx :=
  { prog := P, self := n, selfParams := [], selfRet := .obj, loop := none }

/-- `f._clo(ptr args) -> ptr`: load the arguments, unbox them, call `f`, box the result. -/
def compileClo (P : IProg) (ms : ModState) (f : Name) : Except CompileError (MFunc × ModState) := do
  let g : GenM Unit := do
    let (ps, r) ← sigOf f
    let a ← fresh "x"
    let mut vs : Array MArg := #[]
    for h : k in [0:ps.length] do
      let l ← loadAt .ptr a (8 * k)
      vs := vs.push (← coerce l .obj ps[k], ps[k].mty)
    let x ← fresh
    emit (.call x r.mty (mangle (nameStr f)) vs.toList)
    terminate (.ret (← coerce x r .obj, .ptr))
  let (blocks, ms) ← runFn (dummyCtx P f) ms [("x0", .ptr)] g
  return ({ name := mangle (nameStr f) ++ "._clo", params := [.ptr], ret := .ptr, blocks }, ms)

/-- `pg_apply_1(c, x)`: apply a closure to one argument (design §2.3). -/
def applyFn (P : IProg) : Except CompileError MFunc := do
  let g : GenM Unit := do
    let c ← fresh "x"; let x ← fresh "x"
    let ar ← loadAt (.i 16) c cloArityOff
    let nf ← loadAt (.i 16) c cloNumFixedOff
    let ar64 ← fresh; emit (.cast ar64 "zext" (.i 16) (.i 64) ar)
    let nf64 ← fresh; emit (.cast nf64 "zext" (.i 16) (.i 64) nf)
    let one ← constI 64 1
    let eight ← constI 64 8
    let nf1 ← fresh; emit (.binop nf1 "add" (.i 64) nf64 one)
    let lt ← fresh; emit (.icmp lt 6 (.i 64) nf1 ar64)
    let fixedBytes ← fresh; emit (.binop fixedBytes "mul" (.i 64) nf64 eight)
    terminate (.condBr lt "partial" [] "full" [])
    -- a larger closure: header, m_fun, arity and the fixed arguments copied, then `x`
    startBlock "partial" []
    let c24 ← constI 64 (cloObjOff 0)
    let oldSz ← fresh; emit (.binop oldSz "add" (.i 64) fixedBytes c24)
    let newSz ← fresh; emit (.binop newSz "add" (.i 64) oldSz eight)
    let d ← fresh "o"; emit (.call d .ptr "pg_alloc" [(newSz, .i 64)])
    emit (.memcpy d c oldSz)
    let nf1' ← fresh; emit (.cast nf1' "trunc" (.i 64) (.i 16) nf1)
    storeAt nf1' (.i 16) d cloNumFixedOff
    let slot ← fresh "a"; emit (.gepDyn slot d oldSz)
    emit (.store x .ptr slot)
    terminate (.ret (d, .ptr))
    -- saturated: the arguments in a stack array, then `m_fun(args)`
    startBlock "full" []
    let bytes ← fresh; emit (.binop bytes "mul" (.i 64) ar64 eight)
    let arr ← fresh "a"; emit (.alloca arr bytes)
    let src ← at_ c (cloObjOff 0)
    emit (.memcpy arr src fixedBytes)
    let slot ← fresh "a"; emit (.gepDyn slot arr fixedBytes)
    emit (.store x .ptr slot)
    let fp ← loadAt .ptr c cloFunOff
    let r ← fresh; emit (.callInd r .ptr fp [(arr, .ptr)])
    terminate (.ret (r, .ptr))
  let (blocks, _) ← runFn (dummyCtx P `pg_apply_1) {} [("x0", .ptr), ("x1", .ptr)] g
  return { name := "pg_apply_1", params := [.ptr, .ptr], ret := .ptr, blocks }

/-- `pg_apply_n(c, n, args)`: apply the closure `c` to the `n ≥ 1` pointers of the array `args`
    (`lean_apply_n`). With `rem = arity - nfixed` the arguments the closure
    still takes:
    * `n < rem` (`partial`): one new closure with the fixed arguments and the `n` new ones (one copy);
    * `n = rem` (`exact`): the fixed and the new arguments in a stack array, then `m_fun(array)`;
    * `n > rem` (`over`): the last `n - rem` arguments copied to a heap array `rest` first (a call
      keeps the heap and need not keep the stack), the saturated call on the first `rem`, then
      `pg_apply_n(result, n - rem, rest)`. -/
def applyNFn (P : IProg) : Except CompileError MFunc := do
  let g : GenM Unit := do
    let c ← fresh "x"; let n ← fresh "x"; let args ← fresh "x"
    let ar ← loadAt (.i 16) c cloArityOff
    let nf ← loadAt (.i 16) c cloNumFixedOff
    let ar64 ← fresh; emit (.cast ar64 "zext" (.i 16) (.i 64) ar)
    let nf64 ← fresh; emit (.cast nf64 "zext" (.i 16) (.i 64) nf)
    let eight ← constI 64 8
    let rem ← fresh; emit (.binop rem "sub" (.i 64) ar64 nf64)
    let fixedBytes ← fresh; emit (.binop fixedBytes "mul" (.i 64) nf64 eight)
    let newBytes ← fresh; emit (.binop newBytes "mul" (.i 64) n eight)
    let lt ← fresh; emit (.icmp lt 6 (.i 64) n rem)
    terminate (.condBr lt "partial" [] "check" [])
    -- fewer arguments than the closure takes: one copy with all of them
    startBlock "partial" []
    let c24 ← constI 64 (cloObjOff 0)
    let oldSz ← fresh; emit (.binop oldSz "add" (.i 64) fixedBytes c24)
    let newSz ← fresh; emit (.binop newSz "add" (.i 64) oldSz newBytes)
    let d ← fresh "o"; emit (.call d .ptr "pg_alloc" [(newSz, .i 64)])
    emit (.memcpy d c oldSz)
    let nfn ← fresh; emit (.binop nfn "add" (.i 64) nf64 n)
    let nfn16 ← fresh; emit (.cast nfn16 "trunc" (.i 64) (.i 16) nfn)
    storeAt nfn16 (.i 16) d cloNumFixedOff
    let slot ← fresh "a"; emit (.gepDyn slot d oldSz)
    emit (.memcpy slot args newBytes)
    terminate (.ret (d, .ptr))
    startBlock "check" []
    let eq ← fresh; emit (.icmp eq 0 (.i 64) n rem)
    terminate (.condBr eq "exact" [] "over" [])
    -- exactly the arguments the closure takes: `m_fun(fixed ++ args)`
    startBlock "exact" []
    let bytes ← fresh; emit (.binop bytes "mul" (.i 64) ar64 eight)
    let arr ← fresh "a"; emit (.alloca arr bytes)
    let src ← at_ c (cloObjOff 0)
    emit (.memcpy arr src fixedBytes)
    let slot ← fresh "a"; emit (.gepDyn slot arr fixedBytes)
    emit (.memcpy slot args newBytes)
    let fp ← loadAt .ptr c cloFunOff
    let r ← fresh; emit (.callInd r .ptr fp [(arr, .ptr)])
    terminate (.ret (r, .ptr))
    -- more arguments: the rest to the heap, the saturated call, then the rest applied
    startBlock "over" []
    let restN ← fresh; emit (.binop restN "sub" (.i 64) n rem)
    let restBytes ← fresh; emit (.binop restBytes "mul" (.i 64) restN eight)
    let remBytes ← fresh; emit (.binop remBytes "mul" (.i 64) rem eight)
    let rest ← fresh "o"; emit (.call rest .ptr "pg_alloc" [(restBytes, .i 64)])
    let rsrc ← fresh "a"; emit (.gepDyn rsrc args remBytes)
    emit (.memcpy rest rsrc restBytes)
    let bytes ← fresh; emit (.binop bytes "mul" (.i 64) ar64 eight)
    let arr ← fresh "a"; emit (.alloca arr bytes)
    let src ← at_ c (cloObjOff 0)
    emit (.memcpy arr src fixedBytes)
    let slot ← fresh "a"; emit (.gepDyn slot arr fixedBytes)
    emit (.memcpy slot args remBytes)
    let fp ← loadAt .ptr c cloFunOff
    let r ← fresh; emit (.callInd r .ptr fp [(arr, .ptr)])
    let r2 ← fresh; emit (.call r2 .ptr "pg_apply_n" [(r, .ptr), (restN, .i 64), (rest, .ptr)])
    terminate (.ret (r2, .ptr))
  let (blocks, _) ← runFn (dummyCtx P `pg_apply_n) {} [("x0", .ptr), ("x1", .i 64), ("x2", .ptr)] g
  return { name := "pg_apply_n", params := [.ptr, .i 64, .ptr], ret := .ptr, blocks }

/-- `pg_apply_w<k>(c, x₁, …, xₖ)`: the `k` arguments in a stack array, then
    `pg_apply_n(c, k, array)` (`lean_apply_k`). -/
def applyWrapFn (P : IProg) (k : Nat) : Except CompileError MFunc := do
  let g : GenM Unit := do
    let c ← fresh "x"
    let mut xs : Array String := #[]
    for _ in [0:k] do xs := xs.push (← fresh "x")
    let bytes ← constI 64 (8 * k)
    let arr ← fresh "a"; emit (.alloca arr bytes)
    for h : i in [0:xs.size] do
      let slot ← fresh "a"; emit (.gep slot arr (8 * i))
      emit (.store xs[i] .ptr slot)
    let nk ← constI 64 k
    let r ← fresh; emit (.call r .ptr "pg_apply_n" [(c, .ptr), (nk, .i 64), (arr, .ptr)])
    terminate (.ret (r, .ptr))
  let params := (List.range (k + 1)).map (fun i => (s!"x{i}", MTy.ptr))
  let (blocks, _) ← runFn (dummyCtx P (.mkSimple (applyWrapName k))) {} params g
  return { name := applyWrapName k, params := List.replicate (k + 1) .ptr, ret := .ptr, blocks }

/-- The entry point of Lean's runtime (`lean.h`, v4.36.0) for the slow path of a `Nat` builtin: an
    argument that is not a box. -/
def natBigFn? : Name → Option String
  | ``Nat.add => some "lean_nat_big_add"
  | ``Nat.sub | ``Nat.pred => some "lean_nat_big_sub"
  | ``Nat.mul => some "lean_nat_big_mul"
  | ``Nat.div => some "lean_nat_big_div"
  | ``Nat.mod => some "lean_nat_big_mod"
  | ``Nat.land => some "lean_nat_big_land"
  | ``Nat.lor => some "lean_nat_big_lor"
  | ``Nat.xor => some "lean_nat_big_xor"
  | ``Nat.shiftRight => some "lean_nat_big_shiftr"
  | ``Nat.shiftLeft => some "lean_nat_shiftl"
  | ``Nat.decEq | ``Nat.beq => some "lean_nat_big_eq"
  | ``Nat.decLt | ``Nat.blt => some "lean_nat_big_lt"
  | ``Nat.decLe | ``Nat.ble => some "lean_nat_big_le"
  | _ => none

/-- The entry point `lean_uintN_of_big_nat` (`lean_usize_of_big_nat`) for `ofNat` of a big
    argument at the fixed-width type `ty`. -/
def ofBigNatFn? (ty : Name) : Option String :=
  match ty with
  | `UInt8 => some "lean_uint8_of_big_nat"
  | `UInt16 => some "lean_uint16_of_big_nat"
  | `UInt32 => some "lean_uint32_of_big_nat"
  | `UInt64 => some "lean_uint64_of_big_nat"
  | `USize => some "lean_usize_of_big_nat"
  | _ => none

/-- The runtime entry points the emitted builtins call, declared as externals of the module
    (`lean.h`: a C `bool` result is an `i8`, as in Lean's LLVM emitter). -/
def rtExterns : List MFunc :=
  (["lean_nat_big_add", "lean_nat_big_sub", "lean_nat_big_mul", "lean_nat_big_div",
    "lean_nat_big_mod", "lean_nat_big_land", "lean_nat_big_lor", "lean_nat_big_xor",
    "lean_nat_big_shiftr"].map fun n => { name := n, params := [.ptr, .ptr], ret := .ptr, blocks := [] }) ++
  (["lean_nat_big_eq", "lean_nat_big_lt", "lean_nat_big_le"].map fun n =>
    { name := n, params := [.ptr, .ptr], ret := .i 8, blocks := [] }) ++
  [{ name := "lean_nat_overflow_mul", params := [.i 64, .i 64], ret := .ptr, blocks := [] },
   { name := "lean_big_usize_to_nat", params := [.i 64], ret := .ptr, blocks := [] },
   { name := "lean_big_uint64_to_nat", params := [.i 64], ret := .ptr, blocks := [] },
   { name := "lean_uint8_of_big_nat", params := [.ptr], ret := .i 8, blocks := [] },
   { name := "lean_uint16_of_big_nat", params := [.ptr], ret := .i 16, blocks := [] },
   { name := "lean_uint32_of_big_nat", params := [.ptr], ret := .i 32, blocks := [] },
   { name := "lean_uint64_of_big_nat", params := [.ptr], ret := .i 64, blocks := [] },
   { name := "lean_usize_of_big_nat", params := [.ptr], ret := .i 64, blocks := [] }] ++
  natCalls.map fun e => { name := e.sym, params := List.replicate e.ar .ptr, ret := .ptr, blocks := [] }

/-- `n` fresh registers with the base `x`: the parameters of an emitted builtin. -/
def freshXs : Nat → GenM (List String)
  | 0 => pure []
  | n + 1 => do return (← fresh "x") :: (← freshXs n)

/-- The body of a linked primitive (`natCalls`): one call of the entry point `g` on all the `n` arguments,
    boxed or not (borrowed arguments), as Lean's C back end calls the functions of `lean.h`. The entry of
    `Nat.shiftLeft` has a short way before its call (`builtinBody`), and does not use this body. -/
def linkedBody (n : Nat) (g : String) : GenM Unit := do
  let xs ← freshXs n
  let u ← fresh
  emit (.call u .ptr g (xs.map (·, .ptr)))
  terminate (.ret (u, .ptr))

/-- The realised `Array` and `Int` builtins of pass B's table: the arity of the
    λpure builtin (erased type arguments and proofs included, as pass B passes them), the indices
    of the arguments the runtime's entry point takes, and the entry point (`lean.h`). Arguments and
    result are objects. The entries whose result pass B represents differently from the runtime
    (`Int.decEq`, `decLt`, `decLe`, `decNonneg`: a `Decidable` object, not a `uint8_t`;
    `Array.get!Internal`: the default inside an `Inhabited` object, while Lean's own impure LCNF
    passes the default itself, so one emitted function cannot serve both, see `realLoadFn`;
    `Array.mk`, `Array.toList`: pass B's list encoding, not the runtime's `List`) are not here and
    stay refused. -/
def realCall? : Name → Option (Nat × List Nat × String)
  | ``Array.size => some (2, [1], "lean_array_get_size")
  | ``Array.push => some (3, [1, 2], "lean_array_push")
  | ``Array.getInternal => some (4, [1, 2], "lean_array_fget")
  | ``Array.set! => some (4, [1, 2, 3], "lean_array_set")
  | ``Array.set => some (5, [1, 2, 3], "lean_array_fset")
  | ``Array.swap => some (6, [1, 2, 3], "lean_array_fswap")
  | ``Array.swapIfInBounds => some (4, [1, 2, 3], "lean_array_swap")
  | ``Array.pop => some (2, [1], "lean_array_pop")
  | ``Array.emptyWithCapacity => some (2, [1], "lean_mk_empty_array_with_capacity")
  | ``Array.mkEmpty => some (2, [1], "lean_mk_empty_array_with_capacity")
  | ``Array.replicate => some (3, [1, 2], "lean_mk_array")
  | ``Int.ofNat => some (1, [0], "lean_nat_to_int")
  | ``Int.negSucc => some (1, [0], "lean_int_neg_succ_of_nat")
  | ``Int.add => some (2, [0, 1], "lean_int_add")
  | ``Int.sub => some (2, [0, 1], "lean_int_sub")
  | ``Int.mul => some (2, [0, 1], "lean_int_mul")
  | ``Int.neg => some (1, [0], "lean_int_neg")
  | ``Int.ediv => some (2, [0, 1], "lean_int_ediv")
  | ``Int.emod => some (2, [0, 1], "lean_int_emod")
  | ``Int.tdiv => some (2, [0, 1], "lean_int_div")
  | ``Int.tmod => some (2, [0, 1], "lean_int_mod")
  | ``Int.divExact => some (3, [0, 1], "lean_int_div_exact")
  | ``Int.natAbs => some (1, [0], "lean_nat_abs")
  | _ => none

/-- The parameter names of `realFn` (the arities of `realCall?` are at most 6). -/
def realArgName : Nat → String
  | 0 => "x0"
  | 1 => "x1"
  | 2 => "x2"
  | 3 => "x3"
  | 4 => "x4"
  | _ => "x5"

/-- The emitted function of a realised builtin: one call of its entry point `g` on the arguments
    at the indices `sel` of the `ar` parameters. -/
def realFn (name : String) (ar : Nat) (sel : List Nat) (g : String) : MFunc :=
  { name := name, params := List.replicate ar .ptr, ret := .ptr,
    blocks := [
      { label := "entry", args := (List.range ar).map fun k => (realArgName k, MTy.ptr),
        ops := #[.call "r" .ptr g (sel.map fun k => (realArgName k, MTy.ptr))],
        term := .ret ("r", .ptr) }] }

/-- The entry points of `realCall?` that update their array argument (the first of the arguments
    they take): in place when the array is exclusive (`m_rc = 1`, `lean_is_exclusive`), else on a
    copy (`lean.h`, `lean_ensure_exclusive_array`). -/
def realUpdG (g : String) : Bool :=
  g == "lean_array_push" || g == "lean_array_set" || g == "lean_array_fset" ||
    g == "lean_array_fswap" || g == "lean_array_swap" || g == "lean_array_pop"

/-- `pg_arr_inc(o)`: `m_rc + 1` unless `o` is a box or persistent (`m_rc = 0`): the owned-only
    `pg_inc` (`incFn`) without the test for the largest count, under a name of its own, so that a module of the route with
    reference counts (which adds `pg_inc`) can hold both. -/
def arrIncFn : MFunc :=
  { name := "pg_arr_inc", params := [MTy.ptr], ret := MTy.ptr,
    blocks := [
      { label := "entry", args := [("x0", MTy.ptr)],
        ops := #[MOp.cast "v1" "ptrtoint" MTy.ptr (MTy.i 64) "x0", MOp.const "c2" (MTy.i 64) 1,
                 MOp.binop "v3" "and" (MTy.i 64) "v1" "c2", MOp.icmp "v4" 0 (MTy.i 64) "v3" "c2"],
        term := MTerm.condBr "v4" "done" [] "obj" [] },
      { label := "obj", args := [],
        ops := #[MOp.load "v5" (MTy.i 32) "x0", MOp.const "c6" (MTy.i 32) 0,
                 MOp.icmp "v7" 0 (MTy.i 32) "v5" "c6"],
        term := MTerm.condBr "v7" "done" [] "incr" [] },
      { label := "incr", args := [],
        ops := #[MOp.const "c8" (MTy.i 32) 1, MOp.binop "v9" "add" (MTy.i 32) "v5" "c8",
                 MOp.store "v9" (MTy.i 32) "x0"],
        term := MTerm.br "done" [] },
      { label := "done", args := [], ops := #[], term := MTerm.ret ("x0", MTy.ptr) }] }

/-- The emitted function of a realised update on the route without reference counts
    (`compileProg … (realInc := true)`): `pg_arr_inc` on the array (the parameter `a`), then one
    call of `g` as in `realFn`. The emitted code of that route counts no reference, so an array may
    be used after an update of it; Lean's runtime allocates arrays with `m_rc = 1` and updates an
    exclusive array in place. After the increment the count is not `1`, so the runtime copies, and
    the array before the update is kept. -/
def realIncFn (name : String) (ar a : Nat) (sel : List Nat) (g : String) : MFunc :=
  { name := name, params := List.replicate ar .ptr, ret := .ptr,
    blocks := [
      { label := "entry", args := (List.range ar).map fun k => (realArgName k, MTy.ptr),
        ops := #[.call "i" .ptr "pg_arr_inc" [(realArgName a, MTy.ptr)],
          .call "r" .ptr g (sel.map fun k => (realArgName k, MTy.ptr))],
        term := .ret ("r", .ptr) }] }

/-- The emitted function of a realised builtin of `realCall?`: `realIncFn` for an update when
    `inc` (the route without reference counts), else `realFn`. -/
def realFnOf (inc : Bool) (name : String) (ar : Nat) (sel : List Nat) (g : String) : MFunc :=
  if inc && realUpdG g then realIncFn name ar (sel.headD 0) sel g else realFn name ar sel g

/-- A function for a realised builtin whose entry point takes an object field of an argument
   : the load of the object field `fld` of the parameter `k`, then one call
    of `g` on it and the parameters at `sel`. For pass B's `Array.get!Internal □ inst a i`, whose
    `inst` is the object `Inhabited.mk □ d`: `realLoadFn name 4 1 1 [2, 3] "lean_array_get"`
    (`lean_array_get d a i`). `compileProg` does not emit it: Lean's own impure LCNF calls
    `Array.get!Internal ◾ d a i` with the default itself (`Inhabited` is a structure with one
    field), and `compileProg` compiles a builtin by its name only. -/
def realLoadFn (name : String) (ar k fld : Nat) (sel : List Nat) (g : String) : MFunc :=
  { name := name, params := List.replicate ar .ptr, ret := .ptr,
    blocks := [
      { label := "entry", args := (List.range ar).map fun k => (realArgName k, MTy.ptr),
        ops := #[.gep "fp" (realArgName k) (ctorObjOff fld), .load "fd" .ptr "fp",
          .call "r" .ptr g (("fd", MTy.ptr) :: sel.map fun k => (realArgName k, MTy.ptr))],
        term := .ret ("r", .ptr) }] }

/-- The runtime entry points of the realised builtins, declared as externals of the module. -/
def realExterns : List MFunc :=
  [("lean_array_get_size", 1), ("lean_array_push", 2), ("lean_array_fget", 2),
    ("lean_array_set", 3), ("lean_array_fset", 3), ("lean_array_fswap", 3), ("lean_array_swap", 3),
    ("lean_array_pop", 1), ("lean_mk_empty_array_with_capacity", 1), ("lean_mk_array", 2),
    ("lean_nat_to_int", 1), ("lean_int_neg_succ_of_nat", 1), ("lean_int_add", 2),
    ("lean_int_sub", 2), ("lean_int_mul", 2), ("lean_int_neg", 1), ("lean_int_ediv", 2),
    ("lean_int_emod", 2), ("lean_int_div", 2), ("lean_int_mod", 2), ("lean_int_div_exact", 2),
    ("lean_nat_abs", 1)].map fun (n, k) =>
    { name := n, params := List.replicate k .ptr, ret := .ptr, blocks := [] }

/-- The callees of the calls of a function. -/
def MFunc.callees (fn : MFunc) : List String :=
  fn.blocks.flatMap fun b => b.ops.toList.filterMap fun
    | .call _ _ f _ => some f
    | _ => none

/-- The body of a `Nat` builtin. -/
def builtinBody (f : Name) : GenM Unit := do
  let (ps, r) := (builtinSig f).getD ([], .obj)
  let args ← ps.mapM fun _ => fresh "x"
  let ints ← args.mapM fun a => do let i ← fresh; emit (.cast i "ptrtoint" .ptr (.i 64) a); pure i
  let one ← constI 64 1
  -- all arguments small: the low bit of their conjunction
  let conj ← ints.tail.foldlM (fun acc i => do
    let r ← fresh; emit (.binop r "and" (.i 64) acc i); pure r) ints.head!
  let lo ← fresh; emit (.binop lo "and" (.i 64) conj one)
  let small ← fresh; emit (.icmp small 0 (.i 64) lo one)
  terminate (.condBr small "small" [] "big" [])
  -- an argument that is not a box: the runtime's entry point (`lean_nat_pred` is
  -- `lean_nat_sub(n, lean_box(1))`)
  startBlock "big" []
  let bargs ← if f == ``Nat.pred then do
      let c3 ← constI 64 3
      let b1 ← fresh; emit (.cast b1 "inttoptr" (.i 64) .ptr c3)
      pure [(args.head!, MTy.ptr), (b1, .ptr)]
    else pure (args.map (·, MTy.ptr))
  let u ← fresh; emit (.call u r.mty ((natBigFn? f).getD "pg_unsupported") bargs)
  terminate (.ret (u, r.mty))
  startBlock "small" []
  let ns ← ints.mapM fun i => do let n ← fresh; emit (.binop n "lshr" (.i 64) i one); pure n
  let a := ns.head!
  let b := ns.getD 1 a
  let bin (op : String) : GenM String := do let x ← fresh; emit (.binop x op (.i 64) a b); pure x
  let cmp (pred : Nat) : GenM Unit := do
    let c ← fresh; emit (.icmp c pred (.i 64) a b)
    let z ← fresh; emit (.cast z "zext" (.i 1) (.i 8) c)
    terminate (.ret (z, .i 8))
  let ret (n : String) (check : Bool) : GenM Unit := do
    if check then
      let lim ← constI 64 (2 ^ 63)
      let ovf ← fresh; emit (.icmp ovf 9 (.i 64) n lim)
      -- no block arguments on a conditional branch (the shape check covers `condBr` without
      -- them): the edge to `box` goes through `fits`
      terminate (.condBr ovf "ovf" [] "fits" [])
      -- a sum of `2^63` or more (below `2^64`): `lean_usize_to_nat`'s slow path
      startBlock "ovf" []
      let u ← fresh; emit (.call u .ptr "lean_big_usize_to_nat" [(n, .i 64)])
      terminate (.ret (u, .ptr))
      startBlock "fits" []
      terminate (.br "box" [(n, .i 64)])
    else terminate (.br "box" [(n, .i 64)])
    startBlock "box" [("n", .i 64)]
    let s ← fresh; emit (.binop s "shl" (.i 64) "n" one)
    let o ← fresh; emit (.binop o "or" (.i 64) s one)
    let p ← fresh; emit (.cast p "inttoptr" (.i 64) .ptr o)
    terminate (.ret (p, .ptr))
  let zero ← constI 64 0
  match f with
  | ``Nat.add => ret (← bin "add") true
  | ``Nat.mul =>
    -- the 128 bits of `2a · b`: the high word is 0 exactly when `a · b < 2^63`, and then the low
    -- word with the low bit set is the box of the product
    let a2 ← fresh; emit (.binop a2 "sub" (.i 64) ints.head! one)
    let x ← fresh; emit (.cast x "zext" (.i 64) (.i 128) a2)
    let y ← fresh; emit (.cast y "zext" (.i 64) (.i 128) b)
    let p ← fresh; emit (.binop p "mul" (.i 128) x y)
    let c64 ← constI 128 64
    let h ← fresh; emit (.binop h "lshr" (.i 128) p c64)
    let hi ← fresh; emit (.cast hi "trunc" (.i 128) (.i 64) h)
    let ok ← fresh; emit (.icmp ok 0 (.i 64) hi zero)
    terminate (.condBr ok "mul" [] "omul" [])
    -- a product of `2^63` or more: `lean_nat_overflow_mul`
    startBlock "omul" []
    let u ← fresh; emit (.call u .ptr "lean_nat_overflow_mul" [(a, .i 64), (b, .i 64)])
    terminate (.ret (u, .ptr))
    startBlock "mul" []
    let lo ← fresh; emit (.cast lo "trunc" (.i 128) (.i 64) p)
    let w ← fresh; emit (.binop w "or" (.i 64) lo one)
    let r ← fresh; emit (.cast r "inttoptr" (.i 64) .ptr w)
    terminate (.ret (r, .ptr))
  | ``Nat.sub =>
    let lt ← fresh; emit (.icmp lt 6 (.i 64) a b)
    terminate (.condBr lt "zero" [] "sub" [])
    startBlock "zero" []
    terminate (.br "box" [(zero, .i 64)])
    startBlock "sub" []
    ret (← bin "sub") false
  | ``Nat.div | ``Nat.mod =>
    let z ← fresh; emit (.icmp z 0 (.i 64) b zero)
    terminate (.condBr z "byzero" [] "div" [])
    startBlock "byzero" []
    terminate (.br "box" [(if f == ``Nat.div then zero else a, .i 64)])
    startBlock "div" []
    ret (← bin (if f == ``Nat.div then "udiv" else "urem")) false
  | ``Nat.land => ret (← bin "and") false
  | ``Nat.lor => ret (← bin "or") false
  | ``Nat.xor => ret (← bin "xor") false
  | ``Nat.shiftRight =>
    let c64 ← constI 64 64
    let lt ← fresh; emit (.icmp lt 6 (.i 64) b c64)
    terminate (.condBr lt "shr" [] "zero" [])
    startBlock "zero" []
    terminate (.br "box" [(zero, .i 64)])
    startBlock "shr" []
    ret (← bin "lshr") false
  | ``Nat.shiftLeft =>
    let c64 ← constI 64 64
    let lt ← fresh; emit (.icmp lt 6 (.i 64) b c64)
    terminate (.condBr lt "shl" [] "slow" [])
    -- a shift of 64 or more, or a result of `2^63` or more: `lean_nat_shiftl`
    startBlock "slow" []
    let u ← fresh; emit (.call u .ptr "lean_nat_shiftl" bargs)
    terminate (.ret (u, .ptr))
    startBlock "shl" []
    -- the 128 bits of `2a · 2^b`, with the test of `Nat.mul`
    let a2 ← fresh; emit (.binop a2 "sub" (.i 64) ints.head! one)
    let x ← fresh; emit (.cast x "zext" (.i 64) (.i 128) a2)
    let y ← fresh; emit (.cast y "zext" (.i 64) (.i 128) b)
    let p ← fresh; emit (.binop p "shl" (.i 128) x y)
    let w64 ← constI 128 64
    let h ← fresh; emit (.binop h "lshr" (.i 128) p w64)
    let hi ← fresh; emit (.cast hi "trunc" (.i 128) (.i 64) h)
    let ok ← fresh; emit (.icmp ok 0 (.i 64) hi zero)
    terminate (.condBr ok "fit" [] "slow" [])
    startBlock "fit" []
    let lo ← fresh; emit (.cast lo "trunc" (.i 128) (.i 64) p)
    let w ← fresh; emit (.binop w "or" (.i 64) lo one)
    let r ← fresh; emit (.cast r "inttoptr" (.i 64) .ptr w)
    terminate (.ret (r, .ptr))
  | ``Nat.pred =>
    let z ← fresh; emit (.icmp z 0 (.i 64) a zero)
    terminate (.condBr z "zero" [] "dec" [])
    startBlock "zero" []
    terminate (.br "box" [(zero, .i 64)])
    startBlock "dec" []
    let x ← fresh; emit (.binop x "sub" (.i 64) a one)
    ret x false
  | ``Nat.decEq | ``Nat.beq => cmp 0
  | ``Nat.decLt | ``Nat.blt => cmp 6
  | ``Nat.decLe | ``Nat.ble => cmp 7
  | _ => throwM s!"builtin {f}"

/-- The body of a fixed-width builtin of width `w` at the type `ty`. -/
def uintBody (tyN : Name) (w : Nat) (op : String) (ps : List RTy) (r : RTy) : GenM Unit := do
  let args ← ps.mapM fun _ => fresh "x"
  let a := args.head!
  let b := args.getD 1 a
  let ty : MTy := .i w
  let bin (o : String) : GenM Unit := do
    let x ← fresh; emit (.binop x o ty a b); terminate (.ret (x, ty))
  let cmp (pred : Nat) : GenM Unit := do
    let c ← fresh; emit (.icmp c pred ty a b)
    let z ← fresh; emit (.cast z "zext" (.i 1) (.i 8) c)
    terminate (.ret (z, .i 8))
  let unsupported : GenM Unit := do
    let u ← fresh; emit (.call u .ptr "pg_unsupported" [])
    terminate (.ret (← coerce u .obj r, r.mty))
  match op with
  | "add" | "sub" | "mul" | "land" | "lor" | "xor" =>
    bin (match op with
      | "add" => "add" | "sub" => "sub" | "mul" => "mul" | "land" => "and" | "lor" => "or"
      | _ => "xor")
  | "div" | "mod" =>
    let zero ← constI w 0
    let z ← fresh; emit (.icmp z 0 ty b zero)
    terminate (.condBr z "byzero" [] "div" [])
    startBlock "byzero" []
    terminate (.ret (if op == "div" then zero else a, ty))
    startBlock "div" []
    bin (if op == "div" then "udiv" else "urem")
  | "shiftLeft" | "shiftRight" =>
    let cw ← constI w w
    let m ← fresh; emit (.binop m "urem" ty b cw)
    let x ← fresh; emit (.binop x (if op == "shiftLeft" then "shl" else "lshr") ty a m)
    terminate (.ret (x, ty))
  | "complement" =>
    let ones ← constI w (2 ^ w - 1)
    let x ← fresh; emit (.binop x "xor" ty a ones); terminate (.ret (x, ty))
  | "neg" =>
    let zero ← constI w 0
    let x ← fresh; emit (.binop x "sub" ty zero a); terminate (.ret (x, ty))
  | "ofNat" | "ofNatLCNF" | "ofNatTruncate" =>
    -- `n % 2^w` for a small `n`, as the semantics (`u1 w id`)
    let i ← fresh; emit (.cast i "ptrtoint" .ptr (.i 64) a)
    let one ← constI 64 1
    let lo ← fresh; emit (.binop lo "and" (.i 64) i one)
    let small ← fresh; emit (.icmp small 0 (.i 64) lo one)
    terminate (.condBr small "small" [] "big" [])
    startBlock "big" []
    match (if op == "ofNatTruncate" then none else ofBigNatFn? tyN) with
    | some g =>
      let u ← fresh; emit (.call u ty g [(a, .ptr)])
      terminate (.ret (u, ty))
    | none => unsupported
    startBlock "small" []
    let n ← fresh; emit (.binop n "lshr" (.i 64) i one)
    terminate (.ret (← coerce n (.u 64) (.u w), ty))
  | "toNat" =>
    if w < 64 then
      terminate (.ret (← coerce a (.u w) .obj, .ptr))
    else
      let lim ← constI 64 (2 ^ 63)
      let ok ← fresh; emit (.icmp ok 6 (.i 64) a lim)
      terminate (.condBr ok "small" [] "big" [])
      startBlock "big" []
      let u ← fresh
      emit (.call u .ptr (if tyN == `USize then "lean_big_usize_to_nat" else "lean_big_uint64_to_nat")
        [(a, .i 64)])
      terminate (.ret (u, .ptr))
      startBlock "small" []
      let one ← constI 64 1
      let s ← fresh; emit (.binop s "shl" (.i 64) a one)
      let o ← fresh; emit (.binop o "or" (.i 64) s one)
      let p ← fresh; emit (.cast p "inttoptr" (.i 64) .ptr o)
      terminate (.ret (p, .ptr))
  | "toUInt8" | "toUInt16" | "toUInt32" | "toUInt64" | "toUSize" =>
    terminate (.ret (← coerce a (.u w) r, r.mty))
  | "decEq" | "beq" => cmp 0
  | "decLt" | "blt" => cmp 6
  | "decLe" | "ble" => cmp 7
  | _ => throwM s!"fixed-width builtin {op}"

/-- The fixed-width type of a builtin of `uintOp?`: `UInt8` of `UInt8.add` and of `Nat.toUInt8`. -/
def uintTyName : Name → Name
  | .str (.str .anonymous "Nat") s => Name.mkSimple (s.drop 2).toString
  | .str ty _ => ty
  | n => n

def compileBuiltin (P : IProg) (f : Name) : Except CompileError MFunc := do
  let (ps, r) := (builtinSig f).getD ([], .obj)
  let params := (List.range ps.length).map (fun k => s!"x{k}") |>.zip (ps.map RTy.mty)
  let body := match uintOp? f with
    | some (w, op) => uintBody (uintTyName f) w op ps r
    | none =>
      if f == ``Char.ofNatAux then uintBody `Char 32 "ofNat" ps r
      else if f == ``Nat.shiftLeft then builtinBody f
      else if let some e := natCall? f then linkedBody e.ar e.sym
      else if f == ``getObjTagNat then do
        let _ ← fresh "x"; let x ← fresh "x"
        let t ← objTag x
        -- the tag of a runtime number (`LeanMPZ`): its λpure meaning is the number, Lean's
        -- runtime reads 250; not covered
        let c250 ← constI 64 250
        let isMpz ← fresh; emit (.icmp isMpz 0 (.i 64) t c250)
        terminate (.condBr isMpz "mpz" [] "tagok" [])
        startBlock "mpz" []
        let u ← fresh; emit (.call u .ptr "pg_unsupported" [])
        terminate (.ret (u, .ptr))
        startBlock "tagok" []
        let one ← constI 64 1
        let sh ← fresh; emit (.binop sh "shl" (.i 64) t one)
        let o ← fresh; emit (.binop o "or" (.i 64) sh one)
        let p ← fresh; emit (.cast p "inttoptr" (.i 64) .ptr o)
        terminate (.ret (p, .ptr))
      else builtinBody f
  let (blocks, _) ← runFn (dummyCtx P f) {} params body
  return { name := mangle (nameStr f), params := ps.map RTy.mty, ret := r.mty, blocks }

/-- The result of compilation. -/
structure Compiled where
  module : MModule
  /-- The symbol of the `._clo` companion of each name used in a `pap`. -/
  clos : List (String × Name)
  /-- The arity of each name used in a `pap`. -/
  arities : List (Name × Nat)
  /-- The byte width of scalar fields, by constructor name and key `n + off`. -/
  widths : List ((Name × Nat) × Nat)
  deriving Inhabited

/-- **The bound of the worklists**: the emitter and the passes treat at most 10^12 names (declarations and calls) in one
    program. The number only makes the loops end; the loops stop when no name is left. -/
abbrev maxNames : Nat := 1000000000000

/-- Compile the declarations of `P` reachable from `roots`, the companions `f._clo` of the names
    used in `pap`, `pg_apply_1`, the builtins used, and the declarations of the externals
    `pg_alloc`, `pg_unsupported` and the runtime entry points the builtins call (`rtExterns`,
    `realExterns`). With `realInc` (the route without reference counts) the realised updates are
    `realIncFn`, and the module holds `pg_arr_inc` (`arrIncFn`) when one of them is emitted. With
    `bitTag` a `cases` that passes `bitPlan` tests the low bit of the pointer. -/
def compileProg (P : IProg) (roots : List Name) (applyN : Bool := false) (realInc : Bool := false)
    (bitTag : Bool := false) :
    Except CompileError Compiled := do
  let mut ms : ModState := { refs := roots.toArray }
  let mut done : Array Name := #[]
  let mut funcs : Array MFunc := #[]
  let mut i := 0
  -- the worklist `ms.refs`, which compilation extends; at most `maxNames` names, else an error
  for _ in [0:maxNames] do
    if h : i < ms.refs.size then
      let f := ms.refs[i]
      i := i + 1
      if done.contains f then continue
      done := done.push f
      match P.decl? f with
      | some d =>
        let (fn, ms') ← compileDecl P ms d applyN bitTag
        ms := ms'
        funcs := funcs.push fn
      | none =>
        if (builtinSig f).isSome then funcs := funcs.push (← compileBuiltin P f)
        else if let some (ar, sel, g) := realCall? f then
          funcs := funcs.push (realFnOf realInc (mangle (nameStr f)) ar sel g)
        else if (P.prim? f).isSome then throw (.unsupported s!"builtin {f}")
        else throw (.malformed s!"unknown function {f}")
    else break
  -- the bound of the loop is reached with names left: no module without their functions
  if i < ms.refs.size then throw (.unsupported "more than 10^12 names in the program")
  let mut arities : List (Name × Nat) := []
  for f in ms.clos do
    let (fn, ms') ← compileClo P ms f
    ms := ms'
    funcs := funcs.push fn
    let ar := match P.decl? f with
      | some d => d.params.size
      | none => ((builtinSig f).map (·.1.length)).getD 0
    arities := (f, ar) :: arities
  if applyN then
    -- the wrappers of the argument counts that some function applies, and `pg_apply_n`
    let called := funcs.toList.flatMap MFunc.callees
    let ks := (List.range (called.length + 1)).filter fun k =>
      0 < k && called.contains (applyWrapName k)
    for k in ks do funcs := funcs.push (← applyWrapFn P k)
    funcs := funcs.push (← applyNFn P)
  else
    funcs := funcs.push (← applyFn P)
  funcs := funcs.push { name := "pg_alloc", params := [.i 64], ret := .ptr, blocks := [] }
  funcs := funcs.push { name := "pg_unsupported", params := [], ret := .ptr, blocks := [] }
  -- the runtime entry points the builtins call
  let called := funcs.toList.flatMap MFunc.callees
  for e in rtExterns do
    if called.contains e.name then funcs := funcs.push e
  for e in realExterns do
    if called.contains e.name then funcs := funcs.push e
  if called.contains "pg_arr_inc" then funcs := funcs.push arrIncFn
  return { module := { funcs := funcs.toList }
           clos := ms.clos.toList.map fun f => (mangle (nameStr f) ++ "._clo", f)
           arities, widths := ms.widths.toList }

end PureVeir.Compiler
