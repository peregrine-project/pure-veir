module

public import PureVeir.Compiler.Emit

/-!
# The check on functions

`arOK sig Comp k f`: a computed data-flow check. It gives each register an abstract value `AV` and accepts
`f` only if no operation observes the address of a cell:

* a branch, a switch, an integer operation has operands of the equal kind (`isCl`); the exceptions are
  the tests of the low bit of a pointer (`pint`, `andp`, `bit`, `tst`);
* a pointer is loaded and stored at offsets that are multiples of 8 in its cell; an integer load reads
  the header (bytes `0` to `7`), or the arities of a closure (bytes `16` to `23`);
* a new cell gets a complete header before the next call, jump or return (`Pend`).

Memory facts of the state: `clo r`: the cell of `r`, if live, has the words of a closure; `ctr r`: its tag
is not 245. The annotations of the labels are computed (`infer`) and then checked (`blockOK`), so the
soundness proof does not speak about `infer`.
-/

@[expose] public section

namespace PureVeir.Proof.Arena

open PureVeir.Compiler

/-- The abstract value of a register. -/
inductive AV
  /-- An integer of width `w`, of the equal kind. -/
  | ci (w : Nat)
  /-- An `i64` of the equal kind in `[lo, hi]`, a multiple of 8 if `al`. -/
  | num (lo hi : Nat) (al : Bool)
  /-- An address of the equal kind. -/
  | ca
  /-- The address of a companion function, or poison. -/
  | fn
  /-- An address of the equal kind, or the base of a heap cell. -/
  | hv
  /-- The base of a stack cell. -/
  | sp
  /-- The address in `r` plus an offset in `[lo, hi]`, a multiple of 8 if `al`. -/
  | gp (r : String) (lo hi : Nat) (al : Bool)
  /-- `ptrtoint` of the address in `r`. -/
  | pint (r : String)
  /-- An `i64` whose low bit is of the equal kind; if it is 1, every address in `Ls` is of the equal kind. -/
  | andp (Ls : List String)
  /-- An `i64` of the equal kind; if it is 1, every address in `Ls` is of the equal kind. -/
  | bit (Ls : List String)
  /-- The same for an `i1`. -/
  | tst (Ls : List String)
  /-- The tag byte of the cell of `r`, as an integer of width `w`. -/
  | tag (w : Nat) (r : String)
  /-- An `i1`; if it is 1, the tag of the cell of `r` is 245. -/
  | istag (r : String)
  /-- `r << 32`. -/
  | shz (r : String)
  /-- `h ||| (r << 32)`. -/
  | hdrd (h : Nat) (r : String)
  deriving DecidableEq, Repr, Inhabited

/-- The registers that an abstract value mentions. -/
def AV.refs : AV → List String
  | .gp r _ _ _ | .pint r | .tag _ r | .istag r | .shz r | .hdrd _ r => [r]
  | .andp Ls | .bit Ls | .tst Ls => Ls
  | _ => []

/-- The cell that is being initialised. -/
inductive PK
  /-- A new cell; its size is the value of the register `n`. -/
  | raw (n : String)
  /-- A cell whose header was replaced; the header says `s` bytes. -/
  | inpl (s : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- The abstract state. -/
structure ASt where
  env : List (String × AV) := []
  /-- `(r, true)`: `clo r`; `(r, false)`: `ctr r`. -/
  facts : List (String × Bool) := []
  pend : Option (String × PK) := none
  armed : Bool := false
  /-- Registers that hold the base of a heap cell. -/
  hp : List String := []
  deriving DecidableEq, Repr, Inhabited

def ASt.get (s : ASt) (r : String) : Option AV := (s.env.find? fun e => e.1 == r).map (·.2)

/-- Set a register: every entry that mentions it goes. -/
def ASt.set (s : ASt) (r : String) (a : AV) : Option ASt :=
  if a.refs.contains r then none else
  match s.pend with
  | some (r', .raw n) => if r' = r ∨ n = r then none else some (go s)
  | some (r', .inpl _) => if r' = r then none else some (go s)
  | none => some (go s)
where
  go (s : ASt) : ASt :=
    { s with env := (r, a) :: s.env.filter fun e => e.1 != r && !e.2.refs.contains r
             facts := s.facts.filter fun e => e.1 != r
             hp := s.hp.filter fun q => q != r }

/-- Of the equal kind, without a look at the other registers. -/
def AV.clA : AV → Bool
  | .ci _ | .num .. | .ca | .fn | .bit _ | .tst _ | .tag .. | .istag _ | .shz _ | .hdrd .. => true
  | _ => false

/-- Of the equal kind. -/
def ASt.isCl (s : ASt) (a : AV) : Bool :=
  a.clA || match a with
    | .pint r => (s.get r).any AV.clA
    | _ => false

def ASt.regCl (s : ASt) (r : String) : Bool := (s.get r).any s.isCl

/-- An address that may be stored: of the equal kind, or the base of a heap cell. -/
def AV.isAd : AV → Bool
  | .ca | .fn | .hv => true
  | _ => false

def ASt.regAd (s : ASt) (r : String) : Bool := (s.get r).any AV.isAd

/-- The registers whose low bits the value collects. -/
def AV.lows : AV → Option (List String)
  | .pint r => some [r]
  | .andp Ls => some Ls
  | _ => none

/-- Without the entries that speak of the memory. -/
def ASt.killMem (s : ASt) : ASt :=
  { s with env := s.env.filter fun e => match e.2 with
             | .tag .. | .istag _ => false
             | _ => true
           facts := [] }

def ASt.killTag (s : ASt) : ASt :=
  { s with env := s.env.filter fun e => match e.2 with
             | .tag .. | .istag _ => false
             | _ => true }

/-- The value of a parameter or a result of the type `t`. -/
def ofTy : MTy → AV
  | .ptr => .hv
  | .i w => .ci w

/-- The value in the register `r` may be passed at the type `t`. -/
def ASt.fits (s : ASt) (t : MTy) (r : String) : Bool :=
  match t with
  | .ptr => s.regAd r
  | .i w => match s.get r with
    | some (.ci w') => w' == w
    | some (.num ..) => w == 64
    | some (.bit _) => w == 64
    | some (.tst _) => w == 1
    | some (.istag _) => w == 1
    | some (.tag w' _) => w' == w
    | some (.pint q) => w == 64 && (s.get q).any AV.clA
    | _ => false

/-- The base register, the offsets and the alignment of an address. -/
def ASt.base (s : ASt) (p : String) : Option (String × Nat × Nat × Bool) :=
  match s.get p with
  | some .hv => some (p, 0, 0, true)
  | some .sp => some (p, 0, 0, true)
  | some (.gp b lo hi al) => some (b, lo, hi, al)
  | _ => none

/-- The size field of a header word. -/
def hSize (h : Nat) : Nat := h / 2 ^ 32 % 2 ^ 16
/-- The tag of a header word. -/
def hTag (h : Nat) : Nat := h / 2 ^ 56 % 2 ^ 8

/-! ## Operations -/

def avBin (s : ASt) (op : String) (w : Nat) (a b : String) (x y : AV) : Option AV :=
  match op, w, x.lows, y with
  | "and", 64, some L, .num 1 1 _ => some (.bit L)
  | "and", 64, some L, y =>
    match y.lows with
    | some L' => some (.andp (L ++ L'))
    | none => if s.isCl x && s.isCl y then some (.ci 64) else none
  | _, _, _, _ =>
    if s.isCl x && s.isCl y then
      match op, w, x, y with
      | "mul", 64, .num lo hi _, .num 8 8 _ =>
        if 8 * hi < 2 ^ 64 then some (.num (8 * lo) (8 * hi) true) else some (.num 0 (2 ^ 64) true)
      | "mul", 64, _, .num 8 8 _ => some (.num 0 (2 ^ 64) true)
      | "add", 64, .num lo hi al, .num lo' hi' al' =>
        if hi + hi' < 2 ^ 64 then some (.num (lo + lo') (hi + hi') (al && al')) else some (.ci 64)
      | "shl", 64, .num .., .num 32 32 _ => some (.shz a)
      | "or", 64, .num h h' _, .shz r => if h = h' then some (.hdrd h r) else some (.ci 64)
      | _, _, _, _ => some (.ci w)
    else none

def avIcmp (s : ASt) (pred w : Nat) (x y : AV) : Option AV :=
  match pred, w, x, y with
  | 0, 64, .bit L, .num 1 1 _ => some (.tst L)
  | 0, 64, .tag 64 r, .num 245 245 _ => some (.istag r)
  | _, _, _, _ => if s.isCl x && s.isCl y then some (.ci 1) else none

def avCast (s : ASt) (op : String) (src dst : MTy) (a : String) (x : AV) : Option AV :=
  match op, src, dst with
  | "ptrtoint", .ptr, .i 64 => if x.isAd then some (.pint a) else none
  | "inttoptr", .i 64, .ptr => if s.isCl x then some .ca else none
  | "zext", .i 16, .i 64 => if s.isCl x then some (.num 0 65535 false) else none
  | "zext", .i 8, .i 64 => match x with
    | .tag 8 r => some (.tag 64 r)
    | _ => if s.isCl x then some (.ci 64) else none
  | "zext", .i _, .i b => if s.isCl x then some (.ci b) else none
  | "trunc", .i _, .i b => if s.isCl x then some (.ci b) else none
  | _, _, _ => none

/-- The address `x` in `b` plus an offset in `[lo, hi]`. -/
def avGep (b : String) (x : AV) (lo hi : Nat) (al : Bool) : Option AV :=
  match x with
  | .hv | .sp => some (.gp b lo hi al)
  | .gp b' lo' hi' al' => some (.gp b' (lo' + lo) (hi' + hi) (al' && al))
  | _ => none

def avLoad (s : ASt) (ty : MTy) (p : String) : Option AV := do
  let (b, lo, hi, al) ← s.base p
  let kb ← s.get b
  match ty with
  | .ptr =>
    if !al then none
    else if kb = .hv && lo = 8 && hi = 8 && s.facts.contains (b, true) then some .fn
    else if kb = .hv || kb = .sp then some .hv else none
  | .i w =>
    if kb = .hv && lo = hi && (w = 8 || w = 16 || w = 32) then
      if w = 8 && lo = 7 then some (.tag 8 b)
      else if lo + w / 8 ≤ 8 then some (.ci w)
      else if 16 ≤ lo && lo + w / 8 ≤ 24 && s.facts.contains (b, true) then some (.ci w)
      else none
    else none

/-- The state after a header of `sz` bytes and the tag `t` is stored in the cell of `b`. -/
def headSt (s : ASt) (b : String) (t : Nat) (pend : Option (String × PK)) : ASt :=
  { s.killTag with facts := [(b, t == 245)], pend }

/-- No cell but that of `b` is being initialised. -/
def ASt.pendAt (s : ASt) (b : String) : Bool :=
  match s.pend with
  | none => true
  | some (b', _) => b' = b

def stStore (s : ASt) (v p : String) : Option ASt := do
  let (b, lo, hi, al) ← s.base p
  let kb ← s.get b
  let x ← s.get v
  if x.isAd then
    if !al || !decide (hi < 2 ^ 64) then none
    else if kb = .sp then (if s.pend = none then some s else none)
    else if kb = .hv then
      if lo < 8 || !s.pendAt b then none
      else if s.facts.contains (b, false) then
        some { s with facts := [(b, false)]
                      pend := match s.pend with
                        | some (_, .inpl sz) => if lo = hi && sz ≤ lo + 8 then none else s.pend
                        | _ => s.pend }
      else if s.facts.contains (b, true) && (24 ≤ lo || (lo = 8 && hi = 8 && x = .fn)) then
        some { s with facts := [(b, true)] }
      else none
    else none
  else if kb = .hv && lo = hi then
    match x with
    | .num h h' _ =>
      if h = h' && lo = 0 then
        match s.pend with
        | some (b', .raw n) => match s.get n with
          | some (.num l _ _) =>
            if b' = b && hSize h ≤ l && (hTag h != 245 || s.facts.contains (b, true)) then
              some (headSt s b (hTag h) (if hSize h = 0 then s.pend else none)) else none
          | _ => none
        | none =>
          if 0 < hSize h && hTag h != 245 then
            some (headSt s b (hTag h) (if hSize h ≤ 8 then none else some (b, .inpl (hSize h)))) else none
        | _ => none
      else none
    | .hdrd h n =>
      match s.pend with
      | some (b', .raw n') =>
        if b' = b && n' = n && lo = 0 && hSize h = 0 && h < 2 ^ 64 &&
            (hTag h != 245 || s.facts.contains (b, true)) then
          some (headSt s b (hTag h) none) else none
      | _ => none
    | .ci w =>
      if ((w = 32 && lo = 0) || (w = 8 && lo = 6)) && s.pend = none then some s
      else if w = 16 && (lo = 16 || lo = 18) && s.pendAt b && s.facts.contains (b, true) then
        some { s with facts := [(b, true)] }
      else none
    | _ => none
  else none

/-- The types of the parameters and of the result of the functions of the table. -/
abbrev Sig := ByteArray → Option (List MTy × MTy)

def stCall (sig : Sig) (Comp : ByteArray → Bool) (s : ASt) (r : String) (rty : MTy) (f : String)
    (args : List MArg) : Option ASt :=
  if s.pend ≠ none then none
  else if f = "pg_alloc" then
    match args with
    | [(n, _)] => match s.get n with
      | some (.num lo _ al) =>
        -- a request of `2^64 - 1` bytes fails (the wrap test of `pg_inc`): the code after it needs no invariant
        if lo = 18446744073709551615 && rty = .ptr then some s
        else if al && 8 ≤ lo && rty = .ptr && r != n then
          (({ s.killTag with armed := false } : ASt).set r .hv).map fun s' =>
            { s' with pend := some (r, .raw n), facts := (r, true) :: s'.facts }
        else none
      | _ => none
    | _ => none
  else if f = "pg_free" then
    match args with
    | [(a, _)] => if s.hp.contains a && rty = .ptr then { s.killMem with armed := false }.set r .hv else none
    | _ => none
  else
    match sig (sym f) with
    | none => { s.killMem with armed := false }.set r (ofTy rty)
    | some (ps, rt) =>
      if rt = rty && !Comp (sym f) && decide (args.length = ps.length) &&
          (ps.zip args).all fun q => s.fits q.1 q.2.1 then
        { s.killMem with armed := false }.set r (ofTy rty)
      else none

def stCpy (s : ASt) (d q n : String) : Option ASt := do
  let (b, lo, hi, al) ← s.base q
  let kb ← s.get b
  let kd ← s.get d
  let x ← s.get n
  if !(kb = .hv && al && lo = hi && lo < 2 ^ 64) then none else
  match x with
  | .num l _ true =>
    if kd = .sp && s.pend = none then some s
    else match s.pend with
      | some (d', .raw _) =>
        if d' = d && kd = .hv && lo = 0 && 24 ≤ l && s.facts.contains (b, true) then
          some { s.killTag with facts := s.facts.filter (·.2) } else none
      | _ => none
  | _ => none

/-- After a load through `p` in the state `s0`: its base register holds the base of a heap cell. -/
def ASt.note (s s0 : ASt) (r p : String) : ASt :=
  match s0.base p with
  | some (b, _) => if s0.get b = some .hv && b != r then { s with hp := b :: s.hp } else s
  | none => s

/-- The arguments of a companion function: the base of a stack cell, or a number of addresses that is not 1. -/
def ASt.cArgs (s : ASt) : List MArg → Bool
  | [(a, _)] => s.get a = some .sp
  | args => args.all fun a => s.regAd a.1

/-- The state after an operation. -/
def stOp (sig : Sig) (Comp : ByteArray → Bool) (s : ASt) : MOp → Option ASt
  | .const r (.i w) v =>
    s.set r (if w = 64 then let n := (BitVec.ofInt 64 v).toNat; .num n n (n % 8 == 0) else .ci w)
  | .const _ .ptr _ => none
  | .binop r op (.i w) a b => do s.set r (← avBin s op w a b (← s.get a) (← s.get b))
  | .binop _ _ .ptr _ _ => none
  | .icmp r pred (.i w) a b => do s.set r (← avIcmp s pred w (← s.get a) (← s.get b))
  | .icmp _ _ .ptr _ _ => none
  | .cast r op src dst a => do s.set r (← avCast s op src dst a (← s.get a))
  | .gep r b off => do
    if off < 0 then none else s.set r (← avGep b (← s.get b) off.toNat off.toNat (off.toNat % 8 == 0))
  | .gepDyn r b i => do
    match ← s.get i with
    | .num lo hi al => s.set r (← avGep b (← s.get b) lo hi al)
    | _ => none
  | .load r ty p => do return (← s.set r (← avLoad s ty p)).note s r p
  | .store v _ p => stStore s v p
  | .call r rty f args => stCall sig Comp s r rty f args
  | .callInd r rty fp args =>
    match s.pend, s.get fp with
    | none, some .fn => if s.cArgs args && rty = .ptr then { s.killMem with armed := false }.set r .hv else none
    | _, _ => none
  | .addressof r g => s.set r (if Comp (sym g) then .fn else .ca)
  | .alloca r n =>
    match s.pend, s.armed, s.get n with
    | none, true, some (.num _ _ true) => ({ s with armed := false } : ASt).set r .sp
    | _, _, _ => none
  | .memcpy d q n => stCpy s d q n

def stOps (sig : Sig) (Comp : ByteArray → Bool) : ASt → List MOp → Option ASt
  | s, [] => some s
  | s, o :: os => do stOps sig Comp (← stOp sig Comp s o) os

/-! ## Jumps -/

/-- `a` says at least what `a'` says, in the state `s`. -/
def avLe (s : ASt) (a a' : AV) : Bool :=
  a == a' || match a, a' with
    | .num lo hi al, .num lo' hi' al' => lo' ≤ lo && hi ≤ hi' && (al || !al')
    | .num .., .ci w => w == 64
    | .bit _, .ci w => w == 64
    | .tst _, .ci w => w == 1
    | .istag _, .ci w => w == 1
    | .tag w' _, .ci w => w == w'
    | .pint q, .ci w => w == 64 && (s.get q).any AV.clA
    | .ca, .hv => true
    | .fn, .hv => true
    | .fn, .ca => true
    | _, _ => false

/-- The annotation `t` holds after the parameters `ps` get the values of the registers `args`. -/
def entails (s : ASt) (ps args : List MArg) (t : ASt) : Bool :=
  decide (s.pend = none) && decide (t.pend = none) && decide (ps.length = args.length) &&
  (ps.map (·.1)).Nodup && (args.all fun a => (s.get a.1).isSome) &&
  (t.armed → s.armed) &&
  t.env.all (fun e =>
    match (ps.zip args).find? fun q => q.1.1 == e.1 with
    | some q => (s.get q.2.1).any fun a => avLe s a e.2 && e.2.refs.isEmpty
    | none => (s.get e.1).any (fun a => avLe s a e.2) && e.2.refs.all fun r => !(ps.map (·.1)).contains r) &&
  (t.facts.all fun f => s.facts.contains f && !(ps.map (·.1)).contains f.1) &&
  t.hp.all fun r => s.hp.contains r && !(ps.map (·.1)).contains r

/-- The registers `Ls` are of the equal kind. -/
def ASt.refine (s : ASt) (Ls : List String) : ASt :=
  { s with env := s.env.map fun e => if Ls.contains e.1 && e.2 == .hv then (e.1, .ca) else e }

/-- The state on the true edge of a branch on `c`. -/
def ASt.onTrue (s : ASt) (c : String) : ASt :=
  match s.get c with
  | some (.tst Ls) => s.refine Ls
  | some (.istag r) => { s with facts := (r, true) :: s.facts }
  | _ => s

/-- The annotations of the labels. -/
abbrev Ann := List (String × ASt)

def Ann.get (A : Ann) (l : String) : Option ASt := (A.find? fun e => e.1 == l).map (·.2)

def jumpOK (bs : List MBlock) (A : Ann) (s : ASt) (l : String) (args : List MArg) : Bool :=
  match bs.find? (·.label == l), A.get l with
  | some b, some t => entails s b.args args t
  | _, _ => false

def termOK (bs : List MBlock) (A : Ann) (rt : MTy) (s : ASt) : MTerm → Bool
  | .ret (v, _) => decide (s.pend = none) && s.fits rt v
  | .br l args => jumpOK bs A s l args
  | .condBr c t ta e ea => decide (s.pend = none) && s.regCl c && jumpOK bs A (s.onTrue c) t ta && jumpOK bs A s e ea
  | .switch v (.i _) d cases => s.regCl v && jumpOK bs A s d [] && cases.all fun c => jumpOK bs A s c.2 []
  | .switch _ .ptr _ _ => false
  | .unreachable => true

def blockOK (sig : Sig) (Comp : ByteArray → Bool) (bs : List MBlock) (A : Ann) (rt : MTy) (b : MBlock) : Bool :=
  match A.get b.label with
  | none => true
  | some s => match stOps sig Comp s b.ops.toList with
    | some s' => termOK bs A rt s' b.term
    | none => false

/-! ## The annotations -/

/-- The value without the registers that a parameter does not keep. -/
def AV.gen (s : ASt) (a : AV) : Option AV :=
  match a with
  | .num .. | .bit _ | .shz _ | .hdrd .. => some (.ci 64)
  | .tst _ | .istag _ => some (.ci 1)
  | .tag w _ => some (.ci w)
  | .pint q => if (s.get q).any AV.clA then some (.ci 64) else none
  | .fn | .ca => some .hv
  | .gp .. | .andp _ => none
  | a => some a

/-- The annotation that a jump asks for. -/
def jumpSt (s : ASt) (ps args : List MArg) : ASt :=
  let names := ps.map (·.1)
  { env := ((ps.zip args).filterMap fun q => do some (q.1.1, ← (← s.get q.2.1).gen s)) ++
      s.env.filter fun e => !names.contains e.1 && e.2.refs.all fun r => !names.contains r
    facts := s.facts.filter fun f => !names.contains f.1
    armed := s.armed
    hp := s.hp.filter fun r => !names.contains r }

def meet (a b : ASt) : ASt :=
  { env := a.env.filterMap fun e => do
      let y ← b.get e.1
      if avLe b y e.2 then some e else if avLe a e.2 y then some (e.1, y) else
        let g ← e.2.gen a
        if avLe b y g then some (e.1, g) else none
    facts := a.facts.filter b.facts.contains
    armed := a.armed && b.armed
    hp := a.hp.filter b.hp.contains }

/-- Drop the entries whose registers have no entry. -/
def Ann.join (A : Ann) (l : String) (s : ASt) : Ann :=
  match A.get l with
  | none => A ++ [(l, s)]
  | some t => A.map fun e => if e.1 == l then (l, meet t s) else e

def succs (s : ASt) : MTerm → List (String × List MArg × ASt)
  | .br l args => [(l, args, s)]
  | .condBr c t ta e ea => [(t, ta, s.onTrue c), (e, ea, s)]
  | .switch _ _ d cases => (d, [], s) :: cases.map fun c => (c.2, [], s)
  | _ => []

def round (sig : Sig) (Comp : ByteArray → Bool) (bs : List MBlock) (A : Ann) : Ann :=
  bs.foldl (fun A b =>
    match (A.get b.label).bind fun s => stOps sig Comp s b.ops.toList with
    | some s' => (succs s' b.term).foldl (fun A (l, args, s) =>
        match bs.find? (·.label == l) with
        | some b' => A.join l (jumpSt s b'.args args)
        | none => A) A
    | none => A) A

def infer (sig : Sig) (Comp : ByteArray → Bool) (bs : List MBlock) : Nat → Ann → Ann
  | 0, A => A
  | n + 1, A => let A' := round sig Comp bs A; if A' = A then A else infer sig Comp bs n A'

/-- How a function is entered. -/
inductive Entry
  /-- A function of the table. -/
  | plain
  /-- A companion function: a single parameter is the base of a stack cell, several are addresses. -/
  | comp
  /-- `pg_apply_1`: its first parameter is a closure, and a gap was made. -/
  | app
  deriving DecidableEq, Repr

/-- The state at the entry. -/
def entrySt (k : Entry) (args : List MArg) : ASt :=
  match k with
  | .plain => { env := args.map fun a => (a.1, ofTy a.2) }
  | .comp => match args with
    | [a] => { env := [(a.1, .sp)] }
    | _ => { env := args.map fun a => (a.1, ofTy a.2) }
  | .app => { env := args.map fun a => (a.1, ofTy a.2), armed := true
              facts := (args.head?.map fun a => (a.1, true)).toList }

/-- **The check of a function.** -/
def arOK (sig : Sig) (Comp : ByteArray → Bool) (k : Entry) (f : MFunc) : Bool :=
  match f.blocks with
  | [] => true
  | b :: _ =>
    let s := entrySt k b.args
    let A := infer sig Comp f.blocks 12 [(b.label, s)]
    decide (f.params = b.args.map (·.2)) && (b.args.map (·.1)).Nodup && (k != .comp || b.args.length == 1 || b.args.all fun a => a.2 == .ptr) &&
    decide (A.get b.label = some s) &&
    f.blocks.all fun b' => decide (f.blocks.find? (·.label == b'.label) = some b') && blockOK sig Comp f.blocks A f.ret b'

/-- The types of the functions of a table. -/
def sigOf (t : List (ByteArray × MFunc)) : Sig := fun s => (t.find? fun q => q.1 == s).map fun q => (q.2.params, q.2.ret)

/-- **The check of a table**: `C` are the symbols of the companion functions; `inc`, `dec` are the
    runtime's functions. -/
def arTable (C : List ByteArray) (t : List (ByteArray × MFunc)) : Bool :=
  let sig := sigOf t
  let Comp := fun s => decide (s ∈ C)
  t.all fun q => arOK sig Comp (if q.1 ∈ C then .comp else if q.1 = sym "pg_apply_1" then .app else .plain) q.2

end PureVeir.Proof.Arena
