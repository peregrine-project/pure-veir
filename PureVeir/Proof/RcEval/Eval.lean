module

public import PureVeir.Proof.RcNumRt.Code
public import PureVeir.Proof.RcFree.DecLit

/-!
# An evaluator that the Lean kernel can run

`evalCall P K n f args k` runs the function `f` of the table `P` on a memory `KM` of natural numbers. It covers what
the counted runtime and the output of `compileProgRCN` use; everything else gives `none`. `Sound.lean` proves that a
run that returns is a run of VeIR's interpreter.

* **Bytes.** `KM.mem` is one number with digits in base `2^65`: digit `i` belongs to the eight bytes from
  `base + 8i`; it is `v + 1` if they hold the word `v`, and `0` if nothing is known. An access stays inside one word.
  The kernel has fast arithmetic on such numbers, and a number is always a value, never an unevaluated term.
* **Objects.** `KM.live` lists base and size of the live objects that the run allocated. The run touches no others.
* **Values.** `KV`: an integer with its width, a pointer, or an unknown value (what a kernel without a result returns).
-/

@[expose] public section

namespace PureVeir.Proof.RcEval

open PureVeir.Compiler PureVeir.Proof PureVeir.Proof.Mpn

/-- A value: `i w n` is the integer `n < 2^w`, `p a` the pointer with address `a`. -/
inductive KV where
  | i (w n : Nat)
  | p (a : Nat)
  | u
  deriving DecidableEq, Repr

/-- A memory. -/
structure KM where
  /-- The address of the word of digit 0. -/
  base : Nat
  /-- The address of the next object. -/
  next : Nat
  lim : Nat
  mem : Nat
  live : List (Nat × Nat)
  deriving DecidableEq, Repr

/-! ## Words -/

/-- Digit `i` of `M` in base `2^65`. -/
def dig (M i : Nat) : Nat := (M >>> (65 * i)) % 2 ^ 65

/-- `M` with digit `i` replaced by `d`. -/
def setDig (M i d : Nat) : Nat :=
  (M % 2 ^ (65 * i)) ||| (d <<< (65 * i)) ||| ((M >>> (65 * (i + 1))) <<< (65 * (i + 1)))

/-- `c n` with the number `n` evaluated first. -/
@[inline] def force {α : Type} (n : Nat) (c : Nat → α) : α :=
  match n with
  | 0 => c 0
  | n + 1 => c (n + 1)

/-- A live object of the run holds the `s` bytes from `a`. -/
def KM.ok (k : KM) (a s : Nat) : Bool := k.live.any fun o => Nat.ble o.1 a && Nat.ble (a + s) (o.1 + o.2)

/-- The `s` bytes from `a`, `s ≤ 8`, inside one word. -/
def KM.load (k : KM) (a s : Nat) : Option Nat :=
  let i := (a - k.base) / 8
  let r := (a - k.base) % 8
  if Nat.ble k.base a && Nat.ble (r + s) 8 && k.ok a s then
    match dig k.mem i with
    | 0 => none
    | v + 1 => some ((v >>> (8 * r)) % 2 ^ (8 * s))
  else none

/-- `v < 2^(8s)` stored in the `s` bytes from `a`. A store of less than a word needs a known word. -/
def KM.store (k : KM) (a s v : Nat) : Option KM :=
  let i := (a - k.base) / 8
  let r := (a - k.base) % 8
  if Nat.ble k.base a && Nat.ble (r + s) 8 && k.ok a s then
    if Nat.beq s 8 then
      force (setDig k.mem i (v + 1)) fun M => some { k with mem := M }
    else match dig k.mem i with
      | 0 => none
      | w + 1 =>
        force (setDig k.mem i
          ((w % 2 ^ (8 * r)) + v * 2 ^ (8 * r) + (w / 2 ^ (8 * (r + s))) * 2 ^ (8 * (r + s)) + 1))
          fun M => some { k with mem := M }
  else none

/-- An allocation of `s > 0` bytes. -/
def KM.alloc (k : KM) (s : Nat) : Option (KM × Nat) :=
  if Nat.ble 1 s && Nat.ble (k.next + s + 1) k.lim then
    force ((k.next + s + 1 + 15) / 16 * 16) fun nx =>
      some ({ k with next := nx, live := (k.next, s) :: k.live }, k.next)
  else none

/-- The object at `a` is freed. -/
def KM.free (k : KM) (a : Nat) : Option KM :=
  if k.live.any fun o => Nat.beq o.1 a then
    some { k with live := k.live.filter fun o => !Nat.beq o.1 a }
  else none

/-- `n` words from `a`. -/
def KM.words (k : KM) : Nat → Nat → Option (List Nat)
  | _, 0 => some []
  | a, n + 1 =>
    match k.load a 8 with
    | some w => match k.words (a + 8) n with
      | some ws => some (w :: ws)
      | none => none
    | none => none

/-- The words `ws` stored from `a`. -/
def KM.putWords (k : KM) : Nat → List Nat → Option KM
  | _, [] => some k
  | a, w :: ws =>
    match k.store a 8 w with
    | some k => k.putWords (a + 8) ws
    | none => none

/-! ## Operations -/

abbrev Env := List (String × KV)

def Env.get : Env → String → Option KV
  | [], _ => none
  | (t, v) :: r, s => if s = t then some v else Env.get r s

/-- The value `v`, evaluated, in the register `r`. -/
def Env.put {α : Type} (e : Env) (r : String) (v : KV) (c : Env → α) : α :=
  match v with
  | .i w n => force n fun n => c ((r, .i w n) :: e)
  | .p a => force a fun a => c ((r, .p a) :: e)
  | .u => c ((r, .u) :: e)

def evalBin (op : String) (w x y : Nat) : Option Nat :=
  if op = "add" then some ((x + y) % 2 ^ w)
  else if op = "sub" then some ((2 ^ w - y + x) % 2 ^ w)
  else if op = "mul" then some (x * y % 2 ^ w)
  else if op = "and" then some (x &&& y)
  else if op = "or" then some (x ||| y)
  else if op = "xor" then some (x ^^^ y)
  else if op = "shl" then if y < w then some ((x <<< y) % 2 ^ w) else none
  else if op = "lshr" then if y < w then some (x >>> y) else none
  else if op = "udiv" then if y = 0 then none else some (x / y)
  else if op = "urem" then if y = 0 then none else some (x % y)
  else none

/-- The unsigned predicates and equality. -/
def evalCmp (pred x y : Nat) : Option Bool :=
  match pred with
  | 0 => some (Nat.beq x y)
  | 1 => some (!Nat.beq x y)
  | 6 => some (Nat.ble (x + 1) y)
  | 7 => some (Nat.ble x y)
  | 8 => some (Nat.ble (y + 1) x)
  | 9 => some (Nat.ble y x)
  | _ => none

def evalCast (op : String) (src dst : MTy) (v : KV) : Option KV :=
  match src, dst, v with
  | .i a, .i b, .i a' x =>
    if a' = a then
      if op = "zext" then if a < b then some (.i b x) else none
      else if op = "trunc" then if b < a then some (.i b (x % 2 ^ b)) else none
      else none
    else none
  | .i a, .ptr, .i a' x => if op = "inttoptr" ∧ a = 64 ∧ a' = 64 then some (.p x) else none
  | .ptr, .i b, .p x => if op = "ptrtoint" ∧ b = 64 then some (.i 64 x) else none
  | _, _, _ => none

/-- `a + off` modulo `2^64`. -/
def addOff (a : Nat) (off : Int) : Nat :=
  match off with
  | .ofNat n => (a + n) % 2 ^ 64
  | .negSucc n => (a + (2 ^ 64 - (n + 1) % 2 ^ 64)) % 2 ^ 64

def getAll (e : Env) : List MArg → Option (List KV)
  | [] => some []
  | a :: as => match e.get a.1 with
    | some v => match getAll e as with
      | some vs => some (v :: vs)
      | none => none
    | none => none

/-- The bytes of an integer type with whole bytes. -/
def szOf (w : Nat) : Option Nat :=
  match w with
  | 8 => some 1
  | 16 => some 2
  | 32 => some 4
  | 64 => some 8
  | _ => none

/-- The calls: a function name, arguments and memory to a value and a memory. -/
abbrev KCall := String → List KV → KM → Option (KV × KM)

/-- The type of a value. -/
def KV.hasTy : KV → MTy → Bool
  | .i w _, .i w' => Nat.beq w w'
  | .p _, .ptr => true
  | .u, .i w => Nat.beq w 64
  | _, _ => false

def evalOp {α : Type} (call : KCall) (o : MOp) (e : Env) (k : KM) (c : Env → KM → Option α) : Option α :=
  match o with
  | .const r (.i w) v => e.put r (.i w (BitVec.ofInt w v).toNat) fun e => c e k
  | .binop r op (.i w) a b =>
    match e.get a, e.get b with
    | some (.i w1 x), some (.i w2 y) =>
      if w1 = w ∧ w2 = w then
        match evalBin op w x y with
        | some z => e.put r (.i w z) fun e => c e k
        | none => none
      else none
    | _, _ => none
  | .icmp r pred (.i w) a b =>
    match e.get a, e.get b with
    | some (.i w1 x), some (.i w2 y) =>
      if w1 = w ∧ w2 = w then
        match evalCmp pred x y with
        | some true => c ((r, .i 1 1) :: e) k
        | some false => c ((r, .i 1 0) :: e) k
        | none => none
      else none
    | _, _ => none
  | .cast r op src dst a =>
    match e.get a with
    | some v => match evalCast op src dst v with
      | some z => e.put r z fun e => c e k
      | none => none
    | none => none
  | .gep r b off =>
    match e.get b with
    | some (.p a) => e.put r (.p (addOff a off)) fun e => c e k
    | _ => none
  | .gepDyn r b i =>
    match e.get b, e.get i with
    | some (.p a), some (.i 64 n) => e.put r (.p ((a + n) % 2 ^ 64)) fun e => c e k
    | _, _ => none
  | .load r (.i w) p =>
    match e.get p, szOf w with
    | some (.p a), some s => match k.load a s with
      | some n => e.put r (.i w n) fun e => c e k
      | none => none
    | _, _ => none
  | .load r .ptr p =>
    match e.get p with
    | some (.p a) => match k.load a 8 with
      | some n => e.put r (.p n) fun e => c e k
      | none => none
    | _ => none
  | .store v _ p =>
    match e.get v, e.get p with
    | some (.i w n), some (.p a) => match szOf w with
      | some s => match k.store a s n with
        | some k => c e k
        | none => none
      | none => none
    | some (.p n), some (.p a) => match k.store a 8 n with
      | some k => c e k
      | none => none
    | _, _ => none
  | .call r ty f args =>
    match getAll e args with
    | some vs => match call f vs k with
      | some (v, k) => if v.hasTy ty then e.put r v fun e => c e k else none
      | none => none
    | none => none
  | _ => none

def evalOps {α : Type} (call : KCall) : List MOp → Env → KM → (Env → KM → Option α) → Option α
  | [], e, k, c => c e k
  | o :: os, e, k, c => evalOp call o e k fun e k => evalOps call os e k c

/-! ## Functions -/

def bindK (e : Env) : List MArg → List KV → Option Env
  | [], [] => some e
  | p :: ps, v :: vs => match bindK e ps vs with
    | some e => some ((p.1, v) :: e)
    | none => none
  | _, _ => none

def jumpTo (bs : List MBlock) (e : Env) (l : String) (args : List MArg) : Option (MBlock × Env) :=
  match blockOf bs l, getAll e args with
  | some b, some vs => match bindK e b.args vs with
    | some e => some (b, e)
    | none => none
  | _, _ => none

/-- The target of a terminator, or the returned value. -/
inductive Next where
  | ret (v : KV)
  | go (l : String) (args : List MArg)
  | bad

def nextOf (t : MTerm) (e : Env) : Next :=
  match t with
  | .ret v => match e.get v.1 with
    | some v => .ret v
    | none => .bad
  | .br l args => .go l args
  | .condBr c t ta f fa => match e.get c with
    | some (.i 1 b) => if b = 1 then .go t ta else .go f fa
    | _ => .bad
  | .switch v (.i w) d cases => match e.get v with
    | some (.i w' x) =>
      if w' = w then .go (((cases.find? fun c => Nat.beq (c.1 % 2 ^ w) x).map (·.2)).getD d) [] else .bad
    | _ => .bad
  | _ => .bad

def evalFrom (call : KCall) (bs : List MBlock) : Nat → List MOp → MTerm → Env → KM → Option (KV × KM)
  | 0, _, _, _, _ => none
  | n + 1, ops, t, e, k =>
    evalOps call ops e k fun e k =>
      match nextOf t e with
      | .ret v => some (v, k)
      | .go l args => match jumpTo bs e l args with
        | some (b, e) => evalFrom call bs n b.ops.toList b.term e k
        | none => none
      | .bad => none

/-- The arguments have the parameter types. -/
def argsTy : List KV → List MTy → Bool
  | [], [] => true
  | v :: vs, t :: ts => v.hasTy t && argsTy vs ts
  | _, _ => false

def evalFn (call : KCall) (F : Nat) (fn : MFunc) (args : List KV) (k : KM) : Option (KV × KM) :=
  match fn.blocks with
  | b :: _ =>
    if argsTy args fn.params then
      match bindK [] b.args args with
      | some e => match evalFrom call fn.blocks F b.ops.toList b.term e k with
        | some (v, k) => if v.hasTy fn.ret then some (v, k) else none
        | none => none
      | none => none
    else none
  | [] => none

/-! ## The handlers -/

/-- A kernel on two arrays of `n` words: the result words, and the returned value. -/
def evalLin (g : Nat → List Nat → List Nat → List Nat × KV) (args : List KV) (k : KM) : Option (KV × KM) :=
  match args with
  | [.p r, .p a, .p b, .i 64 n] =>
    if (Nat.ble r a || Nat.ble (a + 8 * n) r) && (Nat.ble r b || Nat.ble (b + 8 * n) r) && k.ok r (8 * n) &&
        k.ok a (8 * n) && k.ok b (8 * n) && Nat.ble k.next k.lim then
      match k.words a n, k.words b n with
      | some as, some bs => match k.putWords r (g n as bs).1 with
        | some k => some ((g n as bs).2, k)
        | none => none
      | _, _ => none
    else none
  | _ => none

def evalAdd (n : Nat) (as bs : List Nat) : List Nat × KV :=
  force (lval as + lval bs) fun s => (toWords n s, .i 64 (s / 2 ^ (64 * n)))

def evalSub (n : Nat) (as bs : List Nat) : List Nat × KV :=
  force (lval as) fun a => force (lval bs) fun b =>
    (toWords n (a + 2 ^ (64 * n) - b), .i 64 (if Nat.ble b a then 0 else 1))

/-- `mpn_mul_basecase_rt`, on a result array of zeros. -/
def evalMul (args : List KV) (k : KM) : Option (KV × KM) :=
  match args with
  | [.p r, .p a, .p b, .i 64 un, .i 64 vn] =>
    let len := 8 * (un + vn + 1)
    if (Nat.ble (r + len) a || Nat.ble (a + 8 * un) r) && (Nat.ble (r + len) b || Nat.ble (b + 8 * vn) r) &&
        k.ok r len && k.ok a (8 * un) && k.ok b (8 * vn) && Nat.ble k.next k.lim then
      match k.words a un, k.words b vn, k.words r (un + vn + 1) with
      | some us, some vs, some zs =>
        if zs = List.replicate (un + vn + 1) 0 then
          match k.putWords r (toWords (un + vn) (lval us * lval vs) ++ [0]) with
          | some k => some (.u, k)
          | none => none
        else none
      | _, _, _ => none
    else none
  | _ => none

/-- `mpn_shift_rt`: `n + 1` words from `n` words and the low word at the result. -/
def evalShift (args : List KV) (k : KM) : Option (KV × KM) :=
  match args with
  | [.p r, .p a, .i 64 n, .i 64 sh] =>
    if (Nat.ble (r + 8) a || Nat.ble (a + 8 * n) r) && k.ok r (8 * (n + 1)) && k.ok a (8 * n) &&
        Nat.ble 1 sh && Nat.ble (sh + 1) 64 && Nat.ble k.next k.lim then
      match k.words a n, k.load r 8 with
      | some us, some lo =>
        if Nat.ble (lo + 1) (2 ^ sh) then
          match k.putWords r (toWords (n + 1) (lval us * 2 ^ sh + lo)) with
          | some k => some (.u, k)
          | none => none
        else none
      | _, _ => none
    else none
  | _ => none

/-- `pg_alloc`, `pg_free` and the kernels. -/
def evalExt (f : String) (args : List KV) (k : KM) : Option (KV × KM) :=
  if f = "pg_alloc" then match args with
    | [.i 64 s] => match k.alloc s with
      | some (k, a) => some (.p a, k)
      | none => none
    | _ => none
  else if f = "pg_free" then match args with
    | [.p a] => match k.free a with
      | some k => some (.p a, k)
      | none => none
    | _ => none
  else if f = addName then evalLin evalAdd args k
  else if f = subName then evalLin evalSub args k
  else if f = mulName then evalMul args k
  else if f = shiftName then evalShift args k
  else none

/-- **The run of the function `f`**, with `n` levels of calls and at most `F` blocks in each. -/
def evalCall (P : List MFunc) (F : Nat) : Nat → KCall
  | 0 => fun _ _ _ => none
  | n + 1 => fun f args k =>
    match P.find? fun fn => decide (fn.name = f) with
    | some fn => evalFn (evalCall P F n) F fn args k
    | none => evalExt f args k

end PureVeir.Proof.RcEval
