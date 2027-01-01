module

public import PureVeir.Proof.RcEval.Freed
public import PureVeir.Proof.RcNumAlloc.Defs

/-!
# The kernel evaluator with the arena

`evalCallS P K n f args k` runs the function `f` of the table `P` as `evalCall` does, on three memories: the objects
of the second allocator (`KS.n`, the memory of the evaluator without the arena), a part of the arena (`KS.a`) and the first words of the
arena's state (`KS.s`). An access goes to the memory of its address. `pg_num_alloc` and `pg_num_free` are the
allocator on `KS.n`; `pg_free` is the arena's (`raFree`); `pg_alloc` gives `none`, so the evaluator covers code
with the inline allocation, whose slow path is not taken. `EvalSound.lean` proves that a run that returns is a run
of VeIR's interpreter.
-/

@[expose] public section

namespace PureVeir.Proof.NumAlloc

open PureVeir.Compiler PureVeir.Proof PureVeir.Proof.Mpn PureVeir.Proof.RcEval
open PureVeir.Proof.Arena (freeSlot)

/-- The memories of a run with both allocators. -/
structure KS where
  /-- The objects of the second allocator. -/
  n : KM
  /-- The arena. -/
  a : KM
  /-- The arena's state. -/
  s : KM
  deriving DecidableEq, Repr

def KS.load (k : KS) (x s : Nat) : Option Nat :=
  if Nat.ble k.n.base x then k.n.load x s
  else if Nat.ble k.s.base x then k.s.load x s
  else k.a.load x s

def KS.store (k : KS) (x s v : Nat) : Option KS :=
  if Nat.ble k.n.base x then match k.n.store x s v with
    | some n => some { k with n := n }
    | none => none
  else if Nat.ble k.s.base x then match k.s.store x s v with
    | some s => some { k with s := s }
    | none => none
  else match k.a.store x s v with
    | some a => some { k with a := a }
    | none => none

abbrev KCallS := String → List KV → KS → Option (KV × KS)

def evalOpS {α : Type} (call : KCallS) (o : MOp) (e : RcEval.Env) (k : KS) (c : RcEval.Env → KS → Option α) : Option α :=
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

def evalOpsS {α : Type} (call : KCallS) : List MOp → RcEval.Env → KS → (RcEval.Env → KS → Option α) → Option α
  | [], e, k, c => c e k
  | o :: os, e, k, c => evalOpS call o e k fun e k => evalOpsS call os e k c

def evalFromS (call : KCallS) (bs : List MBlock) : Nat → List MOp → MTerm → RcEval.Env → KS → Option (KV × KS)
  | 0, _, _, _, _ => none
  | n + 1, ops, t, e, k =>
    evalOpsS call ops e k fun e k =>
      match nextOf t e with
      | .ret v => some (v, k)
      | .go l args => match jumpTo bs e l args with
        | some (b, e) => evalFromS call bs n b.ops.toList b.term e k
        | none => none
      | .bad => none

def evalFnS (call : KCallS) (F : Nat) (fn : MFunc) (args : List KV) (k : KS) : Option (KV × KS) :=
  match fn.blocks with
  | b :: _ =>
    if argsTy args fn.params then
      match bindK [] b.args args with
      | some e => match evalFromS call fn.blocks F b.ops.toList b.term e k with
        | some (v, k) => if v.hasTy fn.ret then some (v, k) else none
        | none => none
      | none => none
    else none
  | [] => none

/-- The arena's `pg_free`. -/
def evalFreeA (args : List KV) (k : KS) : Option (KV × KS) :=
  match args with
  | [.p a] => match k.load (a + 4) 2 with
    | some s => if s = 0 then some (.p a, k) else match k.load (freeSlot ((s + 7) / 8)) 8 with
      | some h => match k.store a 8 h with
        | some k => match k.store (freeSlot ((s + 7) / 8)) 8 a with
          | some k => some (.p a, k)
          | none => none
        | none => none
      | none => none
    | none => none
  | _ => none

/-- The result of a function on the second allocator. -/
def onN (k : KS) : Option (KV × KM) → Option (KV × KS)
  | some (v, n) => some (v, { k with n := n })
  | none => none

/-- The two allocators and the kernels. -/
def evalExtS (f : String) (args : List KV) (k : KS) : Option (KV × KS) :=
  if f = "pg_num_alloc" then match args with
    | [.i 64 s] => match k.n.alloc s with
      | some (n, a) => some (.p a, { k with n := n })
      | none => none
    | _ => none
  else if f = "pg_num_free" then match args with
    | [.p a] => match k.n.free a with
      | some n => some (.p a, { k with n := n })
      | none => none
    | _ => none
  else if f = "pg_free" then evalFreeA args k
  else if f = addName then onN k (evalLin evalAdd args k.n)
  else if f = subName then onN k (evalLin evalSub args k.n)
  else if f = mulName then onN k (evalMul args k.n)
  else if f = shiftName then onN k (evalShift args k.n)
  else none

/-- **The run of the function `f`**, with `n` levels of calls and at most `F` blocks in each. -/
def evalCallS (P : List MFunc) (F : Nat) : Nat → KCallS
  | 0 => fun _ _ _ => none
  | n + 1 => fun f args k =>
    match P.find? fun fn => decide (fn.name = f) with
    | some fn => evalFnS (evalCallS P F n) F fn args k
    | none => evalExtS f args k

/-! ## The start and the end of a run -/

/-- The start: an arena from `lo` of which the run may use `len` bytes, the end `hi` of the arena, the free lists of
    the first `c` classes empty, the second allocator from `base` to `lim`. -/
def startS (lo len hi c base lim : Nat) : KS where
  n := ⟨base, base, lim, 0, []⟩
  a := ⟨lo, lo, lo, 0, [(lo, len)]⟩
  s := ⟨allocState, allocState, allocState, ofDigits (lo + 1) (hi + 1) c, [(allocState, 16 + 8 * c)]⟩
where
  /-- The digits `x`, `y`, and `c` times the digit 1. -/
  ofDigits (x y : Nat) : Nat → Nat
    | 0 => setDig (setDig 0 0 x) 1 y
    | c + 1 => force (ofDigits x y c) fun M => setDig M (c + 2) 1

/-- The blocks `l` are the free list from `a`. -/
def linkedS (k : KS) : Nat → List (Nat × Nat) → Bool
  | a, [] => Nat.beq a 0
  | a, (x, _) :: l => Nat.beq a x && match k.a.load x 8 with
    | some y => linkedS k y l
    | none => false

def tilesS : Nat → List (Nat × Nat) → Nat → Bool
  | a, [], p => Nat.beq a p
  | a, (b, e) :: B, p => Nat.beq b a && Nat.ble 1 e && Nat.beq (e % 8) 0 && tilesS (b + e) B p

/-- The end of a run: the box of `r`, no live object of the second allocator, and the used region `[lo, p)` of the
    arena is tiled by the blocks `B`, which are the nodes `F` (class, address, length) of the free lists of the first
    `c` classes. -/
def endS (c lo hi p : Nat) (B : List (Nat × Nat)) (F : List (Nat × Nat × Nat)) (r : Nat) (x : Option (KV × KS)) :
    Bool :=
  match x with
  | some (.p a, k) =>
    decide (r < 2 ^ 63) && Nat.beq a (2 * r + 1) && k.n.live.isEmpty &&
    decide (k.s.load allocState 8 = some p) && Nat.ble p hi && tilesS lo B p && B.isPerm (F.map (·.2)) &&
    (F.all fun x => Nat.ble 1 x.1 && Nat.ble (8 * x.1) x.2.2 && Nat.ble (x.1 + 1) c) &&
    (List.range c).all fun i => match k.s.load (freeSlot i) 8 with
      | some h => linkedS k h ((F.filter fun x => decide (x.1 = i)).map (·.2))
      | none => false
  | _ => false

/-- The table of the functions `P`, by symbol. -/
def tabS (P : List MFunc) : List (ByteArray × MFunc) := P.map fun f => (sym f.name, f)

/-- The calls in the functions `P` of a program and in the number runtime have the result types of the shape
    checks. -/
def tyS (P : List MFunc) : Bool :=
  (P.all fun fn => fnTy (RcLink.tyFor (RcMain.fueled 0 (tabS P)) fn) fn) && ownFns.all fun fn => fnTy ownTy fn

end PureVeir.Proof.NumAlloc
