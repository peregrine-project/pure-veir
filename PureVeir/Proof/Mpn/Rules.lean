module

public import PureVeir.Proof.Mpn.Guard
public import PureVeir.Proof.Mpn.Glue
public import PureVeir.Proof.Companion
import all Veir.Data.Pointer.Basic
import all Veir.IR.Attribute
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation
import all Veir.Data.LLVM.Int.Basic
import all Veir.Data.LLVM.Ptr.Basic

/-!
# Rules for the VeIR functions of the runtime

**Runs.** `Safe T call bs Q ops term regs m`: the run of the function with the blocks `bs`, from the
operations `ops` and the terminator `term`, at every fuel fails or ends in a returned value and a
memory with `Q`. This is partial correctness: the fuel is the number of blocks, and a run that
exhausts it fails, which every field of `RtModels` allows. `Safe.step` runs one block;
`Safe.func` gives the specification of a call (`runFuncCFG`).

**Loops.** `Safe.loop`: an invariant `I k` indexed by the number of iterations left. For limb
arrays, `Filled m₀ m rp n ws` is the invariant "the words `ws` are written from `rp`, inside an
array of `n` words, and every other byte is as in `m₀`"; `Filled.snoc` is its step by one store.

**Memory.** `load_limb` (a word of an array), `Filled.start`, `Filled.words`, `alloc_rule` (an
array of `n` words), `AddModel.run`/`SubModel.run` (a kernel call on parts of arrays).
-/

@[expose] public section

namespace PureVeir.Proof.Mpn

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof

variable {T : MTy → TypeAttr} {call : CallOracle}

/-! ## The operations on words and addresses -/

/-- A truth value as the result of a comparison. -/
def argBit (p : Prop) [Decidable p] : RuntimeValue := .int 1 (.val (if p then 1#1 else 0#1))

theorem word_add (x y : Nat) : LLVM.Int.add (.val (BitVec.ofNat 64 x)) (.val (BitVec.ofNat 64 y)) =
    .val (BitVec.ofNat 64 (x + y)) := by
  simp [LLVM.Int.add, Id.run, BitVec.ofNat_add]

theorem word_mul (x y : Nat) : LLVM.Int.mul (.val (BitVec.ofNat 64 x)) (.val (BitVec.ofNat 64 y)) =
    .val (BitVec.ofNat 64 (x * y)) := by
  simp [LLVM.Int.mul, Id.run, BitVec.ofNat_mul]

theorem word_sub {x y : Nat} (h : y ≤ x) :
    LLVM.Int.sub (.val (BitVec.ofNat 64 x)) (.val (BitVec.ofNat 64 y)) =
      .val (BitVec.ofNat 64 (x - y)) := by
  simp only [LLVM.Int.sub, Id.run]
  simp
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- A subtraction that may wrap. -/
theorem word_sub_wrap {x y : Nat} (hy : y < 2 ^ 64) :
    LLVM.Int.sub (.val (BitVec.ofNat 64 x)) (.val (BitVec.ofNat 64 y)) =
      .val (BitVec.ofNat 64 ((x + 2 ^ 64 - y) % 2 ^ 64)) := by
  simp only [LLVM.Int.sub, Id.run]
  simp
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem word_eq {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    LLVM.Int.icmp (.val (BitVec.ofNat 64 x)) (.val (BitVec.ofNat 64 y)) .eq =
      .val (if x = y then 1#1 else 0#1) := by
  have : (BitVec.ofNat 64 x = BitVec.ofNat 64 y) ↔ x = y := by
    rw [← BitVec.toNat_inj, word_toNat hx, word_toNat hy]
  have e : (BitVec.ofNat 64 x == BitVec.ofNat 64 y) = decide (x = y) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, this]
  by_cases h : x = y <;> simp [LLVM.Int.icmp, LLVM.IntPred.eval, Id.run, e, h]

theorem word_ult {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    LLVM.Int.icmp (.val (BitVec.ofNat 64 x)) (.val (BitVec.ofNat 64 y)) .ult =
      .val (if x < y then 1#1 else 0#1) := by
  have : (BitVec.ofNat 64 x).ult (BitVec.ofNat 64 y) = decide (x < y) := by
    rw [BitVec.ult, word_toNat hx, word_toNat hy]
  by_cases h : x < y <;> simp [LLVM.Int.icmp, LLVM.IntPred.eval, Id.run, this, h]

/-- `getelementptr` with a dynamic offset, on natural numbers. -/
theorem gepDyn_nat (a i : Nat) :
    UInt64.ofInt (((ptrAt a).address.toNat : Int) + (BitVec.ofNat 64 i).toInt) =
      UInt64.ofNat (a + i) := by
  have ha : ((ptrAt a).address.toNat : Int) = (a % 2 ^ 64 : Nat) := by
    simp [ptrAt, UInt64.toNat_ofNat']
  have hi := BitVec.toInt_eq_toNat_cond (BitVec.ofNat 64 i)
  rw [BitVec.toNat_ofNat] at hi
  apply UInt64.toNat_inj.mp
  rw [ha, hi]
  unfold UInt64.ofInt
  rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat']
  split <;> omega

/-- A box as the machine word `2n + 1`. -/
theorem ptrOf_word (m : MemoryState) (n : Nat) :
    m.ptrFromInt (.val (BitVec.ofNat 64 n)) = .val (ptrAt n) := by
  obtain ⟨p, h1, h2⟩ := ptrFromInt_val m (BitVec.ofNat 64 n)
  rw [h1]; congr 1
  have : p.address = UInt64.ofNat n := by
    apply UInt64.toNat_inj.mp; rw [h2, UInt64.toNat_ofNat', BitVec.toNat_ofNat]
  cases p; simp only [ptrAt] at this ⊢; rw [this]

theorem word_and_one (x : Nat) :
    LLVM.Int.and (.val (BitVec.ofNat 64 x)) (.val (BitVec.ofNat 64 1)) =
      .val (BitVec.ofNat 64 (x % 2)) := by
  simp only [LLVM.Int.and]
  refine congrArg LLVM.Int.val (BitVec.eq_of_toNat_eq ?_)
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [show (1 % 2 ^ 64 : Nat) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem word_half {x : Nat} (h : x < 2 ^ 64) :
    LLVM.Int.lshr (.val (BitVec.ofNat 64 x)) (.val (BitVec.ofNat 64 1)) =
      .val (BitVec.ofNat 64 (x / 2)) := by
  simp [LLVM.Int.lshr, Id.run]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

theorem word_zext (p : Prop) [Decidable p] (h : 1 < 64) :
    LLVM.Int.zext (.val (if p then 1#1 else 0#1)) 64 false h =
      .val (BitVec.ofNat 64 (if p then 1 else 0)) := by
  by_cases hp : p <;> simp [LLVM.Int.zext, Id.run, hp]

theorem byte_zext (p : Prop) [Decidable p] (h : 1 < 8) :
    LLVM.Int.zext (.val (if p then 1#1 else 0#1)) 8 false h =
      .val (BitVec.ofNat 8 (if p then 1 else 0)) := by
  by_cases hp : p <;> simp [LLVM.Int.zext, Id.run, hp]

/-- The integer in a register, by its value. -/
def intOfVal : Option RuntimeValue → (w : Nat) → Option (LLVM.Int w)
  | some (.int w' x), w => if h : w' = w then some (h ▸ x) else none
  | _, _ => none

theorem regInt_eq (r : Regs) (a : String) (w : Nat) : r.int a w = intOfVal (r a) w := by
  unfold Regs.int intOfVal
  split <;> simp_all

theorem intOfVal_some {w : Nat} (x : LLVM.Int w) : intOfVal (some (.int w x)) w = some x := by
  simp [intOfVal]

theorem gepDyn_ptr (a i : Nat) :
    (⟨UInt64.ofInt (((ptrAt a).address.toNat : Int) + (BitVec.ofNat 64 i).toInt)⟩ : Pointer) =
      ptrAt (a + i) := by
  rw [gepDyn_nat]; rfl

theorem gep_ptr (a k : Nat) (h : a < 2 ^ 64) :
    gepSem (.val (ptrAt a)) (k : Int) = .val (ptrAt (a + k)) := by
  rw [gepSem_nat, ptrAt_address h]

theorem ptrtoint_word (a : Nat) :
    LLVM.Ptr.toInt (.val (ptrAt a)) = .val (BitVec.ofNat 64 a) := by
  simp only [LLVM.Ptr.toInt, ptrAt]
  congr 1

theorem constWord (n : Nat) : BitVec.ofInt 64 (n : Int) = BitVec.ofNat 64 n := bitVec_ofInt_natCast 64 n

theorem constLit (w n : Nat) : BitVec.ofInt w (no_index (OfNat.ofNat n : Int)) = BitVec.ofNat w n :=
  bitVec_ofInt_natCast w n

section Ops
variable (T : MTy → TypeAttr) (call : CallOracle) (os : List MOp) (regs : Regs) (m : MemoryState)

/-! One operation at the head of a list, for each operation but the call (`Safe.call`). -/

theorem ops_const (r : String) (w : Nat) (v : Int) :
    execOps T call (.const r (.i w) v :: os) (regs, m) =
      execOps T call os (regs.set r (.int w (.val (BitVec.ofInt w v))), m) := rfl
theorem ops_binop (r op : String) (w : Nat) (a b : String) :
    execOps T call (.binop r op (.i w) a b :: os) (regs, m) =
      ((match regs.int a w, regs.int b w with
        | some x, some y =>
          match binopSem op x y with
          | some z => .ok (regs.set r (.int w z), m)
          | none => binopFail op y
        | _, _ => .fail none) >>= execOps T call os) := rfl
theorem ops_icmp (r : String) (pred w : Nat) (a b : String) :
    execOps T call (.icmp r pred (.i w) a b :: os) (regs, m) =
      ((match regs.int a w, regs.int b w, LLVM.IntPred.fromNat pred with
        | some x, some y, some pr => .ok (regs.set r (.int 1 (LLVM.Int.icmp x y pr)), m)
        | _, _, _ => .fail none) >>= execOps T call os) := rfl
theorem ops_cast (r op : String) (src dst : MTy) (a : String) :
    execOps T call (.cast r op src dst a :: os) (regs, m) =
      (execOp T call (.cast r op src dst a) (regs, m) >>= execOps T call os) := rfl
theorem ops_gep (r b : String) (off : Int) :
    execOps T call (.gep r b off :: os) (regs, m) =
      (execOp T call (.gep r b off) (regs, m) >>= execOps T call os) := rfl
theorem ops_gepDyn (r b i : String) :
    execOps T call (.gepDyn r b i :: os) (regs, m) =
      (execOp T call (.gepDyn r b i) (regs, m) >>= execOps T call os) := rfl
theorem ops_load (r : String) (ty : MTy) (p : String) :
    execOps T call (.load r ty p :: os) (regs, m) =
      (execOp T call (.load r ty p) (regs, m) >>= execOps T call os) := rfl
theorem ops_store (v : String) (ty : MTy) (p : String) :
    execOps T call (.store v ty p :: os) (regs, m) =
      (execOp T call (.store v ty p) (regs, m) >>= execOps T call os) := rfl

end Ops

/-- Runs the operations of a block on registers with known values, up to the first call. The extra
    lemmas give the values of registers, loads and stores, and the comparisons. -/
macro "run_ops" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [ops_const, ops_binop, ops_icmp, ops_cast, ops_gep, ops_gepDyn, ops_load,
    ops_store, execOps_nil, execOp, ptrOf_word, ptrtoint_word, regInt_eq, intOfVal_some, regs_set_apply,
    argPtr, argWord, binopSem, castSem, LLVM.IntPred.fromNat, Interp.bind_ok, Interp.pure_eq,
    word_add, word_mul, word_and_one, word_zext, gepDyn_ptr, constWord, constLit, and_self, true_and,
    List.mapM_cons, List.mapM_nil, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
    List.toList_toArray, List.cons_append, List.nil_append, String.reduceEq, ↓reduceIte, ↓reduceDIte, $ls,*])

/-! ## Runs of blocks -/

/-- Every run from here fails or ends with `Q`. -/
def Safe (T : MTy → TypeAttr) (call : CallOracle) (bs : List MBlock)
    (Q : RuntimeValue × MemoryState → Prop) (ops : List MOp) (term : MTerm) (regs : Regs)
    (m : MemoryState) : Prop :=
  ∀ F, OkOrFail (runFrom T call bs F ops term regs m) Q

variable {bs : List MBlock} {Q : RuntimeValue × MemoryState → Prop}

/-- A jump to the block `l` with the arguments `args` is safe. -/
def Enters (T : MTy → TypeAttr) (call : CallOracle) (bs : List MBlock)
    (Q : RuntimeValue × MemoryState → Prop) (regs : Regs) (m : MemoryState) (l : String)
    (args : List MArg) : Prop :=
  match blockOf bs l, args.mapM (fun a => regs a.1) with
  | some b, some vs =>
    match bindInto regs b.args vs with
    | some regs' => Safe T call bs Q b.ops.toList b.term regs' m
    | none => False
  | _, _ => False

/-- The terminator `term` is safe. A condition is a truth value `argBit p`. -/
def Exits (T : MTy → TypeAttr) (call : CallOracle) (bs : List MBlock)
    (Q : RuntimeValue × MemoryState → Prop) (regs : Regs) (m : MemoryState) : MTerm → Prop
  | .ret (v, _) => ∃ rv, regs v = some rv ∧ Q (rv, m)
  | .br l args => Enters T call bs Q regs m l args
  | .condBr c t ta e ea => ∃ (p : Prop) (_ : Decidable p), regs c = some (argBit p) ∧
      (p → Enters T call bs Q regs m t ta) ∧ (¬ p → Enters T call bs Q regs m e ea)
  | .switch _ _ _ _ => False
  | .unreachable => False

theorem Enters.jump {regs : Regs} {m : MemoryState} {l : String} {args : List MArg}
    (h : Enters T call bs Q regs m l args) (F : Nat) :
    OkOrFail (match blockOf bs l, args.mapM (fun a => regs a.1) with
      | some b, some vs =>
        match bindInto regs b.args vs with
        | some regs' => runFrom T call bs F b.ops.toList b.term regs' m
        | none => .fail none
      | _, _ => .fail none) Q := by
  unfold Enters at h
  split at h
  · split at h
    · exact h F
    · exact h.elim
  · exact h.elim

/-- **One block**: its operations end in a state from which the terminator is safe. -/
theorem Safe.step {ops : List MOp} {term : MTerm} {regs : Regs} {m : MemoryState}
    (h : OkOrFail (execOps T call ops (regs, m)) fun s => Exits T call bs Q s.1 s.2 term) :
    Safe T call bs Q ops term regs m := by
  intro F
  cases F with
  | zero => exact .inl ⟨none, by simp [runFrom]⟩
  | succ F =>
    rw [runFrom_succ]
    refine h.bind fun s hs => ?_
    obtain ⟨r, m'⟩ := s
    cases term with
    | ret v =>
      obtain ⟨v, t⟩ := v
      obtain ⟨rv, h1, h2⟩ := hs
      have h1 : r v = some rv := h1
      simp only [termExit, h1, Interp.bind_ok]
      exact .ok h2
    | br l args => exact Enters.jump hs F
    | condBr c t ta e ea =>
      obtain ⟨p, hd, h1, h2, h3⟩ := hs
      have h1 : r c = some (argBit p) := h1
      have he : termExit r (.condBr c t ta e ea) =
          .ok (.inr (if p then (t, ta) else (e, ea))) := by
        simp only [termExit, h1, argBit]
        by_cases hp : p <;> simp [hp]
      dsimp only
      rw [he, Interp.bind_ok]
      by_cases hp : p
      · rw [ite_eq_left hp]; exact Enters.jump (h2 hp) F
      · rw [ite_eq_right hp]; exact Enters.jump (h3 hp) F
    | switch v ty d cases => exact hs.elim
    | unreachable => exact hs.elim

/-- A block that only jumps to `t` with arguments. The shape check of the link (`termShapedB`) takes
    a `condBr` without block arguments only, so a conditional jump with arguments goes through such
    a block. -/
def hopBlock (l t : String) (args : List MArg) : MBlock :=
  { label := l, args := [], ops := #[], term := .br t args }

theorem Enters.hop {regs : Regs} {m : MemoryState} {l t : String} {args : List MArg}
    (hb : blockOf bs l = some (hopBlock l t args)) (h : Enters T call bs Q regs m t args) :
    Enters T call bs Q regs m l [] := by
  simp only [Enters, hb, List.mapM_nil]
  exact Safe.step (.inr ⟨(regs, m), rfl, h⟩)

/-- **A call**: the entry block is safe one frame deeper. -/
theorem Safe.func {fn : MFunc} {b : MBlock} {rest : List MBlock} {args : Array RuntimeValue}
    {m : MemoryState} {regs : Regs} {P : MemoryState × Array RuntimeValue → Prop}
    (hb : fn.blocks = b :: rest) (hr : bindArgs b.args args.toList = some regs)
    (h : Safe T call fn.blocks (fun r => P (r.2.popFrame m.depth, #[r.1])) b.ops.toList b.term regs
      (enter m)) (F : Nat) : OkOrFail (runFuncCFG T call F fn args m) P := by
  unfold runFuncCFG
  rw [hb] at h ⊢
  simp only [hr]
  exact (h F).bind fun r hr => .ok hr

/-- **A call in a block**: from the specification `P` of the callee on the arguments. -/
theorem okOrFail_call {r : String} {t : MTy} {f : String} {args : List MArg} {os : List MOp}
    {regs : Regs} {m : MemoryState} {P : MemoryState × Array RuntimeValue → Prop}
    {R : Regs × MemoryState → Prop} (vs : List RuntimeValue)
    (hv : args.mapM (fun a => regs a.1) = some vs) (hc : OkOrFail (call (sym f) vs.toArray m) P)
    (h : ∀ m' rs, P (m', rs) → ∃ v, rs = #[v] ∧
      OkOrFail (execOps T call os (regs.set r v, m')) R) :
    OkOrFail (execOps T call (.call r t f args :: os) (regs, m)) R := by
  rw [execOps_cons]
  simp only [execOp, hv]
  rw [Interp.bind_assoc']
  refine hc.bind fun s hs => ?_
  obtain ⟨m', rs⟩ := s
  obtain ⟨v, rfl, h2⟩ := h m' rs hs
  exact h2

/-- **The loop rule.** `I k` is the invariant at the head with `k` iterations left. If each
    iteration is safe when the next one is, the loop is safe. -/
theorem Safe.loop {ops : List MOp} {term : MTerm} {I : Nat → Regs → MemoryState → Prop}
    (h0 : ∀ regs m, I 0 regs m → Safe T call bs Q ops term regs m)
    (hs : ∀ k, (∀ regs m, I k regs m → Safe T call bs Q ops term regs m) →
      ∀ regs m, I (k + 1) regs m → Safe T call bs Q ops term regs m) :
    ∀ k regs m, I k regs m → Safe T call bs Q ops term regs m
  | 0 => h0
  | k + 1 => hs k (Safe.loop h0 hs k)

/-! ## Words of arrays -/

theorem WordsAt.word {m : MemoryState} {a : Nat} {ls : List Nat} (h : WordsAt m a ls) {k : Nat}
    (hk : k < ls.length) : LiveHolds m (a + 8 * k) 8 ∧ ls[k] < 2 ^ 64 :=
  ⟨h.1.sub (by omega) (by omega), h.2.1 _ (List.getElem_mem hk)⟩

theorem WordsAt.congr_bytes {m m' : MemoryState} {a : Nat} {ls : List Nat} (h : WordsAt m a ls)
    (ho : m'.objects = m.objects)
    (hb : ∀ b, InRange a (8 * ls.length) b → m'.byte (UInt64.ofNat b) = m.byte (UInt64.ofNat b)) :
    WordsAt m' a ls :=
  ⟨h.1.congr ho, h.2.1, fun k hk j hj => by
    rw [hb _ ⟨by omega, by omega⟩]; exact h.2.2 k hk j hj⟩

theorem wordsAt_append {m : MemoryState} {a : Nat} {xs ys : List Nat} (h : WordsAt m a (xs ++ ys)) :
    WordsAt m a xs ∧ WordsAt m (a + 8 * xs.length) ys := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨l1, l2⟩ := limbs_append.mp h2
  rw [List.length_append] at h1
  refine ⟨⟨h1.sub (by omega) (by omega), l1, fun k hk j hj => ?_⟩,
    h1.sub (by omega) (by omega), l2, fun k hk j hj => ?_⟩
  · have := h3 k (by rw [List.length_append]; omega) j hj
    rwa [List.getElem_append_left hk] at this
  · have := h3 (xs.length + k) (by rw [List.length_append]; omega) j hj
    rw [List.getElem_append_right (by omega)] at this
    simp only [Nat.add_sub_cancel_left] at this
    rw [show a + 8 * xs.length + 8 * k + j = a + 8 * (xs.length + k) + j by omega]
    exact this

theorem WordBytes.append {m : MemoryState} {a : Nat} {xs ys : List Nat} (h1 : WordBytes m a xs)
    (h2 : WordBytes m (a + 8 * xs.length) ys) : WordBytes m a (xs ++ ys) := by
  intro k hk j hj
  rw [List.length_append] at hk
  rcases Nat.lt_or_ge k xs.length with h | h
  · rw [List.getElem_append_left h]; exact h1 k h j hj
  · rw [List.getElem_append_right h]
    have := h2 (k - xs.length) (by omega) j hj
    rwa [show a + 8 * xs.length + 8 * (k - xs.length) + j = a + 8 * k + j by omega] at this

theorem WordsAt.take {m : MemoryState} {a : Nat} {ls : List Nat} (h : WordsAt m a ls) (k : Nat) :
    WordsAt m a (ls.take k) := by
  rw [← List.take_append_drop k ls] at h; exact (wordsAt_append h).1

theorem WordsAt.drop {m : MemoryState} {a : Nat} {ls : List Nat} (h : WordsAt m a ls) {k : Nat}
    (hk : k ≤ ls.length) : WordsAt m (a + 8 * k) (ls.drop k) := by
  rw [← List.take_append_drop k ls] at h
  have := (wordsAt_append h).2
  rwa [List.length_take, Nat.min_eq_left hk] at this

/-- An `i64` load of a word of an array (of a live object, heap or frame). -/
theorem load_limb {sg : IntegerType.Signedness} (hT : (T (.i 64)).val = .integerType ⟨64, sg⟩)
    {m : MemoryState} (hinv : HeapInv m) {a : Nat} {ls : List Nat} (h : WordsAt m a ls) {k : Nat}
    (hk : k < ls.length) : m.llvmLoad (ptrAt (a + 8 * k)) (T (.i 64)) = .ok (argWord ls[k]) := by
  obtain ⟨hh, hq⟩ := h.word hk
  have hlt := hh.lt
  have h0 := live_ne_zero hinv hh (by decide)
  have hb : LiveBytesAt m (a + 8 * k) (leBytes 8 ls[k]) :=
    ⟨by simpa using hh, fun i hi => by
      simp only [leBytes_length] at hi
      rw [leBytes_getElem]; exact h.2.2 k hk i hi⟩
  have hnull : ptrAt (a + 8 * k) ≠ .null := by
    intro e
    have := congrArg (fun p : Pointer => p.address.toNat) e
    simp only [Pointer.null] at this
    rw [ptrAt_address (by omega)] at this
    exact h0 (by simpa using this)
  obtain ⟨hl, hp⟩ := load_of_liveBytesAt hb (by simp)
  simp only [leBytes_length] at hl hp
  unfold MemoryState.llvmLoad
  simp only [hnull, ite_false]
  rw [hT]
  simp only
  rw [show (8 : UInt64) = UInt64.ofNat 8 from rfl, hl,
    MemoryState.hasPoison_of_zero hp (fun j hj => by
      simp only [ByteArray.size, List.size_toArray, List.length_replicate] at hj
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)]
  simp only [Interp.bind_ok, Bool.false_eq_true, ite_false, Interp.pure_eq, Interp.ok.injEq,
    argWord, RuntimeValue.int.injEq, heq_eq_eq, true_and]
  rw [leBytes_eight_eq, UInt64.toUInt64LE_toByteArrayLE]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, UInt64.toNat_ofNat', Nat.mod_mod]

/-! ## Filling an array -/

/-- The words `ws` are written from `rp`, inside a live array of `n` words, and every other byte,
    and the rest of the state, is as in `m₀`. -/
structure Filled (m₀ m : MemoryState) (rp n : Nat) (ws : List Nat) : Prop where
  room : LiveHolds m₀ rp (8 * n)
  le : ws.length ≤ n
  writes : Writes m₀ m rp (8 * ws.length)
  limbs : Limbs ws
  bytes : WordBytes m rp ws

theorem Filled.start {m : MemoryState} {rp n : Nat} (h : LiveHolds m rp (8 * n)) :
    Filled m m rp n [] :=
  ⟨h, Nat.zero_le _, Writes.refl _ _ _, Limbs.nil, fun k hk => absurd hk (by simp)⟩

theorem Filled.words {m₀ m : MemoryState} {rp n : Nat} {ws : List Nat} (h : Filled m₀ m rp n ws) :
    WordsAt m rp ws :=
  ⟨(h.room.sub (Nat.le_refl _) (by have := h.le; omega)).congr h.writes.objects, h.limbs, h.bytes⟩

/-- One more word, by an `i64` store at the end of the written part. -/
theorem Filled.snoc {m₀ m : MemoryState} {rp n : Nat} {ws : List Nat} (h : Filled m₀ m rp n ws)
    (hinv : HeapInv m₀) (hn : ws.length < n) {w : Nat} (hw : w < 2 ^ 64) :
    ∃ m', m.llvmStore (ptrAt (rp + 8 * ws.length)) (argWord w) = .ok m' ∧
      Filled m₀ m' rp n (ws ++ [w]) := by
  have hr : LiveHolds m (rp + 8 * ws.length) (8 * [w].length) :=
    (h.room.sub (by omega) (by simp; omega)).congr h.writes.objects
  have h0 := live_ne_zero hinv h.room (by omega)
  obtain ⟨m', h1, h2, h3⟩ := storeLimbs_ok (limbs_cons.mpr ⟨hw, Limbs.nil⟩) hr (by omega)
  have hs : m.llvmStore (ptrAt (rp + 8 * ws.length)) (argWord w) = .ok m' := by
    simp only [storeLimbs] at h1
    obtain ⟨m1, h4, h5⟩ := Interp.bind_eq_ok h1
    cases h5; exact h4
  have hlt := h.room.lt
  refine ⟨m', hs, h.room, by simp; omega, ?_, limbs_append.mpr ⟨h.limbs, limbs_cons.mpr ⟨hw, Limbs.nil⟩⟩, ?_⟩
  · exact (h.writes.widen (Nat.le_refl _) (by simp; omega)).trans
      (h2.widen (by omega) (by simp; omega))
  · exact WordBytes.append (h2.wordBytes h.bytes (by omega) (by omega)) h3

/-- The source of a loop from low to high words: the words not yet read are as in `m₀`, when the
    result array is equal to or below the source, or above its words. -/
theorem Filled.source {m₀ m : MemoryState} {rp sp n : Nat} {ws xs : List Nat}
    (h : Filled m₀ m rp n ws) (hs : WordsAt m₀ sp xs) (hl : xs.length = n)
    (ho : BelowOrPast rp sp n) : WordsAt m (sp + 8 * ws.length) (xs.drop ws.length) := by
  have := h.le
  refine h.writes.wordsAt (hs.drop (by omega)) ?_
  rw [List.length_drop]
  rcases ho with h1 | h1 <;> omega

/-! ## Calls and allocations -/

theorem Writes.nla {m m' : MemoryState} {a len : Nat} (h : Writes m m' a len) (hn : NLA m) :
    NLA m' := hn.of_objects h.objects h.depth

/-- The return from a function that only writes bytes. -/
theorem writes_return {m m' : MemoryState} {a len : Nat} (hn : NLA m)
    (h : Writes (enter m) m' a len) : Writes m (m'.popFrame m.depth) a len := by
  have h1 := popFrame_depth_nla hn
  refine ⟨?_, h.globals, h.heapLimit, rfl, fun b hb hd => h.bytes b hb hd⟩
  have h2 : (m'.popFrame m.depth).objects = ((enter m).popFrame m.depth).objects := by
    simp only [MemoryState.popFrame, h.objects]
  rw [h2, h1]

/-- The return from a function that leaves the memory of its frame. -/
theorem return_self {m : MemoryState} (hn : NLA m) (rs : Array RuntimeValue) :
    ((enter m).popFrame m.depth, rs) = (m, rs) := by rw [popFrame_depth_nla hn]

theorem WordsAt.popFrame {m m' : MemoryState} {a len b : Nat} {ls : List Nat} (hn : NLA m)
    (hw : Writes (enter m) m' b len) (h : WordsAt m' a ls) : WordsAt (m'.popFrame m.depth) a ls := by
  have h1 := (writes_return hn hw).objects
  have h2 : m'.objects = m.objects := hw.objects
  exact ⟨h.1.congr (h1.trans h2.symm), h.2.1, h.2.2⟩

theorem WordsAt.enter {m : MemoryState} {a : Nat} {ls : List Nat} (h : WordsAt m a ls) :
    WordsAt (enter m) a ls := h

/-- **An array of `n` words**: `pg_alloc` fails or returns a new heap object of `8n` bytes, outside
    the objects of `m₀`, at `65536` or above. -/
theorem alloc_rule {m₀ m : MemoryState} (hr : RtAlloc m₀ m) (hn : NLA m) {n : Nat}
    (h : n < 2 ^ 64) :
    OkOrFail (pgAlloc #[argWord n] m) fun r => RtAlloc m₀ r.1 ∧ NLA r.1 ∧ RtAlloc m r.1 ∧
      ∃ a, r.2 = #[argPtr a] ∧ a % 8 = 0 ∧ 65536 ≤ a ∧ a + n < 2 ^ 64 ∧
        HeapHolds r.1 a n ∧ FreshIn m a n ∧ FreshIn m₀ a n := by
  have hw : (⟨BitVec.ofNat 64 n⟩ : UInt64).toNat = n := word_toNat h
  have e : pgAlloc #[argWord n] m = (m.alloc ⟨BitVec.ofNat 64 n⟩ none >>= fun r =>
      .ok (r.1, #[RuntimeValue.addr (.val r.2)])) := rfl
  rw [e]
  cases ha : m.alloc ⟨BitVec.ofNat 64 n⟩ none with
  | ub e => exact absurd ha (alloc_ne_ub _ _ _ _)
  | fail e => exact .inl ⟨e, rfl⟩
  | ok r =>
    obtain ⟨m', p⟩ := r
    have hA := allocAt_of_alloc ha
    rw [hw] at hA
    obtain ⟨h1, h2⟩ := hr.alloc hA
    obtain ⟨h3, h4⟩ := (RtAlloc.refl hr.heap).alloc hA
    exact .inr ⟨_, rfl, h1, (allocNone_nla hn ha).1, h3, p.address.toNat, by
      simp [argPtr, ptrAt_self], hA.2.2.2.1, hA.2.2.2.2, hA.2.1, allocAt_heapHolds hA, h4, h2⟩

/-- A kernel `(rp, ap, bp, n)` for addition, on lists: the result words and the carry are `kAdd`. -/
theorem AddModel.run {f : Ext} (h : AddModel f) {m : MemoryState} {rp ap bp n : Nat}
    {as bs : List Nat} (hp : LinearPre m rp ap bp as bs n) :
    ∃ m', f (args3 rp ap bp n) m = .ok (m', #[argWord (kAdd as bs).2]) ∧ Writes m m' rp (8 * n) ∧
      WordsAt m' rp (kAdd as bs).1 := by
  obtain ⟨m', rs, cy, h1, h2, h3, h4, -, h6⟩ := h m rp ap bp as bs n hp
  have hla := hp.la
  subst hla
  have e := kAdd_unique h4.2.1 h3 h6
  rw [← e]; exact ⟨m', h1, h2, h4⟩

/-- A kernel `(rp, ap, bp, n)` for subtraction, on lists: words and borrow are `kSub`. -/
theorem SubModel.run {f : Ext} (h : SubModel f) {m : MemoryState} {rp ap bp n : Nat}
    {as bs : List Nat} (hp : LinearPre m rp ap bp as bs n) :
    ∃ m', f (args3 rp ap bp n) m = .ok (m', #[argWord (kSub as bs).2]) ∧ Writes m m' rp (8 * n) ∧
      WordsAt m' rp (kSub as bs).1 := by
  obtain ⟨m', rs, bw, h1, h2, h3, h4, h5, h6⟩ := h m rp ap bp as bs n hp
  have hla := hp.la
  subst hla
  have e := kSub_unique hp.a.2.1 hp.b.2.1 h4.2.1 h3 hp.lb.symm h5 h6
  rw [← e]; exact ⟨m', h1, h2, h4⟩

end PureVeir.Proof.Mpn
