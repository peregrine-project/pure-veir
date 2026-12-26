module

public import PureVeir.Proof.Mpn.DivLoop
public import PureVeir.Proof.Mpn.Shift
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation
import all Veir.Data.LLVM.Int.Basic
import all Veir.Data.LLVM.Ptr.Basic

/-!
# `lean_nat_big_div` and `lean_nat_big_mod` as VeIR functions

`divModFn name w` is the function for the quotient (`w = true`) or the remainder (`w = false`); the two
differ only in the blocks that return.

* Divisor 0, or a dividend with fewer limbs than the divisor: the quotient is 0, the remainder is the
  dividend, returned as the same object (`a / 0 = 0`, `a % 0 = a`).
* Divisor of one limb: `pg_div_word` (`divShort` of `Div.lean`).
* Divisor of two limbs or more: `divKnuth` of `Div.lean`. One new array holds, in this order, the
  shifted divisor (`n + 1` words), the scratch array of the digits (`n + 3`), the shifted dividend
  (`an + 2`) and the quotient (`an + 2 - n`). A dividend of `2^58` limbs or more fails (`oomB`).

A dividend below the divisor with the same number of limbs is not tested for: its digit is 0.
`pg_limbs_nat` normalises both results and makes a box of a result below `2^63`.
-/

@[expose] public section

namespace PureVeir.Proof.Mpn

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof

variable {T : MTy → TypeAttr} {call : CallOracle}

/-! ## The function -/

def dmEntry : MBlock :=
  { label := "entry", args := [("a", .ptr), ("b", .ptr)],
    ops := #[.call "bn" (.i 64) "pg_nat_len" [("b", .ptr)], .call "an" (.i 64) "pg_nat_len" [("a", .ptr)],
      .const "o1" (.i 64) 1, .icmp "c1" 0 (.i 64) "bn" "o1"],
    term := .condBr "c1" "one" [] "many" [] }
def dmOne : MBlock :=
  { label := "one", args := [],
    ops := #[.call "v" (.i 64) "pg_nat_low" [("b", .ptr)], .const "z1" (.i 64) 0,
      .icmp "c2" 0 (.i 64) "v" "z1"],
    term := .condBr "c2" "small" [] "short" [] }

/-- The quotient 0, or the dividend as the remainder. -/
def dmSmall : Bool → MBlock
  | true =>
    { label := "small", args := [],
      ops := #[.const "o3" (.i 64) 1, .cast "pz" "inttoptr" (.i 64) .ptr "o3"],
      term := .ret ("pz", .ptr) }
  | false => { label := "small", args := [], ops := #[], term := .ret ("a", .ptr) }

def dmShortPre : List MOp :=
  [.const "c8" (.i 64) 8, .binop "oa" "mul" (.i 64) "c8" "an", .binop "na" "add" (.i 64) "an" "o1",
    .binop "sz" "mul" (.i 64) "c8" "na", .call "rp" .ptr "pg_alloc" [("sz", .i 64)],
    .gepDyn "bf" "rp" "oa", .call "ap" .ptr "pg_nat_limbs" [("a", .ptr), ("bf", .ptr)],
    .call "r" (.i 64) "pg_div_word" [("rp", .ptr), ("ap", .ptr), ("an", .i 64), ("v", .i 64)]]
def dmShortFin : Bool → List MOp
  | true => [.call "res" .ptr "pg_limbs_nat" [("rp", .ptr), ("an", .i 64)]]
  | false =>
    [.store "r" (.i 64) "rp", .call "res" .ptr "pg_limbs_nat" [("rp", .ptr), ("o1", .i 64)]]
def dmShort (w : Bool) : MBlock :=
  { label := "short", args := [], ops := (dmShortPre ++ dmShortFin w).toArray,
    term := .ret ("res", .ptr) }

def dmMany : MBlock :=
  { label := "many", args := [], ops := #[.icmp "c3" 6 (.i 64) "an" "bn"],
    term := .condBr "c3" "small" [] "size" [] }
def dmSize : MBlock :=
  { label := "size", args := [],
    ops := #[.const "lim" (.i 64) ((2 ^ 58 : Nat) : Int), .icmp "c4" 6 (.i 64) "an" "lim"],
    term := .condBr "c4" "long" [] "oom" [] }

/-- The array and the addresses of its four parts. -/
def dmLong : MBlock :=
  { label := "long", args := [],
    ops := #[.const "d8" (.i 64) 8, .const "o2" (.i 64) 2, .const "o4" (.i 64) 3,
      .binop "n1" "add" (.i 64) "bn" "o1", .binop "n3" "add" (.i 64) "bn" "o4",
      .binop "a2" "add" (.i 64) "an" "o2", .binop "k" "sub" (.i 64) "a2" "bn",
      .binop "s1" "add" (.i 64) "n1" "n3", .binop "s2" "add" (.i 64) "s1" "a2",
      .binop "s3" "add" (.i 64) "s2" "k", .binop "sl" "mul" (.i 64) "d8" "s3",
      .call "vp" .ptr "pg_alloc" [("sl", .i 64)],
      .binop "f1" "mul" (.i 64) "d8" "n1", .gepDyn "tp" "vp" "f1",
      .binop "f2" "mul" (.i 64) "d8" "n3", .gepDyn "up" "tp" "f2",
      .binop "f3" "mul" (.i 64) "d8" "a2", .gepDyn "qp" "up" "f3"],
    term := .br "run" [] }

/-- The normalising shift of both operands, and the digits. -/
def dmRun : MBlock :=
  { label := "run", args := [],
    ops := #[.call "bp" .ptr "pg_nat_limbs" [("b", .ptr), ("tp", .ptr)],
      .call "al" .ptr "pg_nat_limbs" [("a", .ptr), ("tp", .ptr)],
      .binop "n0" "sub" (.i 64) "bn" "o1", .binop "f0" "mul" (.i 64) "d8" "n0",
      .gepDyn "bt" "bp" "f0", .load "t" (.i 64) "bt",
      .call "sh" (.i 64) "pg_limb_clz" [("t", .i 64)],
      .call "x1" (.i 64) "pg_limbs_shl1" [("vp", .ptr), ("bp", .ptr), ("bn", .i 64), ("sh", .i 64)],
      .call "x2" (.i 64) "pg_limbs_shl1" [("up", .ptr), ("al", .ptr), ("an", .i 64), ("sh", .i 64)],
      .binop "a1" "add" (.i 64) "an" "o1", .binop "f4" "mul" (.i 64) "d8" "a1",
      .gepDyn "ut" "up" "f4", .const "z" (.i 64) 0, .store "z" (.i 64) "ut",
      .call "x3" (.i 64) "pg_div_loop" [("up", .ptr), ("k", .i 64), ("vp", .ptr), ("bn", .i 64),
        ("qp", .ptr), ("tp", .ptr)]],
    term := .br "fin" [] }

/-- The quotient, or the test whether the remainder has to be shifted back. -/
def dmFin : Bool → MBlock
  | true =>
    { label := "fin", args := [],
      ops := #[.call "rq" .ptr "pg_limbs_nat" [("qp", .ptr), ("k", .i 64)]], term := .ret ("rq", .ptr) }
  | false =>
    { label := "fin", args := [], ops := #[.icmp "e" 0 (.i 64) "sh" "z"],
      term := .condBr "e" "whole" [] "bits" [] }
def dmWhole : MBlock :=
  { label := "whole", args := [],
    ops := #[.call "rw" .ptr "pg_limbs_nat" [("up", .ptr), ("bn", .i 64)]], term := .ret ("rw", .ptr) }
def dmBits : MBlock :=
  { label := "bits", args := [],
    ops := #[.store "z" (.i 64) "tp", .const "c64" (.i 64) 64, .binop "s5" "sub" (.i 64) "c64" "sh",
      .call "kv" (.i 64) shiftName [("tp", .ptr), ("up", .ptr), ("bn", .i 64), ("s5", .i 64)],
      .gepDyn "t1" "tp" "d8", .call "rb" .ptr "pg_limbs_nat" [("t1", .ptr), ("bn", .i 64)]],
    term := .ret ("rb", .ptr) }

/-- The blocks that only the remainder has. -/
def dmRem : Bool → List MBlock
  | true => []
  | false => [dmWhole, dmBits]

/-- The quotient (`w = true`) or the remainder of `a` by `b`. -/
def divModFn (name : String) (w : Bool) : MFunc :=
  { name := name, params := [.ptr, .ptr], ret := .ptr,
    blocks := [dmEntry, dmOne, dmSmall w, dmShort w, dmMany, dmSize, dmLong, dmRun, dmFin w, oomB] ++
      dmRem w }

/-- `lean_nat_big_div(a, b)`. -/
def bigDivFn : MFunc := divModFn "lean_nat_big_div" true
/-- `lean_nat_big_mod(a, b)`. -/
def bigModFn : MFunc := divModFn "lean_nat_big_mod" false

/-- What the function returns. -/
def dmOp (w : Bool) (a b : Nat) : Nat := if w then a / b else a % b

/-- The functions of the lower levels that division calls. -/
structure DivCalls (call : CallOracle) : Prop where
  mul : MulCalls call
  word : DivWordSpec (call (sym "pg_div_word"))
  clz : ClzSpec (call (sym "pg_limb_clz"))
  shl1 : Shl1Spec (call (sym "pg_limbs_shl1"))
  loop : DivLoopSpec (call (sym "pg_div_loop"))

/-! ## The list facts -/

theorem View.natObj {m : MemoryState} {a : Nat} {ls : List Nat} (h : View m a ls) :
    NatObj limbRep m a (lval ls) := by
  rcases h with ⟨n, h1, h2, rfl⟩ | ⟨d, h1, h2, h3⟩
  · exact .inl ⟨by rw [lval_singleton]; exact h1, by rw [lval_singleton]; exact h2⟩
  · exact .inr ⟨h3, h3, d, ls, h1, h2, rfl⟩

/-- A number of two limbs or more is an object in normal form. -/
theorem View.norm {m : MemoryState} {a : Nat} {ls : List Nat} (h : View m a ls)
    (h2 : 2 ≤ ls.length) : Norm ls := by
  rcases h with ⟨n, -, -, rfl⟩ | ⟨d, -, h, -⟩
  · simp at h2
  · exact h

/-- The shift of the divisor from its top limb, and the shifted divisor with its zero limb. -/
theorem knuth_divisor {b : List Nat} (hb : Norm b) (hne : 0 < b.length) :
    0 < b[b.length - 1] ∧ normShift b = 63 - b[b.length - 1].log2 ∧ normShift b < 64 ∧
      shl1 b (normShift b) = (shl1 b (normShift b)).take b.length ++ [0] ∧
      ((shl1 b (normShift b)).take b.length).length = b.length ∧
      0 < lval (((shl1 b (normShift b)).take b.length).drop (b.length - 1)) := by
  have hne' : b ≠ [] := List.length_pos_iff.mp hne
  have h1 : b.drop (b.length - 1) = [b[b.length - 1]] := by
    rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le (by omega)]
  have ht := hb.top_pos hne'
  rw [h1, lval_singleton] at ht
  obtain ⟨hs, hfit, htop⟩ := normShift_spec hb hne'
  obtain ⟨v1, v2, v3⟩ := shl1_spec hb.1 hs
  have hvl : ((shl1 b (normShift b)).take b.length).length = b.length := by
    rw [List.length_take]; omega
  have hv := lval_take_of_lt (ls := shl1 b (normShift b)) (n := b.length) (by omega)
    (by rw [v3]; exact hfit)
  refine ⟨ht, by rw [normShift, h1, lval_singleton], hs, ?_, hvl, ?_⟩
  · refine lval_inj v1 (limbs_append.mpr ⟨v1.take _, limbs_replicate_zero 1⟩) (by
      rw [List.length_append, hvl, v2]; rfl) ?_
    rw [lval_append, hv]; simp
  · rw [lval_drop _ (v1.take _) (by omega), hv, v3]
    refine Nat.div_pos (Nat.le_trans ?_ htop) (pow64_pos _)
    exact Nat.le_mul_of_pos_left _ (by decide)

/-- **The lists of the long division**: the shift `sh`, the shifted divisor `v`, the start of the
    remainder `r` and the limbs `xs` that give one digit each; the results are those of `divKnuth`. -/
theorem knuth_lists {a b : List Nat} (ha : Norm a) (hb : Norm b) (hne : 0 < b.length)
    (hl : b.length ≤ a.length) :
    ∃ (sh : Nat) (v xs r : List Nat), sh = 63 - b[b.length - 1].log2 ∧ sh < 64 ∧
      shl1 b sh = v ++ [0] ∧ v.length = b.length ∧ 0 < lval (v.drop (v.length - 1)) ∧
      shl1 a sh ++ [0] = xs ++ r ∧ (shl1 a sh).length = a.length + 1 ∧
      xs.length = a.length + 2 - b.length ∧ r.length = v.length ∧
      lval (divLoop v r xs).2 = lval a / lval b ∧
      lval (if sh = 0 then (divLoop v r xs).1 else (kShl (divLoop v r xs).1 (64 - sh) 0).drop 1) =
        lval a % lval b := by
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := knuth_divisor hb hne
  obtain ⟨-, u2, -⟩ := shl1_spec ha.1 h2
  obtain ⟨-, -, k3, k4⟩ := divKnuth_spec ha hb (List.length_pos_iff.mp hne) hl
  have e : (shl1 a (normShift b)).length - (b.length - 1) = a.length + 2 - b.length := by omega
  simp only [divKnuth, e] at k3 k4
  refine ⟨normShift b, (shl1 b (normShift b)).take b.length,
    (shl1 a (normShift b)).take (a.length + 2 - b.length),
    (shl1 a (normShift b)).drop (a.length + 2 - b.length) ++ [0], h1, h2, h3, h4,
    by rw [h4]; exact h5, ?_, u2, ?_, ?_, k3, k4⟩
  · rw [← List.append_assoc, List.take_append_drop]
  · rw [List.length_take]; omega
  · rw [List.length_append, List.length_drop, List.length_singleton]; omega

/-! ## The blocks -/

section Blocks
variable {name : String} {w : Bool} {m : MemoryState} {a b : Nat} {as bs : List Nat}

/-- The result, as the postcondition of a run inside the function. -/
abbrev DmQ (m : MemoryState) (w : Bool) (as bs : List Nat) (r : RuntimeValue × MemoryState) : Prop :=
  RetNum m (dmOp w (lval as) (lval bs)) (r.2.popFrame m.depth, #[r.1])

/-- Divisor 0, or dividend below the divisor. -/
theorem dmSmall_enters (hinv : HeapInv m) (hnla : NLA m) (ha : a < 2 ^ 64) (hva : View m a as)
    (h : lval bs = 0 ∨ lval as < lval bs) {regs : Regs} (r1 : regs "a" = some (argPtr a)) :
    Enters T call (divModFn name w).blocks (DmQ m w as bs) regs (enter m) "small" [] := by
  have hinv' : HeapInv (enter m) := heapInv_depth hinv _
  cases w with
  | true =>
    have h0 : dmOp true (lval as) (lval bs) = 0 := by
      rcases h with h | h
      · simp [dmOp, h]
      · simp [dmOp, Nat.div_eq_of_lt h]
    have b1 : blockOf (divModFn name true).blocks "small" = some (dmSmall true) := rfl
    simp only [Enters, b1, dmSmall]
    run_ops [bindInto]
    refine Safe.step ?_
    run_ops []
    refine .ok ⟨argPtr (boxWord 0), by run_ops [boxWord], ?_⟩
    unfold DmQ
    rw [h0]
    exact ret_num hnla (RtAlloc.refl hinv') (RtAlloc.refl hinv') (by decide) (.inl ⟨by decide, rfl⟩)
  | false =>
    have h0 : dmOp false (lval as) (lval bs) = lval as := by
      rcases h with h | h
      · simp [dmOp, h]
      · simp [dmOp, Nat.mod_eq_of_lt h]
    have b1 : blockOf (divModFn name false).blocks "small" = some (dmSmall false) := rfl
    simp only [Enters, b1, dmSmall]
    run_ops [bindInto]
    refine Safe.step (.ok ⟨argPtr a, r1, ?_⟩)
    unfold DmQ
    rw [h0]
    exact ret_num hnla (RtAlloc.refl hinv') (RtAlloc.refl hinv') ha
      (hva.mono (extends_depth m (m.depth + 1))).natObj

/-- Divisor of one limb. -/
theorem dmShort_enters (hC : DivCalls call) (hinv : HeapInv m) (hnla : NLA m) (ha : a < 2 ^ 64)
    (hva : View m a as) {v : Nat} (h0 : 0 < v) (hv : v < 2 ^ 64) {regs : Regs}
    (r1 : regs "a" = some (argPtr a)) (r2 : regs "an" = some (argWord as.length))
    (r3 : regs "o1" = some (argWord 1)) (r4 : regs "v" = some (argWord v)) :
    Enters T call (divModFn name w).blocks (DmQ m w as [v]) regs (enter m) "short" [] := by
  have hinv' : HeapInv (enter m) := heapInv_depth hinv _
  have has := hva.size
  have hap := hva.length_pos
  have b1 : blockOf (divModFn name w).blocks "short" = some (dmShort w) := by cases w <;> rfl
  obtain ⟨s1, s2, s3⟩ := divShort_spec hv h0 hva.limbs
  have hq : lval (divShort v as).1 = lval as / v := by
    rw [← s3, Nat.mul_comm, Nat.mul_add_div h0, Nat.div_eq_of_lt s2, Nat.add_zero]
  have hr : (divShort v as).2 = lval as % v := by
    rw [← s3, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt s2]
  have hsl := divShort_length v as
  simp only [Enters, b1, dmShort]
  run_ops [bindInto]
  refine Safe.step ?_
  simp only [dmShortPre, List.cons_append, List.nil_append]
  run_ops [r2, r3]
  refine okOrFail_call [argWord (8 * (as.length + 1))] (by run_ops []) (by
    rw [hC.mul.limb.alloc]
    exact alloc_rule (RtAlloc.refl hinv') hnla.depth_succ (n := 8 * (as.length + 1)) (by omega)) ?_
  rintro m1 rs ⟨hr1, hn1, -, rp, rfl, -, hrp, hrlt, hh1, -, hfr⟩
  refine ⟨_, rfl, ?_⟩
  run_ops []
  refine okOrFail_call [argPtr a, argPtr (rp + 8 * as.length)] (by run_ops [r1])
    (limbs_in hC.mul.limb.limbs hinv' hr1 hn1 (by omega) hh1 hfr ha
      (hva.mono (extends_depth m (m.depth + 1)))) ?_
  rintro m2 rs ⟨p, rfl, hr2, hn2, w2, hs2, hp2⟩
  refine ⟨_, rfl, ?_⟩
  have hh2 := w2.heapHolds hh1
  refine okOrFail_call [argPtr rp, argPtr p, argWord as.length, argWord v] (by run_ops [r2, r4])
    (hC.word m2 rp p v as hr2.heap hn2 hs2
      (LiveHolds.of_heapHolds (hh2.sub (Nat.le_refl _) (by omega)))
      (by unfold Apart at hp2 ⊢; omega) h0 hv) ?_
  rintro m3 rs ⟨h3, w3, d3⟩
  refine ⟨_, h3, ?_⟩
  have hr3 := hr2.writes w3 (hfr.sub (Nat.le_refl _) (by omega)) hinv'
  have hh3 := w3.heapHolds hh2
  cases w with
  | true =>
    simp only [dmShortFin]
    refine nat_ret hC.mul.limb.nat hnla hr3 (w3.nla hn2) (ls := (divShort v as).1) (n := as.length)
      ⟨by rw [hsl]; exact hh3.sub (Nat.le_refl _) (by omega), d3.2⟩ hsl hrp ?_ (by run_ops [])
      (by run_ops [r2])
    simp only [dmOp, ite_true, lval_singleton, hq]
  | false =>
    obtain ⟨m4, st, w4, d4⟩ := store_limb hr3.heap
      (LiveHolds.of_heapHolds (hh3.sub (Nat.le_refl rp) (by omega : rp + 8 ≤ _)))
      (Nat.lt_trans s2 hv)
    simp only [argWord] at st
    simp only [dmShortFin]
    run_ops [st]
    refine nat_ret hC.mul.limb.nat hnla (hr3.writes w4 (hfr.sub (Nat.le_refl _) (by omega)) hinv')
      (w4.nla (w3.nla hn2)) (ls := [(divShort v as).2]) (n := 1)
      ⟨(w4.heapHolds hh3).sub (Nat.le_refl _) (by simp; omega), d4.2⟩ rfl hrp ?_ (by run_ops [])
      (by run_ops [r3])
    simp only [dmOp, Bool.false_eq_true, ite_false, lval_singleton, hr]

/-- The returning blocks after the digit loop: `p` is the pair of remainder and quotient digits. -/
theorem dmFin_enters (hC : DivCalls call) (hinv : HeapInv m) (hnla : NLA m) {m1 : MemoryState}
    (hr : RtAlloc (enter m) m1) (hn : NLA m1) {tp up qp N k sh : Nat} {p : List Nat × List Nat}
    (hh : HeapHolds m1 tp N) (hfr : FreshIn (enter m) tp N) (htp : 65536 ≤ tp)
    (hup : tp + 8 * (bs.length + 3) ≤ up) (hqp : up + 8 * bs.length ≤ qp)
    (hN : qp + 8 * k ≤ tp + N) (hbs : bs.length < 2 ^ 61) (h1 : WordsAt m1 up p.1)
    (h2 : WordsAt m1 qp p.2)
    (l1 : p.1.length = bs.length) (l2 : p.2.length = k) (hsh : sh < 64)
    (hdiv : lval p.2 = lval as / lval bs)
    (hmod : lval (if sh = 0 then p.1 else (kShl p.1 (64 - sh) 0).drop 1) = lval as % lval bs)
    {regs : Regs} (r1 : regs "up" = some (argPtr up)) (r2 : regs "qp" = some (argPtr qp))
    (r3 : regs "tp" = some (argPtr tp)) (r4 : regs "k" = some (argWord k))
    (r5 : regs "bn" = some (argWord bs.length)) (r6 : regs "sh" = some (argWord sh))
    (r7 : regs "z" = some (argWord 0)) (r8 : regs "d8" = some (argWord 8)) :
    Enters T call (divModFn name w).blocks (DmQ m w as bs) regs m1 "fin" [] := by
  have hinv' : HeapInv (enter m) := heapInv_depth hinv _
  cases w with
  | true =>
    have b1 : blockOf (divModFn name true).blocks "fin" = some (dmFin true) := rfl
    simp only [Enters, b1, dmFin]
    run_ops [bindInto]
    refine Safe.step ?_
    refine nat_ret hC.mul.limb.nat hnla hr hn (ls := p.2) (n := k)
      ⟨by rw [l2]; exact hh.sub (by omega) (by omega), h2.2⟩ l2 (by omega) ?_ r2 r4
    simp only [dmOp, ite_true, hdiv]
  | false =>
    have b1 : blockOf (divModFn name false).blocks "fin" = some (dmFin false) := rfl
    have b2 : blockOf (divModFn name false).blocks "whole" = some dmWhole := rfl
    have b3 : blockOf (divModFn name false).blocks "bits" = some dmBits := rfl
    simp only [Enters, b1, dmFin]
    run_ops [bindInto]
    refine Safe.step ?_
    run_ops [r6, r7, word_eq (show sh < 2 ^ 64 by omega) (show 0 < 2 ^ 64 by decide)]
    refine .ok ⟨sh = 0, inferInstance, by run_ops [argBit], fun h0 => ?_, fun h0 => ?_⟩
    · rw [ite_eq_left h0] at hmod
      simp only [Enters, b2, dmWhole]
      run_ops [bindInto]
      refine Safe.step ?_
      refine nat_ret hC.mul.limb.nat hnla hr hn (ls := p.1) (n := bs.length)
        ⟨by rw [l1]; exact hh.sub (by omega) (by omega), h1.2⟩ l1 (by omega) ?_ (by run_ops [r1])
        (by run_ops [r5])
      simp only [dmOp, Bool.false_eq_true, ite_false, hmod]
    · rw [ite_eq_right h0] at hmod
      simp only [Enters, b3, dmBits]
      run_ops [bindInto]
      refine Safe.step ?_
      obtain ⟨m2, st, w2, d2⟩ := store_limb hr.heap (w := 0)
        (LiveHolds.of_heapHolds (hh.sub (Nat.le_refl tp) (by omega : tp + 8 ≤ _))) (by decide)
      simp only [argWord] at st
      run_ops [r3, r7, st, r6, word_sub (show sh ≤ 64 by omega)]
      have hr2 := hr.writes w2 (hfr.sub (Nat.le_refl _) (by omega)) hinv'
      have hh2 := w2.heapHolds hh
      refine okOrFail_call [argPtr tp, argPtr up, argWord p.1.length, argWord (64 - sh)]
        (by rw [l1]; run_ops [r3, r1, r5])
        (hC.mul.shift m2 tp up p.1 (64 - sh) 0 ⟨hr2.heap, w2.wordsAt h1 (by omega),
          LiveHolds.of_heapHolds (hh2.sub (Nat.le_refl _) (by rw [l1]; omega)), d2, by omega,
          by omega, Nat.pow_pos (by decide), by omega⟩) ?_
      rintro m3 rs ⟨rv, h3, w3, d3⟩
      refine ⟨_, h3, ?_⟩
      rw [l1] at w3
      have d4 := d3.drop (k := 1) (by simp [kShl])
      have hdl : ((kShl p.1 (64 - sh) 0).drop 1).length = bs.length := by
        simp only [List.length_drop, kShl, toWords_length, l1]; omega
      run_ops [r3, r8]
      refine nat_ret hC.mul.limb.nat hnla
        (hr2.writes w3 (hfr.sub (Nat.le_refl _) (by omega)) hinv') (w3.nla (w2.nla hn))
        (ls := (kShl p.1 (64 - sh) 0).drop 1) (n := bs.length) (d := tp + 8)
        ⟨by rw [hdl]; exact (w3.heapHolds hh2).sub (by omega) (by omega), d4.2⟩ hdl (by omega) ?_
        (by run_ops []) (by run_ops [r5])
      simp only [dmOp, Bool.false_eq_true, ite_false, hmod]

/-- The normalising shift and the digit loop, in the new array of `N` bytes at `vp`. -/
theorem dmRun_enters {sg : IntegerType.Signedness}
    (hT : (T (.i 64)).val = .integerType ⟨64, sg⟩) (hC : DivCalls call) (hinv : HeapInv m)
    (hnla : NLA m) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hva : View m a as) (hvb : View m b bs)
    (h2 : 2 ≤ bs.length) (hl : bs.length ≤ as.length) (hsz : as.length < 2 ^ 58) {m1 : MemoryState}
    (hr1 : RtAlloc (enter m) m1) (hn1 : NLA m1) {vp tp up qp N : Nat}
    (hh1 : HeapHolds m1 vp N) (hfr : FreshIn (enter m) vp N) (hvp : 65536 ≤ vp)
    (etp : tp = vp + 8 * (bs.length + 1)) (eup : up = tp + 8 * (bs.length + 3))
    (eqp : qp = up + 8 * (as.length + 2)) (hN : qp + 8 * (as.length + 2 - bs.length) = vp + N)
    {regs : Regs} (r1 : regs "a" = some (argPtr a)) (r2 : regs "b" = some (argPtr b))
    (r3 : regs "an" = some (argWord as.length)) (r4 : regs "bn" = some (argWord bs.length))
    (r5 : regs "o1" = some (argWord 1)) (r6 : regs "d8" = some (argWord 8))
    (r7 : regs "vp" = some (argPtr vp)) (r8 : regs "tp" = some (argPtr tp))
    (r9 : regs "up" = some (argPtr up)) (r10 : regs "qp" = some (argPtr qp))
    (r11 : regs "k" = some (argWord (as.length + 2 - bs.length))) :
    Enters T call (divModFn name w).blocks (DmQ m w as bs) regs m1 "run" [] := by
  have hinv' : HeapInv (enter m) := heapInv_depth hinv _
  have b1 : blockOf (divModFn name w).blocks "run" = some dmRun := by cases w <;> rfl
  have hNb := hvb.norm h2
  have hNa := hva.norm (Nat.le_trans h2 hl)
  have ht0 := (knuth_divisor hNb (by omega)).1
  have ht64 := hNb.1 _ (List.getElem_mem (show bs.length - 1 < bs.length by omega))
  obtain ⟨sh, v, xs, r, hsh, hs64, hve, hvl, hvt, hxr, u2, hxl, hrl, k3, k4⟩ :=
    knuth_lists hNa hNb (by omega) hl
  simp only [Enters, b1, dmRun]
  run_ops [bindInto]
  refine Safe.step ?_
  -- the limbs of the operands
  refine okOrFail_call [argPtr b, argPtr tp] (by run_ops [r2, r8]) (by
    rw [etp]
    exact limbs_in hC.mul.limb.limbs hinv' hr1 hn1 (N := N) (by omega) hh1 hfr hb
      (hvb.mono (extends_depth m (m.depth + 1)))) ?_
  rintro m2 rs ⟨q, rfl, hr2, hn2, w2, hs2, hp2⟩
  refine ⟨_, rfl, ?_⟩
  have hh2 := w2.heapHolds hh1
  have hqa : Apart vp N q (8 * bs.length) := hp2.resolve_left fun h => by omega
  refine okOrFail_call [argPtr a, argPtr tp] (by run_ops [r1, r8]) (by
    rw [etp]
    exact limbs_in hC.mul.limb.limbs hinv' hr2 hn2 (N := N) (by omega) hh2 hfr ha
      (hva.mono (extends_depth m (m.depth + 1)))) ?_
  rintro m3 rs ⟨p, rfl, hr3, hn3, w3, hs3, hp3⟩
  refine ⟨_, rfl, ?_⟩
  have hh3 := w3.heapHolds hh2
  have hpa : Apart vp N p (8 * as.length) := hp3.resolve_left fun h => by omega
  unfold Apart at hqa hpa
  have hb3 : WordsAt m3 q bs := w3.wordsAt hs2 (by omega)
  have live : ∀ {m' : MemoryState} {c n : Nat}, HeapHolds m' vp N → vp ≤ c → c + n ≤ vp + N →
      LiveHolds m' c n := fun h h1 h2 => LiveHolds.of_heapHolds (h.sub h1 h2)
  -- the shift
  have hld := load_limb hT hr3.heap hb3 (k := bs.length - 1) (by omega)
  simp only [argWord] at hld
  run_ops [r4, r5, r6, word_sub (show 1 ≤ bs.length by omega), hld]
  refine okOrFail_call [argWord bs[bs.length - 1]] (by run_ops []) (hC.clz m3 _ hn3 ht0 ht64) ?_
  intro m' rs hE; cases hE
  refine ⟨_, rfl, ?_⟩
  rw [← hsh]
  -- the shifted operands
  refine okOrFail_call [argPtr vp, argPtr q, argWord bs.length, argWord sh]
    (by run_ops [r7, r4])
    (hC.shl1 m3 vp q sh bs hr3.heap hn3 hb3 (live hh3 (Nat.le_refl _) (by omega))
      (by unfold Apart; omega) hs64) ?_
  rintro m4 rs ⟨h4, w4, d4⟩
  refine ⟨_, h4, ?_⟩
  have hh4 := w4.heapHolds hh3
  refine okOrFail_call [argPtr up, argPtr p, argWord as.length, argWord sh]
    (by run_ops [r9, r3])
    (hC.shl1 m4 up p sh as (w4.heapInv hr3.heap) (w4.nla hn3)
      (w4.wordsAt hs3 (by omega)) (live hh4 (by omega) (by omega)) (by unfold Apart; omega) hs64) ?_
  rintro m5 rs ⟨h5, w5, d5⟩
  refine ⟨_, h5, ?_⟩
  have hh5 := w5.heapHolds hh4
  obtain ⟨m6, st, w6, d6⟩ := store_limb (w5.heapInv (w4.heapInv hr3.heap)) (w := 0)
    (p := up + 8 * (as.length + 1)) (live hh5 (by omega) (by omega)) (by decide)
  simp only [argWord] at st
  run_ops [r3, r5, r6, r9, st]
  have hh6 := w6.heapHolds hh5
  -- the digits
  rw [hve] at d4
  have hl' : (v ++ [0]).length = bs.length + 1 := by rw [List.length_append, hvl]; rfl
  have hvw : WordsAt m6 vp (v ++ [0]) :=
    w6.wordsAt (w5.wordsAt d4 (by rw [hl']; omega)) (by rw [hl']; omega)
  have huw : WordsAt m6 up (shl1 as sh ++ [0]) :=
    wordsAt_join (live hh6 (by omega) (by rw [u2]; simp; omega))
      (w6.wordsAt d5 (by rw [u2]; omega)) (by rw [u2]; exact d6)
  rw [hxr] at huw
  refine okOrFail_call [argPtr up, argWord xs.length, argPtr vp, argWord v.length, argPtr qp, argPtr tp]
    (by rw [hxl, hvl]; run_ops [r9, r11, r7, r4, r10, r8])
    (hC.loop m6 up vp qp tp v r xs ⟨w6.heapInv (w5.heapInv (w4.heapInv hr3.heap)),
      w6.nla (w5.nla (w4.nla hn3)), huw, hvw, live hh6 (by omega) (by omega),
      live hh6 (by omega) (by omega), hrl, by omega, hvt, by omega, by omega,
      by omega⟩) ?_
  rintro m7 rs ⟨h7, w7, d7, e7⟩
  refine ⟨_, h7, ?_⟩
  have hw : Writes m3 m7 vp N :=
    ((((w4.widen (Nat.le_refl _) (by omega)).trans (w5.widen (by omega) (by omega))).trans
      (w6.widen (by omega) (by omega))).trans (w7.widen (by omega) (by omega)))
  obtain ⟨g1, g2⟩ := divLoop_length hrl xs
  rw [execOps_nil]
  refine .ok ?_
  simp only [Exits]
  exact dmFin_enters hC hinv hnla (hr3.writes hw hfr hinv') (hw.nla hn3) (N := vp + N - tp)
    (tp := tp) (up := up) (qp := qp) (k := as.length + 2 - bs.length) (sh := sh) (p := divLoop v r xs)
    ((hw.heapHolds hh3).sub (by omega) (by omega)) (hfr.sub (by omega) (by omega)) (by omega)
    (by omega) (by omega) (by omega) (by omega) d7 e7 (by rw [g1, hvl]) (by rw [g2, hxl]) hs64 k3 k4
    (by run_ops [r9]) (by run_ops [r10]) (by run_ops [r8]) (by run_ops [r11]) (by run_ops [r4])
    (by run_ops []) (by run_ops []) (by run_ops [r6])

end Blocks

/-! ## The entry points -/

/-- **Quotient and remainder on all numbers.** -/
theorem divModFn_all {sg : IntegerType.Signedness}
    (hT : (T (.i 64)).val = .integerType ⟨64, sg⟩) (hC : DivCalls call) (name : String) (w : Bool)
    (F : Nat) : NatFnAllN limbRep (runFuncCFG T call F (divModFn name w)) (dmOp w) := by
  refine natFnAll_of_views fun m a b as bs hinv hnla ha hb hva hvb => ?_
  have hinv' : HeapInv (enter m) := heapInv_depth hinv _
  have hva' := hva.mono (extends_depth m (m.depth + 1))
  have hvb' := hvb.mono (extends_depth m (m.depth + 1))
  have has := hva.size
  have hbs := hvb.size
  have hbp := hvb.length_pos
  refine Safe.func (b := dmEntry) (rest := (divModFn name w).blocks.tail) rfl rfl
    (P := RetNum m (dmOp w (lval as) (lval bs))) ?_ F
  have b1 : blockOf (divModFn name w).blocks "one" = some dmOne := by cases w <;> rfl
  have b2 : blockOf (divModFn name w).blocks "many" = some dmMany := by cases w <;> rfl
  have b3 : blockOf (divModFn name w).blocks "size" = some dmSize := by cases w <;> rfl
  have b4 : blockOf (divModFn name w).blocks "long" = some dmLong := by cases w <;> rfl
  have b5 : blockOf (divModFn name w).blocks "oom" = some oomB := by cases w <;> rfl
  refine Safe.step ?_
  simp only [dmEntry]
  refine okOrFail_call [argPtr b] (by run_ops [])
    (hC.mul.limb.len _ b bs hinv' hnla.depth_succ hb hvb') ?_
  intro m' rs h; cases h
  refine ⟨_, rfl, ?_⟩
  refine okOrFail_call [argPtr a] (by run_ops [])
    (hC.mul.limb.len _ a as hinv' hnla.depth_succ ha hva') ?_
  intro m' rs h; cases h
  refine ⟨_, rfl, ?_⟩
  run_ops [word_eq (show bs.length < 2 ^ 64 by omega) (show 1 < 2 ^ 64 by decide)]
  refine .ok ⟨bs.length = 1, inferInstance, by run_ops [argBit], fun h1 => ?_, fun h1 => ?_⟩
  · -- one limb
    obtain ⟨v, rfl⟩ := List.length_eq_one_iff.mp h1
    have hv := (limbs_cons.mp hvb.limbs).1
    simp only [Enters, b1, dmOne]
    run_ops [bindInto]
    refine Safe.step ?_
    refine okOrFail_call [argPtr b] (by run_ops [])
      (hC.mul.low _ b [v] hinv' hnla.depth_succ hb hvb') ?_
    intro m' rs h; cases h
    refine ⟨_, rfl, ?_⟩
    run_ops [List.headD_cons, word_eq hv (show 0 < 2 ^ 64 by decide)]
    refine .ok ⟨v = 0, inferInstance, by run_ops [argBit], fun h0 => ?_, fun h0 => ?_⟩
    · exact dmSmall_enters hinv hnla ha hva (.inl (by rw [lval_singleton]; exact h0)) (by run_ops [])
    · exact dmShort_enters hC hinv hnla ha hva (by omega) hv (by run_ops []) (by run_ops [])
        (by run_ops []) (by run_ops [])
  · -- two limbs or more
    simp only [Enters, b2, dmMany]
    run_ops [bindInto]
    refine Safe.step ?_
    run_ops [word_ult (show as.length < 2 ^ 64 by omega) (show bs.length < 2 ^ 64 by omega)]
    refine .ok ⟨as.length < bs.length, inferInstance, by run_ops [argBit], fun h2 => ?_,
      fun h2 => ?_⟩
    · exact dmSmall_enters hinv hnla ha hva
        (.inr (lval_lt_of_length_lt hva.limbs (hvb.norm (by omega)) h2)) (by run_ops [])
    simp only [Enters, b3, dmSize]
    run_ops [bindInto]
    refine Safe.step ?_
    run_ops [word_ult (show as.length < 2 ^ 64 by omega) (show 2 ^ 58 < 2 ^ 64 by decide)]
    refine .ok ⟨as.length < 2 ^ 58, inferInstance, by run_ops [argBit], fun h3 => ?_,
      fun _ => oom_enters hC.mul.limb.alloc b5 hinv' hnla.depth_succ⟩
    simp only [Enters, b4, dmLong]
    run_ops [bindInto]
    refine Safe.step ?_
    run_ops [word_sub (show bs.length ≤ as.length + 2 by omega)]
    refine okOrFail_call [argWord (8 * (bs.length + 1 + (bs.length + 3) + (as.length + 2) +
        (as.length + 2 - bs.length)))] (by run_ops []) (by
      rw [hC.mul.limb.alloc]
      exact alloc_rule (RtAlloc.refl hinv') hnla.depth_succ
        (n := 8 * (bs.length + 1 + (bs.length + 3) + (as.length + 2) +
          (as.length + 2 - bs.length))) (by omega)) ?_
    rintro m1 rs ⟨hr1, hn1, -, vp, rfl, -, hvp, hlt, hh1, -, hfr⟩
    refine ⟨_, rfl, ?_⟩
    run_ops []
    refine .ok ?_
    simp only [Exits]
    exact dmRun_enters hT hC hinv hnla ha hb hva hvb (by omega) (by omega) h3 hr1 hn1 hh1 hfr hvp
      rfl rfl rfl (by omega) (by run_ops []) (by run_ops []) (by run_ops []) (by run_ops [])
      (by run_ops []) (by run_ops []) (by run_ops []) (by run_ops []) (by run_ops []) (by run_ops [])
      (by run_ops [])

/-- **`lean_nat_big_div`** meets its field on the memories with `NLA`, for `limbRep`. -/
theorem bigDivFn_spec {sg : IntegerType.Signedness}
    (hT : (T (.i 64)).val = .integerType ⟨64, sg⟩) (hC : DivCalls call) (F : Nat) :
    NatFn2N limbRep (runFuncCFG T call F bigDivFn) (· / ·) := (divModFn_all hT hC _ true F).fn2

/-- **`lean_nat_big_mod`** meets its field on the memories with `NLA`, for `limbRep`. -/
theorem bigModFn_spec {sg : IntegerType.Signedness}
    (hT : (T (.i 64)).val = .integerType ⟨64, sg⟩) (hC : DivCalls call) (F : Nat) :
    NatFn2N limbRep (runFuncCFG T call F bigModFn) (· % ·) := (divModFn_all hT hC _ false F).fn2

end PureVeir.Proof.Mpn
