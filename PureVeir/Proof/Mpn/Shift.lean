module

public import PureVeir.Proof.Mpn.Fill
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation
import all Veir.Data.LLVM.Int.Basic
import all Veir.Data.LLVM.Ptr.Basic

/-!
# `lean_nat_big_shiftr` and `lean_nat_shiftl` as VeIR functions

A shift by `s` is `q = s / 64` whole limbs and `r = s % 64` bits. The kernel shifts to the left by
`0 < sh < 64`; for `r = 0` the words are copied instead.

* **Right.** The kernel shifts the limbs from `q` on by `64 - r` and the lowest word is dropped.
  A shift amount of two or more limbs gives 0, except for a number of `2^58` limbs or more, where
  the function fails (`oomB`).
* **Left.** `q` zero words, then the shifted limbs. A shift amount of two or more limbs, or a
  result of `2^60` words or more, fails; 0 is shifted to 0 for every amount. Lean's runtime panics
  when the shift amount is not a box.

The limb of a box operand goes to the word after the lowest result word of the kernel, where the
kernel allows a source.
-/

@[expose] public section

namespace PureVeir.Proof.Mpn

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof

variable {T : MTy → TypeAttr} {call : CallOracle}

/-! ## Common rules -/

/-- `pg_limbs_nat` as the last operation. -/
theorem nat_ret (hN : NatSpec (call (sym "pg_limbs_nat"))) {m m1 : MemoryState} (hnla : NLA m)
    (hr : RtAlloc (enter m) m1) (hn : NLA m1) {d n v : Nat} {ls : List Nat} (hl : LimbsAt m1 d ls)
    (hlen : ls.length = n) (hd : 65536 ≤ d) (hv : lval ls = v) {bs : List MBlock} {regs : Regs}
    {rd rn res : String} (r1 : regs rd = some (argPtr d)) (r2 : regs rn = some (argWord n)) :
    OkOrFail (execOps T call [.call res .ptr "pg_limbs_nat" [(rd, .ptr), (rn, .i 64)]] (regs, m1))
      fun s => Exits T call bs (fun r => RetNum m v (r.2.popFrame m.depth, #[r.1])) s.1 s.2
        (.ret (res, .ptr)) := by
  subst hlen hv
  refine okOrFail_call [argPtr d, argWord ls.length] (by simp [r1, r2])
    (hN m1 d ls hr.heap hn hl hd) ?_
  rintro m2 rs ⟨hr2, p, hp, rfl, hO⟩
  refine ⟨_, rfl, ?_⟩
  rw [execOps_nil]
  exact .ok ⟨argPtr p, by simp [Regs.set], ret_num hnla hr hr2 hp hO⟩

/-- A shift amount of at least two limbs is at least `2^64`. -/
theorem View.two_limbs {m : MemoryState} {a : Nat} {ls : List Nat} (h : View m a ls)
    (h1 : ls.length ≠ 1) : 2 ^ 64 ≤ lval ls := by
  have hp := h.length_pos
  rcases h with ⟨n, -, -, rfl⟩ | ⟨d, -, hN, -⟩
  · exact absurd rfl h1
  · have h2 := lval_ge hN (by rintro rfl; simp at hp)
    have h3 : 2 ^ (64 * 1) ≤ 2 ^ (64 * (ls.length - 1)) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.mul_one] at h3
    exact Nat.le_trans h3 h2

/-- All bits are shifted out. -/
theorem shr_zero {ls : List Nat} (h : Limbs ls) {s : Nat} (hs : 64 * ls.length ≤ s) :
    lval ls >>> s = 0 := by
  rw [Nat.shiftRight_eq_div_pow]
  exact Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (lval_lt h) (Nat.pow_le_pow_right (by decide) hs))

/-- One word at the start of a new array. -/
theorem store_first {m₀ m : MemoryState} {rp n : Nat} (hinv : HeapInv m₀) (hr : RtAlloc m₀ m)
    (hh : HeapHolds m rp n) (hn : 8 ≤ n) (hfr : FreshIn m₀ rp n) :
    ∃ m', m.llvmStore (ptrAt rp) (argWord 0) = .ok m' ∧ RtAlloc m₀ m' ∧ Writes m m' rp 8 ∧
      WordsAt m' rp [0] := by
  obtain ⟨m', h1, h2⟩ := (Filled.start (LiveHolds.of_heapHolds
    (hh.sub (Nat.le_refl _) (by omega : rp + 8 * 1 ≤ rp + n)))).snoc hr.heap (by decide) (w := 0)
    (by decide)
  simp only [List.length_nil, Nat.mul_zero, Nat.add_zero, List.nil_append] at h1 h2
  have hw : Writes m m' rp 8 := h2.writes
  exact ⟨m', h1, hr.writes hw (hfr.sub (Nat.le_refl _) (by omega)) hinv, hw, h2.words⟩

/-- The limbs of an operand, with a word inside a new array as the place for the limb of a box: they
    are that word, or disjoint from the whole array. -/
theorem limbs_in {f : Ext} (hf : LimbsSpec f) {m₀ m : MemoryState} (hinv : HeapInv m₀)
    (hr : RtAlloc m₀ m) (hn : NLA m) {rp N off a : Nat} {as : List Nat} (hN : off + 8 ≤ N)
    (hh : HeapHolds m rp N) (hfr : FreshIn m₀ rp N) (ha : a < 2 ^ 64) (hv : View m₀ a as) :
    OkOrFail (f #[argPtr a, argPtr (rp + off)] m) fun r => ∃ p, r.2 = #[argPtr p] ∧
      RtAlloc m₀ r.1 ∧ NLA r.1 ∧ Writes m r.1 (rp + off) 8 ∧ WordsAt r.1 p as ∧
      ((p = rp + off ∧ as.length = 1) ∨ Apart rp N p (8 * as.length)) := by
  refine (hf m a (rp + off) as hr.heap hn ha (hv.mono hr.ext)
    (LiveHolds.of_heapHolds (hh.sub (by omega) (by omega)))).mono fun r hR => ?_
  rcases hR with ⟨h1, d, h2, h3⟩ | ⟨h2, h3, h4, n, -, -, h7⟩
  · obtain ⟨m', rs⟩ := r
    obtain rfl : m' = m := h1
    refine ⟨d, h2, hr, hn, Writes.refl _ _ _, h3.limbs.words, .inr ?_⟩
    rcases hv with ⟨n, -, h6, -⟩ | ⟨d', ho, -, -⟩
    · have := h3.even; simp only [h6, boxWord] at this; omega
    · obtain ⟨rfl, -⟩ := h3.unique (ho.mono hr.ext)
      exact hfr.apart (LiveHolds.of_heapHolds ho.limbs.1)
  · exact ⟨_, h2, hr.writes h3 (hfr.sub (by omega) (by omega)) hinv, h3.nla hn, h3, h4,
      .inl ⟨rfl, by rw [h7]; rfl⟩⟩

/-! ## `lean_nat_big_shiftr` -/

def srEntry : MBlock :=
  { label := "entry", args := [("a", .ptr), ("b", .ptr)],
    ops := #[.call "bn" (.i 64) "pg_nat_len" [("b", .ptr)], .call "an" (.i 64) "pg_nat_len" [("a", .ptr)],
      .const "o1" (.i 64) 1, .icmp "c" 0 (.i 64) "bn" "o1"],
    term := .condBr "c" "one" [] "big" [] }
def srBig : MBlock :=
  { label := "big", args := [],
    ops := #[.const "lim" (.i 64) ((2 ^ 58 : Nat) : Int), .icmp "c2" 6 (.i 64) "an" "lim"],
    term := .condBr "c2" "zero" [] "oom" [] }
def srOne : MBlock :=
  { label := "one", args := [],
    ops := #[.call "s" (.i 64) "pg_nat_low" [("b", .ptr)], .const "c6" (.i 64) 6,
      .binop "q" "lshr" (.i 64) "s" "c6", .icmp "c3" 6 (.i 64) "q" "an"],
    term := .condBr "c3" "go" [] "zero" [] }
def srGo : MBlock :=
  { label := "go", args := [],
    ops := #[.binop "hn" "sub" (.i 64) "an" "q", .const "c1" (.i 64) 1,
      .binop "k" "add" (.i 64) "hn" "c1", .const "c8" (.i 64) 8, .binop "sz" "mul" (.i 64) "c8" "k",
      .call "rp" .ptr "pg_alloc" [("sz", .i 64)], .gepDyn "b1" "rp" "c8",
      .call "ap" .ptr "pg_nat_limbs" [("a", .ptr), ("b1", .ptr)],
      .binop "oq" "mul" (.i 64) "c8" "q", .gepDyn "up" "ap" "oq", .const "c63" (.i 64) 63,
      .binop "r" "and" (.i 64) "s" "c63", .const "z" (.i 64) 0, .icmp "e" 0 (.i 64) "r" "z"],
    term := .condBr "e" "whole" [] "bits" [] }
def srWhole : MBlock :=
  { label := "whole", args := [],
    ops := #[.call "cz" (.i 64) "pg_limbs_incr" [("rp", .ptr), ("up", .ptr), ("hn", .i 64), ("z", .i 64)],
      .call "res" .ptr "pg_limbs_nat" [("rp", .ptr), ("hn", .i 64)]],
    term := .ret ("res", .ptr) }
def srBits : MBlock :=
  { label := "bits", args := [],
    ops := #[.store "z" (.i 64) "rp", .const "c64" (.i 64) 64, .binop "sh" "sub" (.i 64) "c64" "r",
      .call "kv" (.i 64) shiftName [("rp", .ptr), ("up", .ptr), ("hn", .i 64), ("sh", .i 64)],
      .call "res2" .ptr "pg_limbs_nat" [("b1", .ptr), ("hn", .i 64)]],
    term := .ret ("res2", .ptr) }

/-- `lean_nat_big_shiftr(a, b)`. -/
def shiftrFn : MFunc :=
  { name := "lean_nat_big_shiftr", params := [.ptr, .ptr], ret := .ptr,
    blocks := [srEntry, srBig, srOne, srGo, srWhole, srBits, natZero, oomB] }

/-- The value of the right shift from the limbs from `s / 64` on. -/
theorem shr_value {as : List Nat} (h : Limbs as) {s : Nat} (hq : s / 64 ≤ as.length) :
    lval as >>> s = lval (as.drop (s / 64)) / 2 ^ (s % 64) := by
  rw [Nat.shiftRight_eq_div_pow, lval_drop _ h hq, Nat.div_div_eq_div_mul, ← Nat.pow_add]
  congr 2; omega

/-- **The right shift on all numbers.** -/
theorem shiftrFn_all (hC : MulCalls call) (F : Nat) :
    NatFnAllN limbRep (runFuncCFG T call F shiftrFn) (· >>> ·) := by
  refine natFnAll_of_views fun m a b as bs hinv hnla ha hb hva hvb => ?_
  have hinv' : HeapInv (enter m) := heapInv_depth hinv _
  have hva' := hva.mono (extends_depth m (m.depth + 1))
  have hvb' := hvb.mono (extends_depth m (m.depth + 1))
  have has := hva.size
  have hbs := hvb.size
  refine Safe.func (b := srEntry) (rest := [srBig, srOne, srGo, srWhole, srBits, natZero, oomB])
    rfl rfl (P := RetNum m (lval as >>> lval bs)) ?_ F
  have b1 : blockOf shiftrFn.blocks "big" = some srBig := rfl
  have b2 : blockOf shiftrFn.blocks "one" = some srOne := rfl
  have b3 : blockOf shiftrFn.blocks "go" = some srGo := rfl
  have b4 : blockOf shiftrFn.blocks "whole" = some srWhole := rfl
  have b5 : blockOf shiftrFn.blocks "bits" = some srBits := rfl
  refine Safe.step ?_
  simp only [srEntry]
  refine okOrFail_call [argPtr b] (by run_ops [])
    (hC.limb.len _ b bs hinv' hnla.depth_succ hb hvb') ?_
  intro m' rs h; cases h
  refine ⟨_, rfl, ?_⟩
  refine okOrFail_call [argPtr a] (by run_ops [])
    (hC.limb.len _ a as hinv' hnla.depth_succ ha hva') ?_
  intro m' rs h; cases h
  refine ⟨_, rfl, ?_⟩
  run_ops [word_eq (show bs.length < 2 ^ 64 by omega) (show 1 < 2 ^ 64 by decide)]
  refine .ok ⟨bs.length = 1, inferInstance, by run_ops [argBit], fun h1 => ?_, fun h1 => ?_⟩
  rotate_left
  · -- a shift amount of two or more limbs
    have h64 := hvb.two_limbs h1
    simp only [Enters, b1, srBig]
    run_ops [bindInto]
    refine Safe.step ?_
    run_ops [word_ult (show as.length < 2 ^ 64 by omega) (show 2 ^ 58 < 2 ^ 64 by decide)]
    refine .ok ⟨as.length < 2 ^ 58, inferInstance, by run_ops [argBit], fun h => ?_,
      fun _ => oom_enters hC.limb.alloc rfl hinv' hnla.depth_succ⟩
    exact zero_enters rfl hnla (RtAlloc.refl hinv') (shr_zero hva.limbs (by omega))
  obtain ⟨s, rfl⟩ := List.length_eq_one_iff.mp h1
  have hs := (limbs_cons.mp hvb.limbs).1
  rw [lval_singleton]
  simp only [Enters, b2, srOne]
  run_ops [bindInto]
  refine Safe.step ?_
  refine okOrFail_call [argPtr b] (by run_ops [])
    (hC.low _ b [s] hinv' hnla.depth_succ hb hvb') ?_
  intro m' rs h; cases h
  refine ⟨_, rfl, ?_⟩
  run_ops [List.headD_cons, word_div64 hs, word_ult (show s / 64 < 2 ^ 64 by omega)
    (show as.length < 2 ^ 64 by omega)]
  refine .ok ⟨s / 64 < as.length, inferInstance, by run_ops [argBit], fun hq => ?_, fun hq =>
    zero_enters rfl hnla (RtAlloc.refl hinv') (shr_zero hva.limbs (by omega))⟩
  -- the array of `hn + 1` words
  have hval := shr_value hva.limbs (Nat.le_of_lt hq)
  generalize hqd : s / 64 = q at *
  have hld : (as.drop q).length = as.length - q := List.length_drop
  simp only [Enters, b3, srGo]
  run_ops [bindInto]
  refine Safe.step ?_
  run_ops [word_sub (Nat.le_of_lt hq)]
  refine okOrFail_call [argWord (8 * (as.length - q + 1))] (by run_ops []) (by
    rw [hC.limb.alloc]
    exact alloc_rule (RtAlloc.refl hinv') hnla.depth_succ (n := 8 * (as.length - q + 1))
      (by omega)) ?_
  rintro m1 rs ⟨hr1, hn1, -, rp, rfl, -, hrp, hrlt, hh1, -, hfr⟩
  refine ⟨_, rfl, ?_⟩
  run_ops []
  refine okOrFail_call [argPtr a, argPtr (rp + 8)] (by run_ops [])
    (limbs_in hC.limb.limbs hinv' hr1 hn1 (by omega) hh1 hfr ha hva') ?_
  rintro m2 rs ⟨p, rfl, hr2, hn2, hw2, hs2, hp2⟩
  refine ⟨_, rfl, ?_⟩
  have hh2 := hw2.heapHolds hh1
  have hsrc : WordsAt m2 (p + 8 * q) (as.drop q) := hs2.drop (Nat.le_of_lt hq)
  -- the source is above the lowest word of the result, or below the array
  have hpl : rp + 8 ≤ p + 8 * q ∨ p + 8 * q + 8 * (as.length - q) ≤ rp := by
    unfold Apart at hp2; omega
  run_ops [word_mod64, word_eq (show s % 64 < 2 ^ 64 by omega) (show 0 < 2 ^ 64 by decide)]
  refine .ok ⟨s % 64 = 0, inferInstance, by run_ops [argBit], fun h0 => ?_, fun h0 => ?_⟩
  · -- whole limbs
    simp only [Enters, b4, srWhole]
    run_ops [bindInto]
    refine Safe.step ?_
    refine okOrFail_call [argPtr rp, argPtr (p + 8 * q), argWord (as.length - q), argWord 0]
      (by run_ops [])
      (copy_rule hC.limb.incr hr2.heap hn2 hld hsrc
        (LiveHolds.of_heapHolds (hh2.sub (by omega) (by omega)))
        (hpl.imp (fun h => by omega) (fun h => h))) ?_
    rintro m3 rs ⟨h3, w3, d3⟩
    refine ⟨_, h3, ?_⟩
    refine nat_ret hC.limb.nat hnla (hr2.writes w3 (hfr.sub (by omega) (by omega)) hinv')
      (w3.nla hn2) (ls := as.drop q) (n := as.length - q)
      ⟨by rw [hld]; exact (w3.heapHolds hh2).sub (by omega) (by omega), d3.2⟩ hld hrp ?_
      (by run_ops []) (by run_ops [])
    rw [hval, h0, Nat.pow_zero, Nat.div_one]
  · -- whole limbs and bits
    simp only [Enters, b5, srBits]
    run_ops [bindInto]
    refine Safe.step ?_
    obtain ⟨m3, st3, hr3, w3, d3⟩ := store_first hinv' hr2 hh2 (by omega) hfr
    simp only [argWord] at st3
    run_ops [st3, word_sub (show s % 64 ≤ 64 by omega)]
    have hh3 := w3.heapHolds hh2
    refine okOrFail_call [argPtr rp, argPtr (p + 8 * q), argWord (as.drop q).length,
        argWord (64 - s % 64)] (by rw [hld]; run_ops [])
      (hC.shift m3 rp (p + 8 * q) (as.drop q) (64 - s % 64) 0
        ⟨hr3.heap, w3.wordsAt hsrc (by rw [hld]; omega),
          LiveHolds.of_heapHolds (hh3.sub (by omega) (by rw [hld]; omega)), d3, by omega, by omega,
          Nat.pow_pos (by decide), by rw [hld]; omega⟩) ?_
    rintro m4 rs ⟨rv, h4, w4, d4⟩
    refine ⟨_, h4, ?_⟩
    rw [hld] at w4
    have hkl : (kShl (as.drop q) (64 - s % 64) 0).length = as.length - q + 1 := by
      simp only [kShl, toWords_length, hld]
    have d5 := d4.drop (k := 1) (by omega)
    have hdl : ((kShl (as.drop q) (64 - s % 64) 0).drop 1).length = as.length - q := by
      rw [List.length_drop, hkl]; omega
    refine nat_ret hC.limb.nat hnla (hr3.writes w4 hfr hinv')
      (w4.nla (w3.nla hn2)) (ls := (kShl (as.drop q) (64 - s % 64) 0).drop 1) (n := as.length - q)
      (d := rp + 8)
      ⟨by rw [hdl]; exact (w4.heapHolds hh3).sub (by omega) (by omega), d5.2⟩ hdl (by omega) ?_
      (by run_ops []) (by run_ops [])
    rw [hval, lval_shr (hva.limbs.drop q) (by omega) (by omega)]

/-- **`lean_nat_big_shiftr`** meets its field on the memories with `NLA`, for `limbRep`. -/
theorem shiftrFn_spec (hC : MulCalls call) (F : Nat) :
    NatFn2N limbRep (runFuncCFG T call F shiftrFn) (· >>> ·) := (shiftrFn_all hC F).fn2

/-! ## `lean_nat_shiftl` -/

def slEntry : MBlock :=
  { label := "entry", args := [("a", .ptr), ("b", .ptr)],
    ops := #[.cast "w" "ptrtoint" .ptr (.i 64) "a", .const "o1" (.i 64) 1, .icmp "c" 0 (.i 64) "w" "o1"],
    term := .condBr "c" "zero" [] "nz" [] }
def slNz : MBlock :=
  { label := "nz", args := [],
    ops := #[.call "bn" (.i 64) "pg_nat_len" [("b", .ptr)], .const "o2" (.i 64) 1,
      .icmp "c2" 0 (.i 64) "bn" "o2"],
    term := .condBr "c2" "one" [] "oom" [] }
def slOne : MBlock :=
  { label := "one", args := [],
    ops := #[.call "s" (.i 64) "pg_nat_low" [("b", .ptr)], .call "an" (.i 64) "pg_nat_len" [("a", .ptr)],
      .const "c6" (.i 64) 6, .binop "q" "lshr" (.i 64) "s" "c6", .binop "k0" "add" (.i 64) "q" "an",
      .const "lim" (.i 64) ((2 ^ 60 : Nat) : Int), .icmp "c3" 6 (.i 64) "k0" "lim"],
    term := .condBr "c3" "go" [] "oom" [] }
def slGo : MBlock :=
  { label := "go", args := [],
    ops := #[.const "c1" (.i 64) 1, .binop "k" "add" (.i 64) "k0" "c1", .const "c8" (.i 64) 8,
      .binop "sz" "mul" (.i 64) "c8" "k", .call "rp" .ptr "pg_alloc" [("sz", .i 64)],
      .binop "oq" "mul" (.i 64) "c8" "q", .gepDyn "r1" "rp" "oq", .gepDyn "b1" "r1" "c8",
      .call "ap" .ptr "pg_nat_limbs" [("a", .ptr), ("b1", .ptr)],
      .call "zz" (.i 64) "pg_limbs_zero" [("rp", .ptr), ("q", .i 64)], .const "c63" (.i 64) 63,
      .binop "r" "and" (.i 64) "s" "c63", .const "z" (.i 64) 0, .icmp "e" 0 (.i 64) "r" "z"],
    term := .condBr "e" "whole" [] "bits" [] }
def slWhole : MBlock :=
  { label := "whole", args := [],
    ops := #[.call "cz" (.i 64) "pg_limbs_incr" [("r1", .ptr), ("ap", .ptr), ("an", .i 64), ("z", .i 64)],
      .call "res" .ptr "pg_limbs_nat" [("rp", .ptr), ("k0", .i 64)]],
    term := .ret ("res", .ptr) }
def slBits : MBlock :=
  { label := "bits", args := [],
    ops := #[.store "z" (.i 64) "r1",
      .call "kv" (.i 64) shiftName [("r1", .ptr), ("ap", .ptr), ("an", .i 64), ("r", .i 64)],
      .call "res2" .ptr "pg_limbs_nat" [("rp", .ptr), ("k", .i 64)]],
    term := .ret ("res2", .ptr) }

/-- `lean_nat_shiftl(a, b)`. -/
def shiftlFn : MFunc :=
  { name := "lean_nat_shiftl", params := [.ptr, .ptr], ret := .ptr,
    blocks := [slEntry, slNz, slOne, slGo, slWhole, slBits, natZero, oomB] }

/-- The value of `s / 64` zero limbs below a number shifted by `s % 64`. -/
theorem shl_value (n s : Nat) {ls : List Nat} (h : lval ls = n * 2 ^ (s % 64)) :
    lval (List.replicate (s / 64) 0 ++ ls) = n <<< s := by
  rw [lval_append, lval_replicate_zero, List.length_replicate, h, Nat.zero_add,
    Nat.shiftLeft_eq, Nat.mul_left_comm, ← Nat.pow_add]
  congr 2; omega

/-- **`lean_nat_shiftl`** meets its field on the memories with `NLA`, for `limbRep`. -/
theorem shiftlFn_spec (hC : MulCalls call) (F : Nat) :
    NatFnAllN limbRep (runFuncCFG T call F shiftlFn) (· <<< ·) := by
  refine natFnAll_of_views fun m a b as bs hinv hnla ha hb hva hvb => ?_
  have hinv' : HeapInv (enter m) := heapInv_depth hinv _
  have hva' := hva.mono (extends_depth m (m.depth + 1))
  have hvb' := hvb.mono (extends_depth m (m.depth + 1))
  have has := hva.size
  have hap := hva.length_pos
  have hbs := hvb.size
  refine Safe.func (b := slEntry) (rest := [slNz, slOne, slGo, slWhole, slBits, natZero, oomB])
    rfl rfl (P := RetNum m (lval as <<< lval bs)) ?_ F
  have b1 : blockOf shiftlFn.blocks "nz" = some slNz := rfl
  have b2 : blockOf shiftlFn.blocks "one" = some slOne := rfl
  have b3 : blockOf shiftlFn.blocks "go" = some slGo := rfl
  have b4 : blockOf shiftlFn.blocks "whole" = some slWhole := rfl
  have b5 : blockOf shiftlFn.blocks "bits" = some slBits := rfl
  have hoom : ∀ regs, Enters T call shiftlFn.blocks
      (fun r => RetNum m (lval as <<< lval bs) (r.2.popFrame m.depth, #[r.1])) regs (enter m)
      "oom" [] := fun _ => oom_enters hC.limb.alloc rfl hinv' hnla.depth_succ
  refine Safe.step ?_
  simp only [slEntry]
  run_ops [word_eq ha (show 1 < 2 ^ 64 by decide)]
  refine .ok ⟨a = 1, inferInstance, by run_ops [argBit], fun h1 => ?_, fun _ => ?_⟩
  · -- the number 0
    refine zero_enters rfl hnla (RtAlloc.refl hinv') ?_
    rcases hva with ⟨n, -, h2, rfl⟩ | ⟨d, ho, -⟩
    · have : n = 0 := by rw [h1] at h2; simp only [boxWord] at h2; omega
      subst this; simp
    · have := ho.even; omega
  simp only [Enters, b1, slNz]
  run_ops [bindInto]
  refine Safe.step ?_
  refine okOrFail_call [argPtr b] (by run_ops [])
    (hC.limb.len _ b bs hinv' hnla.depth_succ hb hvb') ?_
  intro m' rs h; cases h
  refine ⟨_, rfl, ?_⟩
  run_ops [word_eq (show bs.length < 2 ^ 64 by omega) (show 1 < 2 ^ 64 by decide)]
  refine .ok ⟨bs.length = 1, inferInstance, by run_ops [argBit], fun h1 => ?_, fun _ => hoom _⟩
  obtain ⟨s, rfl⟩ := List.length_eq_one_iff.mp h1
  have hs := (limbs_cons.mp hvb.limbs).1
  rw [lval_singleton] at hoom ⊢
  simp only [Enters, b2, slOne]
  run_ops [bindInto]
  refine Safe.step ?_
  refine okOrFail_call [argPtr b] (by run_ops [])
    (hC.low _ b [s] hinv' hnla.depth_succ hb hvb') ?_
  intro m' rs h; cases h
  refine ⟨_, rfl, ?_⟩
  refine okOrFail_call [argPtr a] (by run_ops [])
    (hC.limb.len _ a as hinv' hnla.depth_succ ha hva') ?_
  intro m' rs h; cases h
  refine ⟨_, rfl, ?_⟩
  run_ops [List.headD_cons, word_div64 hs, word_ult (show s / 64 + as.length < 2 ^ 64 by omega)
    (show 2 ^ 60 < 2 ^ 64 by decide)]
  refine .ok ⟨s / 64 + as.length < 2 ^ 60, inferInstance, by run_ops [argBit], fun hk => ?_,
    fun _ => hoom _⟩
  -- the array of `q + an + 1` words
  have hval := fun ls => shl_value (lval as) s (ls := ls)
  generalize hqd : s / 64 = q at *
  simp only [Enters, b3, slGo]
  run_ops [bindInto]
  refine Safe.step ?_
  run_ops []
  refine okOrFail_call [argWord (8 * (q + as.length + 1))] (by run_ops []) (by
    rw [hC.limb.alloc]
    exact alloc_rule (RtAlloc.refl hinv') hnla.depth_succ (n := 8 * (q + as.length + 1))
      (by omega)) ?_
  rintro m1 rs ⟨hr1, hn1, -, rp, rfl, -, hrp, hrlt, hh1, -, hfr⟩
  refine ⟨_, rfl, ?_⟩
  run_ops []
  rw [Nat.add_assoc rp]
  refine okOrFail_call [argPtr a, argPtr (rp + (8 * q + 8))] (by run_ops [])
    (limbs_in hC.limb.limbs hinv' hr1 hn1 (by omega) hh1 hfr ha hva') ?_
  rintro m2 rs ⟨p, rfl, hr2, hn2, hw2, hs2, hpl⟩
  refine ⟨_, rfl, ?_⟩
  have hh2 := hw2.heapHolds hh1
  -- the zero words
  refine okOrFail_call [argPtr rp, argWord q] (by run_ops [])
    (hC.zero m2 rp q hr2.heap hn2 (LiveHolds.of_heapHolds (hh2.sub (by omega) (by omega)))) ?_
  rintro m3 rs ⟨h3, w3, d3⟩
  refine ⟨_, h3, ?_⟩
  have hh3 := w3.heapHolds hh2
  have hr3 := hr2.writes w3 (hfr.sub (by omega) (by omega)) hinv'
  have hn3 := w3.nla hn2
  have hsrc : WordsAt m3 p as := w3.wordsAt hs2 (by unfold Apart at hpl; omega)
  have hlr : (List.replicate q 0).length = q := List.length_replicate
  run_ops [word_mod64, word_eq (show s % 64 < 2 ^ 64 by omega) (show 0 < 2 ^ 64 by decide)]
  refine .ok ⟨s % 64 = 0, inferInstance, by run_ops [argBit], fun h0 => ?_, fun h0 => ?_⟩
  · -- whole limbs
    simp only [Enters, b4, slWhole]
    run_ops [bindInto]
    refine Safe.step ?_
    refine okOrFail_call [argPtr (rp + 8 * q), argPtr p, argWord as.length, argWord 0]
      (by run_ops [])
      (copy_rule hC.limb.incr hr3.heap hn3 rfl hsrc
        (LiveHolds.of_heapHolds (hh3.sub (by omega) (by omega)))
        (by unfold Apart at hpl; unfold BelowOrPast; omega)) ?_
    rintro m4 rs ⟨h4, w4, d4⟩
    refine ⟨_, h4, ?_⟩
    obtain ⟨c1, c2⟩ := lo_hi d3 hlr d4 w4
    have hlen : (List.replicate q 0 ++ as).length = q + as.length := by
      rw [List.length_append, hlr]
    exact nat_ret hC.limb.nat hnla (hr3.writes w4 (hfr.sub (by omega) (by omega)) hinv')
      (w4.nla hn3) (ls := List.replicate q 0 ++ as) (n := q + as.length)
      ⟨by rw [hlen]; exact (w4.heapHolds hh3).sub (by omega) (by omega), c2, c1⟩ hlen hrp
      (hval as (by rw [h0, Nat.pow_zero, Nat.mul_one])) (by run_ops []) (by run_ops [])
  · -- whole limbs and bits
    simp only [Enters, b5, slBits]
    run_ops [bindInto]
    refine Safe.step ?_
    obtain ⟨m4, st4, hr4, w4, d4⟩ := store_first (rp := rp + 8 * q) (n := 8 * (as.length + 1)) hinv'
      hr3 (hh3.sub (by omega) (by omega)) (by omega) (hfr.sub (by omega) (by omega))
    simp only [argWord] at st4
    run_ops [st4]
    have hh4 := w4.heapHolds hh3
    refine okOrFail_call [argPtr (rp + 8 * q), argPtr p, argWord as.length, argWord (s % 64)]
      (by run_ops [])
      (hC.shift m4 (rp + 8 * q) p as (s % 64) 0
        ⟨hr4.heap, w4.wordsAt hsrc (by unfold Apart at hpl; omega),
          LiveHolds.of_heapHolds (hh4.sub (by omega) (by omega)), d4, by omega, by omega,
          Nat.pow_pos (by decide), by unfold Apart at hpl; omega⟩) ?_
    rintro m5 rs ⟨rv, h5, w5, d5⟩
    refine ⟨_, h5, ?_⟩
    have hkl : (kShl as (s % 64) 0).length = as.length + 1 := by simp only [kShl, toWords_length]
    obtain ⟨c1, c2⟩ := lo_hi (w4.wordsAt d3 (by rw [hlr]; omega)) hlr d5 w5
    have hlen : (List.replicate q 0 ++ kShl as (s % 64) 0).length = q + as.length + 1 := by
      rw [List.length_append, hlr, hkl]; omega
    refine nat_ret hC.limb.nat hnla (hr4.writes w5 (hfr.sub (by omega) (by omega)) hinv')
      (w5.nla (w4.nla hn3)) (ls := List.replicate q 0 ++ kShl as (s % 64) 0)
      (n := q + as.length + 1) ⟨by rw [hlen]; exact w5.heapHolds hh4, c2, c1⟩ hlen hrp
      (hval _ ?_) (by run_ops []) (by run_ops [])
    rw [lval_kShl hva.limbs (by omega) (Nat.pow_pos (by decide)), Nat.add_zero]

end PureVeir.Proof.Mpn
