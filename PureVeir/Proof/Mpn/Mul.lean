module

public import PureVeir.Proof.Mpn.Fill
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation
import all Veir.Data.LLVM.Int.Basic
import all Veir.Data.LLVM.Ptr.Basic

/-!
# `lean_nat_big_mul` and `lean_nat_overflow_mul` as VeIR functions

* `limbsMulFn`, `pg_limbs_mul(up, un, vp, vn)`: the product of two arrays as a number: a new array
  of `un + vn + 1` words, set to zero, the kernel, normalisation. The array is new, so it is
  disjoint from both sources. From `2^60` words on it fails by a request that cannot be met.
* `mulFn`: the limbs of the operands and `pg_limbs_mul`. The kernel does not allow a source inside
  the result, so the limb of a box goes to an array of two words of its own, one per operand. The
  function therefore works for two boxes too (`mulFn_all`), which `lean_nat_pow` uses.
* `ovfMulFn`: the two words in such an array, and `pg_limbs_mul`.
-/

@[expose] public section

namespace PureVeir.Proof.Mpn

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof

variable {T : MTy → TypeAttr} {call : CallOracle}

/-! ## `pg_limbs_mul` -/

def lmEntry : MBlock :=
  { label := "entry", args := [("up", .ptr), ("un", .i 64), ("vp", .ptr), ("vn", .i 64)],
    ops := #[.const "c1" (.i 64) 1, .binop "k0" "add" (.i 64) "un" "vn",
      .binop "k" "add" (.i 64) "k0" "c1", .const "lim" (.i 64) ((2 ^ 60 : Nat) : Int),
      .icmp "c" 6 (.i 64) "k" "lim"],
    term := .condBr "c" "go" [] "oom" [] }
def lmGo : MBlock :=
  { label := "go", args := [],
    ops := #[.const "c8" (.i 64) 8, .binop "sz" "mul" (.i 64) "c8" "k",
      .call "rp" .ptr "pg_alloc" [("sz", .i 64)],
      .call "zz" (.i 64) "pg_limbs_zero" [("rp", .ptr), ("k", .i 64)],
      .call "kv" (.i 64) mulName
        [("rp", .ptr), ("up", .ptr), ("vp", .ptr), ("un", .i 64), ("vn", .i 64)],
      .call "res" .ptr "pg_limbs_nat" [("rp", .ptr), ("k", .i 64)]],
    term := .ret ("res", .ptr) }

/-- `pg_limbs_mul(up, un, vp, vn)`: the number `up[0..un] * vp[0..vn]`. -/
def limbsMulFn : MFunc :=
  { name := "pg_limbs_mul", params := [.ptr, .i 64, .ptr, .i 64], ret := .ptr,
    blocks := [lmEntry, lmGo, oomB] }

def LimbsMulSpec (f : Ext) : Prop :=
  ∀ (m : MemoryState) (up vp : Nat) (us vs : List Nat), HeapInv m → NLA m → WordsAt m up us →
    WordsAt m vp vs →
    OkOrFail (f #[argPtr up, argWord us.length, argPtr vp, argWord vs.length] m)
      (RetNum m (lval us * lval vs))

/-- **The product of two arrays, for all lengths.** -/
theorem limbsMulFn_spec (hC : MulCalls call) (F : Nat) :
    LimbsMulSpec (runFuncCFG T call F limbsMulFn) := by
  intro m up vp us vs hinv hnla hu hv
  have hinv' : HeapInv (enter m) := heapInv_depth hinv _
  have hul := hu.1.lt
  have hvl := hv.1.lt
  refine Safe.func (b := lmEntry) (rest := [lmGo, oomB]) rfl rfl
    (P := RetNum m (lval us * lval vs)) ?_ F
  have b1 : blockOf limbsMulFn.blocks "go" = some lmGo := rfl
  refine Safe.step ?_
  simp only [lmEntry]
  run_ops [word_ult (show us.length + vs.length + 1 < 2 ^ 64 by omega)
    (show 2 ^ 60 < 2 ^ 64 by decide)]
  refine .ok ⟨us.length + vs.length + 1 < 2 ^ 60, inferInstance, by run_ops [argBit], fun h => ?_,
    fun _ => oom_enters hC.limb.alloc rfl hinv' hnla.depth_succ⟩
  simp only [Enters, b1, lmGo]
  run_ops [bindInto]
  refine Safe.step ?_
  run_ops []
  refine okOrFail_call [argWord (8 * (us.length + vs.length + 1))] (by run_ops []) (by
    rw [hC.limb.alloc]
    exact alloc_rule (RtAlloc.refl hinv') hnla.depth_succ
      (n := 8 * (us.length + vs.length + 1)) (by omega)) ?_
  rintro m1 rs ⟨hr1, hn1, -, rp, rfl, -, hrp, hrlt, hh1, -, hfr⟩
  refine ⟨_, rfl, ?_⟩
  have ou : Apart rp (8 * (us.length + vs.length + 1)) up (8 * us.length) := hfr.apart hu.1
  have ov : Apart rp (8 * (us.length + vs.length + 1)) vp (8 * vs.length) := hfr.apart hv.1
  have hu1 : WordsAt m1 up us := hu.enter.rt hr1
  have hv1 : WordsAt m1 vp vs := hv.enter.rt hr1
  -- the zero words
  refine okOrFail_call [argPtr rp, argWord (us.length + vs.length + 1)] (by run_ops [])
    (hC.zero m1 rp _ hr1.heap hn1 (LiveHolds.of_heapHolds hh1)) ?_
  rintro m2 rs ⟨h1, w2, d2⟩
  refine ⟨_, h1, ?_⟩
  have hr2 := hr1.writes w2 hfr hinv'
  have hh2 := w2.heapHolds hh1
  -- the kernel
  refine okOrFail_call [argPtr rp, argPtr up, argPtr vp, argWord us.length, argWord vs.length]
    (by run_ops [])
    (hC.mul m2 rp up vp us vs ⟨hr2.heap, w2.wordsAt hu1 (by unfold Apart at ou; omega),
      w2.wordsAt hv1 (by unfold Apart at ov; omega), d2, ou, ov⟩) ?_
  rintro m3 rs ⟨rv, h2, w3, d3⟩
  refine ⟨_, h2, ?_⟩
  have hr3 := hr2.writes w3 hfr hinv'
  have hlen : (kMul us vs).length = us.length + vs.length + 1 := by simp [kMul]
  -- the number
  refine okOrFail_call [argPtr rp, argWord (kMul us vs).length] (by rw [hlen]; run_ops [])
    (hC.limb.nat m3 rp (kMul us vs) hr3.heap (w3.nla (w2.nla hn1))
      ⟨by rw [hlen]; exact w3.heapHolds hh2, d3.2⟩ hrp) ?_
  rintro m4 rs ⟨hr4, p, hp, rfl, hN⟩
  refine ⟨_, rfl, ?_⟩
  rw [execOps_nil]
  rw [lval_kMul hu.2.1 hv.2.1] at hN
  exact .ok ⟨argPtr p, by run_ops [], ret_num hnla hr3 hr4 hp hN⟩

/-! ## Multiplication -/

def mulEntry : MBlock :=
  { label := "entry", args := [("x", .ptr), ("y", .ptr)],
    ops := #[.const "c16" (.i 64) 16, .call "buf" .ptr "pg_alloc" [("c16", .i 64)],
      .const "c8" (.i 64) 8, .gepDyn "b1" "buf" "c8",
      .call "xn" (.i 64) "pg_nat_len" [("x", .ptr)], .call "yn" (.i 64) "pg_nat_len" [("y", .ptr)],
      .call "xp" .ptr "pg_nat_limbs" [("x", .ptr), ("buf", .ptr)],
      .call "yp" .ptr "pg_nat_limbs" [("y", .ptr), ("b1", .ptr)],
      .call "res" .ptr "pg_limbs_mul" [("xp", .ptr), ("xn", .i 64), ("yp", .ptr), ("yn", .i 64)]],
    term := .ret ("res", .ptr) }

/-- `lean_nat_big_mul(x, y)`. -/
def mulFn : MFunc :=
  { name := "lean_nat_big_mul", params := [.ptr, .ptr], ret := .ptr, blocks := [mulEntry] }

/-- `RetNum` of a callee, in a function whose memory was `m`. -/
theorem ret_call {m m1 : MemoryState} (hnla : NLA m) (h1 : RtAlloc (enter m) m1) {n : Nat}
    {r : MemoryState × Array RuntimeValue} (h : RetNum m1 n r) :
    ∃ v, r.2 = #[v] ∧ RetNum m n (r.1.popFrame m.depth, #[v]) := by
  obtain ⟨h2, p, hp, h3, h4⟩ := h
  exact ⟨_, h3, ret_num hnla h1 h2 hp h4⟩

/-- **`lean_nat_big_mul` on all numbers**, two boxes included. -/
theorem mulFn_all (hC : MulCalls call) (hM : LimbsMulSpec (call (sym "pg_limbs_mul"))) (F : Nat) :
    NatFnAllN limbRep (runFuncCFG T call F mulFn) (· * ·) := by
  refine natFnAll_of_views fun m x y as bs hinv hnla hx hy hva hvb => ?_
  have hinv' : HeapInv (enter m) := heapInv_depth hinv _
  have hva' := hva.mono (extends_depth m (m.depth + 1))
  have hvb' := hvb.mono (extends_depth m (m.depth + 1))
  refine Safe.func (b := mulEntry) (rest := []) rfl rfl (P := RetNum m (lval as * lval bs)) ?_ F
  refine Safe.step ?_
  simp only [mulEntry]
  run_ops []
  refine okOrFail_call [argWord 16] (by run_ops []) (by
    rw [hC.limb.alloc]
    exact alloc_rule (RtAlloc.refl hinv') hnla.depth_succ (n := 16) (by decide)) ?_
  rintro m1 rs ⟨hr1, hn1, -, buf, rfl, -, hb64, hblt, hh1, -, hfr⟩
  refine ⟨_, rfl, ?_⟩
  run_ops []
  refine okOrFail_call [argPtr x] (by run_ops [])
    (hC.limb.len _ x as hr1.heap hn1 hx (hva'.mono hr1.ext)) ?_
  intro m' rs h; cases h
  refine ⟨_, rfl, ?_⟩
  refine okOrFail_call [argPtr y] (by run_ops [])
    (hC.limb.len _ y bs hr1.heap hn1 hy (hvb'.mono hr1.ext)) ?_
  intro m' rs h; cases h
  refine ⟨_, rfl, ?_⟩
  -- the limbs of the operands
  refine okOrFail_call [argPtr x, argPtr buf] (by run_ops [])
    (limbs_rule hC.limb.limbs hinv' hr1 hn1 (by decide) hh1 hfr hx hva') ?_
  rintro m2 rs ⟨p, rfl, hr2, hn2, hh2, -, hs2, -⟩
  refine ⟨_, rfl, ?_⟩
  refine okOrFail_call [argPtr y, argPtr (buf + 8)] (by run_ops [])
    (limbs_rule hC.limb.limbs hinv' hr2 hn2 (N := 8) (by decide)
      (hh2.sub (by omega) (by omega)) (hfr.sub (by omega) (by omega)) hy hvb') ?_
  rintro m3 rs ⟨q, rfl, hr3, hn3, -, hw3, hs3, -⟩
  refine ⟨_, rfl, ?_⟩
  have hs2' : WordsAt m3 p as := hw3.wordsAt hs2.words (by
    rcases hs2.place with ⟨rfl, h⟩ | h | h <;> omega)
  refine okOrFail_call [argPtr p, argWord as.length, argPtr q, argWord bs.length] (by run_ops [])
    (hM m3 p q as bs hr3.heap hn3 hs2' hs3.words) ?_
  intro m4 rs h
  obtain ⟨v, h1, h2⟩ := ret_call hnla hr3 h
  refine ⟨v, h1, ?_⟩
  rw [execOps_nil]
  exact .ok ⟨v, by run_ops [], h2⟩

/-- **`lean_nat_big_mul`** meets its field on the memories with `NLA`, for `limbRep`. -/
theorem mulFn_spec (hC : MulCalls call) (hM : LimbsMulSpec (call (sym "pg_limbs_mul"))) (F : Nat) :
    NatFn2N limbRep (runFuncCFG T call F mulFn) (· * ·) := (mulFn_all hC hM F).fn2

/-! ## The product of two words -/

def ovfEntry : MBlock :=
  { label := "entry", args := [("x", .i 64), ("y", .i 64)],
    ops := #[.const "c16" (.i 64) 16, .call "buf" .ptr "pg_alloc" [("c16", .i 64)],
      .const "c8" (.i 64) 8, .gepDyn "b1" "buf" "c8", .store "x" (.i 64) "buf",
      .store "y" (.i 64) "b1", .const "c1" (.i 64) 1,
      .call "res" .ptr "pg_limbs_mul" [("buf", .ptr), ("c1", .i 64), ("b1", .ptr), ("c1", .i 64)]],
    term := .ret ("res", .ptr) }

/-- `lean_nat_overflow_mul(x, y)`. -/
def ovfMulFn : MFunc :=
  { name := "lean_nat_overflow_mul", params := [.i 64, .i 64], ret := .ptr, blocks := [ovfEntry] }

/-- **`lean_nat_overflow_mul`** meets its field on the memories with `NLA`, for `limbRep`. -/
theorem ovfMulFn_spec (hC : MulCalls call) (hM : LimbsMulSpec (call (sym "pg_limbs_mul")))
    (F : Nat) : NatOvfMulN limbRep (runFuncCFG T call F ovfMulFn) := by
  intro m x y hinv hnla
  have hinv' : HeapInv (enter m) := heapInv_depth hinv _
  suffices h : OkOrFail (runFuncCFG T call F ovfMulFn #[argWord x.toNat, argWord y.toNat] m)
      (RetNum m (x.toNat * y.toNat)) by
    simp only [argWord, BitVec.ofNat_toNat, BitVec.setWidth_eq] at h
    refine h.mono fun r ⟨h1, p', h2, h3, h4⟩ => ⟨h1, ptrAt p', h3, ?_⟩
    rw [ptrAt_address h2]; exact h4
  have hx := x.isLt
  have hy := y.isLt
  generalize x.toNat = x at hx ⊢
  generalize y.toNat = y at hy ⊢
  refine Safe.func (b := ovfEntry) (rest := []) rfl rfl (P := RetNum m (x * y)) ?_ F
  refine Safe.step ?_
  simp only [ovfEntry]
  run_ops []
  refine okOrFail_call [argWord 16] (by run_ops []) (by
    rw [hC.limb.alloc]
    exact alloc_rule (RtAlloc.refl hinv') hnla.depth_succ (n := 16) (by decide)) ?_
  rintro m1 rs ⟨hr1, hn1, -, buf, rfl, -, hb64, hblt, hh1, -, hfr⟩
  refine ⟨_, rfl, ?_⟩
  have hroom : LiveHolds m1 buf (8 * 2) := LiveHolds.of_heapHolds hh1
  obtain ⟨m2, s2, f2⟩ := (Filled.start hroom).snoc hr1.heap (by decide) hx
  obtain ⟨m3, s3, f3⟩ := f2.snoc hr1.heap (by simp) hy
  simp only [List.length_nil, Nat.mul_zero, Nat.add_zero, List.nil_append, argWord,
    List.length_singleton, Nat.mul_one, List.cons_append] at s2 s3 f3
  run_ops [s2, s3]
  have hw : Writes m1 m3 buf 16 := f3.writes
  have hr3 := hr1.writes hw hfr hinv'
  obtain ⟨d1, d2⟩ := wordsAt_append (xs := [x]) (ys := [y]) f3.words
  refine okOrFail_call [argPtr buf, argWord [x].length, argPtr (buf + 8), argWord [y].length]
    (by run_ops [List.length_singleton]) (hM m3 buf (buf + 8) [x] [y] hr3.heap (hw.nla hn1) d1 d2) ?_
  intro m4 rs h
  rw [lval_singleton, lval_singleton] at h
  obtain ⟨v, h1, h2⟩ := ret_call hnla hr3 h
  refine ⟨v, h1, ?_⟩
  rw [execOps_nil]
  exact .ok ⟨v, by run_ops [], h2⟩

end PureVeir.Proof.Mpn
