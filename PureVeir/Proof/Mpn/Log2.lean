module

public import PureVeir.Proof.Mpn.DivMod
public import PureVeir.Proof.Mpn.ModelsGL
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation
import all Veir.Data.LLVM.Int.Basic
import all Veir.Data.LLVM.Ptr.Basic

/-!
# `lean_nat_log2` as a VeIR function

For a number with `n` limbs and top limb `v > 0`, `log2` is `64 n - 1 - clz v` (`log2_limbs`). A box
and an object of one limb are one case (`pg_nat_low`); for more limbs the top limb is loaded from
the object. The result is a box; nothing is allocated.

* `log2 0 = 0`, as in Lean.
* An object of `2^57` limbs or more fails (`oomB`), as its result need not fit in a box.
-/

@[expose] public section

namespace PureVeir.Proof.Mpn

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof

variable {T : MTy → TypeAttr} {call : CallOracle}

/-! ## The function -/

def lgEntry : MBlock :=
  { label := "entry", args := [("x", .ptr)],
    ops := #[.call "n" (.i 64) "pg_nat_len" [("x", .ptr)], .const "o1" (.i 64) 1,
      .icmp "c" 0 (.i 64) "n" "o1"],
    term := .condBr "c" "one" [] "many" [] }
def lgOne : MBlock :=
  { label := "one", args := [],
    ops := #[.call "v1" (.i 64) "pg_nat_low" [("x", .ptr)], .const "z" (.i 64) 0,
      .icmp "e" 0 (.i 64) "v1" "z"],
    term := .condBr "e" "zero" [] "some" [] }
def lgMany : MBlock :=
  { label := "many", args := [],
    ops := #[.const "lim" (.i 64) ((2 ^ 57 : Nat) : Int), .icmp "c2" 6 (.i 64) "n" "lim"],
    term := .condBr "c2" "long" [] "oom" [] }

/-- The load of the top limb of an object. -/
def lgLong : MBlock :=
  { label := "long", args := [],
    ops := #[.gep "a" "x" digitsOff, .load "d" .ptr "a", .binop "j" "sub" (.i 64) "n" "o1",
      .const "c8" (.i 64) 8, .binop "o" "mul" (.i 64) "c8" "j", .gepDyn "q" "d" "o",
      .load "v2" (.i 64) "q"],
    term := .br "top" [("v2", .i 64)] }

/-- `64 n - 1 - clz v`, as a box. -/
def lgTop : MBlock :=
  { label := "top", args := [("v", .i 64)],
    ops := #[.call "s" (.i 64) "pg_limb_clz" [("v", .i 64)], .const "c64" (.i 64) 64,
      .binop "w" "mul" (.i 64) "c64" "n", .binop "t" "sub" (.i 64) "w" "o1",
      .binop "r" "sub" (.i 64) "t" "s", .binop "r2" "add" (.i 64) "r" "r",
      .binop "b" "add" (.i 64) "r2" "o1", .cast "p" "inttoptr" (.i 64) .ptr "b"],
    term := .ret ("p", .ptr) }

/-- `lean_nat_log2(x)`. -/
def log2Fn : MFunc :=
  { name := "lean_nat_log2", params := [.ptr], ret := .ptr,
    blocks := [lgEntry, lgOne, natZero, hopBlock "some" "top" [("v1", .i 64)], lgMany, lgLong, lgTop,
      oomB] }

/-! ## The value -/

/-- **`log2` from the limb count and the top limb.** -/
theorem log2_limbs {ls : List Nat} (h : Limbs ls) (hl : 0 < ls.length)
    (hv : 0 < ls[ls.length - 1]) :
    (lval ls).log2 = 64 * ls.length - 1 - (63 - ls[ls.length - 1].log2) := by
  have h64 := h _ (List.getElem_mem (show ls.length - 1 < ls.length by omega))
  have h1 : ls.drop (ls.length - 1) = [ls[ls.length - 1]] := by
    rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le (by omega)]
  have h2 := lval_take_drop (ls.length - 1) (ls := ls) (by omega)
  have h3 := lval_lt (h.take (ls.length - 1))
  rw [h1, lval_singleton] at h2
  rw [List.length_take, Nat.min_eq_left (by omega)] at h3
  generalize ls[ls.length - 1] = v at *
  have hlg : v.log2 < 64 := (Nat.log2_lt (by omega)).mpr h64
  have g1 : 2 ^ v.log2 ≤ v := Nat.log2_self_le (by omega)
  have g2 : v + 1 ≤ 2 ^ (v.log2 + 1) := Nat.lt_log2_self
  have k1 := Nat.mul_le_mul_left (2 ^ (64 * (ls.length - 1))) g1
  have k2 := Nat.mul_le_mul_left (2 ^ (64 * (ls.length - 1))) g2
  rw [← Nat.pow_add] at k1 k2
  rw [Nat.mul_add, Nat.mul_one] at k2
  have hne : lval ls ≠ 0 := by
    have := Nat.pow_pos (n := 64 * (ls.length - 1) + v.log2) (show 0 < 2 by decide)
    omega
  refine (Nat.log2_eq_iff hne).mpr ⟨?_, ?_⟩
  · rw [show 64 * ls.length - 1 - (63 - v.log2) = 64 * (ls.length - 1) + v.log2 by omega]
    omega
  · rw [show 64 * ls.length - 1 - (63 - v.log2) + 1 = 64 * (ls.length - 1) + (v.log2 + 1) by omega]
    omega

/-- `NatFnAll1N` from a specification on views. -/
theorem natFnAll1_of_views {f : Ext} {op : Nat → Nat}
    (h : ∀ (m : MemoryState) (x : Nat) (as : List Nat), HeapInv m → NLA m → x < 2 ^ 64 →
      View m x as → OkOrFail (f #[argPtr x] m) (RetNum m (op (lval as)))) :
    NatFnAll1N limbRep f op := by
  intro m p a hinv hnla ha
  obtain ⟨as, va, rfl⟩ := ha.view
  have := h m _ as hinv hnla (UInt64.toNat_lt p.address) va
  simp only [argPtr, ptrAt_self] at this
  refine this.mono fun r ⟨h1, p', h2, h3, h4⟩ => ⟨h1, ptrAt p', h3, ?_⟩
  rw [ptrAt_address h2]; exact h4

/-- The block `top`: `v` is the top limb. -/
theorem lgTop_enters (hZ : ClzSpec (call (sym "pg_limb_clz"))) {m : MemoryState} (hinv : HeapInv m)
    (hnla : NLA m) {ls : List Nat} (hls : Limbs ls) (hl : 0 < ls.length) (hs : ls.length < 2 ^ 57)
    (hv : 0 < ls[ls.length - 1]) {regs : Regs} {v : String}
    (r1 : regs v = some (argWord ls[ls.length - 1])) (r2 : regs "n" = some (argWord ls.length))
    (r3 : regs "o1" = some (argWord 1)) :
    Enters T call log2Fn.blocks
      (fun r => RetNum m (lval ls).log2 (r.2.popFrame m.depth, #[r.1])) regs (enter m) "top"
      [(v, .i 64)] := by
  have hinv' : HeapInv (enter m) := heapInv_depth hinv _
  have b1 : blockOf log2Fn.blocks "top" = some lgTop := rfl
  have h64 := hls _ (List.getElem_mem (show ls.length - 1 < ls.length by omega))
  have hlg := log2_limbs hls hl hv
  simp only [Enters, b1, lgTop]
  run_ops [r1, bindInto, Option.map_some]
  refine Safe.step ?_
  refine okOrFail_call [argWord ls[ls.length - 1]] (by run_ops [])
    (hZ (enter m) _ hnla.depth_succ hv h64) ?_
  intro m' rs h; cases h
  refine ⟨_, rfl, ?_⟩
  run_ops [r2, r3, word_sub (show 1 ≤ 64 * ls.length by omega),
    word_sub (show 63 - ls[ls.length - 1].log2 ≤ 64 * ls.length - 1 by omega)]
  rw [← hlg]
  have hb : (lval ls).log2 < 2 ^ 63 := by omega
  refine .ok ⟨argPtr (boxWord (lval ls).log2), by run_ops [boxWord, Nat.two_mul], ?_⟩
  exact ret_num hnla (RtAlloc.refl hinv') (RtAlloc.refl hinv') (boxWord_lt hb) (.inl ⟨hb, rfl⟩)

/-- **`lean_nat_log2` meets its model on the memories with `NLA`**, for `limbRep`: boxes and number
    objects, every fuel. -/
theorem log2Fn_spec {sg : IntegerType.Signedness} (hT : (T (.i 64)).val = .integerType ⟨64, sg⟩)
    {pa : LLVM.PointerType} (hP : (T .ptr).val = .llvmPointerType pa) (hC : MulCalls call)
    (hZ : ClzSpec (call (sym "pg_limb_clz"))) (F : Nat) :
    NatFnAll1N limbRep (runFuncCFG T call F log2Fn) Nat.log2 := by
  refine natFnAll1_of_views fun m x as hinv hnla hx hva => ?_
  have hinv' : HeapInv (enter m) := heapInv_depth hinv _
  have hva' := hva.mono (extends_depth m (m.depth + 1))
  have has := hva.size
  have hap := hva.length_pos
  refine Safe.func (b := lgEntry) (rest := log2Fn.blocks.tail) rfl rfl
    (P := RetNum m (lval as).log2) ?_ F
  have b1 : blockOf log2Fn.blocks "one" = some lgOne := rfl
  have b2 : blockOf log2Fn.blocks "many" = some lgMany := rfl
  have b3 : blockOf log2Fn.blocks "long" = some lgLong := rfl
  refine Safe.step ?_
  simp only [lgEntry]
  refine okOrFail_call [argPtr x] (by run_ops [])
    (hC.limb.len _ x as hinv' hnla.depth_succ hx hva') ?_
  intro m' rs h; cases h
  refine ⟨_, rfl, ?_⟩
  run_ops [word_eq (show as.length < 2 ^ 64 by omega) (show 1 < 2 ^ 64 by decide)]
  refine .ok ⟨as.length = 1, inferInstance, by run_ops [argBit], fun h1 => ?_, fun h1 => ?_⟩
  · -- a box, or one limb
    obtain ⟨v, rfl⟩ := List.length_eq_one_iff.mp h1
    have hv := (limbs_cons.mp hva.limbs).1
    simp only [Enters, b1, lgOne]
    run_ops [bindInto]
    refine Safe.step ?_
    refine okOrFail_call [argPtr x] (by run_ops [])
      (hC.low _ x [v] hinv' hnla.depth_succ hx hva') ?_
    intro m' rs h; cases h
    refine ⟨_, rfl, ?_⟩
    run_ops [List.headD_cons, word_eq hv (show 0 < 2 ^ 64 by decide)]
    refine .ok ⟨v = 0, inferInstance, by run_ops [argBit], fun h0 => ?_, fun h0 => ?_⟩
    · exact zero_enters rfl hnla (RtAlloc.refl hinv') (by rw [lval_singleton, h0]; rfl)
    · refine Enters.hop (t := "top") (args := [("v1", .i 64)]) rfl ?_
      exact lgTop_enters hZ hinv hnla (ls := [v]) hva.limbs (by simp) (by simp)
        (Nat.pos_of_ne_zero h0) (by run_ops [List.length_singleton]; rfl) (by run_ops []) (by run_ops [])
  · -- two limbs or more: an object
    simp only [Enters, b2, lgMany]
    run_ops [bindInto]
    refine Safe.step ?_
    run_ops [word_ult (show as.length < 2 ^ 64 by omega) (show 2 ^ 57 < 2 ^ 64 by decide)]
    refine .ok ⟨as.length < 2 ^ 57, inferInstance, by run_ops [argBit], fun h2 => ?_,
      fun _ => oom_enters hC.limb.alloc rfl hinv' hnla.depth_succ⟩
    rcases hva' with ⟨n, -, -, rfl⟩ | ⟨d, ho, hN, -⟩
    · simp at h1
    have hv := (knuth_divisor hN hap).1
    have l1 := ho.load_digits hP
    have l2 := load_limb hT hinv' ho.limbs.words (k := as.length - 1) (by omega)
    simp only [argPtr] at l1
    simp only [argWord] at l2
    simp only [Enters, b3, lgLong]
    run_ops [bindInto]
    refine Safe.step ?_
    run_ops [gep_ptr x digitsOff hx, l1, word_sub (show 1 ≤ as.length by omega), l2]
    refine .ok ?_
    simp only [Exits]
    exact lgTop_enters hZ hinv hnla hva.limbs hap h2 hv (by run_ops []) (by run_ops []) (by run_ops [])

end PureVeir.Proof.Mpn
