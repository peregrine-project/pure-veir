module

public import PureVeir.Proof.RcRet.DivMod
public import PureVeir.Proof.Mpn.Log2
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation
import all Veir.Data.LLVM.Int.Basic
import all Veir.Data.LLVM.Ptr.Basic

/-!
# The logarithm returns

`lean_nat_log2` reads the number of limbs and the top limb, allocates nothing and returns a box. It stops for a number of
`2^57` limbs or more, whose logarithm need not fit in a box; `log2B` then asks for memory that no run has.
-/

@[expose] public section

namespace PureVeir.Proof.RcRet

open PureVeir.Proof.RcMain.Free (CntObj cntRep)
open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof PureVeir.Proof.Mpn PureVeir.Proof.Mpn.Cnt

variable {T : MTy → TypeAttr} {call : CallOracle} {lim c : Nat}

/-- The block `top`: `v` is the top limb. -/
theorem lgTop_box (hZ : ClzSpec (call (sym "pg_limb_clz"))) {m : MemoryState}
    (hnla : NLA m) {ls : List Nat} (hls : Limbs ls) (hl : 0 < ls.length) (hs : ls.length < 2 ^ 57)
    (hv : 0 < ls[ls.length - 1]) {regs : Regs} {v : String}
    (r1 : regs v = some (argWord ls[ls.length - 1])) (r2 : regs "n" = some (argWord ls.length))
    (r3 : regs "o1" = some (argWord 1)) :
    Enters T call log2Fn.blocks
      (fun r => (r.2.popFrame m.depth, #[r.1]) = (m, #[argPtr (boxWord (lval ls).log2)]) ∧ (lval ls).log2 < 2 ^ 63)
      regs (enter m) "top" [(v, .i 64)] := by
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
  exact .ok ⟨argPtr (boxWord (lval ls).log2), by run_ops [boxWord, Nat.two_mul], return_self hnla _, hb⟩

/-- **`lean_nat_log2` returns.** -/
theorem log2Fn_specC {sg : IntegerType.Signedness} (hT : (T (.i 64)).val = .integerType ⟨64, sg⟩)
    {pa : LLVM.PointerType} (hP : (T .ptr).val = .llvmPointerType pa) (hC : MulCallsC lim call)
    (hZ : ClzSpec (call (sym "pg_limb_clz"))) (F : Nat) :
    BoxC1 lim (runFuncCFG T call F log2Fn) log2B Nat.log2 := by
  intro c m x a hinv hnla hrm hx ha
  obtain ⟨as, hva, rfl⟩ := natObj_viewC ha
  have hinv' : HeapInv (enter m) := heapInv_depth hinv _
  have hva' := hva.mono (extends_depth m (m.depth + 1))
  have has := hva.size
  have hap := hva.length_pos
  simp only [log2B, ← viewC_wl hva] at hrm
  have hs : as.length < 2 ^ 57 := Classical.byContradiction fun h =>
    hrm.absurd (by rw [ite_eq_right h]; omega)
  refine Safe.func (b := lgEntry) (rest := log2Fn.blocks.tail) rfl rfl
    (P := fun r => r = (m, #[argPtr (boxWord (lval as).log2)]) ∧ (lval as).log2 < 2 ^ 63) ?_ F
  have b1 : blockOf log2Fn.blocks "one" = some lgOne := rfl
  have b2 : blockOf log2Fn.blocks "many" = some lgMany := rfl
  have b3 : blockOf log2Fn.blocks "long" = some lgLong := rfl
  have b4 : blockOf log2Fn.blocks "zero" = some natZero := rfl
  refine Safe.step ?_
  simp only [lgEntry]
  refine okOrFail_call [argPtr x] (by run_ops []) (hC.limb.len _ x as hinv' hnla.depth_succ hx hva') ?_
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
    refine okOrFail_call [argPtr x] (by run_ops []) (hC.low _ x [v] hinv' hnla.depth_succ hx hva') ?_
    intro m' rs h; cases h
    refine ⟨_, rfl, ?_⟩
    run_ops [List.headD_cons, word_eq hv (show 0 < 2 ^ 64 by decide)]
    refine .ok ⟨v = 0, inferInstance, by run_ops [argBit], fun h0 => ?_, fun h0 => ?_⟩
    · subst h0
      simp only [Enters, b4, natZero]
      run_ops [bindInto]
      refine Safe.step ?_
      run_ops []
      exact .ok ⟨argPtr 1, by run_ops [], return_self hnla _, by decide⟩
    · refine Enters.hop (t := "top") (args := [("v1", .i 64)]) rfl ?_
      exact lgTop_box hZ hnla (ls := [v]) hva.limbs (by simp) (by simp)
        (Nat.pos_of_ne_zero h0) (by run_ops [List.length_singleton]; rfl) (by run_ops []) (by run_ops [])
  · -- two limbs or more: an object
    simp only [Enters, b2, lgMany]
    run_ops [bindInto]
    refine Safe.step ?_
    run_ops [word_ult (show as.length < 2 ^ 64 by omega) (show 2 ^ 57 < 2 ^ 64 by decide)]
    refine .ok ⟨as.length < 2 ^ 57, inferInstance, by run_ops [argBit], fun h2 => ?_, fun h2 => absurd hs h2⟩
    rcases hva' with ⟨n, -, -, rfl⟩ | ⟨d, ho, hN, -⟩
    · simp at h1
    have hv := (knuth_divisor hN hap).1
    have l1 := cntObj_load_digits hP ho
    have l2 := load_limb hT hinv' ho.limbs.words (k := as.length - 1) (by omega)
    simp only [argPtr] at l1
    simp only [argWord] at l2
    simp only [Enters, b3, lgLong]
    run_ops [bindInto]
    refine Safe.step ?_
    run_ops [gep_ptr x digitsOff hx, l1, word_sub (show 1 ≤ as.length by omega), l2]
    refine .ok ?_
    simp only [Exits]
    exact lgTop_box hZ hnla hva.limbs hap h2 hv (by run_ops []) (by run_ops []) (by run_ops [])

end PureVeir.Proof.RcRet
