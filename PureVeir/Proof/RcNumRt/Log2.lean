module

public import PureVeir.Proof.Mpn.Log2Box
public import PureVeir.Proof.RcNumRt.View
public import PureVeir.Proof.RcNumRt.DivMod
import all Veir.Interpreter.Memory

/-!
# The logarithm over the counted runtime

The code of `lean_nat_log2` is that of `Proof/Mpn` (`log2Fn`): it reads no count, allocates nothing and returns a box.
-/

@[expose] public section

namespace PureVeir.Proof.Mpn.Cnt

open PureVeir.Proof.RcMain.Free (CntObj cntRep)
open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof

variable {T : MTy → TypeAttr} {call : CallOracle}

/-- The numbers with counts. -/
theorem logView_cnt {pa : LLVM.PointerType} (hP : (T .ptr).val = .llvmPointerType pa) (hC : MulCallsC call)
    (hZ : ClzSpec (call (sym "pg_limb_clz"))) : LogView T call ViewC where
  alloc := hC.limb.alloc
  len := hC.limb.len
  low := hC.low
  clz := hZ
  mono := fun he h => h.mono he
  limbs := fun h => ⟨h.limbs, h.length_pos, by have := h.size; omega⟩
  many := fun h h1 => by
    rcases h with ⟨n, -, -, rfl⟩ | ⟨d, ho, hN, -⟩
    · simp at h1
    · exact ⟨hN, d, cntObj_load_digits hP ho, ho.limbs.words⟩

/-- **`lean_nat_log2` on numbers with counts**: it reads no count. -/
theorem log2Fn_specC {sg : IntegerType.Signedness} (hT : (T (.i 64)).val = .integerType ⟨64, sg⟩)
    {pa : LLVM.PointerType} (hP : (T .ptr).val = .llvmPointerType pa) (hC : MulCallsC call)
    (hZ : ClzSpec (call (sym "pg_limb_clz"))) (F : Nat) :
    NatBox1N cntRep (runFuncCFG T call F log2Fn) Nat.log2 := by
  intro m p a hinv hnla ha
  obtain ⟨as, va, rfl⟩ := natObj_viewC ha
  have := log2Fn_view hT (logView_cnt hP hC hZ) F hinv hnla (UInt64.toNat_lt p.address) va
  simp only [argPtr, ptrAt_self] at this
  exact this.mono fun r ⟨h1, h2⟩ => by subst h1; exact ⟨rfl, h2, rfl⟩

end PureVeir.Proof.Mpn.Cnt
