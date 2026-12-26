import PureVeirTest.RCBorrowEx
import PureVeirTest.RCBorrowExJ
import PureVeir.Proof.RCBorrowJY

/-!
# The owned-only `copy` and `even`/`odd` through the knot of the J-Y model

The inferred flags of `copy`, `even` and `odd` are all `true` (`PureVeirTest.RCBorrowEx`), so
the owned-only derivations give the hypotheses of the knot with join points and borrowed variables kept
throughout, with no borrowed variables:

* `copy` from the owned-only `cp_hF` (`RCFragL`) through `knotHF_toYJ`: `callSpecCBY_knotJ_copy`;
* `even`/`odd` from the owned-only pass with join points (`PureVeirTest.RCEvenOddJ`) through
  `KnotDeclJ.toYJ` and `callSpecCBY_knot_groupJ`: `callSpecCBY_knot_evenOddJ`.
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof

namespace PureVeirTest.RCBorrowExJY

variable {R : RtCtx} [NoKinds R]

open Veir PureVeirTest.RCKnotAdd in
/-- **`copy` through the J-Y knot** with its inferred flags `[true]`. -/
theorem callSpecCBY_knotJ_copy [OvfRt] {T : MTy → TypeAttr} {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    {N : Bool} {ms ms' : PureVeir.Compiler.ModState} {fn : MFunc}
    (hc : PureVeir.Compiler.compileDecl PgC ms copyRC N = .ok (fn, ms')) (hN : N = false) (fuel : Nat) :
    ∀ n, CallSpecCB R PgC (knotRC T fi [(sym (mangle (nameStr cpN)), fuel, fn)] n) cpN [true]
      copyBf copyPre :=
  callSpecCBY_knotJ hT8 hT hT16 hT64 hTp fi (f := cpN) (fd := copyRC) (fuel := fuel) rfl rfl
    (tys := [.obj]) rfl (by simp) rfl cp_self (eo_nodup _ _ _) hc hN _ (by simp) cp_syms.1 cp_syms.2.1
    cp_syms.2.2.1 cp_syms.2.2.2 (fl := List.replicate copyRC.params.size true) rfl (knotHF_toYJ cp_hF)

open Veir PureVeirTest.RCEvenOddJ PureVeirTest.RCKnotAdd in
/-- **The owned-only `even`/`odd` from the pass with join points through the J-Y knot** (all flags
    `true`). -/
theorem callSpecCBY_knot_evenOddJ [OvfRt] {T : MTy → TypeAttr} {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat) {N : Bool}
    {msE msE' msO msO' : PureVeir.Compiler.ModState} {fnE fnO : MFunc}
    (hcE : PureVeir.Compiler.compileDecl RCEvenOddJ.PgS msE evD N = .ok (fnE, msE'))
    (hcO : PureVeir.Compiler.compileDecl RCEvenOddJ.PgS msO odD N = .ok (fnO, msO')) (hN : N = false)
    (fuelE fuelO : Nat) :
    ∀ n, ∀ g ∈ [evN, odN], CallSpecCB R RCEvenOddJ.PgS (knotRC T fi [(sym (mangle (nameStr evN)), fuelE, fnE),
      (sym (mangle (nameStr odN)), fuelO, fnO)] n) g [true] BfEO eoPre := by
  refine callSpecCBY_knot_groupJ (N := N) hT8 hT hT16 hT64 hTp fi _ [evN, odN]
    (fun _ => List.replicate 1 true) (fun _ => BfEO) (fun _ => eoPre) hN ?_
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl
  · exact (knotDeclJ_even (fuel := fuelE) hcE (by simp)).toYJ
  · refine (knotDeclJ_odd (fuel := fuelO) hcO ?_).toYJ
    rw [symE, symO]
    have hne : (sym "PureVeirTest.RCKnotAdd.even" == sym "PureVeirTest.RCKnotAdd.odd") = false := by
      decide
    simp [List.find?, hne]

end PureVeirTest.RCBorrowExJY
