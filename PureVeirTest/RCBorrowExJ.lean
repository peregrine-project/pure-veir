import PureVeirTest.RCBorrowAdd
import PureVeirTest.RCEvenOddJ
import PureVeir.Proof.RCBorrowJoin

/-!
# Instances through the borrowed theorem for the owned-only fragment with join points

* `add` with its first parameter borrowed (`PureVeirTest.RCBorrowAdd`): its derivation in
  `RCFragB` is one in `RCFragJB` (`RCFragB.toJ`), so `callSpecCB_knotJ` applies:
  `callSpecCB_knotJ_addB`.
* the owned-only `even`/`odd` from the pass in the fragment with join points (`PureVeirTest.RCEvenOddJ`,
  whose group hypothesis comes from the owned-only pass): through `KnotDeclJ.toB` and
  `callSpecCB_knot_groupJ` with all flags `true`: `callSpecCB_knot_evenOddJ`.
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof

namespace PureVeirTest.RCBorrowExJ

variable {R : RtCtx} [NoKinds R]

open Veir PureVeirTest.RCBorrowAdd in
/-- **`add` with a borrowed first parameter through the knot of the fragment with join points.** -/
theorem callSpecCB_knotJ_addB [OvfRt] {T : MTy → TypeAttr} {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    {N : Bool} {ms ms' : PureVeir.Compiler.ModState} {fn : MFunc}
    (hc : PureVeir.Compiler.compileDecl PgB ms addRCB N = .ok (fn, ms')) (hN : N = false) (fuel : Nat) :
    ∀ n, CallSpecCB R PgB (knotRC T fi [(sym (mangle (nameStr addN)), fuel, fn)] n) addN
      [false, true] addBf addPre :=
  callSpecCB_knotJ hT8 hT hT16 hT64 hTp fi (f := addN) (fd := addRCB) (fuel := fuel) rfl rfl
    (tys := [.obj, .obj]) rfl (by simp) rfl addB_self addB_nodup hc hN _ (by simp) addB_syms.1
    addB_syms.2.1 addB_syms.2.2.1 addB_syms.2.2.2 rfl
    (fun c h Tx vs hl hfc hpre k => (addB_hF c h Tx vs hl hfc hpre k).toJ)

open Veir PureVeirTest.RCEvenOddJ PureVeirTest.RCKnotAdd in
/-- **The owned-only `even`/`odd` from the pass with join points through the borrowed knot** (all flags
    `true`). -/
theorem callSpecCB_knot_evenOddJ [OvfRt] {T : MTy → TypeAttr} {sg8 sg : IntegerType.Signedness}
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
  refine callSpecCB_knot_groupJ (N := N) hT8 hT hT16 hT64 hTp fi _ [evN, odN]
    (fun _ => List.replicate 1 true) (fun _ => BfEO) (fun _ => eoPre) hN ?_
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl
  · exact (knotDeclJ_even (fuel := fuelE) hcE (by simp)).toB
  · refine (knotDeclJ_odd (fuel := fuelO) hcO ?_).toB
    rw [symE, symO]
    have hne : (sym "PureVeirTest.RCKnotAdd.even" == sym "PureVeirTest.RCKnotAdd.odd") = false := by
      decide
    simp [List.find?, hne]

end PureVeirTest.RCBorrowExJ
