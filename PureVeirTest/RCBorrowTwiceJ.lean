import PureVeirTest.RCBorrowTwice
import PureVeir.Proof.RCBorrowJY

/-!
# `twice` through the fragment with join points and borrowed variables

The derivations of `PureVeirTest.RCBorrowTwice` (`add`'s and `twice`'s bodies in `RCFragY`, the
first parameter of both borrowed throughout) are derivations in `RCFragJY` without join points
(`RCFragY.toJ`), so the knot and the declaration theorem of the fragment with join points apply:

* `callSpecCBY_knotJ_addT`: `add` at every level of the knot (`callSpecCBY_knotJ`);
* `compileDecl_twiceJ`: the compiled `twice`, run with level `n` of the knot of `add`
  (`compileDecl_cntJY_correct`), with the conclusion of `compileDecl_twice`.
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof
open PureVeirTest.RCBorrowAdd PureVeirTest.RCBorrowTwice

namespace PureVeirTest.RCBorrowTwiceJ

variable {R : RtCtx} [NoKinds R]

open Veir in
/-- **`add` (first parameter borrowed throughout) at every level of the knot of the fragment with
    join points**, in the program with `twice`. -/
theorem callSpecCBY_knotJ_addT [OvfRt] {T : MTy → TypeAttr} {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    {N : Bool} {ms ms' : PureVeir.Compiler.ModState} {fn : MFunc}
    (hc : PureVeir.Compiler.compileDecl PgT ms addRCB N = .ok (fn, ms')) (hN : N = false) (fuel : Nat) :
    ∀ n, CallSpecCB R PgT (knotRC T fi [(sym (mangle (nameStr addN)), fuel, fn)] n) addN
      [false, true] addBf addPre :=
  callSpecCBY_knotJ hT8 hT hT16 hT64 hTp fi (f := addN) (fd := addRCB) (fuel := fuel) rfl rfl
    (tys := [.obj, .obj]) rfl (by simp) rfl addB_self addB_nodup hc hN _ (by simp) addB_syms.1
    addB_syms.2.1 addB_syms.2.2.1 addB_syms.2.2.2 rfl
    (fun c h Tx vs hl hfc hpre k => (addY_hF c h Tx vs hl hfc hpre k).toJ)

open Veir in
/-- **The compiled `twice` through the declaration theorem of the fragment with join points and
    borrowed variables**: the statement of `compileDecl_twice`, from `compileDecl_cntJY_correct`
    and the knot `callSpecCBY_knotJ_addT`. -/
theorem compileDecl_twiceJ [OvfRt] {T : MTy → TypeAttr} {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    {N : Bool} {msA msA' ms ms' : PureVeir.Compiler.ModState} {fnA fn : MFunc}
    (hcA : PureVeir.Compiler.compileDecl PgT msA addRCB N = .ok (fnA, msA'))
    (hc : PureVeir.Compiler.compileDecl PgT ms twiceD N = .ok (fn, ms')) (hN : N = false) (fuel n : Nat)
    {U : List CEnt} {Tx : List Nat} {vx vy : IVal} (hx : IsLN vx) (hfy : IVal.FirstClass vy)
    {ax ay : Nat} (has : ∀ a ∈ [ax, ay], a < 2 ^ 64) {m m₀ : MemoryState} {D : List Nat}
    {G : List CEnt} (hv : CountViewD (U.map CEnt.a) D m₀ m) (hinv : HeapInv m₀)
    (hgl : GlobalsOK m₀)
    (hrel : ∀ j (h1 : j < [vx, vy].length) (h2 : j < [ax, ay].length), RObj R m₀ [vx, vy][j] [ax, ay][j])
    (hbx : ax % 2 = 1 ∨ ax ∈ Tx)
    (hch : CHeap U m G (ay :: Tx)) (hcl : CClosed G (ay :: Tx)) {Bk : Nat}
    (hb : total G (ay :: Tx) + (2 * (lnDepth vx + 1) + Bk) < 2 ^ 32) (f' : Nat) :
    OkOrFail (runFuncCFG T (knotRC T fi [(sym (mangle (nameStr addN)), fuel, fnA)] n) f' fn
        ([ax, ay].map fun a => RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩)).toArray m)
      fun r => ∃ w, (∃ kf, evalCode PgT kf (bindParams [] (declParams twiceD) [vx, vy]) bodyTw =
        .ok w) ∧ ∃ rv, r.2 = #[rv] ∧ CntPostE R m₀ Tx Bk w rv r.1 := by
  obtain ⟨hi, hde, hfr, hal⟩ := knotRC_rt T fi [(sym (mangle (nameStr addN)), fuel, fnA)] n
  exact compileDecl_cntJY_correct hT8 hT hT16 hT64 hTp fi hi hde hfr hal rfl (tys := [.obj, .obj]) rfl
    (by simp) rfl twice_self twice_nodup hc hN (fl := [false, true])
    (fun k => (twice_hF (callSpecCBY_knotJ_addT hT8 hT hT16 hT64 hTp fi hcA hN fuel n) Tx vx vy hx hfy
      k).toJ)
    rfl rfl has hv hinv hgl hrel (by intro a ha; simp [selF] at ha; subst ha; exact hbx) hch hcl hb f'

end PureVeirTest.RCBorrowTwiceJ
