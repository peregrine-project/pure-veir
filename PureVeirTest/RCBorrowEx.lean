import PureVeirTest.RCKnotAdd
import PureVeir.Proof.RCBorrowKnot
import PureVeir.Compiler.RCBorrow

/-!
# The owned-only examples `even`/`odd` and `copy` through the borrowed theorem

Borrow inference (`RCB.inferBorrow … false`, projections incremented) on programs whose entry
`main` calls `even` or `copy` makes every parameter owned: `copy` stores the projection `x.0` in a
constructor (so `x` is owned), and `even`/`odd` pass the projection `x.0`, an owned variable, to
each other in tail calls (so the callee's parameter is owned, by the tail-call rule). The pass with
these flags gives the owned-only outputs `evenRC`, `oddRC`, `copyRC` (`#guard`, printed forms), and the owned-only
derivations of those bodies give the hypotheses of the borrowed knot with all flags `true`
(`knotHF_toB`, `KnotDecl.toB`): `callSpecCB_knot_copy`, `callSpecCB_knot_evenOdd`.
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof
open PureVeirTest.RCKnotAdd

namespace PureVeirTest.RCBorrowEx

def tobj : Expr := .const `tobj []
def zM : FVarId := ⟨Name.mkNum `_rcbex 1⟩
def oM : FVarId := ⟨Name.mkNum `_rcbex 2⟩
def mM : FVarId := ⟨Name.mkNum `_rcbex 3⟩

/-- `main := f (s z)` for a unary function `f` on the constructors `ciZ`/`ciS`. -/
def mainOf (mainN f : Name) (c0 c1 : CtorInfo) : Decl .impure :=
  { name := mainN, levelParams := [], type := tobj, params := #[], inlineAttr? := none,
    value := .code (.let { fvarId := zM, binderName := `z, type := tobj, value := .ctor c0 #[] }
      (.let { fvarId := oM, binderName := `o, type := tobj, value := .ctor c1 #[.fvar zM, .fvar zM] }
        (.let { fvarId := mM, binderName := `m, type := tobj, value := .fap f #[.fvar oM] }
          (.return mM)))) }

/-! ## `copy` -/

def mainC : Name := `RCBorrowEx.mainC
def copySrc : Decl .impure := mkD cpN xC preCopy
def PSC : IProg := IProg.ofDecls [mainOf mainC cpN ciNil ciCons, copySrc]
def SC : RCB.Sig := RCB.inferBorrow PSC [mainC] false

theorem sc_copy : SC.flags cpN = some [true] := by decide +kernel

-- The pass with the inferred flags gives the owned-only `copyRC`.
#guard match (RCB.rcDeclB PSC SC copySrc true false).value, copyRC.value with
  | .code b₁, .code b₂ => showC b₁ == showC b₂
  | _, _ => false

variable {R : RtCtx} [NoKinds R]

open Veir in
/-- **`copy` through the borrowed knot**: with its inferred flags `[true]`, `copyRC` satisfies
    `CallSpecCB … [true]` at every level of the knot (`callSpecCB_knot` with `knotHF_toB` of the owned-only
    `cp_hF`). -/
theorem callSpecCB_knot_copy [OvfRt] {T : MTy → TypeAttr} {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) {sg16 : IntegerType.Signedness}
    (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩) {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    {N : Bool} {ms ms' : PureVeir.Compiler.ModState} {fn : MFunc}
    (hc : PureVeir.Compiler.compileDecl PgC ms copyRC N = .ok (fn, ms')) (fuel : Nat) :
    ∀ n, CallSpecCB R PgC (knotRC T fi [(sym (mangle (nameStr cpN)), fuel, fn)] n) cpN [true]
      copyBf copyPre :=
  callSpecCB_knot hT8 hT hT16 hTp fi (f := cpN) (fd := copyRC) (fuel := fuel) rfl rfl (tys := [.obj])
    rfl (by simp) rfl cp_self (eo_nodup _ _ _) hc _ (by simp) cp_syms.1 cp_syms.2.1 cp_syms.2.2.1
    cp_syms.2.2.2 (fl := List.replicate copyRC.params.size true) rfl (knotHF_toB cp_hF)

/-! ## `even` and `odd` -/

def mainE : Name := `RCBorrowEx.mainE
def evenSrc : Decl .impure := mkD evN xE (eoPreBody xE nE rE tE ciT odN)
def oddSrc : Decl .impure := mkD odN xO (eoPreBody xO nO rO tO ciF evN)

/-- `main := even (s z)` (a one-field successor). -/
def mainEO : Decl .impure :=
  { name := mainE, levelParams := [], type := tobj, params := #[], inlineAttr? := none,
    value := .code (.let { fvarId := zM, binderName := `z, type := tobj, value := .ctor ciZ #[] }
      (.let { fvarId := oM, binderName := `o, type := tobj, value := .ctor ciS #[.fvar zM] }
        (.let { fvarId := mM, binderName := `m, type := tobj, value := .fap evN #[.fvar oM] }
          (.return mM)))) }

def PSE : IProg := IProg.ofDecls [mainEO, evenSrc, oddSrc]
def SE : RCB.Sig := RCB.inferBorrow PSE [mainE] false

theorem se_even : SE.flags evN = some [true] := by decide +kernel
theorem se_odd : SE.flags odN = some [true] := by decide +kernel

-- The pass with the inferred flags gives the owned-only `evenRC` and `oddRC`.
#guard [(evenSrc, evenRC), (oddSrc, oddRC)].all fun (d, d') =>
  match (RCB.rcDeclB PSE SE d true false).value, d'.value with
  | .code b₁, .code b₂ => showC b₁ == showC b₂
  | _, _ => false

open Veir in
/-- **`even` and `odd` through the borrowed knot**: with their inferred flags `[true]`, both satisfy
    `CallSpecCB … [true]` at every level of the knot (`callSpecCB_knot_group` with `KnotDecl.toB` of
    the owned-only `knotDecl_even`, `knotDecl_odd`). -/
theorem callSpecCB_knot_evenOdd [OvfRt] {T : MTy → TypeAttr} {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) {sg16 : IntegerType.Signedness}
    (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩) {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat) {N : Bool}
    {msE msE' msO msO' : PureVeir.Compiler.ModState} {fnE fnO : MFunc}
    (hcE : PureVeir.Compiler.compileDecl PgEO msE evenRC N = .ok (fnE, msE'))
    (hcO : PureVeir.Compiler.compileDecl PgEO msO oddRC N = .ok (fnO, msO')) (fuelE fuelO : Nat) :
    ∀ n, ∀ g ∈ [evN, odN], CallSpecCB R PgEO (knotRC T fi [(sym (mangle (nameStr evN)), fuelE, fnE),
      (sym (mangle (nameStr odN)), fuelO, fnO)] n) g [true] (fun _ => 1) eoPre := by
  refine callSpecCB_knot_group (N := N) hT8 hT hT16 hTp fi _ [evN, odN] (fun _ => List.replicate 1 true)
    (fun _ _ => 1) (fun _ => eoPre) ?_
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl
  · exact (knotDecl_even (fuel := fuelE) hcE (by simp)).toB
  · refine (knotDecl_odd (fuel := fuelO) hcO ?_).toB
    rw [symE, symO]
    have hne : (sym "PureVeirTest.RCKnotAdd.even" == sym "PureVeirTest.RCKnotAdd.odd") = false := by
      decide
    simp [List.find?, hne]

end PureVeirTest.RCBorrowEx
