import PureVeir
import PureVeirTest.RCKnotAdd

/-!
# The knot's hypothesis from the pass, for `add`

An earlier file derives the hypothesis `hF` of `callSpecC_knot` for `add` by hand, on a copy of the pass's
output (`add_hF` on `addRC`, checked against the pass by `#guard`). Here it is derived from the
pass by `rcDecl_hF`: the source `add` (the whole-program `More.add` of `dsRec`, `#guard`) gets the source
judgment `SrcL` (`addSrc_hS`: values, the callee's specification and the budget, no owned lists,
no `inc`/`dec`), and `rcDecl_hF` gives `RCFragL` for the body of `RC.rcDecl PS addSrc true`, the
pass's own output, in the program `PgS = RC.rcProg PS true`. `callSpecC_knot_addS` applies the
knot to the compiled pass output.

The budget of the source judgment is coarser than that one (`5 · lnDepth x` against
`lnDepth x + 1`): `SrcL` counts one unit per projection, per argument of a call or constructor
and per allocation, an upper bound on the pass's increments.
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof
open PureVeirTest.RCKnotAdd

namespace PureVeirTest.RCPassAdd

/-- The `s` alternative before the pass: `let n := x.0; let r := add n y; let s := s r; return s`. -/
def srcS : Code .impure := .let dN (.let dR (.let dS (.return dS.fvarId)))

/-- The `z` alternative before the pass. -/
def srcZ : Code .impure := .return yV

def bodySrc : Code .impure :=
  .cases (.mk `tobj (.const `tobj []) xV #[.ctorAlt ciZ srcZ rfl, .ctorAlt ciS srcS rfl])

/-- `add` before the pass. -/
def addSrc : Decl .impure := { addRC with value := .code bodySrc }

-- `addSrc` is the whole-program `add` (same printed body).
#guard (match addD.value with | .code b => showC b == showC bodySrc | _ => false)

def PS : IProg := IProg.ofDecls [addSrc]

/-- The program after the pass with counted headers. -/
def PgS : IProg := RC.rcProg PS true

/-- The pass's context for `add`. -/
def CS : RC.Ctx := RC.declCtx PS addSrc true

theorem cs_params_obj : ((declParams addSrc).all fun z => CS.isObj z) = true := by decide +kernel
theorem cs_obj_n : CS.isObj nV = true := by decide +kernel
theorem cs_obj_r : CS.isObj rV = true := by decide +kernel
theorem cs_obj_s : CS.isObj sV = true := by decide +kernel
theorem cs_params_add : CS.params addN = some [true, true] := by decide +kernel
theorem cs_live : ((RC.live CS bodySrc).all fun z => (declParams addSrc).contains z) = true := by
  decide +kernel

theorem hC : ∀ z ∈ declParams addSrc, CS.isObj z = true := List.all_eq_true.1 cs_params_obj

theorem hfv : ∀ z ∈ RC.live CS bodySrc, z ∈ declParams addSrc := fun z hz =>
  List.contains_iff_mem.1 (List.all_eq_true.1 cs_live z hz)

/-- The budget of the source judgment: five units per level. -/
def BfS : List IVal → Nat
  | [x, _] => 5 * lnDepth x
  | _ => 0

theorem ne_nr : (nV == rV) = false := by decide
theorem ne_ns : (nV == sV) = false := by decide
theorem ne_rs : (rV == sV) = false := by decide
theorem ne_xn : (xV == nV) = false := by decide
theorem ne_xr : (xV == rV) = false := by decide
theorem ne_xs : (xV == sV) = false := by decide
theorem ne_yn : (yV == nV) = false := by decide
theorem ne_yr : (yV == rV) = false := by decide
theorem ne_ys : (yV == sV) = false := by decide

theorem sig_addS : SigT PgS addN (RC.rcDecl PS addSrc true) [.obj, .obj] .obj :=
  ⟨rfl, ⟨_, rfl⟩, rfl, rfl⟩

variable {R : RtCtx} [NoKinds R]

/-- The `z` alternative. -/
theorem srcZ_frag {c : Veir.CallOracle} {env : PureVeir.Compiler.Env} {ρ : IEnv} {qy : String}
    {vy : IVal} {B : Nat} (hy : env.vars[yV]? = some (qy, .obj)) (hvy : ρ.find? yV = some vy)
    (hfy : IVal.FirstClass vy) : SrcL R PgS c CS env ρ B srcZ :=
  .ret env ρ B yV qy vy hy hvy hfy

/-- The `s` alternative, under `add`'s specification. -/
theorem srcS_frag {c : Veir.CallOracle} {env : PureVeir.Compiler.Env} {ρ : IEnv} {qx qy : String}
    {vn vy : IVal} {B : Nat}
    (hx : env.vars[xV]? = some (qx, .obj)) (hy : env.vars[yV]? = some (qy, .obj))
    (hn0 : env.vars[nV]? = none) (hr0 : env.vars[rV]? = none) (hs0 : env.vars[sV]? = none)
    (hvx : ρ.find? xV = some (.ctor ciS [vn] [])) (hvy : ρ.find? yV = some vy)
    (hfy : IVal.FirstClass vy) (hn : IsLN vn) (hB : BfS [vn, vy] + 5 ≤ B)
    (hspec : CallSpecC R PgS c addN 2 BfS addPre) :
    SrcL R PgS c CS env ρ B srcS := by
  refine .oproj env ρ B dN _ 0 xV qx ciS [vn] [] vn rfl rfl hx hvx (by decide) rfl hn.firstClass hn0 cs_obj_n
    (by omega) fun r => ?_
  have h1 : IEnv.find? ((dN.fvarId, vn) :: ρ) nV = some vn := by
    rw [IEnv.find?_cons]; simp [dN]
  have h2 : IEnv.find? ((dN.fvarId, vn) :: ρ) yV = some vy := by
    rw [IEnv.find?_cons]; simp [dN, ne_ny, hvy]
  have e1 : ({ env with vars := env.vars.insert dN.fvarId (r, .obj) } : PureVeir.Compiler.Env).vars[nV]?
      = some (r, .obj) := by simp [dN]
  have e2 : ({ env with vars := env.vars.insert dN.fvarId (r, .obj) } : PureVeir.Compiler.Env).vars[yV]?
      = some (qy, .obj) := by simp [dN, Std.HashMap.getElem?_insert, ne_ny, hy]
  have e3 : ({ env with vars := env.vars.insert dN.fvarId (r, .obj) } : PureVeir.Compiler.Env).vars[rV]?
      = none := by simp [dN, Std.HashMap.getElem?_insert, ne_nr, hr0]
  refine SrcL.call _ _ [nV, yV] (B - 1) BfS addPre 2 dR _ addN #[.fvar nV, .fvar yV] [vn, vy]
    (RC.rcDecl PS addSrc true) [.obj, .obj] [true, true] rfl rfl rfl
    (.cons ⟨h1, hn.firstClass⟩ (.cons ⟨h2, hfy⟩ .nil))
    (fun z hz => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact ⟨r, e1⟩
      · exact ⟨qy, e2⟩)
    sig_addS (by simp) rfl cs_params_add (by simp) hspec ⟨vn, vy, rfl, hn⟩ e3 cs_obj_r
    (by simp [BfS] at hB ⊢; omega) fun r' w hw => ?_
  have e4 : ({ ({ env with vars := env.vars.insert dN.fvarId (r, .obj) } : PureVeir.Compiler.Env) with
      vars := (env.vars.insert dN.fvarId (r, .obj)).insert dR.fvarId (r', .obj) } :
      PureVeir.Compiler.Env).vars[sV]? = none := by
    simp [dN, dR, Std.HashMap.getElem?_insert, ne_ns, ne_rs, hs0]
  refine SrcL.ctor _ _ [rV] 2 dS _ ciS #[.fvar rV] [w] rfl rfl rfl
    (.cons ⟨by simp [IEnv.find?_cons, dR], hw⟩ .nil)
    (fun z hz => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      subst hz
      exact ⟨r', by simp [dR]⟩)
    rfl (by decide) (by decide) (by decide) rfl rfl e4 cs_obj_s (by decide) fun r'' => ?_
  exact .ret _ _ _ dS.fvarId r'' (.ctor ciS [w] []) (by simp [ctorEnv]) (by simp [IEnv.find?_cons]) trivial

/-- The tags of the source alternatives are below `2 ^ 64`. -/
theorem src_tags : ∀ (j k : Nat),
    ((#[.ctorAlt ciZ srcZ rfl, .ctorAlt ciS srcS rfl] : Array (Alt .impure))[j]?.bind ctorTag?)
      = some k → k < 2 ^ 64 := by
  intro j k h
  rcases j with _ | _ | j
  · simp [ctorTag?, ciZ] at h; omega
  · simp [ctorTag?, ciS] at h; omega
  · simp at h

/-- **The source judgment for `add`** under its own specification, for every input whose first
    argument is a unary natural, with budget `BfS [x, y] = 5 · lnDepth x`. -/
theorem addSrc_hS : ∀ c : Veir.CallOracle, CallSpecC R PgS c addN addSrc.params.size BfS addPre →
    ∀ (vs : List IVal), vs.length = addSrc.params.size → (∀ v ∈ vs, IVal.FirstClass v) →
      addPre vs → ∀ k, SrcL R PgS c CS (paramEnv addSrc [.obj, .obj] k)
        (bindParams [] (declParams addSrc) vs) (BfS vs) bodySrc := by
  intro c hspec vs _ hfc hpre k
  obtain ⟨vx, vy, rfl, hx⟩ := hpre
  have hfy : IVal.FirstClass vy := hfc vy (by simp)
  have hM : (paramEnv addSrc [.obj, .obj] k).vars =
      ((∅ : Std.HashMap FVarId (String × RTy)).insert xV (nm "x" k, .obj)).insert yV
        (nm "x" (k + 1), .obj) := rfl
  have hex : (paramEnv addSrc [.obj, .obj] k).vars[xV]? = some (nm "x" k, .obj) := by
    rw [hM, Std.HashMap.getElem?_insert, Std.HashMap.getElem?_insert, ne_yx]; simp
  have hey : (paramEnv addSrc [.obj, .obj] k).vars[yV]? = some (nm "x" (k + 1), .obj) := by
    rw [hM, Std.HashMap.getElem?_insert]; simp
  have hen : (paramEnv addSrc [.obj, .obj] k).vars[nV]? = none := by
    rw [hM]; simp [ne_xn, ne_yn]
  have her : (paramEnv addSrc [.obj, .obj] k).vars[rV]? = none := by
    rw [hM]; simp [ne_xr, ne_yr]
  have hes : (paramEnv addSrc [.obj, .obj] k).vars[sV]? = none := by
    rw [hM]; simp [ne_xs, ne_ys]
  have hρx : IEnv.find? (bindParams [] (declParams addSrc) [vx, vy]) xV = some vx := by
    simp [bindParams, declParams, addSrc, addRC, IEnv.find?_cons, ne_yx]
  have hρy : IEnv.find? (bindParams [] (declParams addSrc) [vx, vy]) yV = some vy := by
    simp [bindParams, declParams, addSrc, addRC, IEnv.find?_cons]
  cases hx with
  | z =>
    refine .cases _ _ _ _ _ ciZ [] [] srcZ
      (fun j => if j = 1 then [(yV, vy), (xV, .ctor ciS [.ctor ciZ [] []] [])]
        else bindParams [] (declParams addSrc) [.ctor ciZ [] [], vy])
      (fun j => if j = 1 then 5 else BfS [.ctor ciZ [] [], vy])
      hex hρx src_tags rfl (srcZ_frag hey hρy hfy) ?_
    intro j hj
    rcases j with _ | _ | j
    · exact srcZ_frag hey hρy hfy
    · exact srcS_frag hex hey hen her hes (by simp [IEnv.find?_cons, ne_yx])
        (by simp [IEnv.find?_cons]) hfy IsLN.z (by simp [BfS, lnDepth]) hspec
    · have : j + 1 + 1 < 2 := hj
      omega
  | @s vn hn =>
    have hB : BfS [vn, vy] + 5 ≤ BfS [.ctor ciS [vn] [], vy] := by simp [BfS, lnDepth]; omega
    refine .cases _ _ _ _ _ ciS [vn] [] srcS
      (fun _ => bindParams [] (declParams addSrc) [.ctor ciS [vn] [], vy])
      (fun _ => BfS [.ctor ciS [vn] [], vy])
      hex hρx src_tags rfl (srcS_frag hex hey hen her hes hρx hρy hfy hn hB hspec) ?_
    intro j hj
    rcases j with _ | _ | j
    · exact srcZ_frag hey hρy hfy
    · exact srcS_frag hex hey hen her hes hρx hρy hfy hn hB hspec
    · have : j + 1 + 1 < 2 := hj
      omega

/-- `add` after the pass, in the form `rcDecl_eq` gives. -/
def fdS : Decl .impure := { addSrc with value := .code (altTail CS (declParams addSrc) bodySrc) }

theorem hd_S : PgS.decl? addN = some fdS := by
  rw [show PgS.decl? addN = some (RC.rcDecl PS addSrc true) from rfl, rcDecl_eq rfl hC]
  rfl

theorem self_S : hasSelfTail fdS.name (altTail CS (declParams addSrc) bodySrc) = false := by
  decide +kernel

/-- **The knot's hypothesis for the pass's output, from the pass**: `rcDecl_hF` with the source
    judgment `addSrc_hS`. -/
theorem addS_hF : ∀ c : Veir.CallOracle, CallSpecC R PgS c addN addSrc.params.size BfS addPre →
    ∀ (Tx : List Nat) (vs : List IVal), vs.length = addSrc.params.size →
      (∀ v ∈ vs, IVal.FirstClass v) → addPre vs → ∀ k,
      RCFragL R PgS c Tx (paramEnv addSrc [.obj, .obj] k) (bindParams [] (declParams addSrc) vs)
        (declParams addSrc) [] (BfS vs) (altTail CS (declParams addSrc) bodySrc) :=
  rcDecl_hF (P := PS) (Pg := PgS) (f := addN) (d := addSrc) (b := bodySrc) rfl (by simp) add_nodup
    hC hfv addSrc_hS

-- `compileDecl` emits a function for the pass's output.
#guard match PureVeir.Compiler.compileDecl PgS {} (RC.rcDecl PS addSrc true) false with
  | .ok _ => true
  | .error _ => false

open Veir in
/-- **The pass's output for `add` satisfies its specification at every level of the knot**, with
    the knot's hypothesis derived from the pass (`addS_hF`), every other hypothesis proved except
    the success of `compileDecl` (`hc`; checked above). -/
theorem callSpecC_knot_addS [OvfRt] {T : MTy → TypeAttr} {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) {sg16 : IntegerType.Signedness}
    (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    {N : Bool} {ms ms' : PureVeir.Compiler.ModState} {fn : MFunc}
    (hc : PureVeir.Compiler.compileDecl PgS ms fdS N = .ok (fn, ms')) (fuel : Nat) :
    ∀ n, CallSpecC R PgS (knotRC T fi [(sym (mangle (nameStr addN)), fuel, fn)] n) addN 2 BfS
      addPre :=
  callSpecC_knot hT8 hT hT16 hTp fi (f := addN) (fd := fdS) (fuel := fuel) hd_S rfl (tys := [.obj, .obj]) rfl
    (by simp) rfl self_S add_nodup hc _ (by simp) add_syms.1 add_syms.2.1 add_syms.2.2.1
    add_syms.2.2.2 addS_hF

end PureVeirTest.RCPassAdd
