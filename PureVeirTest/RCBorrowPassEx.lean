import PureVeirTest.RCBorrowAdd
import PureVeir.Proof.RCBorrowPassFrag

/-!
# The knot's hypothesis from the borrowed pass, for `add`

`PureVeirTest.RCBorrowAdd` derives the hypothesis of the borrowed knot for `add` (flags
`[false, true]`: `x` borrowed, `y` owned) by hand, on a copy of the pass's output. Here it is
derived from the pass by `rcDeclB_hF`: the source `add` gets the source judgment `SrcLB` under the
pass's context `CB = RCB.declCtxB PS SB addSrc true false` (`addP_hS`: values, the callee's
specification with flags, the budget; no owned lists, no `inc`/`dec`), and `rcDeclB_hF` gives
`RCFragY` for the body of `RCB.rcDeclB PS SB addSrc true false`, the pass's own output, in the
program `PgP = RCB.rcProgB PS SB true false`. `callSpecCBY_knot_addP` applies the knot of the
fragment with borrowed variables to the compiled pass output.

The budget is the owned-only coarse one for the source judgment (`5 · lnDepth x`, `PureVeirTest.RCPassAdd`).
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof
open PureVeirTest.RCBorrowAdd

namespace PureVeirTest.RCBorrowPassEx

/-- The program after the borrowed pass (inferred signature, counted headers, projections
    incremented). -/
def PgP : IProg := RCB.rcProgB PS SB true false

/-- The pass's context for `add`. -/
def CB : RCB.CtxB := RCB.declCtxB PS SB addSrc true false

theorem cb_params_obj : ((declParams addSrc).all fun z => (RC.declCtx PS addSrc true).isObj z) = true := by
  decide +kernel
theorem cb_obj_n : CB.isObj nV = true := by decide +kernel
theorem cb_obj_r : CB.isObj rV = true := by decide +kernel
theorem cb_obj_s : CB.isObj sV = true := by decide +kernel
theorem cb_bor_beq : (CB.bor == [xV]) = true := by decide +kernel
theorem cb_bor : CB.bor = [xV] := beq_iff_eq.1 cb_bor_beq
theorem cb_live : ((RC.live CB.toCtx bodySrc).all fun z => (declParams addSrc).contains z) = true := by
  decide +kernel

theorem hC : ∀ z ∈ declParams addSrc, (RC.declCtx PS addSrc true).isObj z = true :=
  List.all_eq_true.1 cb_params_obj

theorem hfv : ∀ z ∈ RC.live CB.toCtx bodySrc, z ∈ declParams addSrc := fun z hz =>
  List.contains_iff_mem.1 (List.all_eq_true.1 cb_live z hz)

theorem add_nodup : (declParams addSrc).Nodup := addB_nodup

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

theorem sig_addP : SigT PgP addN (RCB.rcDeclB PS SB addSrc true false) [.obj, .obj] .obj :=
  ⟨rfl, ⟨_, rfl⟩, rfl, rfl⟩

theorem ne_sx : (sV == xV) = false := by decide

theorem y_not_bor : yV ∉ CB.bor := by rw [cb_bor]; simpa using ne_yx
theorem s_not_bor : sV ∉ CB.bor := by rw [cb_bor]; simpa using ne_sx

variable {R : RtCtx} [NoKinds R]

/-- The `z` alternative (`return y`, `y` owned). -/
theorem srcZ_frag {c : Veir.CallOracle} {env : PureVeir.Compiler.Env} {ρ : IEnv} {qy : String}
    {vy : IVal} {B : Nat} (hy : env.vars[yV]? = some (qy, .obj)) (hvy : ρ.find? yV = some vy)
    (hfy : IVal.FirstClass vy) : SrcLB R PgP c CB env ρ B (.return yV) :=
  .ret env ρ B yV qy vy hy hvy hfy fun h => absurd h y_not_bor

/-- The `s` alternative, under `add`'s specification with flags `[false, true]`. -/
theorem srcS_frag {c : Veir.CallOracle} {env : PureVeir.Compiler.Env} {ρ : IEnv} {qx qy : String}
    {vn vy : IVal} {B : Nat}
    (hx : env.vars[xV]? = some (qx, .obj)) (hy : env.vars[yV]? = some (qy, .obj))
    (hn0 : env.vars[nV]? = none) (hr0 : env.vars[rV]? = none) (hs0 : env.vars[sV]? = none)
    (hvx : ρ.find? xV = some (.ctor ciS [vn] [])) (hvy : ρ.find? yV = some vy)
    (hfy : IVal.FirstClass vy) (hn : IsLN vn) (hB : BfS [vn, vy] + 5 ≤ B)
    (hspec : CallSpecCB R PgP c addN [false, true] BfS addPre) :
    SrcLB R PgP c CB env ρ B (.let dN (.let dR (.let dS (.return sV)))) := by
  refine .oproj env ρ B dN _ 0 xV qx ciS [vn] [] vn rfl rfl hx hvx (by decide) rfl hn.firstClass hn0 cb_obj_n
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
  refine SrcLB.call _ _ [nV, yV] (B - 1) BfS addPre 2 dR _ addN #[.fvar nV, .fvar yV] [vn, vy]
    (RCB.rcDeclB PS SB addSrc true false) [.obj, .obj] [false, true] rfl rfl rfl
    (.cons ⟨h1, hn.firstClass⟩ (.cons ⟨h2, hfy⟩ .nil))
    (fun z hz => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact ⟨r, e1⟩
      · exact ⟨qy, e2⟩)
    sig_addP (by simp) rfl flags_add rfl hspec ⟨vn, vy, rfl, hn⟩ e3 cb_obj_r
    (by simp [BfS] at hB ⊢; omega) fun r' w hw => ?_
  have e4 : ({ ({ env with vars := env.vars.insert dN.fvarId (r, .obj) } : PureVeir.Compiler.Env) with
      vars := (env.vars.insert dN.fvarId (r, .obj)).insert dR.fvarId (r', .obj) } :
      PureVeir.Compiler.Env).vars[sV]? = none := by
    simp [dN, dR, Std.HashMap.getElem?_insert, ne_ns, ne_rs, hs0]
  refine SrcLB.ctor _ _ [rV] 2 dS _ ciS #[.fvar rV] [w] rfl rfl rfl
    (.cons ⟨by simp [IEnv.find?_cons, dR], hw⟩ .nil)
    (fun z hz => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      subst hz
      exact ⟨r', by simp [dR]⟩)
    rfl (by decide) (by decide) (by decide) rfl rfl e4 cb_obj_s (by decide) fun r'' => ?_
  exact .ret _ _ _ dS.fvarId r'' (.ctor ciS [w] []) (by simp [ctorEnv]) (by simp [IEnv.find?_cons]) trivial
    fun h => absurd h s_not_bor

/-- The tags of the source alternatives are below `2 ^ 64`. -/
theorem src_tags : ∀ (j k : Nat),
    ((#[.ctorAlt ciZ (.return yV) rfl, .ctorAlt ciS (.let dN (.let dR (.let dS (.return sV)))) rfl] :
      Array (Alt .impure))[j]?.bind ctorTag?) = some k → k < 2 ^ 64 := by
  intro j k h
  rcases j with _ | _ | j
  · simp [ctorTag?, ciZ] at h; omega
  · simp [ctorTag?, ciS] at h; omega
  · simp at h

/-- **The source judgment for `add`** under its own specification with flags `[false, true]`, for
    every input whose first argument is a unary natural, with budget `BfS [x, y] = 5 · lnDepth x`. -/
theorem addP_hS : ∀ c : Veir.CallOracle, CallSpecCB R PgP c addN [false, true] BfS addPre →
    ∀ (vs : List IVal), vs.length = addSrc.params.size → (∀ v ∈ vs, IVal.FirstClass v) →
      addPre vs → ∀ k, SrcLB R PgP c CB (paramEnv addSrc [.obj, .obj] k)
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
    simp [bindParams, declParams, addSrc, pX, pY, IEnv.find?_cons, ne_yx]
  have hρy : IEnv.find? (bindParams [] (declParams addSrc) [vx, vy]) yV = some vy := by
    simp [bindParams, declParams, addSrc, pX, pY, IEnv.find?_cons]
  cases hx with
  | z =>
    refine .cases _ _ _ _ _ ciZ [] [] (.return yV)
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
    refine .cases _ _ _ _ _ ciS [vn] [] (.let dN (.let dR (.let dS (.return sV))))
      (fun _ => bindParams [] (declParams addSrc) [.ctor ciS [vn] [], vy])
      (fun _ => BfS [.ctor ciS [vn] [], vy])
      hex hρx src_tags rfl (srcS_frag hex hey hen her hes hρx hρy hfy hn hB hspec) ?_
    intro j hj
    rcases j with _ | _ | j
    · exact srcZ_frag hey hρy hfy
    · exact srcS_frag hex hey hen her hes hρx hρy hfy hn hB hspec
    · have : j + 1 + 1 < 2 := hj
      omega

/-- `add` after the borrowed pass, in the form `rcDeclB_eq` gives. -/
def fdP : Decl .impure :=
  { addSrc with value := .code (altTailB CB (selT [false, true] (declParams addSrc)) bodySrc) }

theorem hd_P : PgP.decl? addN = some fdP := by
  rw [show PgP.decl? addN = some (RCB.rcDeclB PS SB addSrc true false) from rfl,
    rcDeclB_eq rfl hC add_nodup sb_add rfl]
  rfl

theorem self_P : hasSelfTail fdP.name (altTailB CB (selT [false, true] (declParams addSrc)) bodySrc) = false := by
  decide +kernel

/-- **The knot's hypothesis for the borrowed pass's output, from the pass**: `rcDeclB_hF` with the
    source judgment `addP_hS`. -/
theorem addP_hF : ∀ c : Veir.CallOracle, CallSpecCB R PgP c addN [false, true] BfS addPre →
    ∀ (Tx : List Nat) (vs : List IVal), vs.length = addSrc.params.size →
      (∀ v ∈ vs, IVal.FirstClass v) → addPre vs → ∀ k,
      RCFragY R PgP c Tx (selF [false, true] (declParams addSrc)) (paramEnv addSrc [.obj, .obj] k)
        (bindParams [] (declParams addSrc) vs) (selT [false, true] (declParams addSrc)) [] (BfS vs)
        (altTailB CB (selT [false, true] (declParams addSrc)) bodySrc) :=
  rcDeclB_hF (P := PS) (S := SB) (Pg := PgP) (f := addN) (d := addSrc) (b := bodySrc) rfl (by simp)
    add_nodup hC sb_add rfl hfv addP_hS

-- `compileDecl` emits a function for the pass's output.
#guard match PureVeir.Compiler.compileDecl PgP {} (RCB.rcDeclB PS SB addSrc true false) false with
  | .ok _ => true
  | .error _ => false

open Veir in
/-- **The borrowed pass's output for `add` satisfies its specification with flags `[false, true]`
    at every level of the knot**, with the knot's hypothesis derived from the pass (`addP_hF`),
    every other hypothesis proved except the success of `compileDecl` (`hc`; checked above). -/
theorem callSpecCBY_knot_addP [OvfRt] {T : MTy → TypeAttr} {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) {sg16 : IntegerType.Signedness}
    (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩) {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    {N : Bool} {ms ms' : PureVeir.Compiler.ModState} {fn : MFunc}
    (hc : PureVeir.Compiler.compileDecl PgP ms fdP N = .ok (fn, ms')) (fuel : Nat) :
    ∀ n, CallSpecCB R PgP (knotRC T fi [(sym (mangle (nameStr addN)), fuel, fn)] n) addN
      [false, true] BfS addPre :=
  callSpecCBY_knot hT8 hT hT16 hTp fi (f := addN) (fd := fdP) (fuel := fuel) hd_P rfl (tys := [.obj, .obj])
    rfl (by simp) rfl self_P add_nodup hc _ (by simp) addB_syms.1 addB_syms.2.1 addB_syms.2.2.1
    addB_syms.2.2.2 rfl addP_hF

end PureVeirTest.RCBorrowPassEx
