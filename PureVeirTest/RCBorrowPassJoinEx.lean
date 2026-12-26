import PureVeirTest.RCBorrowAdd
import PureVeir.Proof.RCBorrowPassJoin2

/-!
# A join point reading a borrowed parameter, from the borrowed pass

`g x y := jp j z := (cases x | z => return z | s => let w := s z; return w); jmp j y` on unary
naturals, in a program whose entry `main` calls `g`. Borrow inference (`RCB.inferBorrow … false`)
makes `x` borrowed (only cased on, inside the join point's body) and `y` owned (a `jmp` argument):
`sg_g`. The pass (`RCB.rcDeclB … true false`) inserts no `inc` or `dec`, only the counted header
of `w` (`#guard`, printed form): `y`'s reference moves to the join point's parameter, the join
point's body consumes it (returned or stored in `w`), and `x` is never decremented.

The join point's body reads the borrowed parameter `x` after the jump, so the derivation needs the
J-Y fragment's premises: at the `jmp`, `x` is a variable of the join point's defining environment;
the join point's parameter `z` is not borrowed. `gP_hS`: the source judgment `SrcLJB` for every
input whose first argument is a constructor of the unary naturals (budget 3); `gP_hF`: the knot's
hypothesis from the pass (`rcDeclB_hFJ`); `callSpecCBY_knotJ_gP`: the compiled pass output meets
its specification with flags `[false, true]` at every level of the knot (`callSpecCBY_knotJ`), every
hypothesis proved except the success of `compileDecl` (checked by `#guard`).
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof
open PureVeirTest.RCBorrowAdd

namespace PureVeirTest.RCBorrowPassJoinEx

def jV : FVarId := ⟨Name.mkNum `_rcbpj 1⟩
def zV : FVarId := ⟨Name.mkNum `_rcbpj 2⟩
def wV : FVarId := ⟨Name.mkNum `_rcbpj 3⟩
def gzM : FVarId := ⟨Name.mkNum `_rcbpj 4⟩
def goM : FVarId := ⟨Name.mkNum `_rcbpj 5⟩
def gmM : FVarId := ⟨Name.mkNum `_rcbpj 6⟩

def pZ : Param .impure := { fvarId := zV, binderName := `z, type := tobj, borrow := false }
def dW : LetDecl .impure := { fvarId := wV, binderName := `w, type := tobj, value := .ctor ciS #[.fvar zV] }

/-- The join point's body: `cases x | z => return z | s => let w := s z; return w`. -/
def jpBody : Code .impure :=
  .cases (.mk `tobj tobj xV #[.ctorAlt ciZ (.return zV) rfl, .ctorAlt ciS (.let dW (.return wV)) rfl])

def jpD : FunDecl .impure := .mk jV `j #[pZ] tobj jpBody

theorem jp_fv : jpD.fvarId = jV := rfl
theorem jp_params : jpParams jpD = [zV] := rfl
theorem jp_ps : jpD.params = #[pZ] := rfl

/-- `g` before the pass. -/
def gBody : Code .impure := .jp jpD (.jmp jV #[.fvar yV])

def gN : Name := `RCBorrowPassJoinEx.g
def gMainN : Name := `RCBorrowPassJoinEx.main

def gSrc : Decl .impure :=
  { name := gN, levelParams := [], type := tobj, params := #[pX, pY], value := .code gBody,
    inlineAttr? := none }

/-- `main := g (s z) z`. -/
def gMain : Decl .impure :=
  { name := gMainN, levelParams := [], type := tobj, params := #[], inlineAttr? := none,
    value := .code (.let { fvarId := gzM, binderName := `z, type := tobj, value := .ctor ciZ #[] }
      (.let { fvarId := goM, binderName := `o, type := tobj, value := .ctor ciS #[.fvar gzM] }
        (.let { fvarId := gmM, binderName := `m, type := tobj, value := .fap gN #[.fvar goM, .fvar gzM] }
          (.return gmM)))) }

def gPS : IProg := IProg.ofDecls [gMain, gSrc]

/-- The inferred signature (projections incremented, `projB := false`). -/
def gSG : RCB.Sig := RCB.inferBorrow gPS [gMainN] false

/-- **`x` borrowed, `y` owned.** -/
theorem sg_g : gSG.flags gN = some [false, true] := by decide +kernel

/-- A printed form of code with join points. -/
partial def showJB : Code .impure → String
  | .jp d k => s!"jp {d.fvarId.name} {d.params.toList.map fun p => toString p.fvarId.name} := " ++
      showJB d.value ++ "; " ++ showJB k
  | .jmp j as => s!"jmp {j.name} {as.toList.map fun (a : Arg .impure) => match a with
      | Arg.fvar x => toString x.name | _ => "?"}"
  | .let d k => s!"let {d.fvarId.name}; " ++ showJB k
  | .cases cs => s!"cases {cs.discr.name} [" ++
      ", ".intercalate (cs.alts.toList.map fun a => showJB a.getCode) ++ "]"
  | .return x => s!"return {x.name}"
  | .inc x n cc pp k _ => (if !cc && pp then s!"init {x.name}; " else s!"inc {x.name} {n}; ") ++ showJB k
  | .dec x n _ _ _ k _ => s!"dec {x.name} {n}; " ++ showJB k
  | _ => "?"

-- The pass's output (printed): no `inc`/`dec`, the counted header's `init` after the constructor.
#guard match (RCB.rcDeclB gPS gSG gSrc true false).value with
  | .code b => showJB b == "jp _rcbpj.1 [_rcbpj.2] := cases _rcbadd.1 [return _rcbpj.2, " ++
      "let _rcbpj.3; init _rcbpj.3; return _rcbpj.3]; jmp _rcbpj.1 [_rcbadd.2]"
  | _ => false

/-- The program after the borrowed pass. -/
def gPg : IProg := RCB.rcProgB gPS gSG true false

/-- The pass's context for `g`. -/
def CG : RCB.CtxB := RCB.declCtxB gPS gSG gSrc true false

theorem cg_params_obj : ((declParams gSrc).all fun z => (RC.declCtx gPS gSrc true).isObj z) = true := by
  decide +kernel
theorem cg_obj_z : CG.isObj zV = true := by decide +kernel
theorem cg_obj_w : CG.isObj wV = true := by decide +kernel
theorem cg_bor_beq : (CG.bor == [xV]) = true := by decide +kernel
theorem cg_bor : CG.bor = [xV] := beq_iff_eq.1 cg_bor_beq
theorem cg_live : ((RC.live CG.toCtx gBody).all fun z => (declParams gSrc).contains z) = true := by
  decide +kernel
theorem cg_live_jp : ((RC.live CG.toCtx jpBody).all fun z =>
    (jpParams jpD).contains z || (RC.live CG.toCtx gBody).contains z) = true := by
  decide +kernel

theorem hCg : ∀ z ∈ declParams gSrc, (RC.declCtx gPS gSrc true).isObj z = true :=
  List.all_eq_true.1 cg_params_obj

theorem hfvg : ∀ z ∈ RC.live CG.toCtx gBody, z ∈ declParams gSrc := fun z hz =>
  List.contains_iff_mem.1 (List.all_eq_true.1 cg_live z hz)

theorem hlvg : ∀ z ∈ RC.live CG.toCtx jpD.value, z ∉ jpParams jpD →
    z ∈ RC.live CG.toCtx (.jp jpD (.jmp jV #[.fvar yV])) := by
  intro z hz hzp
  have h := List.all_eq_true.1 cg_live_jp z hz
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · exact absurd (List.contains_iff_mem.1 h) hzp
  · exact List.contains_iff_mem.1 h

theorem g_nodup : (declParams gSrc).Nodup := addB_nodup

theorem ne_jx : (jV == xV) = false := by decide
theorem ne_jy : (jV == yV) = false := by decide
theorem ne_zx : (zV == xV) = false := by decide
theorem ne_xw : (xV == wV) = false := by decide
theorem ne_yw : (yV == wV) = false := by decide
theorem ne_zw : (zV == wV) = false := by decide

theorem z_not_bor : zV ∉ CG.bor := by rw [cg_bor]; simpa using ne_zx
theorem w_not_bor : wV ∉ CG.bor := by rw [cg_bor]; simpa using (show (wV == xV) = false by decide)

/-- The precondition: the first argument is a constructor of the unary naturals. -/
def gPre (vs : List IVal) : Prop :=
  ∃ vx vy, vs = [vx, vy] ∧ (vx = .ctor ciZ [] [] ∨ ∃ u, vx = .ctor ciS [u] [])

/-- The join point's specification. -/
def jpPre (vs : List IVal) : Prop := ∃ v, vs = [v] ∧ IVal.FirstClass v

variable {R : RtCtx} [NoKinds R]

/-- The join point's body under the context of the pass, in every environment that has `x` (an
    object bound to a constructor of the unary naturals) and `z` (an object with a first-class
    value), and not `w`; budget 2. -/
theorem jpBody_src {c : Veir.CallOracle} {Js : List JpC} {env : PureVeir.Compiler.Env} {ρ : IEnv}
    {qx qz : String} {vx vz : IVal} (hx : env.vars[xV]? = some (qx, .obj))
    (hz : env.vars[zV]? = some (qz, .obj)) (hw0 : env.vars[wV]? = none)
    (hvx : ρ.find? xV = some vx) (hvz : ρ.find? zV = some vz) (hfz : IVal.FirstClass vz)
    (hxn : vx = .ctor ciZ [] [] ∨ ∃ u, vx = .ctor ciS [u] []) :
    SrcLJB R gPg c CG Js env ρ 2 jpBody := by
  have hZ : SrcLJB R gPg c CG [] env ρ 2 (.return zV) :=
    .ret CG [] env ρ 2 zV qz vz hz hvz hfz fun h => absurd h z_not_bor
  have hS : ∀ Js : List JpC, SrcLJB R gPg c CG Js env ρ 2 (.let dW (.return wV)) := fun Js =>
    .ctor CG Js env ρ [zV] 2 dW _ ciS #[.fvar zV] [vz] rfl rfl rfl (.cons ⟨hvz, hfz⟩ .nil)
      (fun z hz' => by simp only [List.mem_singleton] at hz'; subst hz'; exact ⟨qz, hz⟩)
      rfl (by decide) (by decide) (by decide) rfl rfl hw0 cg_obj_w (by decide) fun r =>
      .ret CG Js _ _ _ wV r (.ctor ciS [vz] []) (by simp [ctorEnv, dW])
        (by simp [IEnv.find?_cons, dW]) trivial fun h => absurd h w_not_bor
  have htags : ∀ (j k : Nat),
      ((#[.ctorAlt ciZ (.return zV) rfl, .ctorAlt ciS (.let dW (.return wV)) rfl] :
        Array (Alt .impure))[j]?.bind ctorTag?) = some k → k < 2 ^ 64 := by
    intro j k h
    rcases j with _ | _ | j
    · simp [ctorTag?, ciZ] at h; omega
    · simp [ctorTag?, ciS] at h; omega
    · simp at h
  have halts : ∀ (j : Nat) (h : j < 2), SrcLJB R gPg c CG [] env ρ 2
      ((#[.ctorAlt ciZ (.return zV) rfl, .ctorAlt ciS (.let dW (.return wV)) rfl] :
        Array (Alt .impure))[j]'h).getCode := by
    intro j hj
    rcases j with _ | _ | j
    · exact hZ
    · exact hS []
    · omega
  rcases hxn with rfl | ⟨u, rfl⟩
  · refine .cases CG Js env ρ 2 _ qx ciZ [] [] (.return zV) (fun _ => ρ) (fun _ => 2) (fun _ => [])
      hx hvx htags rfl ?_ (fun j hj _ => halts j hj)
    exact .ret CG Js env ρ 2 zV qz vz hz hvz hfz fun h => absurd h z_not_bor
  · exact .cases CG Js env ρ 2 _ qx ciS [u] [] (.let dW (.return wV)) (fun _ => ρ) (fun _ => 2)
      (fun _ => []) hx hvx htags rfl (hS Js) (fun j hj _ => halts j hj)

/-- **The source judgment for `g`**, for every input whose first argument is a constructor of the
    unary naturals, budget 3 (the `jmp`'s argument and the join point's body). -/
theorem gP_hS : ∀ c : Veir.CallOracle, CallSpecCB R gPg c gN [false, true] (fun _ => 3) gPre →
    ∀ (vs : List IVal), vs.length = gSrc.params.size → (∀ v ∈ vs, IVal.FirstClass v) →
      gPre vs → ∀ k, SrcLJB R gPg c CG [] (paramEnv gSrc [.obj, .obj] k)
        (bindParams [] (declParams gSrc) vs) 3 gBody := by
  intro c _ vs _ hfc hpre k
  obtain ⟨vx, vy, rfl, hxn⟩ := hpre
  have hfy : IVal.FirstClass vy := hfc vy (by simp)
  have hM : (paramEnv gSrc [.obj, .obj] k).vars =
      ((∅ : Std.HashMap FVarId (String × RTy)).insert xV (nm "x" k, .obj)).insert yV
        (nm "x" (k + 1), .obj) := rfl
  have hex : (paramEnv gSrc [.obj, .obj] k).vars[xV]? = some (nm "x" k, .obj) := by
    rw [hM, Std.HashMap.getElem?_insert, Std.HashMap.getElem?_insert, ne_yx]; simp
  have hey : (paramEnv gSrc [.obj, .obj] k).vars[yV]? = some (nm "x" (k + 1), .obj) := by
    rw [hM, Std.HashMap.getElem?_insert]; simp
  have hρx : IEnv.find? (bindParams [] (declParams gSrc) [vx, vy]) xV = some vx := by
    simp [bindParams, declParams, gSrc, pX, pY, IEnv.find?_cons, ne_yx]
  have hρy : IEnv.find? (bindParams [] (declParams gSrc) [vx, vy]) yV = some vy := by
    simp [bindParams, declParams, gSrc, pX, pY, IEnv.find?_cons]
  -- the variables of the λpure environment are the parameters
  have hdom : ∀ x v, IEnv.find? (bindParams [] (declParams gSrc) [vx, vy]) x = some v →
      x = yV ∨ x = xV := by
    intro x v h
    simp only [bindParams, declParams, gSrc, List.map, List.zip, List.zipWith,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      List.append_nil, pX, pY] at h
    rw [IEnv.find?_cons] at h
    split at h
    · rename_i h1; exact .inl (beq_iff_eq.1 h1).symm
    · rw [IEnv.find?_cons] at h
      split at h
      · rename_i h1; exact .inr (beq_iff_eq.1 h1).symm
      · simp [IEnv.find?] at h
  refine .jp CG [] _ _ 3 jpD _ [.obj] (fun _ => 2) jpPre rfl (by simp) (by rw [jp_params]; simp)
    (fun p hp => by rw [jp_params, List.mem_singleton] at hp; subst hp; exact cg_obj_z)
    ⟨[.ctor ciZ [] []], _, rfl, trivial⟩
    (fun p hp => by rw [jp_params, List.mem_singleton] at hp; subst hp; exact z_not_bor) hlvg ?_ ?_
  · -- the continuation: `jmp j y`
    intro own body l hownd hownE _ hownB
    refine .jmp _ _ _ _ 3 _ jV #[.fvar yV] [yV] [vy] [.obj] List.mem_cons_self (by simp [jp_fv])
      (by simp) rfl rfl (fun x hx => by simp at hx; subst hx; exact ⟨_, hey⟩) (.cons ⟨?_, hfy⟩ .nil)
      (by simp [IEnv.find?_cons, jp_fv]) rfl ⟨vy, rfl, hfy⟩ (by simp) (fun z q t h => h)
      (fun z hz => hownE z hz) (fun x v hx _ => ⟨?_, ?_⟩) (by simp [RC.Ctx.jpFV, jp_fv])
      (fun b hb => by
        simp [RC.Ctx.jpObj, jp_fv, jp_ps, pZ] at hb; rw [hb]; exact cg_obj_z) hownd hownB
      (fun y hy => by rw [cg_bor] at hy; simp only [List.mem_singleton] at hy; subst hy; exact ⟨_, hex⟩)
    · rw [IEnv.find?_cons, jp_fv, ne_jy]; exact hρy
    · have hxj : (jV == x) = false := by
        rcases hdom x v hx with rfl | rfl
        · exact ne_jy
        · exact ne_jx
      rw [IEnv.find?_cons, jp_fv, hxj]; exact hx
    · rcases hdom x v hx with rfl | rfl
      · exact ⟨_, hey⟩
      · exact ⟨_, hex⟩
  · -- the join point's body
    intro names vs hn hpv
    obtain ⟨v, rfl, hfv⟩ := hpv
    have hn1 : names.length = 1 := hn
    obtain ⟨n0, rfl⟩ : ∃ n0, names = [n0] := by
      rcases names with _ | ⟨n0, _ | ⟨n1, names⟩⟩
      · simp at hn1
      · exact ⟨n0, rfl⟩
      · simp at hn1
    have hV : (foldVars (jpD.params.toList.zip ([n0].zip [.obj]))
        (paramEnv gSrc [.obj, .obj] k).vars) =
        (paramEnv gSrc [.obj, .obj] k).vars.insert zV (n0, .obj) := rfl
    refine jpBody_src (qx := nm "x" k) (qz := n0) (vx := vx) (vz := v) ?_ ?_ ?_ ?_ ?_ hfv hxn
    · show (foldVars _ _)[xV]? = _
      rw [hV, Std.HashMap.getElem?_insert, ne_zx]; simpa using hex
    · show (foldVars _ _)[zV]? = _
      rw [hV, Std.HashMap.getElem?_insert]; simp
    · show (foldVars _ _)[wV]? = _
      rw [hV, hM]; simp [ne_zw, ne_yw, ne_xw]
    · rw [jp_params]; simpa [bindParams, IEnv.find?_cons, ne_zx] using hρx
    · rw [jp_params]; simp [bindParams, IEnv.find?_cons]

/-- `g` after the borrowed pass, in the form `rcDeclB_eq` gives. -/
def fdG : Decl .impure :=
  { gSrc with value := .code (altTailB CG (selT [false, true] (declParams gSrc)) gBody) }

theorem hd_G : gPg.decl? gN = some fdG := by
  rw [show gPg.decl? gN = some (RCB.rcDeclB gPS gSG gSrc true false) from rfl,
    rcDeclB_eq rfl hCg g_nodup sg_g rfl]
  rfl

theorem self_G : hasSelfTail fdG.name (altTailB CG (selT [false, true] (declParams gSrc)) gBody) = false := by
  decide +kernel

/-- **The knot's hypothesis for `g` from the pass** (`rcDeclB_hFJ` with `gP_hS`). -/
theorem gP_hF : ∀ c : Veir.CallOracle, CallSpecCB R gPg c gN [false, true] (fun _ => 3) gPre →
    ∀ (Tx : List Nat) (vs : List IVal), vs.length = gSrc.params.size →
      (∀ v ∈ vs, IVal.FirstClass v) → gPre vs → ∀ k,
      RCFragJY R gPg c Tx (selF [false, true] (declParams gSrc)) [] (paramEnv gSrc [.obj, .obj] k)
        (bindParams [] (declParams gSrc) vs) (selT [false, true] (declParams gSrc)) [] 3
        (altTailB CG (selT [false, true] (declParams gSrc)) gBody) :=
  rcDeclB_hFJ (P := gPS) (S := gSG) (Pg := gPg) (f := gN) (d := gSrc) (b := gBody) rfl (by simp)
    g_nodup hCg sg_g rfl hfvg gP_hS

theorem g_syms : sym (mangle (nameStr gN)) ≠ sym "pg_inc" ∧
    sym (mangle (nameStr gN)) ≠ sym "pg_dec" ∧ sym (mangle (nameStr gN)) ≠ sym "pg_free" ∧
    sym (mangle (nameStr gN)) ≠ sym "pg_alloc" := by
  have e : mangle (nameStr gN) = "RCBorrowPassJoinEx.g" := by decide +kernel
  rw [e]
  exact ⟨sym_ne (by decide), sym_ne (by decide), sym_ne (by decide), sym_ne (by decide)⟩

-- `compileDecl` emits a function for the pass's output.
#guard match PureVeir.Compiler.compileDecl gPg {} fdG false with
  | .ok _ => true
  | .error _ => false

open Veir in
/-- **The borrowed pass's output for `g` (a join point whose body reads the borrowed parameter)
    satisfies its specification with flags `[false, true]` at every level of the knot**, with the
    knot's hypothesis derived from the pass (`gP_hF`), every other hypothesis proved except the
    success of `compileDecl` (`hc`; checked above). -/
theorem callSpecCBY_knotJ_gP [OvfRt] {T : MTy → TypeAttr} {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    {N : Bool} {ms ms' : PureVeir.Compiler.ModState} {fn : MFunc}
    (hc : PureVeir.Compiler.compileDecl gPg ms fdG N = .ok (fn, ms')) (hN : N = false) (fuel : Nat) :
    ∀ n, CallSpecCB R gPg (knotRC T fi [(sym (mangle (nameStr gN)), fuel, fn)] n) gN
      [false, true] (fun _ => 3) gPre :=
  callSpecCBY_knotJ hT8 hT hT16 hT64 hTp fi (f := gN) (fd := fdG) (fuel := fuel) hd_G rfl
    (tys := [.obj, .obj]) rfl (by simp) rfl self_G g_nodup hc hN _ (by simp) g_syms.1 g_syms.2.1
    g_syms.2.2.1 g_syms.2.2.2 rfl gP_hF

end PureVeirTest.RCBorrowPassJoinEx
