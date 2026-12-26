import PureVeir
import PureVeirTest.RCJoinEx

/-!
# Recursion with a join point, from the pass, through the knot

`g x := jp j z := return z; cases x | z => jmp j x | s => let n := x.0; let r := g n; jmp j r`
(a recursive call inside an alternative, its result passed to the join point). The pass with
counted headers gives `… | s => let n := x.0; inc n; dec x; let r := g n; jmp j r`.
`gSrc_hS`: the source has the source judgment `SrcLJ` under `g`'s own specification (budget
`3 · lnDepth x + 1`, precondition: `x` a unary natural); the alternative that is not taken is
derived under a join-point specification of its own environment (the `Jss` of the `cases` rule).
`gS_hF` (`rcDecl_hFJ`) and **`callSpecC_knotJ_g`**: the compiled pass output satisfies its
specification at every level of the knot.
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof
open PureVeirTest.RCKnotAdd PureVeirTest.RCJoinEx

namespace PureVeirTest.RCKnotJEx

def xG : FVarId := ⟨Name.mkNum `_uniq 970⟩
def zG : FVarId := ⟨Name.mkNum `_uniq 971⟩
def jG : FVarId := ⟨Name.mkNum `_uniq 972⟩
def nG : FVarId := ⟨Name.mkNum `_uniq 973⟩
def rG : FVarId := ⟨Name.mkNum `_uniq 974⟩

def gN : Name := `PureVeirTest.RCKnotJEx.g

def jpG : FunDecl .impure :=
  .mk jG `j #[{ fvarId := zG, binderName := `z, type := .const `tobj [], borrow := false }]
    (.const `tobj []) (.return zG)

def dNg : LetDecl .impure :=
  { fvarId := nG, binderName := `n, type := .const `tobj [], value := .oproj 0 xG }
def dRg : LetDecl .impure :=
  { fvarId := rG, binderName := `r, type := .const `tobj [], value := .fap gN #[.fvar nG] }

def altZs : Code .impure := .jmp jG #[.fvar xG]
def altSs : Code .impure := .let dNg (.let dRg (.jmp jG #[.fvar rG]))

def csG : Cases .impure := .mk `tobj (.const `tobj []) xG #[.ctorAlt ciZ altZs rfl, .ctorAlt ciS altSs rfl]

def bodySrc : Code .impure := .jp jpG (.cases csG)

def gSrc : Decl .impure :=
  { name := gN, levelParams := [], type := .const `tobj [],
    params := #[{ fvarId := xG, binderName := `x, type := .const `tobj [], borrow := false }],
    value := .code bodySrc, inlineAttr? := none }

def PG : IProg := IProg.ofDecls [gSrc]
def CG : RC.Ctx := RC.declCtx PG gSrc true
def PgG : IProg := RC.rcProg PG true

theorem cg_params_obj : ((declParams gSrc).all fun z => CG.isObj z) = true := by decide +kernel
theorem cg_obj : ([zG, nG, rG].all fun z => CG.isObj z) = true := by decide +kernel
theorem cg_params_g : CG.params gN = some [true] := by decide +kernel
theorem cg_live : ((RC.live CG bodySrc).all fun z => (declParams gSrc).contains z) = true := by
  decide +kernel

theorem cg_obj_z : CG.isObj zG = true := List.all_eq_true.1 cg_obj zG (by simp)
theorem cg_obj_n : CG.isObj nG = true := List.all_eq_true.1 cg_obj nG (by simp)
theorem cg_obj_r : CG.isObj rG = true := List.all_eq_true.1 cg_obj rG (by simp)

theorem hC : ∀ z ∈ declParams gSrc, CG.isObj z = true := List.all_eq_true.1 cg_params_obj
theorem hfv : ∀ z ∈ RC.live CG bodySrc, z ∈ declParams gSrc := fun z hz =>
  List.contains_iff_mem.1 (List.all_eq_true.1 cg_live z hz)

theorem ne_xn : (xG == nG) = false := by decide
theorem ne_xr : (xG == rG) = false := by decide
theorem ne_nr : (nG == rG) = false := by decide
theorem ne_jx : (jG == xG) = false := by decide
theorem ne_nx : (nG == xG) = false := by decide
theorem ne_rx : (rG == xG) = false := by decide
theorem ne_rn : (rG == nG) = false := by decide
theorem ne_jn : (jG == nG) = false := by decide
theorem ne_jr : (jG == rG) = false := by decide
theorem ne_rj : (rG == jG) = false := by decide
theorem ne_nj : (nG == jG) = false := by decide

/-- The budget: three units per level and one. -/
def BfG : List IVal → Nat
  | [x] => 3 * lnDepth x + 1
  | _ => 0

def PreG (vs : List IVal) : Prop := ∃ x, vs = [x] ∧ IsLN x

theorem sig_g : SigT PgG gN (RC.rcDecl PG gSrc true) [.obj] .obj := ⟨rfl, ⟨_, rfl⟩, rfl, rfl⟩

variable {R : RtCtx} [NoKinds R] {c : Veir.CallOracle}

/-- The pass's context inside the join point. -/
abbrev CK (own : List FVarId) : RC.Ctx :=
  { CG with jps := (jG, jpG.params.toList.map (fun p => CG.isObj p.fvarId), own) :: CG.jps }

/-- The join point's specification, for the definition's λpure environment `ρd`. -/
def sG (env : PureVeir.Compiler.Env) (ρd : IEnv) (l : String) (body : Code .impure)
    (own : List FVarId) : JpC :=
  ⟨jG, l, env, ρd, jpParams jpG, body, own, fun _ => 0, jpPre⟩

theorem ck_fv (own : List FVarId) : (CK own).jpFV jG = own := by
  unfold RC.Ctx.jpFV; simp

theorem ck_obj (own : List FVarId) : ∀ b ∈ (CK own).jpObj jG, b = true := by
  intro b hb
  have e : jpG.params.toList = [{ fvarId := zG, binderName := `z, type := .const `tobj [], borrow := false }] := rfl
  simp only [RC.Ctx.jpObj, List.find?_cons, beq_self_eq_true, Option.map_some, Option.getD_some,
    e, List.map_cons, List.map_nil, List.mem_singleton] at hb
  rw [hb]; exact cg_obj_z

/-- The environment of the definition (the parameter `x`). -/
abbrev envG (k : Nat) : PureVeir.Compiler.Env := paramEnv gSrc [.obj] k

theorem envG_vars (k : Nat) : (envG k).vars =
    (∅ : Std.HashMap FVarId (String × RTy)).insert xG (nm "x" k, .obj) := rfl

theorem envG_x (k : Nat) : (envG k).vars[xG]? = some (nm "x" k, .obj) := by
  rw [envG_vars]; simp

/-- A jump to `j` with an owned argument `a`. -/
theorem jmpG_frag {env env0 : PureVeir.Compiler.Env} {ρd ρ : IEnv} {l : String} {body : Code .impure}
    {own : List FVarId} {a : FVarId} {q : String} {va : IVal} {B : Nat} {Js : List JpC}
    (hs : sG env0 ρd l body own ∈ Js) (hjps : env.jps[jG]? = some (l, [.obj]))
    (henv : env.vars[a]? = some (q, .obj)) (hρa : ρ.find? a = some va) (hfa : IVal.FirstClass va)
    (hρj : ρ.find? jG = some (.jp ρd (jpParams jpG) body))
    (hsub : ∀ (z : FVarId) (q : String) (t : RTy), env0.vars[z]? = some (q, t) → env.vars[z]? = some (q, t))
    (hown : ∀ z ∈ own, ∃ q, env0.vars[z]? = some (q, .obj))
    (hρ' : ∀ x v, ρd.find? x = some v → IVal.FirstClass v →
      ρ.find? x = some v ∧ ∃ e, env0.vars[x]? = some e)
    (hownd : own.Nodup) (hB : 1 ≤ B) :
    SrcLJ R PgG c (CK own) Js env ρ B (.jmp jG #[.fvar a]) :=
  .jmp _ _ _ _ B (sG env0 ρd l body own) jG #[.fvar a] [a] [va] [.obj] hs hjps (by simp) rfl rfl
    (fun x hx => by simp at hx; subst hx; exact ⟨q, henv⟩) (.cons ⟨hρa, hfa⟩ .nil) hρj rfl
    ⟨va, rfl, hfa⟩ (by simp [sG]; omega) hsub hown hρ' (ck_fv own) (ck_obj own) hownd

/-- The `s` alternative, for the definition environment `[(x, s vn)]`, under `g`'s specification. -/
theorem altS_frag {k : Nat} {l : String} {body : Code .impure} {own : List FVarId} {vn : IVal}
    {B : Nat} (hn : IsLN vn) (hB : BfG [vn] + 3 ≤ B) (hspec : CallSpecC R PgG c gN 1 BfG PreG)
    (hownd : own.Nodup) (hownE : ∀ z ∈ own, InEnv (envG k) z) :
    SrcLJ R PgG c (CK own) [sG (envG k) [(xG, .ctor ciS [vn] [])] l body own]
      { envG k with jps := (envG k).jps.insert jG (l, [.obj]) }
      ((jG, .jp [(xG, .ctor ciS [vn] [])] (jpParams jpG) body) :: [(xG, .ctor ciS [vn] [])]) B altSs := by
  have hx : ({ envG k with jps := (envG k).jps.insert jG (l, [.obj]) } : PureVeir.Compiler.Env).vars[xG]?
      = some (nm "x" k, .obj) := envG_x k
  have hn0 : ({ envG k with jps := (envG k).jps.insert jG (l, [.obj]) } : PureVeir.Compiler.Env).vars[nG]?
      = none := by
    show (envG k).vars[nG]? = none
    rw [envG_vars]; simp [Std.HashMap.getElem?_insert, ne_xn]
  have hρx : IEnv.find? ((jG, .jp [(xG, .ctor ciS [vn] [])] (jpParams jpG) body) ::
      [(xG, .ctor ciS [vn] [])]) xG = some (.ctor ciS [vn] []) := by
    simp [IEnv.find?_cons, ne_jx]
  refine .oproj _ _ _ _ B dNg _ 0 xG _ ciS [vn] [] vn rfl rfl hx hρx (by decide) rfl hn.firstClass hn0 cg_obj_n
    (by omega) fun r => ?_
  have e1 : ({ { envG k with jps := (envG k).jps.insert jG (l, [.obj]) } with
      vars := (envG k).vars.insert dNg.fvarId (r, .obj) } : PureVeir.Compiler.Env).vars[nG]? =
      some (r, .obj) := by simp [dNg]
  have hr0 : ({ { envG k with jps := (envG k).jps.insert jG (l, [.obj]) } with
      vars := (envG k).vars.insert dNg.fvarId (r, .obj) } : PureVeir.Compiler.Env).vars[rG]? = none := by
    show ((envG k).vars.insert nG (r, .obj))[rG]? = none
    rw [envG_vars]; simp [Std.HashMap.getElem?_insert, ne_xr, ne_nr]
  have hρn : IEnv.find? ((dNg.fvarId, vn) :: (jG, .jp [(xG, .ctor ciS [vn] [])] (jpParams jpG) body) ::
      [(xG, .ctor ciS [vn] [])]) nG = some vn := by
    rw [IEnv.find?_cons]; simp [dNg]
  refine .call _ _ _ _ [nG] (B - 1) BfG PreG 1 dRg _ gN #[.fvar nG] [vn] (RC.rcDecl PG gSrc true) [.obj]
    [true] rfl rfl rfl (.cons ⟨hρn, hn.firstClass⟩ .nil)
    (fun z hz => by simp at hz; subst hz; exact ⟨r, e1⟩) sig_g (by simp) rfl cg_params_g (by simp)
    hspec ⟨vn, rfl, hn⟩ hr0 cg_obj_r (by simp [BfG] at hB ⊢; omega) fun r' w hw => ?_
  refine jmpG_frag (env0 := envG k) List.mem_cons_self (by simp) (q := r') (by simp [dRg])
    (by rw [IEnv.find?_cons]; simp [dRg]) hw ?_ ?_ ?_ ?_ hownd (by omega)
  · simp [IEnv.find?_cons, dRg, dNg, ne_rj, ne_nj]
  · intro z q t hz
    show (((envG k).vars.insert nG (r, .obj)).insert rG (r', .obj))[z]? = some (q, t)
    have hzx : z = xG := by
      rw [envG_vars] at hz
      refine Classical.byContradiction fun hne => ?_
      have : (xG == z) = false := beq_false_of_ne fun e => hne e.symm
      simp [Std.HashMap.getElem?_insert, this] at hz
    subst hzx
    simp [Std.HashMap.getElem?_insert, ne_nx, ne_rx, hz]
  · intro z hz; exact hownE z hz
  · intro x v hxv hfc
    simp only [IEnv.find?_cons] at hxv
    split at hxv
    · rename_i hb
      have hxx : x = xG := (beq_iff_eq.1 hb).symm
      subst hxx; cases hxv
      refine ⟨?_, _, envG_x k⟩
      simp [IEnv.find?_cons, dRg, dNg, ne_rx, ne_nx, ne_jx]
    · simp [IEnv.find?] at hxv

/-- The `z` alternative: `jmp j x`, for the definition environment `[(x, vx)]`. -/
theorem altZ_frag {k : Nat} {l : String} {body : Code .impure} {own : List FVarId} {vx : IVal}
    {B : Nat} (hfx : IVal.FirstClass vx) (hB : 1 ≤ B) (hownd : own.Nodup)
    (hownE : ∀ z ∈ own, InEnv (envG k) z) :
    SrcLJ R PgG c (CK own) [sG (envG k) [(xG, vx)] l body own]
      { envG k with jps := (envG k).jps.insert jG (l, [.obj]) }
      ((jG, .jp [(xG, vx)] (jpParams jpG) body) :: [(xG, vx)]) B altZs := by
  refine jmpG_frag (env0 := envG k) List.mem_cons_self (by simp) (envG_x k) ?_ hfx
    (by simp [IEnv.find?_cons]) (fun z q t h => h) (fun z hz => hownE z hz) ?_ hownd hB
  · simp [IEnv.find?_cons, ne_jx]
  · intro x v hxv hfc
    simp only [IEnv.find?_cons] at hxv
    split at hxv
    · rename_i hb
      have hxx : x = xG := (beq_iff_eq.1 hb).symm
      subst hxx; cases hxv
      exact ⟨by simp [IEnv.find?_cons, ne_jx], _, envG_x k⟩
    · simp [IEnv.find?] at hxv

theorem csG_tags : ∀ (j k : Nat), (csG.alts[j]?.bind ctorTag?) = some k → k < 2 ^ 64 := by
  intro j k h
  change ((#[.ctorAlt ciZ altZs rfl, .ctorAlt ciS altSs rfl] : Array (Alt .impure))[j]?.bind ctorTag?)
    = some k at h
  rcases j with _ | _ | j
  · simp [ctorTag?, ciZ] at h; omega
  · simp [ctorTag?, ciS] at h; omega
  · simp at h

theorem nodupX : (declParams gSrc).Nodup :=
  show [xG].Nodup from List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩

/-- **The source judgment for `g`** under its own specification, for every unary natural. -/
theorem gSrc_hS : ∀ c : Veir.CallOracle, CallSpecC R PgG c gN gSrc.params.size BfG PreG →
    ∀ (vs : List IVal), vs.length = gSrc.params.size → (∀ v ∈ vs, IVal.FirstClass v) → PreG vs →
    ∀ k, SrcLJ R PgG c CG [] (paramEnv gSrc [.obj] k) (bindParams [] (declParams gSrc) vs) (BfG vs)
      bodySrc := by
  intro c hspec vs _ _ hpre k
  obtain ⟨vx, rfl, hx⟩ := hpre
  have hρ : bindParams [] (declParams gSrc) [vx] = [(xG, vx)] := rfl
  rw [hρ]
  refine .jp CG [] _ _ _ jpG _ [.obj] (fun _ => 0) jpPre rfl (by simp)
    (show [zG].Nodup from List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩)
    (fun p hp => by
      have e : jpParams jpG = [zG] := rfl
      rw [e, List.mem_singleton] at hp; subst hp; exact cg_obj_z) ⟨[.erased], .erased, rfl, trivial⟩
    ?_ (fun own body l hownd hownE _ => ?_) (fun names vs hn hpre => ?_)
  · intro z hz hzp
    exfalso; apply hzp
    have e : RC.live CG jpG.value = [zG] := by
      show RC.fv _ (.return zG) = _; rw [RC.fv]
    rw [e, List.mem_singleton] at hz
    subst hz; exact List.mem_singleton_self _
  · have hxK : ({ envG k with jps := (envG k).jps.insert jG (l, [.obj]) } :
        PureVeir.Compiler.Env).vars[xG]? = some (nm "x" k, .obj) := envG_x k
    cases hx with
    | z =>
      refine .cases (CK own) [sG (envG k) [(xG, .ctor ciZ [] [])] l body own] _ _ _ csG _ ciZ [] [] altZs
        (fun j => if j = 1 then (jG, .jp [(xG, .ctor ciS [.ctor ciZ [] []] [])] (jpParams jpG) body) ::
            [(xG, .ctor ciS [.ctor ciZ [] []] [])]
          else (jG, .jp [(xG, .ctor ciZ [] [])] (jpParams jpG) body) :: [(xG, .ctor ciZ [] [])])
        (fun j => if j = 1 then BfG [.ctor ciS [.ctor ciZ [] []] []] else BfG [.ctor ciZ [] []])
        (fun j => if j = 1 then [sG (envG k) [(xG, .ctor ciS [.ctor ciZ [] []] [])] l body own]
          else [sG (envG k) [(xG, .ctor ciZ [] [])] l body own])
        hxK (by show IEnv.find? ((jG, _) :: _) xG = _; simp [IEnv.find?_cons, ne_jx]) csG_tags rfl
        (altZ_frag trivial (by simp [BfG]) hownd hownE) ?_
      intro j hj _
      rcases j with _ | _ | j
      · exact altZ_frag trivial (by simp [BfG]) hownd hownE
      · exact altS_frag IsLN.z (by simp [BfG, lnDepth]) hspec hownd hownE
      · have : j + 1 + 1 < 2 := hj
        omega
    | @s vn hn =>
      have hB : BfG [vn] + 3 ≤ BfG [.ctor ciS [vn] []] := by simp [BfG, lnDepth]; omega
      refine .cases (CK own) [sG (envG k) [(xG, .ctor ciS [vn] [])] l body own] _ _ _ csG _ ciS [vn] []
        altSs (fun _ => (jG, .jp [(xG, .ctor ciS [vn] [])] (jpParams jpG) body) :: [(xG, .ctor ciS [vn] [])])
        (fun _ => BfG [.ctor ciS [vn] []]) (fun _ => [sG (envG k) [(xG, .ctor ciS [vn] [])] l body own])
        hxK (by show IEnv.find? ((jG, _) :: _) xG = _; simp [IEnv.find?_cons, ne_jx]) csG_tags rfl (altS_frag hn hB hspec hownd hownE) ?_
      intro j hj _
      rcases j with _ | _ | j
      · exact altZ_frag trivial (by simp [BfG]) hownd hownE
      · exact altS_frag hn hB hspec hownd hownE
      · have : j + 1 + 1 < 2 := hj
        omega
  · obtain ⟨v, rfl, hv⟩ := hpre
    obtain ⟨n0, rfl⟩ : ∃ n0, names = [n0] := by
      match names, hn with
      | [n0], _ => exact ⟨n0, rfl⟩
    refine .ret _ _ _ _ 0 zG n0 v ?_ ?_ hv
    · show (((paramEnv gSrc [.obj] k).vars).insert zG (n0, .obj))[zG]? = some (n0, .obj)
      simp
    · show IEnv.find? ((zG, v) :: [(xG, vx)]) zG = some v
      rw [IEnv.find?_cons]; simp

/-- **The knot's hypothesis for `g`, from the pass.** -/
theorem gS_hF : ∀ c : Veir.CallOracle, CallSpecC R PgG c gN gSrc.params.size BfG PreG →
    ∀ (Tx : List Nat) (vs : List IVal), vs.length = gSrc.params.size →
      (∀ v ∈ vs, IVal.FirstClass v) → PreG vs → ∀ k,
      RCFragJ R PgG c Tx [] (paramEnv gSrc [.obj] k) (bindParams [] (declParams gSrc) vs)
        (declParams gSrc) [] (BfG vs) (altTail CG (declParams gSrc) bodySrc) :=
  rcDecl_hFJ (P := PG) (Pg := PgG) (f := gN) (d := gSrc) (b := bodySrc) rfl (by simp) nodupX hC hfv
    gSrc_hS

/-- The pass's output, in the form of `rcDecl_eq`. -/
def gdS : Decl .impure := { gSrc with value := .code (altTail CG (declParams gSrc) bodySrc) }

theorem hdG : PgG.decl? gN = some gdS := by
  rw [show PgG.decl? gN = some (RC.rcDecl PG gSrc true) from rfl, rcDecl_eq rfl hC]
  rfl

theorem gdS_self : hasSelfTail gdS.name (altTail CG (declParams gSrc) bodySrc) = false := by
  decide +kernel

theorem g_syms : sym (mangle (nameStr gN)) ≠ sym "pg_inc" ∧
    sym (mangle (nameStr gN)) ≠ sym "pg_dec" ∧ sym (mangle (nameStr gN)) ≠ sym "pg_free" ∧
    sym (mangle (nameStr gN)) ≠ sym "pg_alloc" := by
  have e : mangle (nameStr gN) = "PureVeirTest.RCKnotJEx.g" := by decide +kernel
  rw [e]
  exact ⟨sym_ne (by decide), sym_ne (by decide), sym_ne (by decide), sym_ne (by decide)⟩

-- `compileDecl` emits a function for the pass's output.
#guard match PureVeir.Compiler.compileDecl PgG {} (RC.rcDecl PG gSrc true) false with
  | .ok _ => true
  | .error _ => false

open Veir in
/-- **The pass's output for `g` (a join point and a recursive call) satisfies its specification
    at every level of the knot**, the knot's hypothesis derived from the pass (`gS_hF`), every
    other hypothesis proved except the success of `compileDecl` (`hc`; checked above). -/
theorem callSpecC_knotJ_g [OvfRt] {T : MTy → TypeAttr} {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    {N : Bool} {ms ms' : PureVeir.Compiler.ModState} {fn : MFunc}
    (hc : PureVeir.Compiler.compileDecl PgG ms gdS N = .ok (fn, ms')) (hN : N = false) (fuel : Nat) :
    ∀ n, CallSpecC R PgG (knotRC T fi [(sym (mangle (nameStr gN)), fuel, fn)] n) gN 1 BfG PreG :=
  callSpecC_knotJ hT8 hT hT16 hT64 hTp fi (f := gN) (fd := gdS) (fuel := fuel) hdG rfl (tys := [.obj]) rfl
    (by simp) rfl gdS_self nodupX hc hN _ (by simp) g_syms.1 g_syms.2.1 g_syms.2.2.1 g_syms.2.2.2 gS_hF

end PureVeirTest.RCKnotJEx
