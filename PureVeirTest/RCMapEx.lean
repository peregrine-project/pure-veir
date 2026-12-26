import PureVeir
import PureVeirTest.RCPapEx

/-!
# A higher-order `map` under the counted heap, from the pass, through the knot

`map f xs := cases xs | nil => return xs | cons => let h := xs.0; let t := xs.1; let h' := f h;
let t' := map f t; let c := cons h' t'; return c`: a closure application (`f h`, one
`pg_apply_1` call) and a recursive call with the closure as argument. The pass with counted
headers increments `f` before its first use (it is live after it), the fields after the
projections, decrements `xs` after them and in the `nil` alternative `f`.

`mapSrc_hS`: the source has the source judgment `SrcLJ` under `map`'s own specification and the
specification `ApplySpecC` of `pg_apply_1` for the closures `f` with `P f` (the known function,
`P` a parameter), budget `(A + 9) · length + 1` where `A` is the budget of one application;
`callSpecC_knot_map`: the pass's output for `map` satisfies its specification at every level of
the knot, under `ApplySpecC` at every level (`callSpecC_knotJA`, the knot with the derivation for
the knot's own levels).

`main xs := let f := pap k1 []; let r := map f xs; return r` with the known function
`k1 a := return a` (in the same program): `mainSrc_hS` (the rules `pap` and `call` under `map`'s
specification for the closures `pap k1 []`), `compileDecl_knot_main`: the compiled `main` at every
level of the knot, `map`'s specification from `callSpecC_knot_map`, under `ApplySpecC` for
`pap k1 []` at every level, for the runtime context `RM` (companion symbols `f._clo`, arities of
the program).
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof
open PureVeirTest.RCKnotAdd PureVeirTest.RCJoinEx

namespace PureVeirTest.RCMapEx

def fM : FVarId := ⟨Name.mkNum `_uniq 1200⟩
def xsM : FVarId := ⟨Name.mkNum `_uniq 1201⟩
def hM : FVarId := ⟨Name.mkNum `_uniq 1202⟩
def tM : FVarId := ⟨Name.mkNum `_uniq 1203⟩
def h2M : FVarId := ⟨Name.mkNum `_uniq 1204⟩
def t2M : FVarId := ⟨Name.mkNum `_uniq 1205⟩
def cM : FVarId := ⟨Name.mkNum `_uniq 1206⟩

def mapN : Name := `PureVeirTest.RCMapEx.map

def dH : LetDecl .impure := mkL hM (.oproj 0 xsM)
def dT : LetDecl .impure := mkL tM (.oproj 1 xsM)
def dA : LetDecl .impure := mkL h2M (.fvar fM #[.fvar hM])
def dR : LetDecl .impure := mkL t2M (.fap mapN #[.fvar fM, .fvar tM])
def dC : LetDecl .impure := mkL cM (.ctor ciCons #[.fvar h2M, .fvar t2M])

def altNil : Code .impure := .return xsM
def altCons : Code .impure := .let dH (.let dT (.let dA (.let dR (.let dC (.return cM)))))

def csM : Cases .impure :=
  .mk `tobj (.const `tobj []) xsM #[.ctorAlt ciNil altNil rfl, .ctorAlt ciCons altCons rfl]

def mapSrc : Decl .impure :=
  { name := mapN, levelParams := [], type := .const `tobj [],
    params := #[{ fvarId := fM, binderName := `f, type := .const `tobj [], borrow := false },
      { fvarId := xsM, binderName := `xs, type := .const `tobj [], borrow := false }],
    value := .code (.cases csM), inlineAttr? := none }

def aK1 : FVarId := ⟨Name.mkNum `_uniq 1210⟩
def k1N : Name := `PureVeirTest.RCMapEx.k1

/-- The known function: `k1 a := return a`. -/
def k1Src : Decl .impure :=
  { name := k1N, levelParams := [], type := .const `tobj [],
    params := #[{ fvarId := aK1, binderName := `a, type := .const `tobj [], borrow := false }],
    value := .code (.return aK1), inlineAttr? := none }

def xsK : FVarId := ⟨Name.mkNum `_uniq 1220⟩
def fK : FVarId := ⟨Name.mkNum `_uniq 1221⟩
def rK : FVarId := ⟨Name.mkNum `_uniq 1222⟩
def mainN : Name := `PureVeirTest.RCMapEx.main

def dF : LetDecl .impure := mkL fK (.pap k1N #[])
def dRm : LetDecl .impure := mkL rK (.fap mapN #[.fvar fK, .fvar xsK])

/-- `main xs := let f := pap k1 []; let r := map f xs; return r`. -/
def mainBody : Code .impure := .let dF (.let dRm (.return rK))

def mainSrc : Decl .impure :=
  { name := mainN, levelParams := [], type := .const `tobj [],
    params := #[{ fvarId := xsK, binderName := `xs, type := .const `tobj [], borrow := false }],
    value := .code mainBody, inlineAttr? := none }

def aK2 : FVarId := ⟨Name.mkNum `_uniq 1230⟩
def bK2 : FVarId := ⟨Name.mkNum `_uniq 1231⟩
def k2N : Name := `PureVeirTest.RCMapEx.k2

/-- A known function of two parameters: `k2 a b := return a`. -/
def k2Src : Decl .impure :=
  { name := k2N, levelParams := [], type := .const `tobj [],
    params := #[{ fvarId := aK2, binderName := `a, type := .const `tobj [], borrow := false },
      { fvarId := bK2, binderName := `b, type := .const `tobj [], borrow := false }],
    value := .code (.return aK2), inlineAttr? := none }

def yK2 : FVarId := ⟨Name.mkNum `_uniq 1240⟩
def xsK2 : FVarId := ⟨Name.mkNum `_uniq 1241⟩
def fK2 : FVarId := ⟨Name.mkNum `_uniq 1242⟩
def rK2 : FVarId := ⟨Name.mkNum `_uniq 1243⟩
def main2N : Name := `PureVeirTest.RCMapEx.main2

def dF2 : LetDecl .impure := mkL fK2 (.pap k2N #[.fvar yK2])
def dRm2 : LetDecl .impure := mkL rK2 (.fap mapN #[.fvar fK2, .fvar xsK2])

/-- `main2 y xs := let f := pap k2 [y]; let r := map f xs; return r`: a closure with one captured
    argument. -/
def main2Body : Code .impure := .let dF2 (.let dRm2 (.return rK2))

def main2Src : Decl .impure :=
  { name := main2N, levelParams := [], type := .const `tobj [],
    params := #[{ fvarId := yK2, binderName := `y, type := .const `tobj [], borrow := false },
      { fvarId := xsK2, binderName := `xs, type := .const `tobj [], borrow := false }],
    value := .code main2Body, inlineAttr? := none }

def PM : IProg := IProg.ofDecls [mapSrc, k1Src, mainSrc, k2Src, main2Src]
def CM : RC.Ctx := RC.declCtx PM mapSrc true
def PgM : IProg := RC.rcProg PM true

theorem cm_params_obj : ((declParams mapSrc).all fun z => CM.isObj z) = true := by decide +kernel
theorem cm_obj : ([hM, tM, h2M, t2M, cM].all fun z => CM.isObj z) = true := by decide +kernel
theorem cm_params_map : CM.params mapN = some [true, true] := by decide +kernel
theorem cm_live : ((RC.live CM (.cases csM)).all fun z => (declParams mapSrc).contains z) = true := by
  decide +kernel

theorem cm_obj_h : CM.isObj hM = true := List.all_eq_true.1 cm_obj hM (by simp)
theorem cm_obj_t : CM.isObj tM = true := List.all_eq_true.1 cm_obj tM (by simp)
theorem cm_obj_h2 : CM.isObj h2M = true := List.all_eq_true.1 cm_obj h2M (by simp)
theorem cm_obj_t2 : CM.isObj t2M = true := List.all_eq_true.1 cm_obj t2M (by simp)
theorem cm_obj_c : CM.isObj cM = true := List.all_eq_true.1 cm_obj cM (by simp)

theorem hCm : ∀ z ∈ declParams mapSrc, CM.isObj z = true := List.all_eq_true.1 cm_params_obj
theorem hfvm : ∀ z ∈ RC.live CM (.cases csM), z ∈ declParams mapSrc := fun z hz =>
  List.contains_iff_mem.1 (List.all_eq_true.1 cm_live z hz)

theorem nodupM : (declParams mapSrc).Nodup :=
  show [fM, xsM].Nodup from List.nodup_cons.2 ⟨fun h => by simp at h; exact absurd h (ne_of_beq_false (by decide : (fM == xsM) = false)),
    List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩⟩

theorem sig_map : SigT PgM mapN (RC.rcDecl PM mapSrc true) [.obj, .obj] .obj :=
  ⟨rfl, ⟨_, rfl⟩, rfl, rfl⟩

/-- The budget of `map` for a closure whose application costs `A`. -/
def BfM (A : Nat) : List IVal → Nat
  | [_, xs] => (A + 9) * listLen xs + 1
  | _ => 0

/-- The precondition of `map`: the closure has `P`, the list is a list. -/
def PreM (P : IVal → Prop) (vs : List IVal) : Prop :=
  ∃ f xs, vs = [f, xs] ∧ P f ∧ IVal.FirstClass f ∧ IsList xs

@[simp] theorem ne_fM_xsM : (fM == xsM) = false := by decide
@[simp] theorem ne_fM_hM : (fM == hM) = false := by decide
@[simp] theorem ne_fM_tM : (fM == tM) = false := by decide
@[simp] theorem ne_fM_h2M : (fM == h2M) = false := by decide
@[simp] theorem ne_fM_t2M : (fM == t2M) = false := by decide
@[simp] theorem ne_fM_cM : (fM == cM) = false := by decide
@[simp] theorem ne_xsM_fM : (xsM == fM) = false := by decide
@[simp] theorem ne_xsM_hM : (xsM == hM) = false := by decide
@[simp] theorem ne_xsM_tM : (xsM == tM) = false := by decide
@[simp] theorem ne_xsM_h2M : (xsM == h2M) = false := by decide
@[simp] theorem ne_xsM_t2M : (xsM == t2M) = false := by decide
@[simp] theorem ne_xsM_cM : (xsM == cM) = false := by decide
@[simp] theorem ne_hM_fM : (hM == fM) = false := by decide
@[simp] theorem ne_hM_xsM : (hM == xsM) = false := by decide
@[simp] theorem ne_hM_tM : (hM == tM) = false := by decide
@[simp] theorem ne_hM_h2M : (hM == h2M) = false := by decide
@[simp] theorem ne_hM_t2M : (hM == t2M) = false := by decide
@[simp] theorem ne_hM_cM : (hM == cM) = false := by decide
@[simp] theorem ne_tM_fM : (tM == fM) = false := by decide
@[simp] theorem ne_tM_xsM : (tM == xsM) = false := by decide
@[simp] theorem ne_tM_hM : (tM == hM) = false := by decide
@[simp] theorem ne_tM_h2M : (tM == h2M) = false := by decide
@[simp] theorem ne_tM_t2M : (tM == t2M) = false := by decide
@[simp] theorem ne_tM_cM : (tM == cM) = false := by decide
@[simp] theorem ne_h2M_fM : (h2M == fM) = false := by decide
@[simp] theorem ne_h2M_xsM : (h2M == xsM) = false := by decide
@[simp] theorem ne_h2M_hM : (h2M == hM) = false := by decide
@[simp] theorem ne_h2M_tM : (h2M == tM) = false := by decide
@[simp] theorem ne_h2M_t2M : (h2M == t2M) = false := by decide
@[simp] theorem ne_h2M_cM : (h2M == cM) = false := by decide
@[simp] theorem ne_t2M_fM : (t2M == fM) = false := by decide
@[simp] theorem ne_t2M_xsM : (t2M == xsM) = false := by decide
@[simp] theorem ne_t2M_hM : (t2M == hM) = false := by decide
@[simp] theorem ne_t2M_tM : (t2M == tM) = false := by decide
@[simp] theorem ne_t2M_h2M : (t2M == h2M) = false := by decide
@[simp] theorem ne_t2M_cM : (t2M == cM) = false := by decide
@[simp] theorem ne_cM_fM : (cM == fM) = false := by decide
@[simp] theorem ne_cM_xsM : (cM == xsM) = false := by decide
@[simp] theorem ne_cM_hM : (cM == hM) = false := by decide
@[simp] theorem ne_cM_tM : (cM == tM) = false := by decide
@[simp] theorem ne_cM_h2M : (cM == h2M) = false := by decide
@[simp] theorem ne_cM_t2M : (cM == t2M) = false := by decide

/-- The environment of the parameters. -/
def envM (k : Nat) : PureVeir.Compiler.Env := paramEnv mapSrc [.obj, .obj] k

theorem envM_vars (k : Nat) : (envM k).vars =
    ((∅ : Std.HashMap FVarId (String × RTy)).insert fM (nm "x" k, .obj)).insert xsM
      (nm "x" (k + 1), .obj) := rfl


/-- Lookups in the environments of the derivation. -/
macro "lk" : tactic => `(tactic| simp only [dH, dT, dA, dR, dC, mkL, envM_vars, ctorEnv,
  Std.HashMap.getElem?_insert, beq_self_eq_true, ite_true, Bool.false_eq_true, ite_false,
  Std.HashMap.getElem?_empty, ne_fM_xsM, ne_fM_hM, ne_fM_tM, ne_fM_h2M, ne_fM_t2M, ne_fM_cM, ne_xsM_fM, ne_xsM_hM, ne_xsM_tM, ne_xsM_h2M, ne_xsM_t2M, ne_xsM_cM, ne_hM_fM, ne_hM_xsM, ne_hM_tM, ne_hM_h2M, ne_hM_t2M, ne_hM_cM, ne_tM_fM, ne_tM_xsM, ne_tM_hM, ne_tM_h2M, ne_tM_t2M, ne_tM_cM, ne_h2M_fM, ne_h2M_xsM, ne_h2M_hM, ne_h2M_tM, ne_h2M_t2M, ne_h2M_cM, ne_t2M_fM, ne_t2M_xsM, ne_t2M_hM, ne_t2M_tM, ne_t2M_h2M, ne_t2M_cM, ne_cM_fM, ne_cM_xsM, ne_cM_hM, ne_cM_tM, ne_cM_h2M, ne_cM_t2M])

/-- The λpure environment of the parameters. -/
def ρM (vf vxs : IVal) : IEnv := bindParams [] (declParams mapSrc) [vf, vxs]

theorem ρM_eq (vf vxs : IVal) : ρM vf vxs = [(xsM, vxs), (fM, vf)] := rfl

variable {R : RtCtx} [NoKinds R] {c : Veir.CallOracle} {A : Nat} {P : IVal → Prop}

set_option maxHeartbeats 400000 in
/-- The `cons` alternative, for the λpure environment of a cons cell, under `map`'s specification
    and that of `pg_apply_1`. -/
theorem altCons_src {k : Nat} {vf vh vt : IVal} (hP : P vf) (hff : IVal.FirstClass vf)
    (hfh : IVal.FirstClass vh) (ht : IsList vt)
    (hspec : CallSpecC R PgM c mapN 2 (BfM A) (PreM P))
    (hA : ApplySpecC R PgM c (fun _ _ => A) (fun vc _ => P vc)) :
    SrcLJ R PgM c CM [] (envM k) (ρM vf (.ctor ciCons [vh, vt] []))
      (BfM A [vf, .ctor ciCons [vh, vt] []]) altCons := by
  have hB : BfM A [vf, .ctor ciCons [vh, vt] []] = (A + 9) * listLen vt + (A + 9) + 1 := by
    simp only [BfM, listLen, Nat.mul_succ]
  rw [hB]
  have hxs : (envM k).vars[xsM]? = some (nm "x" (k + 1), .obj) := by rw [envM_vars]; simp
  have hρxs : (ρM vf (.ctor ciCons [vh, vt] [])).find? xsM = some (.ctor ciCons [vh, vt] []) := by
    rw [ρM_eq]; simp [IEnv.find?_cons]
  refine .oproj CM [] _ _ _ dH _ 0 xsM _ ciCons [vh, vt] [] vh rfl rfl hxs hρxs (by decide) rfl hfh
    (by lk) cm_obj_h (by omega) fun r1 => ?_
  refine .oproj CM [] _ _ _ dT _ 1 xsM (nm "x" (k + 1)) ciCons [vh, vt] [] vt rfl rfl
    (by lk)
    (by simp [dH, mkL, IEnv.find?_cons, ρM_eq]) (by decide) rfl
    ht.firstClass (by lk)
    cm_obj_t (by omega) fun r2 => ?_
  refine .app CM [] _ _ _ (fun _ _ => A) (fun vc _ => P vc) ((A + 9) * listLen vt + 6) dA _ fM hM vf vh
    rfl rfl ⟨nm "x" k, by lk⟩
    ⟨r1, by lk⟩
    (by simp [dH, dT, mkL, IEnv.find?_cons, ρM_eq]) hff
    (by simp [dH, dT, mkL, IEnv.find?_cons, ρM_eq]) hfh hA hP
    (by lk) cm_obj_h2 (by omega)
    fun r3 w hw => ?_
  refine .call CM [] _ _ [fM, tM] ((A + 9) * listLen vt + 6) (BfM A) (PreM P) 3 dR _ mapN
    #[.fvar fM, .fvar tM] [vf, vt] (RC.rcDecl PM mapSrc true) [.obj, .obj] [true, true] rfl rfl rfl
    (.cons ⟨by simp [dH, dT, dA, mkL, IEnv.find?_cons, ρM_eq], hff⟩
      (.cons ⟨by simp [dH, dT, dA, mkL, IEnv.find?_cons], ht.firstClass⟩ .nil))
    (fun z hz => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact ⟨nm "x" k, by lk⟩
      · exact ⟨r2, by lk⟩)
    sig_map (by simp) rfl cm_params_map (by simp) hspec ⟨vf, vt, rfl, hP, hff, ht⟩
    (by lk) cm_obj_t2
    (by simp only [BfM, List.length_cons, List.length_nil]; omega) fun r4 w' hw' => ?_
  refine .ctor CM [] _ _ [h2M, t2M] 3 dC _ ciCons #[.fvar h2M, .fvar t2M] [w, w'] rfl rfl rfl
    (.cons ⟨by simp [dR, dA, mkL, IEnv.find?_cons], hw⟩ (.cons ⟨by simp [dR, mkL, IEnv.find?_cons], hw'⟩ .nil))
    (fun z hz => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact ⟨r3, by lk⟩
      · exact ⟨r4, by lk⟩)
    rfl (by decide) (by decide) (by decide) rfl rfl
    (by lk) cm_obj_c (by simp)
    fun r5 => ?_
  exact .ret CM [] _ _ _ cM r5 (.ctor ciCons [w, w'] []) (by lk)
    (by simp [dC, mkL, IEnv.find?_cons]) trivial

/-- The `nil` alternative (`return xs`), for any λpure environment of the parameters. -/
theorem altNil_src {k : Nat} {vf vxs : IVal} (hfx : IVal.FirstClass vxs) {B : Nat} :
    SrcLJ R PgM c CM [] (envM k) (ρM vf vxs) B altNil :=
  .ret CM [] _ _ B xsM (nm "x" (k + 1)) vxs (by lk) (by simp [ρM_eq, IEnv.find?_cons]) hfx

theorem csM_tags : ∀ (j k : Nat), (csM.alts[j]?.bind ctorTag?) = some k → k < 2 ^ 64 := by
  intro j k h
  change ((#[.ctorAlt ciNil altNil rfl, .ctorAlt ciCons altCons rfl] : Array (Alt .impure))[j]?.bind
    ctorTag?) = some k at h
  rcases j with _ | _ | j
  · simp [ctorTag?, ciNil] at h; omega
  · simp [ctorTag?, ciCons] at h; omega
  · simp at h

/-- **The source judgment for `map`** under its own specification and that of `pg_apply_1`, for
    every closure with `P` and every list. -/
theorem mapSrc_hS (hspec : CallSpecC R PgM c mapN mapSrc.params.size (BfM A) (PreM P))
    (hA : ApplySpecC R PgM c (fun _ _ => A) (fun vc _ => P vc)) :
    ∀ (vs : List IVal), vs.length = mapSrc.params.size → (∀ v ∈ vs, IVal.FirstClass v) →
    PreM P vs → ∀ k, SrcLJ R PgM c CM [] (paramEnv mapSrc [.obj, .obj] k)
      (bindParams [] (declParams mapSrc) vs) (BfM A vs) (.cases csM) := by
  intro vs _ _ hpre k
  obtain ⟨vf, vxs, rfl, hP, hff, hxs⟩ := hpre
  change SrcLJ R PgM c CM [] (envM k) (ρM vf vxs) (BfM A [vf, vxs]) (.cases csM)
  have hq : (envM k).vars[csM.discr]? = some (nm "x" (k + 1), .obj) := by
    show (envM k).vars[xsM]? = _; lk
  cases hxs with
  | nil =>
    refine .cases CM [] _ _ _ csM _ ciNil [] [] altNil
      (fun j => if j = 1 then ρM vf (.ctor ciCons [.erased, .ctor ciNil [] []] []) else ρM vf (.ctor ciNil [] []))
      (fun j => if j = 1 then BfM A [vf, .ctor ciCons [.erased, .ctor ciNil [] []] []]
        else BfM A [vf, .ctor ciNil [] []])
      (fun _ => []) hq (by show (ρM vf _).find? xsM = _; simp [ρM_eq, IEnv.find?_cons]) csM_tags rfl
      (altNil_src (vxs := .ctor ciNil [] []) trivial) ?_
    intro j hj _
    rcases j with _ | _ | j
    · exact altNil_src (vxs := .ctor ciNil [] []) trivial
    · exact altCons_src hP hff trivial IsList.nil (show CallSpecC R PgM c mapN 2 (BfM A) (PreM P) from hspec) hA
    · have : j + 1 + 1 < 2 := hj
      omega
  | @cons vh vt hfh ht =>
    refine .cases CM [] _ _ _ csM _ ciCons [vh, vt] [] altCons
      (fun _ => ρM vf (.ctor ciCons [vh, vt] [])) (fun _ => BfM A [vf, .ctor ciCons [vh, vt] []])
      (fun _ => []) hq (by show (ρM vf _).find? xsM = _; simp [ρM_eq, IEnv.find?_cons]) csM_tags rfl
      (altCons_src hP hff hfh ht (show CallSpecC R PgM c mapN 2 (BfM A) (PreM P) from hspec) hA) ?_
    intro j hj _
    rcases j with _ | _ | j
    · exact altNil_src (IsList.cons hfh ht).firstClass
    · exact altCons_src hP hff hfh ht (show CallSpecC R PgM c mapN 2 (BfM A) (PreM P) from hspec) hA
    · have : j + 1 + 1 < 2 := hj
      omega

/-- The pass's output, in the form of `rcDecl_eq`. -/
def mapdS : Decl .impure := { mapSrc with value := .code (altTail CM (declParams mapSrc) (.cases csM)) }

theorem hdM : PgM.decl? mapN = some mapdS := by
  rw [show PgM.decl? mapN = some (RC.rcDecl PM mapSrc true) from rfl, rcDecl_eq rfl hCm]
  rfl

theorem mapdS_self : hasSelfTail mapdS.name (altTail CM (declParams mapSrc) (.cases csM)) = false := by
  decide +kernel

theorem map_syms : sym (mangle (nameStr mapN)) ≠ sym "pg_inc" ∧
    sym (mangle (nameStr mapN)) ≠ sym "pg_dec" ∧ sym (mangle (nameStr mapN)) ≠ sym "pg_free" ∧
    sym (mangle (nameStr mapN)) ≠ sym "pg_alloc" := by
  have e : mangle (nameStr mapN) = "PureVeirTest.RCMapEx.map" := by decide +kernel
  rw [e]
  exact ⟨sym_ne (by decide), sym_ne (by decide), sym_ne (by decide), sym_ne (by decide)⟩

-- The pass's output for `map`, and `compileDecl` emits a function for it.
#guard match PureVeir.Compiler.compileDecl PgM {} (RC.rcDecl PM mapSrc true) false with
  | .ok _ => true
  | .error _ => false

open Veir in
/-- **`map` from the pass satisfies its specification at every level of the knot**, under the
    specification of `pg_apply_1` at every level (`ApplySpecC`, the named hypothesis `hA`) for the
    closures with `P`: the knot's hypothesis from the pass (`rcDecl_fragJ` of `mapSrc_hS`),
    `callSpecC_knotJA`; the success of `compileDecl` is `hc` (checked above). -/
theorem callSpecC_knot_map [OvfRt] {T : MTy → TypeAttr} {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    {N : Bool} {ms ms' : PureVeir.Compiler.ModState} {fn : MFunc}
    (hc : PureVeir.Compiler.compileDecl PgM ms mapdS N = .ok (fn, ms')) (hN : N = false) (fuel : Nat)
    (fns : List (ByteArray × Nat × MFunc))
    (hf : fns.find? (fun q => q.1 == sym (mangle (nameStr mapN))) =
      some (sym (mangle (nameStr mapN)), fuel, fn))
    (hA : ∀ n, ApplySpecC R PgM (knotRC T fi fns n) (fun _ _ => A) (fun vc _ => P vc)) :
    ∀ n, CallSpecC R PgM (knotRC T fi fns n) mapN 2 (BfM A) (PreM P) :=
  callSpecC_knotJA hT8 hT hT16 hT64 hTp fi (f := mapN) (fd := mapdS) (fuel := fuel) hdM rfl
    (tys := [.obj, .obj]) rfl (by simp) rfl mapdS_self nodupM hc hN fns hf map_syms.1 map_syms.2.1
    map_syms.2.2.1 map_syms.2.2.2
    (fun n hspec Tx vs hlen hfc hpre k => rcDecl_fragJ (P := PM) (d := mapSrc) (b := .cases csM)
      (Tx := Tx) rfl (by simp) nodupM hCm hfvm (mapSrc_hS hspec (hA n) vs hlen hfc hpre k))

/-! ## `main`: a partial application of the known function passed to `map` -/

def CMain : RC.Ctx := RC.declCtx PM mainSrc true

/-- The runtime context: the companion symbols `f._clo`, the arities of `PgM`. -/
def RM : RtCtx :=
  { width := fun _ _ => 0, cloSym := fun f => sym (mangle (nameStr f) ++ "._clo"),
    arity := fun g => (PgM.arity? g).getD 0 }

instance : NoKinds RM := ⟨rfl, rfl⟩

/-- The closures `main` passes to `map`. -/
def PK (v : IVal) : Prop := v = .pap k1N []

theorem cmain_params_obj : ((declParams mainSrc).all fun z => CMain.isObj z) = true := by
  decide +kernel
theorem cmain_obj : ([fK, rK].all fun z => CMain.isObj z) = true := by decide +kernel
theorem cmain_params_map : CMain.params mapN = some [true, true] := by decide +kernel
theorem cmain_live : ((RC.live CMain mainBody).all fun z => (declParams mainSrc).contains z) = true := by
  decide +kernel
theorem hCmain : ∀ z ∈ declParams mainSrc, CMain.isObj z = true := List.all_eq_true.1 cmain_params_obj
theorem hfvmain : ∀ z ∈ RC.live CMain mainBody, z ∈ declParams mainSrc := fun z hz =>
  List.contains_iff_mem.1 (List.all_eq_true.1 cmain_live z hz)
theorem nodupMain : (declParams mainSrc).Nodup :=
  show [xsK].Nodup from List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩

theorem sig_k1 : SigT PgM k1N (RC.rcDecl PM k1Src true) [.obj] .obj := ⟨rfl, ⟨_, rfl⟩, rfl, rfl⟩

@[simp] theorem ne_xsK_fK : (xsK == fK) = false := by decide
@[simp] theorem ne_xsK_rK : (xsK == rK) = false := by decide
@[simp] theorem ne_fK_rK : (fK == rK) = false := by decide
@[simp] theorem ne_fK_xsK : (fK == xsK) = false := by decide
@[simp] theorem ne_rK_xsK : (rK == xsK) = false := by decide
@[simp] theorem ne_rK_fK : (rK == fK) = false := by decide

/-- The budget of `main`: that of `map` and three. -/
def BfMain (A : Nat) : List IVal → Nat
  | [xs] => (A + 9) * listLen xs + 4
  | _ => 0

variable {c : Veir.CallOracle}

/-- **`main`'s source body has the source judgment** under `map`'s specification for the
    closures `pap k1 []`: the rule `pap` (no captured argument), then the call of `map`. -/
theorem mainSrc_hS (hspec : CallSpecC RM PgM c mapN 2 (BfM A) (PreM PK)) {vxs : IVal} (hxs : IsList vxs)
    (k : Nat) : SrcLJ RM PgM c CMain [] (paramEnv mainSrc [.obj] k)
      (bindParams [] (declParams mainSrc) [vxs]) (BfMain A [vxs]) mainBody := by
  have hρ : bindParams [] (declParams mainSrc) [vxs] = [(xsK, vxs)] := rfl
  rw [hρ]
  have hM : (paramEnv mainSrc [.obj] k).vars =
      (∅ : Std.HashMap FVarId (String × RTy)).insert xsK (nm "x" k, .obj) := rfl
  refine .pap CMain [] _ _ [] (BfMain A [vxs]) dF _ k1N (RC.rcDecl PM k1Src true) [.obj] .obj #[] []
    rfl rfl sig_k1 rfl rfl (by decide) rfl .nil (fun z hz => by cases hz) (by simp)
    (by rw [hM]; simp [dF, mkL, Std.HashMap.getElem?_insert]) (List.all_eq_true.1 cmain_obj fK (by simp))
    (by simp [BfMain]) fun r => ?_
  have e1 : ((paramEnv mainSrc [.obj] k).vars.insert dF.fvarId (r, .obj))[fK]? = some (r, .obj) := by
    simp [dF, mkL]
  have e2 : ((paramEnv mainSrc [.obj] k).vars.insert dF.fvarId (r, .obj))[xsK]? = some (nm "x" k, .obj) := by
    rw [hM]; simp only [dF, mkL, Std.HashMap.getElem?_insert, ne_fK_xsK, beq_self_eq_true, Bool.false_eq_true,
      ite_false, ite_true]
  have e3 : ((paramEnv mainSrc [.obj] k).vars.insert dF.fvarId (r, .obj))[rK]? = none := by
    rw [hM]; simp [dF, mkL, Std.HashMap.getElem?_insert]
  have f1 : IEnv.find? ((dF.fvarId, IVal.pap k1N []) :: [(xsK, vxs)]) fK = some (.pap k1N []) := by
    rw [IEnv.find?_cons]; simp [dF, mkL]
  have f2 : IEnv.find? ((dF.fvarId, IVal.pap k1N []) :: [(xsK, vxs)]) xsK = some vxs := by
    rw [IEnv.find?_cons]; simp [dF, mkL, IEnv.find?_cons]
  refine .call CMain [] { paramEnv mainSrc [.obj] k with
      vars := (paramEnv mainSrc [.obj] k).vars.insert dF.fvarId (r, .obj) }
    ((dF.fvarId, IVal.pap k1N []) :: [(xsK, vxs)]) [fK, xsK] (BfMain A [vxs] - 0 - 1) (BfM A) (PreM PK) 0
    dRm _ mapN #[.fvar fK, .fvar xsK] [.pap k1N [], vxs] (RC.rcDecl PM mapSrc true) [.obj, .obj]
    [true, true] rfl rfl rfl (.cons ⟨f1, trivial⟩ (.cons ⟨f2, hxs.firstClass⟩ .nil))
    (fun z hz => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact ⟨r, e1⟩
      · exact ⟨nm "x" k, e2⟩)
    sig_map (by simp) rfl cmain_params_map (by simp) hspec ⟨.pap k1N [], vxs, rfl, rfl, trivial, hxs⟩
    e3 (List.all_eq_true.1 cmain_obj rK (by simp)) (by simp only [BfMain, BfM, List.length_cons, List.length_nil, listLen]; omega) fun r' w hw => ?_
  exact .ret CMain [] _ _ 0 rK r' w (by simp [dRm, mkL]) (by simp [dRm, mkL, IEnv.find?_cons]) hw

/-- The pass's output for `main`, in the form of `rcDecl_eq`. -/
def maindS : Decl .impure := { mainSrc with value := .code (altTail CMain (declParams mainSrc) mainBody) }

theorem maindS_self : hasSelfTail maindS.name (altTail CMain (declParams mainSrc) mainBody) = false := by
  decide +kernel

-- `compileDecl` emits a function for the pass's output of `main`.
#guard match PureVeir.Compiler.compileDecl PgM {} (RC.rcDecl PM mainSrc true) false with
  | .ok _ => true
  | .error _ => false

open Veir in
/-- **`main` from the pass, through the knot**: at every level `n` of the knot over the compiled
    functions `fns` (with `map`'s), the compiled `main` on the address of a list holding one
    reference allocates the closure `pap k1 []`, passes it to `map` (its specification at level
    `n`, `callSpecC_knot_map`) and returns an address related to the λpure result, holding one
    reference, with the counting invariant; under the specification of `pg_apply_1` for that
    closure at every level (`hA`). -/
theorem compileDecl_knot_main [OvfRt] {T : MTy → TypeAttr} {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    {N : Bool} {ms ms' ms₂ ms₂' : PureVeir.Compiler.ModState} {fn fnK : MFunc}
    (hc : PureVeir.Compiler.compileDecl PgM ms mapdS N = .ok (fn, ms')) (hN : N = false) (fuel : Nat)
    (fns : List (ByteArray × Nat × MFunc))
    (hf : fns.find? (fun q => q.1 == sym (mangle (nameStr mapN))) =
      some (sym (mangle (nameStr mapN)), fuel, fn))
    (hA : ∀ n, ApplySpecC RM PgM (knotRC T fi fns n) (fun _ _ => A) (fun vc _ => PK vc))
    (hcK : PureVeir.Compiler.compileDecl PgM ms₂ maindS N = .ok (fnK, ms₂')) (n : Nat)
    {vxs : IVal} (hxs : IsList vxs) {U : List CEnt} {Tx : List Nat}
    {as : List Nat} (hlenA : as.length = 1) (has : ∀ a ∈ as, a < 2 ^ 64) {m m₀ : MemoryState}
    {D : List Nat} {G : List CEnt} (hv : CountViewD (U.map CEnt.a) D m₀ m) (hinv : HeapInv m₀)
    (hgl : GlobalsOK m₀)
    (hrel : ∀ j (h1 : j < [vxs].length) (h2 : j < as.length), RObj RM m₀ [vxs][j] as[j])
    (hch : CHeap U m G (as ++ Tx)) (hcl : CClosed G (as ++ Tx)) {Bk : Nat}
    (hb : total G (as ++ Tx) + (BfMain A [vxs] + Bk) < 2 ^ 32) (f : Nat) :
    OkOrFail (runFuncCFG T (knotRC T fi fns n) f fnK
        (as.map fun a => RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩)).toArray m)
      fun r => ∃ w, (∃ kf, evalCode PgM kf (bindParams [] (declParams mainSrc) [vxs])
          (altTail CMain (declParams mainSrc) mainBody) = .ok w) ∧
        ∃ rv, r.2 = #[rv] ∧ CntPostE RM m₀ Tx Bk w rv r.1 := by
  obtain ⟨hi, hde, hfr, hal⟩ := knotRC_rt T fi fns n
  have hspec := callSpecC_knot_map (R := RM) (A := A) (P := PK) hT8 hT hT16 hT64 hTp fi hc hN fuel fns hf
    hA n
  exact compileDecl_cntJ_correct (B := BfMain A [vxs]) hT8 hT hT16 hT64 hTp fi hi hde hfr hal
    (d := maindS) rfl (tys := [.obj]) rfl (by simp) rfl maindS_self nodupMain hcK hN
    (fun k => rcDecl_fragJ (P := PM) (d := mainSrc) (b := mainBody) rfl (by simp) nodupMain hCmain
      hfvmain (mainSrc_hS hspec hxs k))
    rfl hlenA has hv hinv hgl hrel hch hcl hb f

open Veir in
/-- **`main` through the knot with the emitted `pg_apply_1` among its functions**: the named
    hypothesis `ApplySpecC` of `compileDecl_knot_main` discharged by `applySpecC_knot_clo1`; what
    remains is `CloSpec1C` at every level, the specification of the code at `k1`'s companion
    symbol on a one-word argument array. -/
theorem compileDecl_knot_main_clo [OvfRt] {T : MTy → TypeAttr} {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    {N : Bool} {ms ms' ms₂ ms₂' : PureVeir.Compiler.ModState} {fn fnK : MFunc}
    (hc : PureVeir.Compiler.compileDecl PgM ms mapdS N = .ok (fn, ms')) (hN : N = false) (fuel : Nat)
    (fns : List (ByteArray × Nat × MFunc))
    (hf : fns.find? (fun q => q.1 == sym (mangle (nameStr mapN))) =
      some (sym (mangle (nameStr mapN)), fuel, fn))
    {s : ByteArray} {F : Nat}
    (hfa : fns.find? (fun q => q.1 == sym "pg_apply_1") = some (s, F, applyRCLit))
    (hK : ∀ n, CloSpec1C RM PgM (knotRC T fi fns n) k1N (fun _ => A) (fun _ => True))
    (hcK : PureVeir.Compiler.compileDecl PgM ms₂ maindS N = .ok (fnK, ms₂')) (n : Nat)
    {vxs : IVal} (hxs : IsList vxs) {U : List CEnt} {Tx : List Nat}
    {as : List Nat} (hlenA : as.length = 1) (has : ∀ a ∈ as, a < 2 ^ 64) {m m₀ : MemoryState}
    {D : List Nat} {G : List CEnt} (hv : CountViewD (U.map CEnt.a) D m₀ m) (hinv : HeapInv m₀)
    (hgl : GlobalsOK m₀)
    (hrel : ∀ j (h1 : j < [vxs].length) (h2 : j < as.length), RObj RM m₀ [vxs][j] as[j])
    (hch : CHeap U m G (as ++ Tx)) (hcl : CClosed G (as ++ Tx)) {Bk : Nat}
    (hb : total G (as ++ Tx) + (BfMain A [vxs] + Bk) < 2 ^ 32) (f : Nat) :
    OkOrFail (runFuncCFG T (knotRC T fi fns n) f fnK
        (as.map fun a => RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩)).toArray m)
      fun r => ∃ w, (∃ kf, evalCode PgM kf (bindParams [] (declParams mainSrc) [vxs])
          (altTail CMain (declParams mainSrc) mainBody) = .ok w) ∧
        ∃ rv, r.2 = #[rv] ∧ CntPostE RM m₀ Tx Bk w rv r.1 :=
  compileDecl_knot_main hT8 hT hT16 hT64 hTp fi hc hN fuel fns hf
    (fun n => (applySpecC_knot_clo1 hT8 hT hT16 hTp hfa (by rfl) (by rfl) hK n).mono_pre
      fun _ _ h => ⟨h, trivial⟩) hcK n hxs hlenA has hv hinv hgl hrel hch hcl hb f

/-! ## `k1` and its companion through the knot -/

def CK1 : RC.Ctx := RC.declCtx PM k1Src true

theorem ck1_params_obj : ((declParams k1Src).all fun z => CK1.isObj z) = true := by decide +kernel
theorem ck1_live : ((RC.live CK1 (.return aK1)).all fun z => (declParams k1Src).contains z) = true := by
  decide +kernel

theorem hCk1 : ∀ z ∈ declParams k1Src, CK1.isObj z = true := List.all_eq_true.1 ck1_params_obj
theorem hfvk1 : ∀ z ∈ RC.live CK1 (.return aK1), z ∈ declParams k1Src := fun z hz =>
  List.contains_iff_mem.1 (List.all_eq_true.1 ck1_live z hz)

theorem nodupK1 : (declParams k1Src).Nodup :=
  show [aK1].Nodup from List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩

/-- The pass's derivation for `k1` (`return a`), at any budget. -/
theorem k1Src_hS : ∀ c : Veir.CallOracle, CallSpecC RM PgM c k1N k1Src.params.size (fun _ => A)
      (fun _ => True) →
    ∀ (vs : List IVal), vs.length = k1Src.params.size → (∀ v ∈ vs, IVal.FirstClass v) → True →
    ∀ k, SrcLJ RM PgM c CK1 [] (paramEnv k1Src [.obj] k) (bindParams [] (declParams k1Src) vs)
      A (.return aK1) := by
  intro c _ vs hlen hfc _ k
  match vs, hlen with
  | [v], _ =>
    have e : (paramEnv k1Src [.obj] k).vars =
        (∅ : Std.HashMap FVarId (String × RTy)).insert aK1 (nm "x" k, .obj) := rfl
    exact .ret CK1 [] _ _ A aK1 (nm "x" k) v
      (by rw [e]; simp only [Std.HashMap.getElem?_insert, beq_self_eq_true, ite_true])
      (by simp [bindParams, declParams, k1Src, IEnv.find?_cons]) (hfc v (by simp))

def k1dS : Decl .impure := { k1Src with value := .code (altTail CK1 (declParams k1Src) (.return aK1)) }

theorem hdK1 : PgM.decl? k1N = some k1dS := by
  rw [show PgM.decl? k1N = some (RC.rcDecl PM k1Src true) from rfl, rcDecl_eq rfl hCk1]
  rfl

theorem k1dS_self : hasSelfTail k1dS.name (altTail CK1 (declParams k1Src) (.return aK1)) = false := by
  decide +kernel

theorem mangle_k1 : mangle (nameStr k1N) = "PureVeirTest.RCMapEx.k1" := by decide +kernel

theorem k1_syms : sym (mangle (nameStr k1N)) ≠ sym "pg_inc" ∧
    sym (mangle (nameStr k1N)) ≠ sym "pg_dec" ∧ sym (mangle (nameStr k1N)) ≠ sym "pg_free" ∧
    sym (mangle (nameStr k1N)) ≠ sym "pg_alloc" := by
  rw [mangle_k1]
  exact ⟨sym_ne (by decide), sym_ne (by decide), sym_ne (by decide), sym_ne (by decide)⟩

theorem k1clo_syms : RM.cloSym k1N ≠ sym "pg_inc" ∧ RM.cloSym k1N ≠ sym "pg_dec" ∧
    RM.cloSym k1N ≠ sym "pg_free" ∧ RM.cloSym k1N ≠ sym "pg_alloc" := by
  show sym (mangle (nameStr k1N) ++ "._clo") ≠ _ ∧ sym (mangle (nameStr k1N) ++ "._clo") ≠ _ ∧
    sym (mangle (nameStr k1N) ++ "._clo") ≠ _ ∧ sym (mangle (nameStr k1N) ++ "._clo") ≠ _
  rw [mangle_k1]
  exact ⟨sym_ne (by decide), sym_ne (by decide), sym_ne (by decide), sym_ne (by decide)⟩

-- The pass's output for `k1`, and `compileDecl` emits a function for it.
#guard match PureVeir.Compiler.compileDecl PgM {} (RC.rcDecl PM k1Src true) false with
  | .ok _ => true
  | .error _ => false

-- `compileClo` emits `cloLit1` for `k1`'s companion.
#guard match PureVeir.Compiler.compileClo PgM {} k1N with
  | .ok (fn, _) => decide (fn = cloLit1 (mangle (nameStr k1N)))
  | .error _ => false

open Veir in
/-- **`k1` satisfies its specification at every level of the knot**, from the pass. -/
theorem callSpecC_knot_k1 [OvfRt] {T : MTy → TypeAttr} {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    {N : Bool} {ms ms' : PureVeir.Compiler.ModState} {fn : MFunc}
    (hc : PureVeir.Compiler.compileDecl PgM ms k1dS N = .ok (fn, ms')) (hN : N = false) (fuel : Nat)
    (fns : List (ByteArray × Nat × MFunc))
    (hf : fns.find? (fun q => q.1 == sym (mangle (nameStr k1N))) =
      some (sym (mangle (nameStr k1N)), fuel, fn)) :
    ∀ n, CallSpecC RM PgM (knotRC T fi fns n) k1N 1 (fun _ => A) (fun _ => True) :=
  callSpecC_knotJ hT8 hT hT16 hT64 hTp fi (f := k1N) (fd := k1dS) (fuel := fuel) hdK1 rfl
    (tys := [.obj]) rfl (by simp) rfl k1dS_self nodupK1 hc hN fns hf k1_syms.1 k1_syms.2.1
    k1_syms.2.2.1 k1_syms.2.2.2
    (rcDecl_hFJ (P := PM) (Pg := PgM) (f := k1N) (d := k1Src) (b := .return aK1) rfl (by simp)
      nodupK1 hCk1 hfvk1 k1Src_hS)

open Veir in
/-- **`main` through the knot with `pg_apply_1`, `k1`'s companion, `k1` and `map` among its
    functions**: the result of the compiled `main` on a list is that of `main` in λpure, with the
    counted heap after the call. The hypotheses are the compilations of `map`, `k1` and `main`
    (checked by `#guard` above for the empty module state), the knot's entries, and none on
    unknown code. -/
theorem compileDecl_knot_main_full [OvfRt] {T : MTy → TypeAttr} {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    {N : Bool} {ms ms' ms₂ ms₂' ms₃ ms₃' : PureVeir.Compiler.ModState} {fn fnK fnK1 : MFunc}
    (hc : PureVeir.Compiler.compileDecl PgM ms mapdS N = .ok (fn, ms')) (hN : N = false) (fuel : Nat)
    (hcK1 : PureVeir.Compiler.compileDecl PgM ms₃ k1dS N = .ok (fnK1, ms₃')) (fuelK1 : Nat)
    (fns : List (ByteArray × Nat × MFunc))
    (hf : fns.find? (fun q => q.1 == sym (mangle (nameStr mapN))) =
      some (sym (mangle (nameStr mapN)), fuel, fn))
    (hfk : fns.find? (fun q => q.1 == sym (mangle (nameStr k1N))) =
      some (sym (mangle (nameStr k1N)), fuelK1, fnK1))
    {sw : ByteArray} {Fw : Nat}
    (hfw : fns.find? (fun q => q.1 == RM.cloSym k1N) = some (sw, Fw, cloLit1 (mangle (nameStr k1N))))
    {s : ByteArray} {F : Nat}
    (hfa : fns.find? (fun q => q.1 == sym "pg_apply_1") = some (s, F, applyRCLit))
    (hcK : PureVeir.Compiler.compileDecl PgM ms₂ maindS N = .ok (fnK, ms₂')) (n : Nat)
    {vxs : IVal} (hxs : IsList vxs) {U : List CEnt} {Tx : List Nat}
    {as : List Nat} (hlenA : as.length = 1) (has : ∀ a ∈ as, a < 2 ^ 64) {m m₀ : MemoryState}
    {D : List Nat} {G : List CEnt} (hv : CountViewD (U.map CEnt.a) D m₀ m) (hinv : HeapInv m₀)
    (hgl : GlobalsOK m₀)
    (hrel : ∀ j (h1 : j < [vxs].length) (h2 : j < as.length), RObj RM m₀ [vxs][j] as[j])
    (hch : CHeap U m G (as ++ Tx)) (hcl : CClosed G (as ++ Tx)) {Bk : Nat}
    (hb : total G (as ++ Tx) + (BfMain A [vxs] + Bk) < 2 ^ 32) (f : Nat) :
    OkOrFail (runFuncCFG T (knotRC T fi fns n) f fnK
        (as.map fun a => RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩)).toArray m)
      fun r => ∃ w, (∃ kf, evalCode PgM kf (bindParams [] (declParams mainSrc) [vxs])
          (altTail CMain (declParams mainSrc) mainBody) = .ok w) ∧
        ∃ rv, r.2 = #[rv] ∧ CntPostE RM m₀ Tx Bk w rv r.1 :=
  compileDecl_knot_main_clo (A := A) hT8 hT hT16 hT64 hTp fi hc hN fuel fns hf hfa
    (cloSpec1C_knot hTp hfw k1clo_syms.1 k1clo_syms.2.1 k1clo_syms.2.2.1 k1clo_syms.2.2.2
      (callSpecC_knot_k1 (A := A) hT8 hT hT16 hT64 hTp fi hcK1 hN fuelK1 fns hfk))
    hcK n hxs hlenA has hv hinv hgl hrel hch hcl hb f

/-! ## A closure with a captured argument: `k2` and `main2` -/

def CK2 : RC.Ctx := RC.declCtx PM k2Src true

theorem ck2_params_obj : ((declParams k2Src).all fun z => CK2.isObj z) = true := by decide +kernel
theorem ck2_live : ((RC.live CK2 (.return aK2)).all fun z => (declParams k2Src).contains z) = true := by
  decide +kernel
theorem hCk2 : ∀ z ∈ declParams k2Src, CK2.isObj z = true := List.all_eq_true.1 ck2_params_obj
theorem hfvk2 : ∀ z ∈ RC.live CK2 (.return aK2), z ∈ declParams k2Src := fun z hz =>
  List.contains_iff_mem.1 (List.all_eq_true.1 ck2_live z hz)

@[simp] theorem ne_aK2_bK2 : (aK2 == bK2) = false := by decide
@[simp] theorem ne_bK2_aK2 : (bK2 == aK2) = false := by decide

theorem nodupK2 : (declParams k2Src).Nodup :=
  show [aK2, bK2].Nodup from List.nodup_cons.2 ⟨fun h => by
    simp at h; exact absurd h (ne_of_beq_false (by decide : (aK2 == bK2) = false)),
    List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩⟩

/-- The pass's derivation for `k2` (`return a`; `b` is released by the pass), at any budget. -/
theorem k2Src_hS : ∀ c : Veir.CallOracle, CallSpecC RM PgM c k2N k2Src.params.size (fun _ => A)
      (fun _ => True) →
    ∀ (vs : List IVal), vs.length = k2Src.params.size → (∀ v ∈ vs, IVal.FirstClass v) → True →
    ∀ k, SrcLJ RM PgM c CK2 [] (paramEnv k2Src [.obj, .obj] k) (bindParams [] (declParams k2Src) vs)
      A (.return aK2) := by
  intro c _ vs hlen hfc _ k
  match vs, hlen with
  | [va, vb], _ =>
    have e : (paramEnv k2Src [.obj, .obj] k).vars =
        ((∅ : Std.HashMap FVarId (String × RTy)).insert aK2 (nm "x" k, .obj)).insert bK2
          (nm "x" (k + 1), .obj) := rfl
    exact .ret CK2 [] _ _ A aK2 (nm "x" k) va
      (by rw [e]; simp only [Std.HashMap.getElem?_insert, ne_bK2_aK2, beq_self_eq_true,
        Bool.false_eq_true, ite_false, ite_true])
      (by simp [bindParams, declParams, k2Src, IEnv.find?_cons]) (hfc va (by simp))

def k2dS : Decl .impure := { k2Src with value := .code (altTail CK2 (declParams k2Src) (.return aK2)) }

theorem hdK2 : PgM.decl? k2N = some k2dS := by
  rw [show PgM.decl? k2N = some (RC.rcDecl PM k2Src true) from rfl, rcDecl_eq rfl hCk2]
  rfl

theorem k2dS_self : hasSelfTail k2dS.name (altTail CK2 (declParams k2Src) (.return aK2)) = false := by
  decide +kernel

theorem mangle_k2 : mangle (nameStr k2N) = "PureVeirTest.RCMapEx.k2" := by decide +kernel

theorem k2_syms : sym (mangle (nameStr k2N)) ≠ sym "pg_inc" ∧
    sym (mangle (nameStr k2N)) ≠ sym "pg_dec" ∧ sym (mangle (nameStr k2N)) ≠ sym "pg_free" ∧
    sym (mangle (nameStr k2N)) ≠ sym "pg_alloc" := by
  rw [mangle_k2]
  exact ⟨sym_ne (by decide), sym_ne (by decide), sym_ne (by decide), sym_ne (by decide)⟩

theorem k2clo_syms : RM.cloSym k2N ≠ sym "pg_inc" ∧ RM.cloSym k2N ≠ sym "pg_dec" ∧
    RM.cloSym k2N ≠ sym "pg_free" ∧ RM.cloSym k2N ≠ sym "pg_alloc" := by
  show sym (mangle (nameStr k2N) ++ "._clo") ≠ _ ∧ sym (mangle (nameStr k2N) ++ "._clo") ≠ _ ∧
    sym (mangle (nameStr k2N) ++ "._clo") ≠ _ ∧ sym (mangle (nameStr k2N) ++ "._clo") ≠ _
  rw [mangle_k2]
  exact ⟨sym_ne (by decide), sym_ne (by decide), sym_ne (by decide), sym_ne (by decide)⟩

-- The pass's output for `k2` and for `main2`, and `compileDecl` emits functions for them.
#guard match PureVeir.Compiler.compileDecl PgM {} (RC.rcDecl PM k2Src true) false with
  | .ok _ => true
  | .error _ => false

-- `compileClo` emits `cloLit2` for `k2`'s companion.
#guard match PureVeir.Compiler.compileClo PgM {} k2N with
  | .ok (fn, _) => decide (fn = cloLit2 (mangle (nameStr k2N)))
  | .error _ => false

open Veir in
/-- **`k2` satisfies its specification at every level of the knot**, from the pass. -/
theorem callSpecC_knot_k2 [OvfRt] {T : MTy → TypeAttr} {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    {N : Bool} {ms ms' : PureVeir.Compiler.ModState} {fn : MFunc}
    (hc : PureVeir.Compiler.compileDecl PgM ms k2dS N = .ok (fn, ms')) (hN : N = false) (fuel : Nat)
    (fns : List (ByteArray × Nat × MFunc))
    (hf : fns.find? (fun q => q.1 == sym (mangle (nameStr k2N))) =
      some (sym (mangle (nameStr k2N)), fuel, fn)) :
    ∀ n, CallSpecC RM PgM (knotRC T fi fns n) k2N 2 (fun _ => A) (fun _ => True) :=
  callSpecC_knotJ hT8 hT hT16 hT64 hTp fi (f := k2N) (fd := k2dS) (fuel := fuel) hdK2 rfl
    (tys := [.obj, .obj]) rfl (by simp) rfl k2dS_self nodupK2 hc hN fns hf k2_syms.1 k2_syms.2.1
    k2_syms.2.2.1 k2_syms.2.2.2
    (rcDecl_hFJ (P := PM) (Pg := PgM) (f := k2N) (d := k2Src) (b := .return aK2) rfl (by simp)
      nodupK2 hCk2 hfvk2 k2Src_hS)

def CMain2 : RC.Ctx := RC.declCtx PM main2Src true

/-- The closures `main2` passes to `map`: `k2` with one captured argument. -/
def PK2 (v : IVal) : Prop := ∃ u, v = .pap k2N [u]

theorem cmain2_params_obj : ((declParams main2Src).all fun z => CMain2.isObj z) = true := by
  decide +kernel
theorem cmain2_obj : ([fK2, rK2].all fun z => CMain2.isObj z) = true := by decide +kernel
theorem cmain2_params_map : CMain2.params mapN = some [true, true] := by decide +kernel
theorem cmain2_live : ((RC.live CMain2 main2Body).all fun z => (declParams main2Src).contains z) = true := by
  decide +kernel
theorem hCmain2 : ∀ z ∈ declParams main2Src, CMain2.isObj z = true :=
  List.all_eq_true.1 cmain2_params_obj
theorem hfvmain2 : ∀ z ∈ RC.live CMain2 main2Body, z ∈ declParams main2Src := fun z hz =>
  List.contains_iff_mem.1 (List.all_eq_true.1 cmain2_live z hz)

@[simp] theorem ne_yK2_xsK2 : (yK2 == xsK2) = false := by decide
@[simp] theorem ne_xsK2_yK2 : (xsK2 == yK2) = false := by decide
@[simp] theorem ne_fK2_yK2 : (fK2 == yK2) = false := by decide
@[simp] theorem ne_fK2_xsK2 : (fK2 == xsK2) = false := by decide
@[simp] theorem ne_fK2_rK2 : (fK2 == rK2) = false := by decide
@[simp] theorem ne_rK2_fK2 : (rK2 == fK2) = false := by decide
@[simp] theorem ne_rK2_yK2 : (rK2 == yK2) = false := by decide
@[simp] theorem ne_rK2_xsK2 : (rK2 == xsK2) = false := by decide
@[simp] theorem ne_yK2_fK2 : (yK2 == fK2) = false := by decide
@[simp] theorem ne_xsK2_fK2 : (xsK2 == fK2) = false := by decide
@[simp] theorem ne_xsK2_rK2 : (xsK2 == rK2) = false := by decide
@[simp] theorem ne_yK2_rK2 : (yK2 == rK2) = false := by decide

theorem nodupMain2 : (declParams main2Src).Nodup :=
  show [yK2, xsK2].Nodup from List.nodup_cons.2 ⟨fun h => by
    simp at h; exact absurd h (ne_of_beq_false (by decide : (yK2 == xsK2) = false)),
    List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩⟩

theorem sig_k2 : SigT PgM k2N (RC.rcDecl PM k2Src true) [.obj, .obj] .obj := ⟨rfl, ⟨_, rfl⟩, rfl, rfl⟩

/-- The budget of `main2`: that of `map` and five. -/
def BfMain2 (A : Nat) : List IVal → Nat
  | [_, xs] => (A + 9) * listLen xs + 5
  | _ => 0

/-- **`main2`'s source body has the source judgment** under `map`'s specification for the
    closures `pap k2 [u]`: the rule `pap` (one captured argument), then the call of `map`. -/
theorem main2Src_hS (hspec : CallSpecC RM PgM c mapN 2 (BfM A) (PreM PK2)) {vy vxs : IVal}
    (hy : IVal.FirstClass vy) (hxs : IsList vxs) (k : Nat) :
    SrcLJ RM PgM c CMain2 [] (paramEnv main2Src [.obj, .obj] k)
      (bindParams [] (declParams main2Src) [vy, vxs]) (BfMain2 A [vy, vxs]) main2Body := by
  have hρ : bindParams [] (declParams main2Src) [vy, vxs] = [(xsK2, vxs), (yK2, vy)] := rfl
  rw [hρ]
  have hM : (paramEnv main2Src [.obj, .obj] k).vars =
      ((∅ : Std.HashMap FVarId (String × RTy)).insert yK2 (nm "x" k, .obj)).insert xsK2
        (nm "x" (k + 1), .obj) := rfl
  have fy : IEnv.find? [(xsK2, vxs), (yK2, vy)] yK2 = some vy := by
    rw [IEnv.find?_cons]; simp [IEnv.find?_cons]
  refine .pap CMain2 [] _ _ [yK2] (BfMain2 A [vy, vxs]) dF2 _ k2N (RC.rcDecl PM k2Src true)
    [.obj, .obj] .obj #[.fvar yK2] [vy] rfl rfl sig_k2 rfl rfl (by decide) rfl (.cons ⟨fy, hy⟩ .nil)
    (fun z hz => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      subst hz
      exact ⟨nm "x" k, by rw [hM]; simp only [Std.HashMap.getElem?_insert, ne_xsK2_yK2,
        beq_self_eq_true, Bool.false_eq_true, ite_false, ite_true]⟩) (by simp)
    (by rw [hM]; simp [dF2, mkL, Std.HashMap.getElem?_insert])
    (List.all_eq_true.1 cmain2_obj fK2 (by simp)) (by simp [BfMain2]) fun r => ?_
  have e1 : ((paramEnv main2Src [.obj, .obj] k).vars.insert dF2.fvarId (r, .obj))[fK2]? =
      some (r, .obj) := by simp [dF2, mkL]
  have e2 : ((paramEnv main2Src [.obj, .obj] k).vars.insert dF2.fvarId (r, .obj))[xsK2]? =
      some (nm "x" (k + 1), .obj) := by
    rw [hM]; simp only [dF2, mkL, Std.HashMap.getElem?_insert, ne_fK2_xsK2, beq_self_eq_true,
      Bool.false_eq_true, ite_false, ite_true]
  have e3 : ((paramEnv main2Src [.obj, .obj] k).vars.insert dF2.fvarId (r, .obj))[rK2]? = none := by
    rw [hM]; simp [dF2, mkL, Std.HashMap.getElem?_insert]
  have f1 : IEnv.find? ((dF2.fvarId, IVal.pap k2N [vy]) :: [(xsK2, vxs), (yK2, vy)]) fK2 =
      some (.pap k2N [vy]) := by
    rw [IEnv.find?_cons]; simp [dF2, mkL]
  have f2 : IEnv.find? ((dF2.fvarId, IVal.pap k2N [vy]) :: [(xsK2, vxs), (yK2, vy)]) xsK2 = some vxs := by
    rw [IEnv.find?_cons]; simp [dF2, mkL, IEnv.find?_cons]
  refine .call CMain2 [] { paramEnv main2Src [.obj, .obj] k with
      vars := (paramEnv main2Src [.obj, .obj] k).vars.insert dF2.fvarId (r, .obj) }
    ((dF2.fvarId, IVal.pap k2N [vy]) :: [(xsK2, vxs), (yK2, vy)]) [fK2, xsK2]
    (BfMain2 A [vy, vxs] - [yK2].length - 1) (BfM A) (PreM PK2) 0
    dRm2 _ mapN #[.fvar fK2, .fvar xsK2] [.pap k2N [vy], vxs] (RC.rcDecl PM mapSrc true) [.obj, .obj]
    [true, true] rfl rfl rfl (.cons ⟨f1, trivial⟩ (.cons ⟨f2, hxs.firstClass⟩ .nil))
    (fun z hz => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact ⟨r, e1⟩
      · exact ⟨nm "x" (k + 1), e2⟩)
    sig_map (by simp) rfl cmain2_params_map (by simp) hspec
    ⟨.pap k2N [vy], vxs, rfl, ⟨vy, rfl⟩, trivial, hxs⟩
    e3 (List.all_eq_true.1 cmain2_obj rK2 (by simp))
    (by simp only [BfMain2, BfM, List.length_cons, List.length_nil, listLen]; omega) fun r' w hw => ?_
  exact .ret CMain2 [] _ _ 0 rK2 r' w (by simp [dRm2, mkL]) (by simp [dRm2, mkL, IEnv.find?_cons]) hw

def main2dS : Decl .impure :=
  { main2Src with value := .code (altTail CMain2 (declParams main2Src) main2Body) }

theorem main2dS_self : hasSelfTail main2dS.name (altTail CMain2 (declParams main2Src) main2Body) = false := by
  decide +kernel

#guard match PureVeir.Compiler.compileDecl PgM {} (RC.rcDecl PM main2Src true) false with
  | .ok _ => true
  | .error _ => false

open Veir in
/-- **`main2` end to end through the knot**: `main2 y xs := map (pap k2 [y]) xs` through the knot
    holding `pg_apply_1`, `k2._clo`, `k2` and `map`: the closure with one captured argument is
    applied by the emitted `pg_apply_1` (`applySpecC_knot_cloN`, the two-word companion
    `cloSpec2C_knot`, `k2`'s specification `callSpecC_knot_k2`). The hypotheses are the
    compilations (checked by `#guard` above for the empty module state) and the knot's entries. -/
theorem compileDecl_knot_main2_full [OvfRt] {T : MTy → TypeAttr} {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    {N : Bool} {ms ms' ms₂ ms₂' ms₃ ms₃' : PureVeir.Compiler.ModState} {fn fnK fnK2 : MFunc}
    (hc : PureVeir.Compiler.compileDecl PgM ms mapdS N = .ok (fn, ms')) (hN : N = false) (fuel : Nat)
    (hcK2 : PureVeir.Compiler.compileDecl PgM ms₃ k2dS N = .ok (fnK2, ms₃')) (fuelK2 : Nat)
    (fns : List (ByteArray × Nat × MFunc))
    (hf : fns.find? (fun q => q.1 == sym (mangle (nameStr mapN))) =
      some (sym (mangle (nameStr mapN)), fuel, fn))
    (hfk : fns.find? (fun q => q.1 == sym (mangle (nameStr k2N))) =
      some (sym (mangle (nameStr k2N)), fuelK2, fnK2))
    {sw : ByteArray} {Fw : Nat}
    (hfw : fns.find? (fun q => q.1 == RM.cloSym k2N) = some (sw, Fw, cloLit2 (mangle (nameStr k2N))))
    {s : ByteArray} {F : Nat}
    (hfa : fns.find? (fun q => q.1 == sym "pg_apply_1") = some (s, F, applyRCLit))
    (hcK : PureVeir.Compiler.compileDecl PgM ms₂ main2dS N = .ok (fnK, ms₂')) (n : Nat)
    {vy vxs : IVal} (hy : IVal.FirstClass vy) (hxs : IsList vxs) {U : List CEnt} {Tx : List Nat}
    {as : List Nat} (hlenA : as.length = 2) (has : ∀ a ∈ as, a < 2 ^ 64) {m m₀ : MemoryState}
    {D : List Nat} {G : List CEnt} (hv : CountViewD (U.map CEnt.a) D m₀ m) (hinv : HeapInv m₀)
    (hgl : GlobalsOK m₀)
    (hrel : ∀ j (h1 : j < [vy, vxs].length) (h2 : j < as.length), RObj RM m₀ [vy, vxs][j] as[j])
    (hch : CHeap U m G (as ++ Tx)) (hcl : CClosed G (as ++ Tx)) {Bk : Nat}
    (hb : total G (as ++ Tx) + (BfMain2 (A + 1) [vy, vxs] + Bk) < 2 ^ 32) (f : Nat) :
    OkOrFail (runFuncCFG T (knotRC T fi fns n) f fnK
        (as.map fun a => RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩)).toArray m)
      fun r => ∃ w, (∃ kf, evalCode PgM kf (bindParams [] (declParams main2Src) [vy, vxs])
          (altTail CMain2 (declParams main2Src) main2Body) = .ok w) ∧
        ∃ rv, r.2 = #[rv] ∧ CntPostE RM m₀ Tx Bk w rv r.1 := by
  obtain ⟨hi, hde, hfr, hal⟩ := knotRC_rt T fi fns n
  have hclo := cloSpec2C_knot hTp hfw k2clo_syms.1 k2clo_syms.2.1 k2clo_syms.2.2.1 k2clo_syms.2.2.2
    (callSpecC_knot_k2 (A := A) hT8 hT hT16 hT64 hTp fi hcK2 hN fuelK2 fns hfk)
  have hApp := applySpecC_knot_cloN hT8 hT hT16 hTp hfa (nf := 1) (by decide) (by decide) rfl rfl hclo
  have hA : ∀ n, ApplySpecC RM PgM (knotRC T fi fns n) (fun _ _ => A + 1) (fun vc _ => PK2 vc) :=
    fun n => ((hApp n).mono_pre (fun vc vx ⟨u, hu⟩ => ⟨[u], hu, rfl, trivial⟩)).mono_budget_pre
      (fun vc vx ⟨u, hu⟩ => by subst hu; simp [cloBudget])
  have hspec := callSpecC_knot_map (R := RM) (A := A + 1) (P := PK2) hT8 hT hT16 hT64 hTp fi hc hN
    fuel fns hf hA n
  exact compileDecl_cntJ_correct (B := BfMain2 (A + 1) [vy, vxs]) hT8 hT hT16 hT64 hTp fi hi hde hfr
    hal (d := main2dS) rfl (tys := [.obj, .obj]) rfl (by simp) rfl main2dS_self nodupMain2 hcK hN
    (fun k => rcDecl_fragJ (P := PM) (d := main2Src) (b := main2Body) rfl (by simp) nodupMain2
      hCmain2 hfvmain2 (main2Src_hS hspec hy hxs k))
    rfl hlenA has hv hinv hgl hrel hch hcl hb f

open Veir in
/-- **The partial path at `k2`** (arity 2): through the knot, `pg_apply_1` applies `pap k2 []`
    to one argument by the partial path (`applySpecC_knot_pap`); the premises hold for this
    program by `rfl` and `decide`. -/
theorem applySpecC_knot_k2_pap [OvfRt] {T : MTy → TypeAttr} {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) {fi : Nat}
    {fns : List (ByteArray × Nat × MFunc)} {s : ByteArray} {F : Nat}
    (hfa : fns.find? (fun q => q.1 == sym "pg_apply_1") = some (s, F, applyRCLit)) :
    ∀ n, ApplySpecC RM PgM (knotRC T fi fns n) (fun _ _ => 0)
      (fun vc _ => ∃ us, vc = .pap k2N us ∧ us.length = 0) :=
  applySpecC_knot_pap hT8 hT hT16 hTp hfa (by decide) rfl rfl (by decide)

end PureVeirTest.RCMapEx
