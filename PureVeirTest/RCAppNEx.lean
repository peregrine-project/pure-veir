import PureVeir
import PureVeirTest.RCProgKnotEx

/-!
# A closure application with two arguments through the partial path

The program `PA`: `k2 a b := return a` (of `RCMapEx`), `ap2 h a b := let r := h a b; return r`
(a closure application with two arguments: two `pg_apply_1` calls) and
`main3 a b := let f := pap k2 []; let r := ap2 f a b; return r`. In `main3`, the first
`pg_apply_1` of `ap2` takes the partial path (`pap k2 []` to `pap k2 [a]`), the second the
saturating path with one captured value (`k2 a b`).

`callSpecC_knot_PA`: the three declarations through the knot of the whole program
(`callSpecC_knot_progC`, the companion of `k2` from its compilation run); `main3_knot`: the
compiled `main3` returns the λpure result with the counting invariant. The hypotheses are the
compilations (checked by `#guard` for the empty module state) and the knot's entries.
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof
open PureVeirTest.RCKnotAdd PureVeirTest.RCJoinEx PureVeirTest.RCMapEx

namespace PureVeirTest.RCAppNEx

def hA : FVarId := ⟨Name.mkNum `_uniq 1300⟩
def aA : FVarId := ⟨Name.mkNum `_uniq 1301⟩
def bA : FVarId := ⟨Name.mkNum `_uniq 1302⟩
def rA : FVarId := ⟨Name.mkNum `_uniq 1303⟩
def ap2N : Name := `PureVeirTest.RCAppNEx.ap2

def dAp : LetDecl .impure := mkL rA (.fvar hA #[.fvar aA, .fvar bA])

/-- `ap2 h a b := let r := h a b; return r`. -/
def ap2Src : Decl .impure :=
  { name := ap2N, levelParams := [], type := .const `tobj [],
    params := #[{ fvarId := hA, binderName := `h, type := .const `tobj [], borrow := false },
      { fvarId := aA, binderName := `a, type := .const `tobj [], borrow := false },
      { fvarId := bA, binderName := `b, type := .const `tobj [], borrow := false }],
    value := .code (.let dAp (.return rA)), inlineAttr? := none }

def a3 : FVarId := ⟨Name.mkNum `_uniq 1310⟩
def b3 : FVarId := ⟨Name.mkNum `_uniq 1311⟩
def f3 : FVarId := ⟨Name.mkNum `_uniq 1312⟩
def r3 : FVarId := ⟨Name.mkNum `_uniq 1313⟩
def main3N : Name := `PureVeirTest.RCAppNEx.main3

def dF3 : LetDecl .impure := mkL f3 (.pap k2N #[])
def dR3 : LetDecl .impure := mkL r3 (.fap ap2N #[.fvar f3, .fvar a3, .fvar b3])
def main3Body : Code .impure := .let dF3 (.let dR3 (.return r3))

/-- `main3 a b := let f := pap k2 []; let r := ap2 f a b; return r`. -/
def main3Src : Decl .impure :=
  { name := main3N, levelParams := [], type := .const `tobj [],
    params := #[{ fvarId := a3, binderName := `a, type := .const `tobj [], borrow := false },
      { fvarId := b3, binderName := `b, type := .const `tobj [], borrow := false }],
    value := .code main3Body, inlineAttr? := none }

def PA : IProg := IProg.ofDecls [k2Src, ap2Src, main3Src]
def PgA : IProg := RC.rcProg PA true

/-- The runtime context: the companion symbols `f._clo`, the arities of `PgA`. -/
def RA : RtCtx :=
  { width := fun _ _ => 0, cloSym := fun f => sym (mangle (nameStr f) ++ "._clo"),
    arity := fun g => (PgA.arity? g).getD 0 }

instance : NoKinds RA := ⟨rfl, rfl⟩

def CK2A : RC.Ctx := RC.declCtx PA k2Src true
def CAp : RC.Ctx := RC.declCtx PA ap2Src true
def CM3 : RC.Ctx := RC.declCtx PA main3Src true

-- The pass's outputs and the compilations of the three declarations and of `k2`'s companion.
#guard match PureVeir.Compiler.compileDecl PgA {} (RC.rcDecl PA k2Src true) false with
  | .ok _ => true
  | .error _ => false
#guard match PureVeir.Compiler.compileDecl PgA {} (RC.rcDecl PA ap2Src true) false with
  | .ok _ => true
  | .error _ => false
#guard match PureVeir.Compiler.compileDecl PgA {} (RC.rcDecl PA main3Src true) false with
  | .ok _ => true
  | .error _ => false
#guard match PureVeir.Compiler.compileClo PgA {} k2N with
  | .ok (fn, _) => decide (fn = cloLitN (mangle (nameStr k2N)) 2)
  | .error _ => false
-- The pass consumes `h`, `a` and `b` at the application (no increment, no decrement).
#guard (RC.rcDecl PA ap2Src true).value == .code (.let dAp (.return rA))

/-! ## Facts of the program -/

@[simp] theorem ne_hA_aA : (hA == aA) = false := by decide
@[simp] theorem ne_hA_bA : (hA == bA) = false := by decide
@[simp] theorem ne_hA_rA : (hA == rA) = false := by decide
@[simp] theorem ne_aA_hA : (aA == hA) = false := by decide
@[simp] theorem ne_aA_bA : (aA == bA) = false := by decide
@[simp] theorem ne_aA_rA : (aA == rA) = false := by decide
@[simp] theorem ne_bA_hA : (bA == hA) = false := by decide
@[simp] theorem ne_bA_aA : (bA == aA) = false := by decide
@[simp] theorem ne_bA_rA : (bA == rA) = false := by decide
@[simp] theorem ne_rA_hA : (rA == hA) = false := by decide
@[simp] theorem ne_rA_aA : (rA == aA) = false := by decide
@[simp] theorem ne_rA_bA : (rA == bA) = false := by decide
@[simp] theorem ne_a3_b3 : (a3 == b3) = false := by decide
@[simp] theorem ne_a3_f3 : (a3 == f3) = false := by decide
@[simp] theorem ne_a3_r3 : (a3 == r3) = false := by decide
@[simp] theorem ne_b3_a3 : (b3 == a3) = false := by decide
@[simp] theorem ne_b3_f3 : (b3 == f3) = false := by decide
@[simp] theorem ne_b3_r3 : (b3 == r3) = false := by decide
@[simp] theorem ne_f3_a3 : (f3 == a3) = false := by decide
@[simp] theorem ne_f3_b3 : (f3 == b3) = false := by decide
@[simp] theorem ne_f3_r3 : (f3 == r3) = false := by decide
@[simp] theorem ne_r3_a3 : (r3 == a3) = false := by decide
@[simp] theorem ne_r3_b3 : (r3 == b3) = false := by decide
@[simp] theorem ne_r3_f3 : (r3 == f3) = false := by decide

theorem ck2_params_obj : ((declParams k2Src).all fun z => CK2A.isObj z) = true := by decide +kernel
theorem ck2_live : ((RC.live CK2A (.return aK2)).all fun z => (declParams k2Src).contains z) = true := by
  decide +kernel
theorem cap_params_obj : ((declParams ap2Src).all fun z => CAp.isObj z) = true := by decide +kernel
theorem cap_obj : CAp.isObj rA = true := by decide +kernel
theorem cap_live : ((RC.live CAp (.let dAp (.return rA))).all fun z => (declParams ap2Src).contains z) =
    true := by decide +kernel
theorem cm3_params_obj : ((declParams main3Src).all fun z => CM3.isObj z) = true := by decide +kernel
theorem cm3_obj : ([f3, r3].all fun z => CM3.isObj z) = true := by decide +kernel
theorem cm3_params_ap2 : CM3.params ap2N = some [true, true, true] := by decide +kernel
theorem cm3_live : ((RC.live CM3 main3Body).all fun z => (declParams main3Src).contains z) = true := by
  decide +kernel

theorem hCk2A : ∀ z ∈ declParams k2Src, CK2A.isObj z = true := List.all_eq_true.1 ck2_params_obj
theorem hfvk2A : ∀ z ∈ RC.live CK2A (.return aK2), z ∈ declParams k2Src := fun z hz =>
  List.contains_iff_mem.1 (List.all_eq_true.1 ck2_live z hz)
theorem hCap : ∀ z ∈ declParams ap2Src, CAp.isObj z = true := List.all_eq_true.1 cap_params_obj
theorem hfvap : ∀ z ∈ RC.live CAp (.let dAp (.return rA)), z ∈ declParams ap2Src := fun z hz =>
  List.contains_iff_mem.1 (List.all_eq_true.1 cap_live z hz)
theorem hCm3 : ∀ z ∈ declParams main3Src, CM3.isObj z = true := List.all_eq_true.1 cm3_params_obj
theorem hfvm3 : ∀ z ∈ RC.live CM3 main3Body, z ∈ declParams main3Src := fun z hz =>
  List.contains_iff_mem.1 (List.all_eq_true.1 cm3_live z hz)

theorem nodupAp : (declParams ap2Src).Nodup := by
  show [hA, aA, bA].Nodup
  refine List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩⟩⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨ne_of_beq_false ne_hA_aA, ne_of_beq_false ne_hA_bA⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact ne_of_beq_false ne_aA_bA

theorem nodupM3 : (declParams main3Src).Nodup :=
  show [a3, b3].Nodup from List.nodup_cons.2 ⟨fun h => by
    simp at h; exact absurd h (ne_of_beq_false (by decide : (a3 == b3) = false)),
    List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩⟩

theorem nodupK2A : (declParams k2Src).Nodup := nodupK2

theorem k2A_self : hasSelfTail k2Src.name (altTail CK2A (declParams k2Src) (.return aK2)) = false := by
  decide +kernel
theorem ap_self : hasSelfTail ap2Src.name (altTail CAp (declParams ap2Src) (.let dAp (.return rA))) =
    false := by decide +kernel
theorem m3_self : hasSelfTail main3Src.name (altTail CM3 (declParams main3Src) main3Body) = false := by
  decide +kernel

theorem sig_k2A : SigT PgA k2N (RC.rcDecl PA k2Src true) [.obj, .obj] .obj := ⟨rfl, ⟨_, rfl⟩, rfl, rfl⟩
theorem sig_ap2 : SigT PgA ap2N (RC.rcDecl PA ap2Src true) [.obj, .obj, .obj] .obj :=
  ⟨rfl, ⟨_, rfl⟩, rfl, rfl⟩

theorem objSig_k2A : ObjSig PgA k2N (RC.rcDecl PA k2Src true) := by
  refine ⟨rfl, ⟨_, rfl⟩, fun p hp => ?_, rfl⟩
  have e : (RC.rcDecl PA k2Src true).params = k2Src.params := rfl
  rw [e] at hp
  simp [k2Src] at hp
  rcases hp with rfl | rfl <;> rfl

theorem syms_of {s : String} (e : ∀ c : String, c ∈ ["pg_inc", "pg_dec", "pg_free", "pg_alloc"] → s ≠ c) :
    sym s ≠ sym "pg_inc" ∧ sym s ≠ sym "pg_dec" ∧ sym s ≠ sym "pg_free" ∧ sym s ≠ sym "pg_alloc" :=
  ⟨sym_ne (e _ (by simp)), sym_ne (e _ (by simp)), sym_ne (e _ (by simp)), sym_ne (e _ (by simp))⟩

theorem mangle_ap2 : mangle (nameStr ap2N) = "PureVeirTest.RCAppNEx.ap2" := by decide +kernel
theorem mangle_main3 : mangle (nameStr main3N) = "PureVeirTest.RCAppNEx.main3" := by decide +kernel

theorem ap2_syms : sym (mangle (nameStr ap2N)) ≠ sym "pg_inc" ∧ sym (mangle (nameStr ap2N)) ≠ sym "pg_dec" ∧
    sym (mangle (nameStr ap2N)) ≠ sym "pg_free" ∧ sym (mangle (nameStr ap2N)) ≠ sym "pg_alloc" := by
  rw [mangle_ap2]; exact syms_of (by decide)
theorem main3_syms : sym (mangle (nameStr main3N)) ≠ sym "pg_inc" ∧
    sym (mangle (nameStr main3N)) ≠ sym "pg_dec" ∧ sym (mangle (nameStr main3N)) ≠ sym "pg_free" ∧
    sym (mangle (nameStr main3N)) ≠ sym "pg_alloc" := by
  rw [mangle_main3]; exact syms_of (by decide)
theorem k2cloA_syms : RA.cloSym k2N ≠ sym "pg_inc" ∧ RA.cloSym k2N ≠ sym "pg_dec" ∧
    RA.cloSym k2N ≠ sym "pg_free" ∧ RA.cloSym k2N ≠ sym "pg_alloc" := by
  show sym (mangle (nameStr k2N) ++ "._clo") ≠ _ ∧ sym (mangle (nameStr k2N) ++ "._clo") ≠ _ ∧
    sym (mangle (nameStr k2N) ++ "._clo") ≠ _ ∧ sym (mangle (nameStr k2N) ++ "._clo") ≠ _
  rw [mangle_k2]; exact syms_of (by decide)

/-! ## Specifications -/

def gsA : List Name := [k2N, ap2N, main3N]
def CsA : List Name := [k2N]
def arA (g : Name) : Nat := (PgA.arity? g).getD 0

/-- The budgets: `k2` at `A`, `ap2` two steps of at most `A + 1` and its references, `main3`. -/
def BfA (A : Nat) (g : Name) : List IVal → Nat :=
  if g = ap2N then fun _ => 2 * (A + 1) + 3 else if g = main3N then fun _ => 2 * (A + 1) + 7
  else fun _ => A

/-- The preconditions: `ap2` on `pap k2 []` and two values, `main3` on two values. -/
def PreA (g : Name) : List IVal → Prop :=
  if g = ap2N then fun vs => ∃ va vb, vs = [.pap k2N [], va, vb]
  else if g = main3N then fun vs => vs.length = 2
  else fun _ => True

theorem k2_neA : (k2N = ap2N) = False ∧ (k2N = main3N) = False :=
  ⟨eq_false (by decide), eq_false (by decide)⟩
theorem main3_neA : (main3N = ap2N) = False := eq_false (by decide)

theorem bfA_k2 (A : Nat) : BfA A k2N = fun _ => A := by simp [BfA, k2_neA]
theorem bfA_ap2 (A : Nat) : BfA A ap2N = fun _ => 2 * (A + 1) + 3 := by simp [BfA]
theorem bfA_main3 (A : Nat) : BfA A main3N = fun _ => 2 * (A + 1) + 7 := by simp [BfA, main3_neA]
theorem preA_k2 : PreA k2N = fun _ => True := by simp [PreA, k2_neA]
theorem preA_ap2 : PreA ap2N = fun vs => ∃ va vb, vs = [.pap k2N [], va, vb] := by simp [PreA]
theorem preA_main3 : PreA main3N = fun vs => vs.length = 2 := by simp [PreA, main3_neA]
theorem arA_k2 : arA k2N = 2 := by decide +kernel
theorem arA_ap2 : arA ap2N = 3 := by decide +kernel
theorem arA_main3 : arA main3N = 2 := by decide +kernel
theorem parA_k2 : PgA.arity? k2N = some 2 := by decide +kernel

/-- The chain of `ap2`'s application on `pap k2 []`: the partial path, then the saturating path
    (`chainC_prog`). -/
theorem chain_ap2 (A : Nat) (va vb : IVal) :
    ChainC PgA (PapBudget arA (BfA A)) (PapPre CsA arA PreA) (A + 1) (.pap k2N []) [va, vb] :=
  chainC_prog (g := k2N) (by simp [CsA]) (by rw [arA_k2]; exact parA_k2) (by rw [arA_k2]; omega) [va, vb] []
    (by rw [arA_k2]; simp) fun _ => ⟨by simp [preA_k2], by simp [bfA_k2, arA_k2]⟩

variable {c : Veir.CallOracle} {A : Nat}

/-- `k2`'s source body has the source judgment. -/
theorem k2A_hS (vs : List IVal) (hlen : vs.length = k2Src.params.size) (hfc : ∀ v ∈ vs, IVal.FirstClass v)
    (k : Nat) : SrcLJ RA PgA c CK2A [] (paramEnv k2Src [.obj, .obj] k) (bindParams [] (declParams k2Src) vs)
      A (.return aK2) := by
  match vs, hlen with
  | [va, vb], _ =>
    have e : (paramEnv k2Src [.obj, .obj] k).vars =
        ((∅ : Std.HashMap FVarId (String × RTy)).insert aK2 (nm "x" k, .obj)).insert bK2
          (nm "x" (k + 1), .obj) := rfl
    exact .ret CK2A [] _ _ A aK2 (nm "x" k) va
      (by rw [e]; simp only [Std.HashMap.getElem?_insert, ne_bK2_aK2, beq_self_eq_true,
        Bool.false_eq_true, ite_false, ite_true])
      (by simp [bindParams, declParams, k2Src, IEnv.find?_cons]) (hfc va (by simp))

/-- **`ap2`'s source body has the source judgment** under the program's `ApplySpecC`: the rule
    `appN` (two arguments, the chain `chain_ap2`), then `return`. -/
theorem ap2_hS (hspec : ApplySpecC RA PgA c (PapBudget arA (BfA A)) (PapPre CsA arA PreA))
    {va vb : IVal} (hfa : IVal.FirstClass va) (hfb : IVal.FirstClass vb) (k : Nat) :
    SrcLJ RA PgA c CAp [] (paramEnv ap2Src [.obj, .obj, .obj] k)
      (bindParams [] (declParams ap2Src) [.pap k2N [], va, vb]) (2 * (A + 1) + 3) (.let dAp (.return rA)) := by
  have hρ : bindParams [] (declParams ap2Src) [.pap k2N [], va, vb] =
      [(bA, vb), (aA, va), (hA, .pap k2N [])] := rfl
  rw [hρ]
  have hM : (paramEnv ap2Src [.obj, .obj, .obj] k).vars =
      (((∅ : Std.HashMap FVarId (String × RTy)).insert hA (nm "x" k, .obj)).insert aA
        (nm "x" (k + 1), .obj)).insert bA (nm "x" (k + 2), .obj) := rfl
  refine .appN CAp [] _ _ (2 * (A + 1) + 3) (PapBudget arA (BfA A)) (PapPre CsA arA PreA) (A + 1) 0 dAp _ hA
    #[.fvar aA, .fvar bA] [aA, bA] (.pap k2N []) [va, vb] rfl rfl rfl
    ⟨nm "x" k, by rw [hM]; simp only [Std.HashMap.getElem?_insert, ne_hA_aA, ne_hA_bA, ne_hA_rA, ne_aA_hA, ne_aA_bA, ne_aA_rA, ne_bA_hA, ne_bA_aA, ne_bA_rA, ne_rA_hA, ne_rA_aA, ne_rA_bA, ne_a3_b3, ne_a3_f3, ne_a3_r3, ne_b3_a3, ne_b3_f3, ne_b3_r3, ne_f3_a3, ne_f3_b3, ne_f3_r3, ne_r3_a3, ne_r3_b3, ne_r3_f3, beq_self_eq_true, Bool.false_eq_true, ite_false, ite_true, Std.HashMap.getElem?_empty]⟩
    (fun z hz => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact ⟨nm "x" (k + 1), by rw [hM]; simp only [Std.HashMap.getElem?_insert, ne_hA_aA, ne_hA_bA, ne_hA_rA, ne_aA_hA, ne_aA_bA, ne_aA_rA, ne_bA_hA, ne_bA_aA, ne_bA_rA, ne_rA_hA, ne_rA_aA, ne_rA_bA, ne_a3_b3, ne_a3_f3, ne_a3_r3, ne_b3_a3, ne_b3_f3, ne_b3_r3, ne_f3_a3, ne_f3_b3, ne_f3_r3, ne_r3_a3, ne_r3_b3, ne_r3_f3, beq_self_eq_true, Bool.false_eq_true, ite_false, ite_true, Std.HashMap.getElem?_empty]⟩
      · exact ⟨nm "x" (k + 2), by rw [hM]; simp only [Std.HashMap.getElem?_insert, ne_hA_aA, ne_hA_bA, ne_hA_rA, ne_aA_hA, ne_aA_bA, ne_aA_rA, ne_bA_hA, ne_bA_aA, ne_bA_rA, ne_rA_hA, ne_rA_aA, ne_rA_bA, ne_a3_b3, ne_a3_f3, ne_a3_r3, ne_b3_a3, ne_b3_f3, ne_b3_r3, ne_f3_a3, ne_f3_b3, ne_f3_r3, ne_r3_a3, ne_r3_b3, ne_r3_f3, beq_self_eq_true, Bool.false_eq_true, ite_false, ite_true, Std.HashMap.getElem?_empty]⟩)
    (by simp [IEnv.find?_cons]) trivial
    (.cons ⟨by simp [IEnv.find?_cons], hfa⟩ (.cons ⟨by simp [IEnv.find?_cons], hfb⟩ .nil))
    hspec (chain_ap2 A va vb) (by rw [hM]; simp [dAp, mkL, Std.HashMap.getElem?_insert]) cap_obj
    (by simp only [List.length_cons, List.length_nil]; omega) fun r w hw => ?_
  exact .ret CAp [] _ _ 0 rA r w (by simp [dAp, mkL]) (by simp [dAp, mkL, IEnv.find?_cons]) hw

/-- `ap2_hS` with `SrcLJ.appNR` (the continuation for the application's results only). -/
theorem ap2_hSR (hspec : ApplySpecC RA PgA c (PapBudget arA (BfA A)) (PapPre CsA arA PreA))
    {va vb : IVal} (hfa : IVal.FirstClass va) (hfb : IVal.FirstClass vb) (k : Nat) :
    SrcLJ RA PgA c CAp [] (paramEnv ap2Src [.obj, .obj, .obj] k)
      (bindParams [] (declParams ap2Src) [.pap k2N [], va, vb]) (2 * (A + 1) + 3) (.let dAp (.return rA)) := by
  have hρ : bindParams [] (declParams ap2Src) [.pap k2N [], va, vb] =
      [(bA, vb), (aA, va), (hA, .pap k2N [])] := rfl
  rw [hρ]
  have hM : (paramEnv ap2Src [.obj, .obj, .obj] k).vars =
      (((∅ : Std.HashMap FVarId (String × RTy)).insert hA (nm "x" k, .obj)).insert aA
        (nm "x" (k + 1), .obj)).insert bA (nm "x" (k + 2), .obj) := rfl
  refine .appNR CAp [] _ _ (2 * (A + 1) + 3) (PapBudget arA (BfA A)) (PapPre CsA arA PreA) (A + 1) 0 dAp _ hA
    #[.fvar aA, .fvar bA] [aA, bA] (.pap k2N []) [va, vb] rfl rfl rfl
    ⟨nm "x" k, by rw [hM]; simp only [Std.HashMap.getElem?_insert, ne_hA_aA, ne_hA_bA, ne_hA_rA, ne_aA_hA, ne_aA_bA, ne_aA_rA, ne_bA_hA, ne_bA_aA, ne_bA_rA, ne_rA_hA, ne_rA_aA, ne_rA_bA, ne_a3_b3, ne_a3_f3, ne_a3_r3, ne_b3_a3, ne_b3_f3, ne_b3_r3, ne_f3_a3, ne_f3_b3, ne_f3_r3, ne_r3_a3, ne_r3_b3, ne_r3_f3, beq_self_eq_true, Bool.false_eq_true, ite_false, ite_true, Std.HashMap.getElem?_empty]⟩
    (fun z hz => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact ⟨nm "x" (k + 1), by rw [hM]; simp only [Std.HashMap.getElem?_insert, ne_hA_aA, ne_hA_bA, ne_hA_rA, ne_aA_hA, ne_aA_bA, ne_aA_rA, ne_bA_hA, ne_bA_aA, ne_bA_rA, ne_rA_hA, ne_rA_aA, ne_rA_bA, ne_a3_b3, ne_a3_f3, ne_a3_r3, ne_b3_a3, ne_b3_f3, ne_b3_r3, ne_f3_a3, ne_f3_b3, ne_f3_r3, ne_r3_a3, ne_r3_b3, ne_r3_f3, beq_self_eq_true, Bool.false_eq_true, ite_false, ite_true, Std.HashMap.getElem?_empty]⟩
      · exact ⟨nm "x" (k + 2), by rw [hM]; simp only [Std.HashMap.getElem?_insert, ne_hA_aA, ne_hA_bA, ne_hA_rA, ne_aA_hA, ne_aA_bA, ne_aA_rA, ne_bA_hA, ne_bA_aA, ne_bA_rA, ne_rA_hA, ne_rA_aA, ne_rA_bA, ne_a3_b3, ne_a3_f3, ne_a3_r3, ne_b3_a3, ne_b3_f3, ne_b3_r3, ne_f3_a3, ne_f3_b3, ne_f3_r3, ne_r3_a3, ne_r3_b3, ne_r3_f3, beq_self_eq_true, Bool.false_eq_true, ite_false, ite_true, Std.HashMap.getElem?_empty]⟩)
    (by simp [IEnv.find?_cons]) trivial
    (.cons ⟨by simp [IEnv.find?_cons], hfa⟩ (.cons ⟨by simp [IEnv.find?_cons], hfb⟩ .nil))
    hspec (chain_ap2 A va vb) (by rw [hM]; simp [dAp, mkL, Std.HashMap.getElem?_insert]) cap_obj
    (by simp only [List.length_cons, List.length_nil]; omega) fun r w hw _ => ?_
  exact .ret CAp [] _ _ 0 rA r w (by simp [dAp, mkL]) (by simp [dAp, mkL, IEnv.find?_cons]) hw

/-- **`main3`'s source body has the source judgment** under `ap2`'s specification: the rule
    `pap` (no captured value), the call of `ap2`, `return`. -/
theorem main3_hS (hspec : CallSpecC RA PgA c ap2N 3 (fun _ => 2 * (A + 1) + 3)
      (fun vs => ∃ va vb, vs = [.pap k2N [], va, vb]))
    {va vb : IVal} (hfa : IVal.FirstClass va) (hfb : IVal.FirstClass vb) (k : Nat) :
    SrcLJ RA PgA c CM3 [] (paramEnv main3Src [.obj, .obj] k)
      (bindParams [] (declParams main3Src) [va, vb]) (2 * (A + 1) + 7) main3Body := by
  have hρ : bindParams [] (declParams main3Src) [va, vb] = [(b3, vb), (a3, va)] := rfl
  rw [hρ]
  have hM : (paramEnv main3Src [.obj, .obj] k).vars =
      ((∅ : Std.HashMap FVarId (String × RTy)).insert a3 (nm "x" k, .obj)).insert b3
        (nm "x" (k + 1), .obj) := rfl
  refine .pap CM3 [] _ _ [] (2 * (A + 1) + 7) dF3 _ k2N (RC.rcDecl PA k2Src true)
    [.obj, .obj] .obj #[] [] rfl rfl sig_k2A rfl (by decide +kernel)
    (by decide +kernel) rfl .nil (fun z hz => by cases hz) (by simp)
    (by rw [hM]; simp [dF3, mkL, Std.HashMap.getElem?_insert])
    (List.all_eq_true.1 cm3_obj f3 (by simp)) (by simp only [List.length_nil]; omega) fun r => ?_
  have e1 : ((paramEnv main3Src [.obj, .obj] k).vars.insert dF3.fvarId (r, .obj))[f3]? =
      some (r, .obj) := by simp [dF3, mkL]
  have e2 : ((paramEnv main3Src [.obj, .obj] k).vars.insert dF3.fvarId (r, .obj))[a3]? =
      some (nm "x" k, .obj) := by
    rw [hM]; simp only [dF3, mkL, Std.HashMap.getElem?_insert, ne_a3_b3, ne_a3_f3, ne_b3_a3, ne_b3_f3, ne_f3_a3, ne_f3_b3, beq_self_eq_true, Bool.false_eq_true, ite_false, ite_true]
  have e3 : ((paramEnv main3Src [.obj, .obj] k).vars.insert dF3.fvarId (r, .obj))[b3]? =
      some (nm "x" (k + 1), .obj) := by
    rw [hM]; simp only [dF3, mkL, Std.HashMap.getElem?_insert, ne_a3_b3, ne_a3_f3, ne_b3_a3, ne_b3_f3, ne_f3_a3, ne_f3_b3, beq_self_eq_true, Bool.false_eq_true, ite_false, ite_true]
  have e4 : ((paramEnv main3Src [.obj, .obj] k).vars.insert dF3.fvarId (r, .obj))[r3]? = none := by
    rw [hM]; simp [dF3, mkL, Std.HashMap.getElem?_insert]
  refine .call CM3 [] { paramEnv main3Src [.obj, .obj] k with
      vars := (paramEnv main3Src [.obj, .obj] k).vars.insert dF3.fvarId (r, .obj) }
    ((dF3.fvarId, IVal.pap k2N []) :: [(b3, vb), (a3, va)]) [f3, a3, b3]
    (2 * (A + 1) + 7 - [].length - 1) (fun _ => 2 * (A + 1) + 3)
    (fun vs => ∃ va vb, vs = [.pap k2N [], va, vb]) 0
    dR3 _ ap2N #[.fvar f3, .fvar a3, .fvar b3] [.pap k2N [], va, vb] (RC.rcDecl PA ap2Src true)
    [.obj, .obj, .obj] [true, true, true] rfl rfl rfl
    (.cons ⟨by simp [dF3, mkL, IEnv.find?_cons], trivial⟩
      (.cons ⟨by simp [dF3, mkL, IEnv.find?_cons], hfa⟩ (.cons ⟨by simp [dF3, mkL, IEnv.find?_cons], hfb⟩ .nil)))
    (fun z hz => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl
      · exact ⟨r, e1⟩
      · exact ⟨nm "x" k, e2⟩
      · exact ⟨nm "x" (k + 1), e3⟩)
    sig_ap2 (by simp) rfl cm3_params_ap2 (by simp) hspec ⟨va, vb, rfl⟩
    e4 (List.all_eq_true.1 cm3_obj r3 (by simp)) (by simp only [List.length_cons, List.length_nil]; omega)
    fun r' w hw => ?_
  exact .ret CM3 [] _ _ 0 r3 r' w (by simp [dR3, mkL]) (by simp [dR3, mkL, IEnv.find?_cons]) hw

/-! ## The whole program through the knot -/

open Veir in
/-- **The program `PA` through the knot**: `k2`, `ap2` and `main3` satisfy their specifications at
    every level of the knot holding the three compiled declarations, `k2`'s compiled companion and
    the emitted `pg_apply_1` (`callSpecC_knot_progC`). The hypotheses are the compilations and the
    knot's entries. -/
theorem callSpecC_knot_PA [OvfRt] {T : MTy → TypeAttr} {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat) (A : Nat)
    {N : Bool} (hN : N = false) (fns : List (ByteArray × Nat × MFunc))
    {ms₁ ms₁' ms₂ ms₂' ms₃ ms₃' ms₄ ms₄' : ModState} {fn₁ fn₂ fn₃ fc : MFunc} {u₁ u₂ u₃ w₁ : Nat}
    {s₁ : ByteArray}
    (hc₁ : PureVeir.Compiler.compileDecl PgA ms₁ (RC.rcDecl PA k2Src true) N = .ok (fn₁, ms₁'))
    (hf₁ : fns.find? (fun q => q.1 == sym (mangle (nameStr k2N))) = some (sym (mangle (nameStr k2N)), u₁, fn₁))
    (hc₂ : PureVeir.Compiler.compileDecl PgA ms₂ (RC.rcDecl PA ap2Src true) N = .ok (fn₂, ms₂'))
    (hf₂ : fns.find? (fun q => q.1 == sym (mangle (nameStr ap2N))) = some (sym (mangle (nameStr ap2N)), u₂, fn₂))
    (hc₃ : PureVeir.Compiler.compileDecl PgA ms₃ (RC.rcDecl PA main3Src true) N = .ok (fn₃, ms₃'))
    (hf₃ : fns.find? (fun q => q.1 == sym (mangle (nameStr main3N))) =
      some (sym (mangle (nameStr main3N)), u₃, fn₃))
    (hk : PureVeir.Compiler.compileClo PgA ms₄ k2N = .ok (fc, ms₄'))
    (hw : fns.find? (fun q => q.1 == RA.cloSym k2N) = some (s₁, w₁, fc))
    {s : ByteArray} {F : Nat}
    (hfa : fns.find? (fun q => q.1 == sym "pg_apply_1") = some (s, F, applyRCLit)) :
    ∀ n, ∀ g ∈ gsA, CallSpecC RA PgA (knotRC T fi fns n) g (arA g) (BfA A g) (PreA g) := by
  refine (callSpecC_knot_progC hT8 hT hT16 hT64 hTp fi fns gsA CsA arA (BfA A) PreA hN ?_
    (by simp [CsA, gsA]) hfa ?_ ?_ ?_ ?_).1
  · intro g hg
    simp only [gsA, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · -- `k2`
      refine knotDeclJA_of_src (P := PA) (d := k2Src) (b := .return aK2) (tys := [.obj, .obj]) rfl rfl rfl
        (by simp) rfl nodupK2A hCk2A hfvk2A k2A_self hc₁ hf₁ k2_syms.1 k2_syms.2.1 k2_syms.2.2.1
        k2_syms.2.2.2 (by rw [arA_k2]; rfl) fun c hspecs hA vs hlen hfc hpre k => ?_
      rw [bfA_k2]
      exact k2A_hS vs hlen hfc k
    · -- `ap2`
      refine knotDeclJA_of_src (P := PA) (d := ap2Src) (b := .let dAp (.return rA)) (tys := [.obj, .obj, .obj])
        rfl rfl rfl (by simp) rfl nodupAp hCap hfvap ap_self hc₂ hf₂ ap2_syms.1 ap2_syms.2.1 ap2_syms.2.2.1
        ap2_syms.2.2.2 (by rw [arA_ap2]; rfl) fun c hspecs hA vs hlen hfc hpre k => ?_
      rw [preA_ap2] at hpre
      obtain ⟨va, vb, rfl⟩ := hpre
      rw [bfA_ap2]
      exact ap2_hS hA (hfc va (by simp)) (hfc vb (by simp)) k
    · -- `main3`
      refine knotDeclJA_of_src (P := PA) (d := main3Src) (b := main3Body) (tys := [.obj, .obj]) rfl rfl rfl
        (by simp) rfl nodupM3 hCm3 hfvm3 m3_self hc₃ hf₃ main3_syms.1 main3_syms.2.1 main3_syms.2.2.1
        main3_syms.2.2.2 (by rw [arA_main3]; rfl) fun c hspecs hA vs hlen hfc hpre k => ?_
      have hs := hspecs ap2N (by simp [gsA])
      rw [arA_ap2, bfA_ap2, preA_ap2] at hs
      match vs, hlen with
      | [va, vb], _ =>
        rw [bfA_main3]
        exact main3_hS hs (hfc va (by simp)) (hfc vb (by simp)) k
  · intro g hg
    simp only [CsA, List.mem_cons, List.not_mem_nil, or_false] at hg
    subst hg
    exact ⟨_, ms₄, ms₄', fc, s₁, w₁, objSig_k2A, by rw [arA_k2]; rfl, hk, hw⟩
  · intro g hg
    simp only [CsA, List.mem_cons, List.not_mem_nil, or_false] at hg
    subst hg
    exact k2cloA_syms
  · intro g hg
    simp only [CsA, List.mem_cons, List.not_mem_nil, or_false] at hg
    subst hg; rfl
  · intro g hg
    simp only [CsA, List.mem_cons, List.not_mem_nil, or_false] at hg
    subst hg; rw [arA_k2]; decide

open Veir in
/-- **`main3` end to end through the knot**: the compiled `main3`, called at any level `n + 1` of
    the knot on two references related to `va` and `vb`, fails or returns one reference related to
    the λpure result of `main3 va vb` (`ap2 (pap k2 []) va vb`: one partial and one saturating
    application by `pg_apply_1`), with the counting invariant for the caller's references. -/
theorem main3_knot [OvfRt] {T : MTy → TypeAttr} {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat) (A : Nat)
    {N : Bool} (hN : N = false) (fns : List (ByteArray × Nat × MFunc))
    {ms₁ ms₁' ms₂ ms₂' ms₃ ms₃' ms₄ ms₄' : ModState} {fn₁ fn₂ fn₃ fc : MFunc} {u₁ u₂ u₃ w₁ : Nat}
    {s₁ : ByteArray}
    (hc₁ : PureVeir.Compiler.compileDecl PgA ms₁ (RC.rcDecl PA k2Src true) N = .ok (fn₁, ms₁'))
    (hf₁ : fns.find? (fun q => q.1 == sym (mangle (nameStr k2N))) = some (sym (mangle (nameStr k2N)), u₁, fn₁))
    (hc₂ : PureVeir.Compiler.compileDecl PgA ms₂ (RC.rcDecl PA ap2Src true) N = .ok (fn₂, ms₂'))
    (hf₂ : fns.find? (fun q => q.1 == sym (mangle (nameStr ap2N))) = some (sym (mangle (nameStr ap2N)), u₂, fn₂))
    (hc₃ : PureVeir.Compiler.compileDecl PgA ms₃ (RC.rcDecl PA main3Src true) N = .ok (fn₃, ms₃'))
    (hf₃ : fns.find? (fun q => q.1 == sym (mangle (nameStr main3N))) =
      some (sym (mangle (nameStr main3N)), u₃, fn₃))
    (hk : PureVeir.Compiler.compileClo PgA ms₄ k2N = .ok (fc, ms₄'))
    (hw : fns.find? (fun q => q.1 == RA.cloSym k2N) = some (s₁, w₁, fc))
    {s : ByteArray} {F : Nat}
    (hfa : fns.find? (fun q => q.1 == sym "pg_apply_1") = some (s, F, applyRCLit))
    (n : Nat) {U G : List CEnt} {Tx : List Nat} {va vb : IVal} {pa' pb : Nat} {k : Nat}
    {m m₀ : MemoryState} {D : List Nat}
    (hv : CountViewD (U.map CEnt.a) D m₀ m) (hinv : HeapInv m₀) (hgl : GlobalsOK m₀)
    (hra : RObj RA m₀ va pa') (hrb : RObj RA m₀ vb pb) (hpa : pa' < 2 ^ 64) (hpb : pb < 2 ^ 64)
    (hch : CHeap U m G (pa' :: pb :: Tx)) (hcl : CClosed G (pa' :: pb :: Tx))
    (hb : total G (pa' :: pb :: Tx) + (2 * (A + 1) + 7 + k) < 2 ^ 32) :
    OkOrFail (knotRC T fi fns (n + 1) (sym (mangle (nameStr main3N)))
        #[.addr (.val ⟨UInt64.ofNat pa'⟩), .addr (.val ⟨UInt64.ofNat pb⟩)] m)
      fun r => ∃ w, (∃ kf, callDecl PgA kf main3N [va, vb] = .ok w) ∧ IVal.FirstClass w ∧ ∃ p,
        r.2 = #[.addr (.val ⟨UInt64.ofNat p⟩)] ∧ p < 2 ^ 64 ∧
        ∃ (U' : List CEnt) (m₀' : MemoryState) (D' : List Nat) (G' : List CEnt),
          CountViewD (U'.map CEnt.a) D' m₀' r.1 ∧ HeapInv m₀' ∧ Extends m₀ m₀' ∧ RObj RA m₀' w p ∧
          CHeap U' r.1 G' (p :: Tx) ∧ CClosed G' (p :: Tx) ∧ total G' (p :: Tx) + k < 2 ^ 32 := by
  have hs := callSpecC_knot_PA hT8 hT hT16 hT64 hTp fi A hN fns hc₁ hf₁ hc₂ hf₂ hc₃ hf₃ hk hw hfa (n + 1)
    main3N (by simp [gsA])
  rw [arA_main3, bfA_main3, preA_main3] at hs
  exact hs.spec U G [pa', pb] Tx [va, vb] k m m₀ D hv hinv hgl rfl rfl
    (fun j h1 h2 => by
      match j, h1 with
      | 0, _ => exact hra
      | 1, _ => exact hrb)
    (by simp; exact ⟨hpa, hpb⟩) hch hcl hb rfl

end PureVeirTest.RCAppNEx
