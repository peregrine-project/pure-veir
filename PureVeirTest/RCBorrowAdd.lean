import PureVeir.Proof.RCBorrowKnot
import PureVeir.Compiler.RCBorrow

/-!
# The pass with borrowed parameters on `add`: a borrowed parameter in the knot

An instance of `PureVeir/Proof/RCBorrowKnot.lean` (a test file, as the owned-only instances).

`add x y := cases x | z => return y | s => let n := x.0; let r := add n y; let s := s r; return s`
on unary naturals (the owned-only example, the whole-program `More.add`), in a program whose entry `main` calls
`add`. Borrow inference (`RCB.inferBorrow … false`) makes `x` borrowed (it is only read: cased on
and projected, the projection passed to a borrowed parameter) and `y` owned (returned):
`sb_add`. The pass with these flags (`RCB.rcDeclB … true false`) gives (`#guard`, printed forms)

```
cases x | z => return y
        | s => let n := x.0; inc n; let r := add n y; dec n; let s := s r; init s; return s
```

no `dec x` (the owned-only pass has one in each alternative): the caller keeps `x`'s reference. The
projection `n` is incremented (`projB := false`), passed to the borrowed parameter without moving
its reference and decremented after the call.

`addB_hF`: the body is in `RCFragB` with `x` accessible and `y` owned, under `add`'s own
specification `CallSpecCB … [false, true]`, for every input whose first argument is a unary
natural, with the owned-only budget `lnDepth x + 1`. `callSpecCB_knot_addB` and `compileDecl_knotB_addB`
apply the knot; `compileDecl_knotB_addB_z` meets the start-memory hypotheses with boxed inputs.
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof

namespace PureVeirTest.RCBorrowAdd

def xV : FVarId := ⟨Name.mkNum `_rcbadd 1⟩
def yV : FVarId := ⟨Name.mkNum `_rcbadd 2⟩
def nV : FVarId := ⟨Name.mkNum `_rcbadd 3⟩
def rV : FVarId := ⟨Name.mkNum `_rcbadd 4⟩
def sV : FVarId := ⟨Name.mkNum `_rcbadd 5⟩
def zM : FVarId := ⟨Name.mkNum `_rcbadd 6⟩
def oM : FVarId := ⟨Name.mkNum `_rcbadd 7⟩
def mM : FVarId := ⟨Name.mkNum `_rcbadd 8⟩

def ciZ : CtorInfo := { name := `RCBorrowAdd.LN.z, cidx := 0, size := 0, usize := 0, ssize := 0 }
def ciS : CtorInfo := { name := `RCBorrowAdd.LN.s, cidx := 1, size := 1, usize := 0, ssize := 0 }

def addN : Name := `RCBorrowAdd.add
def mainN : Name := `RCBorrowAdd.main

def tobj : Expr := .const `tobj []

def pX : Param .impure := { fvarId := xV, binderName := `x, type := tobj, borrow := false }
def pY : Param .impure := { fvarId := yV, binderName := `y, type := tobj, borrow := false }

def dN : LetDecl .impure := { fvarId := nV, binderName := `n, type := tobj, value := .oproj 0 xV }
def dR : LetDecl .impure :=
  { fvarId := rV, binderName := `r, type := tobj, value := .fap addN #[.fvar nV, .fvar yV] }
def dS : LetDecl .impure := { fvarId := sV, binderName := `s, type := tobj, value := .ctor ciS #[.fvar rV] }

/-- `add` before the pass. -/
def bodySrc : Code .impure :=
  .cases (.mk `tobj tobj xV #[.ctorAlt ciZ (.return yV) rfl,
    .ctorAlt ciS (.let dN (.let dR (.let dS (.return sV)))) rfl])

def addSrc : Decl .impure :=
  { name := addN, levelParams := [], type := tobj, params := #[pX, pY], value := .code bodySrc,
    inlineAttr? := none }

/-- `main := add (s z) z`. -/
def mainSrc : Decl .impure :=
  { name := mainN, levelParams := [], type := tobj, params := #[], inlineAttr? := none,
    value := .code (.let { fvarId := zM, binderName := `z, type := tobj, value := .ctor ciZ #[] }
      (.let { fvarId := oM, binderName := `o, type := tobj, value := .ctor ciS #[.fvar zM] }
        (.let { fvarId := mM, binderName := `m, type := tobj, value := .fap addN #[.fvar oM, .fvar zM] }
          (.return mM)))) }

def PS : IProg := IProg.ofDecls [mainSrc, addSrc]

/-- The inferred signature (projections incremented, `projB := false`). -/
def SB : RCB.Sig := RCB.inferBorrow PS [mainN] false

/-- **Borrow inference makes `x` borrowed and `y` owned.** -/
theorem sb_add : SB.flags addN = some [false, true] := by decide +kernel

theorem flags_add : RCB.paramFlagsB PS SB addN = some [false, true] := by decide +kernel

/-! ## The pass's output -/

/-- The `s` alternative after the pass. -/
def codeS : Code .impure :=
  .let dN (.inc nV 1 true false (.let dR (.dec nV 1 true false none (.let dS
    (RC.mkInit dS.fvarId (RC.initWord ciS.cidx ciS.size (ctorBytes ciS.size ciS.usize ciS.ssize))
      (.return dS.fvarId))) rfl)) rfl)

def bodyAdd : Code .impure :=
  .cases (.mk `tobj tobj xV #[.ctorAlt ciZ (.return yV) rfl, .ctorAlt ciS codeS rfl])

/-- `add` after the pass. -/
def addRCB : Decl .impure := { addSrc with value := .code bodyAdd }

/-- A printed form of a body (variables, values, `inc`/`dec` flags, alternatives). -/
partial def showC : Code .impure → String
  | .let d k => s!"let {d.fvarId.name} : {d.type} := {match d.value with
      | .oproj i x => s!"proj {i} {x.name}"
      | .fap f as => s!"fap {f} {as.toList.map fun (a : Arg .impure) => match a with | Arg.fvar x => toString x.name | _ => "?"}"
      | .ctor ci as => s!"ctor {ci.name} {ci.cidx} {ci.size} {as.toList.map fun (a : Arg .impure) => match a with | Arg.fvar x => toString x.name | _ => "?"}"
      | _ => "other"};\n" ++ showC k
  | .inc x n cc pp k _ => s!"inc {x.name} {n} {cc} {pp};\n" ++ showC k
  | .dec x n cc pp o k _ => s!"dec {x.name} {n} {cc} {pp} {o};\n" ++ showC k
  | .cases cs => s!"cases {cs.discr.name} [\n" ++ String.intercalate "|\n" (cs.alts.toList.map fun a => match a with
      | .ctorAlt i c _ => s!"alt {i.name} {i.cidx} {i.size} =>\n" ++ showC c
      | .default c => "default =>\n" ++ showC c) ++ "]"
  | .return x => s!"return {x.name}"
  | _ => "other"

-- The pass with borrowed parameters (inferred flags, counted headers, `projB := false`) turns
-- `add` into `addRCB` (same printed body).
#guard (match (RCB.rcDeclB PS SB addSrc true false).value, addRCB.value with
  | .code b₁, .code b₂ => showC b₁ == showC b₂
  | _, _ => false)

-- The owned-only pass decrements `x` in both alternatives; this one does not.
#guard (match (RC.rcDecl PS addSrc true).value with
  | .code b => ((showC b).splitOn s!"dec {xV.name}").length == 3
  | _ => false)

def PgB : IProg := IProg.ofDecls [addRCB]

/-! ## The derivation -/

/-- The unary naturals. -/
inductive IsLN : IVal → Prop
  | z : IsLN (.ctor ciZ [] [])
  | s {v : IVal} : IsLN v → IsLN (.ctor ciS [v] [])

def lnDepth : IVal → Nat
  | .ctor _ (v :: _) _ => lnDepth v + 1
  | _ => 0

/-- The owned-only budget of `add`. -/
def addBf : List IVal → Nat
  | [x, _] => lnDepth x + 1
  | _ => 0

def addPre (vs : List IVal) : Prop := ∃ x y, vs = [x, y] ∧ IsLN x

theorem IsLN.firstClass {v : IVal} (h : IsLN v) : IVal.FirstClass v := by
  cases h <;> trivial

theorem ne_nx : (nV == xV) = false := by decide
theorem ne_ny : (nV == yV) = false := by decide
theorem ne_rn : (rV == nV) = false := by decide
theorem ne_ry : (rV == yV) = false := by decide
theorem ne_yx : (yV == xV) = false := by decide

theorem sig_addB : SigT PgB addN addRCB [.obj, .obj] .obj :=
  ⟨rfl, ⟨bodyAdd, rfl⟩, rfl, rfl⟩

theorem selT_add : selT [false, true] [nV, yV] = [yV] := rfl
theorem selF_add : selF [false, true] [nV, yV] = [nV] := rfl

variable {R : RtCtx} [NoKinds R] {c : Veir.CallOracle} {Tx : List Nat}

/-- The `s` alternative with `x` accessible and `y` owned: `let n := x.0; inc n; let r := add n y;
    dec n; let s := s r; init s; return s`, under `add`'s specification with flags
    `[false, true]`. -/
theorem fragS {env : PureVeir.Compiler.Env} {ρ : IEnv} {qx qy : String} {vn vy : IVal} {B : Nat}
    (hx : env.vars[xV]? = some (qx, .obj)) (hy : env.vars[yV]? = some (qy, .obj))
    (hvx : ρ.find? xV = some (.ctor ciS [vn] [])) (hvy : ρ.find? yV = some vy)
    (hfy : IVal.FirstClass vy) (hn : IsLN vn) (hB : lnDepth vn + 2 ≤ B)
    (hspec : CallSpecCB R PgB c addN [false, true] addBf addPre) :
    RCFragB R PgB c Tx env ρ [yV] [xV] B codeS := by
  refine .oproj env ρ [yV] [xV] B dN _ 0 xV qx ciS [vn] [] vn rfl rfl hx hvx (by decide) rfl hn.firstClass
    (Or.inr List.mem_cons_self) (by simp [dN, nV, yV]) (by simp [dN, nV, xV]) (fun r => ?_)
  refine .inc _ _ [yV] [nV, xV] B nV 1 true false _ rfl r
    (by simp [dN]) (Or.inr List.mem_cons_self) (by omega) rfl ?_
  refine .perm _ _ _ [yV, nV] _ _ _ (List.Perm.swap _ _ _) ?_
  have h1 : IEnv.find? ((dN.fvarId, vn) :: ρ) nV = some vn := by
    rw [IEnv.find?_cons]; simp [dN]
  have h2 : IEnv.find? ((dN.fvarId, vn) :: ρ) yV = some vy := by
    rw [IEnv.find?_cons]; simp [dN, ne_ny, hvy]
  have e1 : ({ env with vars := env.vars.insert dN.fvarId (r, .obj) } : PureVeir.Compiler.Env).vars[nV]?
      = some (r, .obj) := by simp [dN]
  have e2 : ({ env with vars := env.vars.insert dN.fvarId (r, .obj) } : PureVeir.Compiler.Env).vars[yV]?
      = some (qy, .obj) := by simp [dN, Std.HashMap.getElem?_insert, ne_ny, hy]
  have h := RCFragB.callB (R := R) (Pg := PgB) (call := c) (Tx := Tx)
    { env with vars := env.vars.insert dN.fvarId (r, .obj) } ((dN.fvarId, vn) :: ρ)
    [nV, yV] [nV] [nV, xV] [] (B - 1) addBf addPre 0 dR
    (.dec nV 1 true false none (.let dS (RC.mkInit dS.fvarId
      (RC.initWord ciS.cidx ciS.size (ctorBytes ciS.size ciS.usize ciS.ssize)) (.return dS.fvarId))) rfl)
    addN #[.fvar nV, .fvar yV] [vn, vy] addRCB [.obj, .obj] [false, true] rfl rfl rfl
    (.cons ⟨h1, hn.firstClass⟩ (.cons ⟨h2, hfy⟩ .nil))
    (fun z hz => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact ⟨r, e1⟩
      · exact ⟨qy, e2⟩)
    sig_addB (by simp) rfl rfl hspec ⟨vn, vy, rfl, hn⟩ (by rw [selF_add]; simp)
    (fun _ h => by cases h) (by simp [dR, rV, nV]) (by simp)
    (by simp [addBf]; omega) (fun r' w hw => ?_)
  · rw [selT_add] at h
    exact h
  -- after the call: `dec n` (owned, passed to the borrowed parameter)
  refine .perm _ _ _ [nV, rV] _ _ _ (List.Perm.swap _ _ _) ?_
  refine .dec _ _ [rV] [] [] 0 nV 1 true false none _ rfl r
    (by simp [dR, Std.HashMap.getElem?_insert, ne_rn, e1]) (fun _ h => by cases h) ?_
  refine .ctor _ _ [rV] [] [] 1 dS _ ciS #[.fvar rV] [w] rfl rfl rfl
    (.cons ⟨by simp [IEnv.find?_cons, dR], hw⟩ .nil)
    (fun z hz => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      subst hz
      exact ⟨r', by simp [dR]⟩)
    rfl (by decide) (by decide) (by decide) rfl rfl (by simp) (by simp) (Nat.le_refl 1)
    (fun r'' => .ret _ _ [] 0 dS.fvarId r'' (.ctor ciS [w] []) (by simp [ctorEnv])
      (by simp [IEnv.find?_cons]) trivial)

theorem add_tags : ∀ (j k : Nat),
    ((#[.ctorAlt ciZ (.return yV) rfl, .ctorAlt ciS codeS rfl] : Array (Alt .impure))[j]?.bind ctorTag?)
      = some k → k < 2 ^ 64 := by
  intro j k h
  rcases j with _ | _ | j
  · simp [ctorTag?, ciZ] at h; omega
  · simp [ctorTag?, ciS] at h; omega
  · simp at h

/-- **The body of `add` after the pass with borrowed parameters is in `RCFragB`** with `x`
    accessible (borrowed) and `y` owned, under `add`'s own specification with flags
    `[false, true]`, for every pair of first-class inputs whose first is a unary natural, with
    the owned-only budget `addBf [x, y] = lnDepth x + 1`: the hypothesis `hF` of `callSpecCB_knot`. -/
theorem addB_hF : ∀ c : Veir.CallOracle, CallSpecCB R PgB c addN [false, true] addBf addPre →
    ∀ (Tx : List Nat) (vs : List IVal), vs.length = addRCB.params.size →
      (∀ v ∈ vs, IVal.FirstClass v) → addPre vs → ∀ k,
      RCFragB R PgB c Tx { vars := foldVars (addRCB.params.toList.zip
        (((List.range' k addRCB.params.size).map (nm "x")).zip [.obj, .obj])) ∅ }
        (bindParams [] (declParams addRCB) vs) (selT [false, true] (declParams addRCB))
        (selF [false, true] (declParams addRCB)) (addBf vs) bodyAdd := by
  intro c hspec Tx vs _ hfc hpre k
  obtain ⟨vx, vy, rfl, hx⟩ := hpre
  have hfy : IVal.FirstClass vy := hfc vy (by simp)
  have hex : ({ vars := foldVars (addRCB.params.toList.zip
      (((List.range' k addRCB.params.size).map (nm "x")).zip [.obj, .obj])) ∅ } :
      PureVeir.Compiler.Env).vars[xV]? = some (nm "x" k, .obj) := by
    show (((∅ : Std.HashMap FVarId (String × RTy)).insert xV (nm "x" k, .obj)).insert yV
      (nm "x" (k + 1), .obj))[xV]? = _
    rw [Std.HashMap.getElem?_insert, Std.HashMap.getElem?_insert, ne_yx]
    simp
  have hey : ({ vars := foldVars (addRCB.params.toList.zip
      (((List.range' k addRCB.params.size).map (nm "x")).zip [.obj, .obj])) ∅ } :
      PureVeir.Compiler.Env).vars[yV]? = some (nm "x" (k + 1), .obj) := by
    show (((∅ : Std.HashMap FVarId (String × RTy)).insert xV (nm "x" k, .obj)).insert yV
      (nm "x" (k + 1), .obj))[yV]? = _
    rw [Std.HashMap.getElem?_insert]
    simp
  have hρx : IEnv.find? (bindParams [] (declParams addRCB) [vx, vy]) xV = some vx := by
    simp [bindParams, declParams, addRCB, addSrc, pX, pY, IEnv.find?_cons, ne_yx]
  have hρy : IEnv.find? (bindParams [] (declParams addRCB) [vx, vy]) yV = some vy := by
    simp [bindParams, declParams, addRCB, addSrc, pX, pY, IEnv.find?_cons]
  have hO : selT [false, true] (declParams addRCB) = [yV] := rfl
  have hV : selF [false, true] (declParams addRCB) = [xV] := rfl
  rw [hO, hV]
  have hZ : ∀ (ρ : IEnv), IEnv.find? ρ yV = some vy → ∀ B,
      RCFragB R PgB c Tx { vars := foldVars (addRCB.params.toList.zip
        (((List.range' k addRCB.params.size).map (nm "x")).zip [.obj, .obj])) ∅ } ρ [yV] [xV] B
        (.return yV) := fun ρ h B => .ret _ ρ [xV] B yV _ vy hey h hfy
  cases hx with
  | z =>
    refine .cases _ _ [yV] [xV] _ _ _ ciZ [] [] (.return yV)
      (fun j => if j = 1 then [(yV, vy), (xV, .ctor ciS [.ctor ciZ [] []] [])]
        else bindParams [] [xV, yV] [.ctor ciZ [] [], vy])
      (fun _ => [yV]) (fun _ => [xV]) (fun j => if j = 1 then 2 else addBf [.ctor ciZ [] [], vy])
      hex hρx add_tags rfl (Or.inr List.mem_cons_self) (hZ _ hρy _) ?_
    intro j hj
    rcases j with _ | _ | j
    · exact hZ _ (by simp [bindParams, IEnv.find?_cons]) _
    · exact fragS hex hey (by simp [IEnv.find?_cons, ne_yx]) (by simp [IEnv.find?_cons]) hfy
        IsLN.z (by simp [lnDepth]) hspec
    · have : j + 1 + 1 < 2 := hj
      omega
  | @s vn hn =>
    have hB : lnDepth vn + 2 ≤ addBf [.ctor ciS [vn] [], vy] := by simp [addBf, lnDepth]
    refine .cases _ _ [yV] [xV] _ _ _ ciS [vn] [] codeS
      (fun _ => bindParams [] [xV, yV] [.ctor ciS [vn] [], vy])
      (fun _ => [yV]) (fun _ => [xV]) (fun _ => addBf [.ctor ciS [vn] [], vy])
      hex hρx add_tags rfl (Or.inr List.mem_cons_self) (fragS hex hey hρx hρy hfy hn hB hspec) ?_
    intro j hj
    rcases j with _ | _ | j
    · exact hZ _ hρy _
    · exact fragS hex hey hρx hρy hfy hn hB hspec
    · have : j + 1 + 1 < 2 := hj
      omega

theorem addB_self : hasSelfTail addRCB.name bodyAdd = false := by
  simp only [bodyAdd, codeS, addRCB, addSrc, hasSelfTail]
  simp only [Array.any_eq_false]
  intro i hi
  rcases i with _ | _ | i
  · show ¬(true && hasSelfTail addN (.return yV)) = true
    simp [hasSelfTail]
  · show ¬(true && hasSelfTail addN codeS) = true
    simp [hasSelfTail, codeS, dN]
  · have h2 : (Array.attach (#[.ctorAlt ciZ (.return yV) rfl, .ctorAlt ciS codeS rfl] :
        Array (Alt .impure))).size = 2 := rfl
    have : i + 1 + 1 < 2 := h2 ▸ hi
    omega

theorem addB_nodup : (declParams addRCB).Nodup := by
  show [xV, yV].Nodup
  refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩⟩
  intro h
  rw [List.mem_singleton] at h
  have := congrArg FVarId.name h
  revert this
  decide

theorem addB_syms : sym (mangle (nameStr addN)) ≠ sym "pg_inc" ∧
    sym (mangle (nameStr addN)) ≠ sym "pg_dec" ∧ sym (mangle (nameStr addN)) ≠ sym "pg_free" ∧
    sym (mangle (nameStr addN)) ≠ sym "pg_alloc" := by
  have e : mangle (nameStr addN) = "RCBorrowAdd.add" := by decide +kernel
  rw [e]
  exact ⟨sym_ne (by decide), sym_ne (by decide), sym_ne (by decide), sym_ne (by decide)⟩

-- `compileDecl` emits a function for `addRCB`.
#guard match PureVeir.Compiler.compileDecl PgB {} addRCB false with
  | .ok _ => true
  | .error _ => false

open Veir in
/-- **`add` after the pass with borrowed parameters satisfies its specification with flags
    `[false, true]` at every level of the knot**, with the owned-only budget and precondition
    (`callSpecCB_knot` with `addB_hF`). -/
theorem callSpecCB_knot_addB [OvfRt] {T : MTy → TypeAttr} {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) {sg16 : IntegerType.Signedness}
    (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩) {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    {N : Bool} {ms ms' : PureVeir.Compiler.ModState} {fn : MFunc}
    (hc : PureVeir.Compiler.compileDecl PgB ms addRCB N = .ok (fn, ms')) (fuel : Nat) :
    ∀ n, CallSpecCB R PgB (knotRC T fi [(sym (mangle (nameStr addN)), fuel, fn)] n) addN
      [false, true] addBf addPre :=
  callSpecCB_knot hT8 hT hT16 hTp fi (f := addN) (fd := addRCB) (fuel := fuel) rfl rfl (tys := [.obj, .obj])
    rfl (by simp) rfl addB_self addB_nodup hc _ (by simp) addB_syms.1 addB_syms.2.1 addB_syms.2.2.1
    addB_syms.2.2.2 rfl addB_hF

open Veir in
/-- **The compiled `add` with a borrowed first parameter under the counted heap, at every level of
    the knot**: the function `compileDecl` emits for `addRCB`, run with level `n` of the knot, on
    two addresses related to `x` (a unary natural) and `y`, where `y`'s address holds one reference
    that the callee owns and `x`'s address is a box or a reference among the caller's references
    `Tx` (the caller keeps it), with the counting invariant for `y`'s reference and `Tx` and the
    budget `lnDepth x + 1`, returns (if it returns) an address related to the λpure result of the
    body, holding one reference, with the counting invariant for `Tx`. -/
theorem compileDecl_knotB_addB [OvfRt] {T : MTy → TypeAttr} {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) {sg16 : IntegerType.Signedness}
    (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩) {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    {N : Bool} {ms ms' : PureVeir.Compiler.ModState} {fn : MFunc}
    (hc : PureVeir.Compiler.compileDecl PgB ms addRCB N = .ok (fn, ms')) (fuel n : Nat)
    {U : List CEnt} {Tx : List Nat} {vx vy : IVal} (hx : IsLN vx) {ax ay : Nat}
    (has : ∀ a ∈ [ax, ay], a < 2 ^ 64) {m m₀ : MemoryState} {D : List Nat}
    {G : List CEnt} (hv : CountViewD (U.map CEnt.a) D m₀ m) (hinv : HeapInv m₀)
    (hgl : GlobalsOK m₀)
    (hrel : ∀ j (h1 : j < [vx, vy].length) (h2 : j < [ax, ay].length), RObj R m₀ [vx, vy][j] [ax, ay][j])
    (hbx : ax % 2 = 1 ∨ ax ∈ Tx)
    (hch : CHeap U m G (ay :: Tx)) (hcl : CClosed G (ay :: Tx)) {Bk : Nat}
    (hb : total G (ay :: Tx) + (lnDepth vx + 1 + Bk) < 2 ^ 32) (f' : Nat) :
    OkOrFail (runFuncCFG T (knotRC T fi [(sym (mangle (nameStr addN)), fuel, fn)] n) f' fn
        ([ax, ay].map fun a => RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩)).toArray m)
      fun r => ∃ w, (∃ kf, evalCode PgB kf (bindParams [] (declParams addRCB) [vx, vy]) bodyAdd =
        .ok w) ∧ ∃ rv, r.2 = #[rv] ∧ CntPostE R m₀ Tx Bk w rv r.1 :=
  compileDecl_knotB_correct hT8 hT hT16 hTp fi (f := addN) (fd := addRCB) (fuel := fuel) rfl rfl
    (tys := [.obj, .obj]) rfl (by simp) rfl addB_self addB_nodup hc _ (by simp) addB_syms.1
    addB_syms.2.1 addB_syms.2.2.1 addB_syms.2.2.2 (fl := [false, true]) rfl addB_hF n
    (vs := [vx, vy]) rfl rfl has hv hinv hgl hrel
    (by intro a ha; simp [selF] at ha; subst ha; exact hbx) hch hcl hb ⟨vx, vy, rfl, hx⟩ f'

end PureVeirTest.RCBorrowAdd
