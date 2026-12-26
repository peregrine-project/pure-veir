import PureVeirTest.RCBorrowAdd
import PureVeir.Proof.RCBorrowY

/-!
# A borrowed parameter kept through calls: `twice`

`twice x y := add x (add x y)` and `add` of `PureVeirTest.RCBorrowAdd`, in a program whose entry
calls `twice`. Borrow inference makes the first parameter of both borrowed (`st_flags`), and the
pass leaves `twice` unchanged (`#guard`): `x` is passed, without `inc`, to `add`'s borrowed
parameter in two calls, the second after the first. This is outside `RCFragB` (a call keeps only
owned accessible variables, and borrowed arguments must be owned by the caller) and inside
`RCFragY` (a borrowed parameter stays accessible through calls and may be passed on):

* `addY_hF`: `add`'s body in `RCFragY` (`x` borrowed throughout) under its own specification;
  `callSpecCBY_knot_addT`: `add` at every level of the knot, in the program with `twice`;
* `twice_hF`: `twice`'s body in `RCFragY` under `add`'s specification;
* `compileDecl_twice`: the compiled `twice`, run with level `n` of the knot of `add`, on an address
  of `x` that is a box or a reference the caller keeps and an address of `y` holding one
  reference, returns an address related to the λpure result holding one reference, with the
  counting invariant for the caller's references (`compileDecl_cntY_correct`).
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof
open PureVeirTest.RCBorrowAdd

namespace PureVeirTest.RCBorrowTwice

def aV : FVarId := ⟨Name.mkNum `_rcbtw 1⟩
def tV : FVarId := ⟨Name.mkNum `_rcbtw 2⟩
def xT : FVarId := ⟨Name.mkNum `_rcbtw 3⟩
def yT : FVarId := ⟨Name.mkNum `_rcbtw 4⟩
def zM : FVarId := ⟨Name.mkNum `_rcbtw 5⟩
def oM : FVarId := ⟨Name.mkNum `_rcbtw 6⟩
def mM : FVarId := ⟨Name.mkNum `_rcbtw 7⟩

def twN : Name := `RCBorrowTwice.twice
def mainN : Name := `RCBorrowTwice.main

def dA : LetDecl .impure :=
  { fvarId := aV, binderName := `a, type := tobj, value := .fap addN #[.fvar xT, .fvar yT] }
def dT : LetDecl .impure :=
  { fvarId := tV, binderName := `t, type := tobj, value := .fap addN #[.fvar xT, .fvar aV] }

/-- `twice` (before and after the pass: the pass inserts nothing). -/
def bodyTw : Code .impure := .let dA (.let dT (.return tV))

def twiceD : Decl .impure :=
  { name := twN, levelParams := [], type := tobj, inlineAttr? := none, value := .code bodyTw,
    params := #[{ fvarId := xT, binderName := `x, type := tobj, borrow := false },
      { fvarId := yT, binderName := `y, type := tobj, borrow := false }] }

/-- `main := twice (s z) z`. -/
def mainT : Decl .impure :=
  { name := mainN, levelParams := [], type := tobj, params := #[], inlineAttr? := none,
    value := .code (.let { fvarId := zM, binderName := `z, type := tobj, value := .ctor ciZ #[] }
      (.let { fvarId := oM, binderName := `o, type := tobj, value := .ctor ciS #[.fvar zM] }
        (.let { fvarId := mM, binderName := `m, type := tobj, value := .fap twN #[.fvar oM, .fvar zM] }
          (.return mM)))) }

def PS : IProg := IProg.ofDecls [mainT, twiceD, addSrc]
def ST : RCB.Sig := RCB.inferBorrow PS [mainN] false

/-- **Borrow inference**: the first parameters of `twice` and `add` are borrowed. -/
theorem st_flags : ST.flags twN = some [false, true] ∧ ST.flags addN = some [false, true] := by
  decide +kernel

-- The pass with the inferred flags leaves `twice` unchanged and turns `add` into `addRCB`.
#guard match (RCB.rcDeclB PS ST twiceD true false).value, (RCB.rcDeclB PS ST addSrc true false).value,
    addRCB.value with
  | .code b₁, .code b₂, .code b₃ => showC b₁ == showC bodyTw && showC b₂ == showC b₃
  | _, _, _ => false

def PgT : IProg := IProg.ofDecls [addRCB, twiceD]

theorem sig_addT : SigT PgT addN addRCB [.obj, .obj] .obj := ⟨rfl, ⟨bodyAdd, rfl⟩, rfl, rfl⟩
theorem sig_twT : SigT PgT twN twiceD [.obj, .obj] .obj := ⟨rfl, ⟨bodyTw, rfl⟩, rfl, rfl⟩

variable {R : RtCtx} [NoKinds R] {c : Veir.CallOracle} {Tx : List Nat}

/-! ## `add` with its first parameter borrowed throughout -/

/-- The `s` alternative of `add` in `RCFragY` (`x` borrowed throughout). -/
theorem fragSY {env : PureVeir.Compiler.Env} {ρ : IEnv} {qx qy : String} {vn vy : IVal} {B : Nat}
    (hx : env.vars[xV]? = some (qx, .obj)) (hy : env.vars[yV]? = some (qy, .obj))
    (hvx : ρ.find? xV = some (.ctor ciS [vn] [])) (hvy : ρ.find? yV = some vy)
    (hfy : IVal.FirstClass vy) (hn : IsLN vn) (hB : lnDepth vn + 2 ≤ B)
    (hspec : CallSpecCB R PgT c addN [false, true] addBf addPre) :
    RCFragY R PgT c Tx [xV] env ρ [yV] [] B codeS := by
  refine .oproj env ρ [yV] [] B dN _ 0 xV qx ciS [vn] [] vn rfl rfl hx hvx (by decide) rfl hn.firstClass
    (Or.inr (Or.inr List.mem_cons_self)) (by simp [dN, nV, yV]) (by simp) (by simp [dN, nV, xV])
    (fun r => ?_)
  refine .inc _ _ [yV] [nV] B nV 1 true false _ rfl r
    (by simp [dN]) (Or.inr (Or.inl List.mem_cons_self)) (by omega) rfl ?_
  refine .perm _ _ _ [yV, nV] _ _ _ (List.Perm.swap _ _ _) ?_
  have h1 : IEnv.find? ((dN.fvarId, vn) :: ρ) nV = some vn := by
    rw [IEnv.find?_cons]; simp [dN]
  have h2 : IEnv.find? ((dN.fvarId, vn) :: ρ) yV = some vy := by
    rw [IEnv.find?_cons]; simp [dN, ne_ny, hvy]
  have e1 : ({ env with vars := env.vars.insert dN.fvarId (r, .obj) } : PureVeir.Compiler.Env).vars[nV]?
      = some (r, .obj) := by simp [dN]
  have e2 : ({ env with vars := env.vars.insert dN.fvarId (r, .obj) } : PureVeir.Compiler.Env).vars[yV]?
      = some (qy, .obj) := by simp [dN, Std.HashMap.getElem?_insert, ne_ny, hy]
  have h := RCFragY.callB (R := R) (Pg := PgT) (call := c) (Tx := Tx) (Yv := [xV])
    { env with vars := env.vars.insert dN.fvarId (r, .obj) } ((dN.fvarId, vn) :: ρ)
    [nV, yV] [nV] [nV] [] (B - 1) addBf addPre 0 dR
    (.dec nV 1 true false none (.let dS (RC.mkInit dS.fvarId
      (RC.initWord ciS.cidx ciS.size (ctorBytes ciS.size ciS.usize ciS.ssize)) (.return dS.fvarId))) rfl)
    addN #[.fvar nV, .fvar yV] [vn, vy] addRCB [.obj, .obj] [false, true] rfl rfl rfl
    (.cons ⟨h1, hn.firstClass⟩ (.cons ⟨h2, hfy⟩ .nil))
    (fun z hz => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact ⟨r, e1⟩
      · exact ⟨qy, e2⟩)
    sig_addT (by simp) rfl rfl hspec ⟨vn, vy, rfl, hn⟩ (by rw [selF_add]; simp)
    (fun _ h => by cases h) (by simp [dR, rV, nV]) (by simp) (by simp [dR, rV, xV])
    (by simp [addBf]; omega) (fun r' w hw => ?_)
  · rw [selT_add] at h
    exact h
  refine .perm _ _ _ [nV, rV] _ _ _ (List.Perm.swap _ _ _) ?_
  refine .dec _ _ [rV] [] [] 0 nV 1 true false none _ rfl r
    (by simp [dR, Std.HashMap.getElem?_insert, ne_rn, e1]) (fun _ h => by cases h) ?_
  refine .ctor _ _ [rV] [] [] 1 dS _ ciS #[.fvar rV] [w] rfl rfl rfl
    (.cons ⟨by simp [IEnv.find?_cons, dR], hw⟩ .nil)
    (fun z hz => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      subst hz
      exact ⟨r', by simp [dR]⟩)
    rfl (by decide) (by decide) (by decide) rfl rfl (by simp) (by simp) (by simp [dS, sV, xV])
    (Nat.le_refl 1)
    (fun r'' => .ret _ _ [] 0 dS.fvarId r'' (.ctor ciS [w] []) (by simp [ctorEnv])
      (by simp [IEnv.find?_cons]) trivial)

/-- **`add`'s body in `RCFragY`** (`x` borrowed throughout, `y` owned) under its own specification,
    in the program with `twice`. -/
theorem addY_hF : ∀ c : Veir.CallOracle, CallSpecCB R PgT c addN [false, true] addBf addPre →
    ∀ (Tx : List Nat) (vs : List IVal), vs.length = addRCB.params.size →
      (∀ v ∈ vs, IVal.FirstClass v) → addPre vs → ∀ k,
      RCFragY R PgT c Tx (selF [false, true] (declParams addRCB)) { vars := foldVars (addRCB.params.toList.zip
        (((List.range' k addRCB.params.size).map (nm "x")).zip [.obj, .obj])) ∅ }
        (bindParams [] (declParams addRCB) vs) (selT [false, true] (declParams addRCB)) [] (addBf vs) bodyAdd := by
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
      RCFragY R PgT c Tx [xV] { vars := foldVars (addRCB.params.toList.zip
        (((List.range' k addRCB.params.size).map (nm "x")).zip [.obj, .obj])) ∅ } ρ [yV] [] B
        (.return yV) := fun ρ h B => .ret _ ρ [] B yV _ vy hey h hfy
  cases hx with
  | z =>
    refine .cases _ _ [yV] [] _ _ _ ciZ [] [] (.return yV)
      (fun j => if j = 1 then [(yV, vy), (xV, .ctor ciS [.ctor ciZ [] []] [])]
        else bindParams [] [xV, yV] [.ctor ciZ [] [], vy])
      (fun _ => [yV]) (fun _ => []) (fun j => if j = 1 then 2 else addBf [.ctor ciZ [] [], vy])
      hex hρx add_tags rfl (Or.inr (Or.inr List.mem_cons_self)) (hZ _ hρy _) ?_
    intro j hj
    rcases j with _ | _ | j
    · exact hZ _ (by simp [bindParams, IEnv.find?_cons]) _
    · exact fragSY hex hey (by simp [IEnv.find?_cons, ne_yx]) (by simp [IEnv.find?_cons]) hfy
        IsLN.z (by simp [lnDepth]) hspec
    · have : j + 1 + 1 < 2 := hj
      omega
  | @s vn hn =>
    have hB : lnDepth vn + 2 ≤ addBf [.ctor ciS [vn] [], vy] := by simp [addBf, lnDepth]
    refine .cases _ _ [yV] [] _ _ _ ciS [vn] [] codeS
      (fun _ => bindParams [] [xV, yV] [.ctor ciS [vn] [], vy])
      (fun _ => [yV]) (fun _ => []) (fun _ => addBf [.ctor ciS [vn] [], vy])
      hex hρx add_tags rfl (Or.inr (Or.inr List.mem_cons_self)) (fragSY hex hey hρx hρy hfy hn hB hspec) ?_
    intro j hj
    rcases j with _ | _ | j
    · exact hZ _ hρy _
    · exact fragSY hex hey hρx hρy hfy hn hB hspec
    · have : j + 1 + 1 < 2 := hj
      omega

open Veir in
/-- **`add` (first parameter borrowed throughout) at every level of the knot**, in the program
    with `twice`. -/
theorem callSpecCBY_knot_addT [OvfRt] {T : MTy → TypeAttr} {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) {sg16 : IntegerType.Signedness}
    (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩) {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    {N : Bool} {ms ms' : PureVeir.Compiler.ModState} {fn : MFunc}
    (hc : PureVeir.Compiler.compileDecl PgT ms addRCB N = .ok (fn, ms')) (fuel : Nat) :
    ∀ n, CallSpecCB R PgT (knotRC T fi [(sym (mangle (nameStr addN)), fuel, fn)] n) addN
      [false, true] addBf addPre :=
  callSpecCBY_knot hT8 hT hT16 hTp fi (f := addN) (fd := addRCB) (fuel := fuel) rfl rfl (tys := [.obj, .obj])
    rfl (by simp) rfl addB_self addB_nodup hc _ (by simp) addB_syms.1 addB_syms.2.1 addB_syms.2.2.1
    addB_syms.2.2.2 rfl addY_hF

/-! ## `twice` -/

/-- The budget of `twice`: two calls of `add` with the same `x`. -/
def twBf : List IVal → Nat
  | [x, _] => 2 * (lnDepth x + 1)
  | _ => 0

theorem ne_ax : (aV == xT) = false := by decide
theorem ne_ay : (aV == yT) = false := by decide
theorem ne_yxT : (yT == xT) = false := by decide

/-- **`twice`'s body in `RCFragY`** with `x` borrowed and `y` owned, under `add`'s specification:
    `x` is passed to the borrowed parameter of both calls, the second after the first. -/
theorem twice_hF (hspec : CallSpecCB R PgT c addN [false, true] addBf addPre)
    (Tx : List Nat) (vx vy : IVal) (hx : IsLN vx) (hfy : IVal.FirstClass vy) (k : Nat) :
    RCFragY R PgT c Tx (selF [false, true] (declParams twiceD)) { vars := foldVars (twiceD.params.toList.zip
        (((List.range' k twiceD.params.size).map (nm "x")).zip [.obj, .obj])) ∅ }
      (bindParams [] (declParams twiceD) [vx, vy]) (selT [false, true] (declParams twiceD)) []
      (twBf [vx, vy]) bodyTw := by
  have hex : ({ vars := foldVars (twiceD.params.toList.zip
      (((List.range' k twiceD.params.size).map (nm "x")).zip [.obj, .obj])) ∅ } :
      PureVeir.Compiler.Env).vars[xT]? = some (nm "x" k, .obj) := by
    show (((∅ : Std.HashMap FVarId (String × RTy)).insert xT (nm "x" k, .obj)).insert yT
      (nm "x" (k + 1), .obj))[xT]? = _
    rw [Std.HashMap.getElem?_insert, Std.HashMap.getElem?_insert, ne_yxT]
    simp
  have hey : ({ vars := foldVars (twiceD.params.toList.zip
      (((List.range' k twiceD.params.size).map (nm "x")).zip [.obj, .obj])) ∅ } :
      PureVeir.Compiler.Env).vars[yT]? = some (nm "x" (k + 1), .obj) := by
    show (((∅ : Std.HashMap FVarId (String × RTy)).insert xT (nm "x" k, .obj)).insert yT
      (nm "x" (k + 1), .obj))[yT]? = _
    rw [Std.HashMap.getElem?_insert]
    simp
  have hρx : IEnv.find? (bindParams [] (declParams twiceD) [vx, vy]) xT = some vx := by
    simp [bindParams, declParams, twiceD, IEnv.find?_cons, ne_yxT]
  have hρy : IEnv.find? (bindParams [] (declParams twiceD) [vx, vy]) yT = some vy := by
    simp [bindParams, declParams, twiceD, IEnv.find?_cons]
  have hO : selT [false, true] (declParams twiceD) = [yT] := rfl
  have hV : selF [false, true] (declParams twiceD) = [xT] := rfl
  rw [hO, hV]
  have hsT : selT [false, true] [xT, yT] = [yT] := rfl
  have h := RCFragY.callB (R := R) (Pg := PgT) (call := c) (Tx := Tx) (Yv := [xT]) _ _
    [xT, yT] [] [] [] (twBf [vx, vy]) addBf addPre (lnDepth vx + 1) dA (.let dT (.return tV))
    addN #[.fvar xT, .fvar yT] [vx, vy] addRCB [.obj, .obj] [false, true] rfl rfl rfl
    (.cons ⟨hρx, hx.firstClass⟩ (.cons ⟨hρy, hfy⟩ .nil))
    (fun z hz => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact ⟨_, hex⟩
      · exact ⟨_, hey⟩)
    sig_addT (by simp) rfl rfl hspec ⟨vx, vy, rfl, hx⟩
    (by intro z hz; simp [selF] at hz; subst hz; exact .inr List.mem_cons_self)
    (fun _ h => by cases h) (by simp) (by simp) (by simp [dA, aV, xT])
    (by simp [addBf, twBf]; omega) (fun r w hw => ?_)
  · rw [hsT, List.append_nil] at h
    exact h
  -- the second call: `add x a`, `x` still borrowed
  have e1 : ({ ({ vars := foldVars (twiceD.params.toList.zip
      (((List.range' k twiceD.params.size).map (nm "x")).zip [.obj, .obj])) ∅ } :
      PureVeir.Compiler.Env) with vars := (({ vars := foldVars (twiceD.params.toList.zip
      (((List.range' k twiceD.params.size).map (nm "x")).zip [.obj, .obj])) ∅ } :
      PureVeir.Compiler.Env).vars.insert dA.fvarId (r, .obj)) } : PureVeir.Compiler.Env).vars[xT]? =
      some (nm "x" k, .obj) := by
    simp [dA, Std.HashMap.getElem?_insert, ne_ax, hex]
  have hsT2 : selT [false, true] [xT, aV] = [aV] := rfl
  have h2 := RCFragY.callB (R := R) (Pg := PgT) (call := c) (Tx := Tx) (Yv := [xT])
    { ({ vars := foldVars (twiceD.params.toList.zip
      (((List.range' k twiceD.params.size).map (nm "x")).zip [.obj, .obj])) ∅ } :
      PureVeir.Compiler.Env) with vars := (({ vars := foldVars (twiceD.params.toList.zip
      (((List.range' k twiceD.params.size).map (nm "x")).zip [.obj, .obj])) ∅ } :
      PureVeir.Compiler.Env).vars.insert dA.fvarId (r, .obj)) }
    ((dA.fvarId, w) :: bindParams [] (declParams twiceD) [vx, vy])
    [xT, aV] [] [] [] (lnDepth vx + 1) addBf addPre 0 dT (.return tV)
    addN #[.fvar xT, .fvar aV] [vx, w] addRCB [.obj, .obj] [false, true] rfl rfl rfl
    (.cons ⟨by rw [IEnv.find?_cons]; simp [dA, ne_ax, hρx], hx.firstClass⟩
      (.cons ⟨by rw [IEnv.find?_cons]; simp [dA], hw⟩ .nil))
    (fun z hz => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact ⟨_, e1⟩
      · exact ⟨r, by simp [dA]⟩)
    sig_addT (by simp) rfl rfl hspec ⟨vx, w, rfl, hx⟩
    (by intro z hz; simp [selF] at hz; subst hz; exact .inr List.mem_cons_self)
    (fun _ h => by cases h) (by simp) (by simp) (by simp [dT, tV, xT])
    (by simp [addBf]) (fun r' w' hw' => .ret _ _ [] 0 dT.fvarId r' w' (by simp [dT])
      (by rw [IEnv.find?_cons]; simp [dT]) hw')
  rw [hsT2, List.append_nil] at h2
  exact h2

theorem twice_self : hasSelfTail twiceD.name bodyTw = false := by
  have hne : (addN == twN) = false := by decide
  have h0 : hasSelfTail twN (.return tV) = false := by
    unfold hasSelfTail; rfl
  have h1 : hasSelfTail twN (.let dT (.return tV)) = false := by
    unfold hasSelfTail; simp only [dT, hne, Bool.false_and, h0, Bool.false_or]
  have h2 : hasSelfTail twN (.let dA (.let dT (.return tV))) = false := by
    unfold hasSelfTail; simp only [dA, Bool.false_or, h1]
  exact h2

theorem twice_nodup : (declParams twiceD).Nodup := by
  show [xT, yT].Nodup
  refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩⟩
  intro h
  rw [List.mem_singleton] at h
  have := congrArg FVarId.name h
  revert this
  decide

-- `compileDecl` emits functions for `addRCB` and `twice`.
#guard [addRCB, twiceD].all fun d => match PureVeir.Compiler.compileDecl PgT {} d false with
  | .ok _ => true
  | .error _ => false

open Veir in
/-- **The compiled `twice` under the counted heap**: run with level `n` of the knot of `add`, on
    the address `ax` of `x` (a unary natural), a box or among the caller's references `Tx`, and
    the address `ay` of `y` holding one reference, with the counting invariant for `ay :: Tx` and
    budget `2 · (lnDepth x + 1)`, it returns (if it returns) an address related to the λpure result
    of the body, holding one reference, with the counting invariant for `Tx`. -/
theorem compileDecl_twice [OvfRt] {T : MTy → TypeAttr} {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) {sg16 : IntegerType.Signedness}
    (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩) {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    {N : Bool} {msA msA' ms ms' : PureVeir.Compiler.ModState} {fnA fn : MFunc}
    (hcA : PureVeir.Compiler.compileDecl PgT msA addRCB N = .ok (fnA, msA'))
    (hc : PureVeir.Compiler.compileDecl PgT ms twiceD N = .ok (fn, ms')) (fuel n : Nat)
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
  exact compileDecl_cntY_correct hT8 hT hT16 hTp fi hi hde hfr hal rfl (tys := [.obj, .obj]) rfl (by simp) rfl
    twice_self twice_nodup hc (fl := [false, true])
    (fun k => twice_hF (callSpecCBY_knot_addT hT8 hT hT16 hTp fi hcA fuel n) Tx vx vy hx hfy k)
    rfl rfl has hv hinv hgl hrel (by intro a ha; simp [selF] at ha; subst ha; exact hbx) hch hcl hb f'

end PureVeirTest.RCBorrowTwice
