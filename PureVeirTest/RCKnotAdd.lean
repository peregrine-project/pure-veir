import PureVeir
import PureVeirTest.RCNonVacuity

/-!
# The knot's hypotheses can be met by a recursive function that allocates

`add` on unary naturals (the whole-program `More.add`, `dsRec`) after the RC pass with counted headers
(`RC.rcDecl … true`): `cases x | z => dec x; return y | s => let n := x.0; inc n; dec x;
let r := add n y; let s := s r; init s; return s`. It allocates one object per level of
recursion, so its budget grows with its first argument (`addBf [x, y] = lnDepth x + 1`), and its
body cases on `x`, so its derivation needs `x` to be a unary natural (`addPre`). `add_hF`: the
body is in `RCFragL` under its own specification, for every input satisfying `addPre`, which is
the hypothesis `hF` of `callSpecC_knot`; `callSpecC_knot_add` and `compileDecl_knot_add` apply
the knot. Mutual recursion: `even`/`odd` on unary naturals after the pass, the group's hypothesis
`KnotDecl` for both (`knotDecl_even`, `knotDecl_odd`) and `callSpecC_knot_evenOdd`. Lists:
`copy` (two-field constructor, a field shared by the input and the result, budget
`2 · length + 1`): `cp_hF`, `compileDecl_knot_copy`. A composite run: `single` allocates
`cons z nil`, then `copy` runs on it (`single_then_copy`).
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof

namespace PureVeirTest.RCKnotAdd

def xV : FVarId := ⟨Name.mkNum `_uniq 235⟩
def yV : FVarId := ⟨Name.mkNum `_uniq 236⟩
def nV : FVarId := ⟨Name.mkNum `_uniq 268⟩
def rV : FVarId := ⟨Name.mkNum `_uniq 272⟩
def sV : FVarId := ⟨Name.mkNum `_uniq 273⟩

def ciZ : CtorInfo :=
  { name := `PureVeirTest.Regress.lcnf.More.LN.z, cidx := 0, size := 0, usize := 0, ssize := 0 }
def ciS : CtorInfo :=
  { name := `PureVeirTest.Regress.lcnf.More.LN.s, cidx := 1, size := 1, usize := 0, ssize := 0 }

def addN : Name := `PureVeirTest.Regress.lcnf.More.add

def dN : LetDecl .impure :=
  { fvarId := nV, binderName := Name.mkNum `n 10, type := .const `tobj [], value := .oproj 0 xV }
def dR : LetDecl .impure :=
  { fvarId := rV, binderName := Name.mkNum `_x 14, type := .const `tobj [],
    value := .fap addN #[.fvar nV, .fvar yV] }
def dS : LetDecl .impure :=
  { fvarId := sV, binderName := Name.mkNum `_x 15, type := .const `obj [],
    value := .ctor ciS #[.fvar rV] }

/-- The `s` alternative after the pass. -/
def codeS : Code .impure :=
  .let dN (.inc nV 1 true false (.dec xV 1 true false none (.let dR (.let dS
    (RC.mkInit dS.fvarId (RC.initWord ciS.cidx ciS.size (ctorBytes ciS.size ciS.usize ciS.ssize))
      (.return dS.fvarId)))) rfl) rfl)

/-- The `z` alternative after the pass. -/
def codeZ : Code .impure := .dec xV 1 true false none (.return yV) rfl

def bodyAdd : Code .impure :=
  .cases (.mk `tobj (.const `tobj []) xV #[.ctorAlt ciZ codeZ rfl, .ctorAlt ciS codeS rfl])

/-- `add` after the pass. -/
def addRC : Decl .impure :=
  { name := addN, levelParams := [], type := .const `tobj [],
    params := #[{ fvarId := xV, binderName := Name.mkNum `x 1, type := .const `tobj [], borrow := false },
      { fvarId := yV, binderName := Name.mkNum `x 2, type := .const `tobj [], borrow := false }],
    value := .code bodyAdd, inlineAttr? := none }

def PgA : IProg := IProg.ofDecls [addRC]

/-! ## `addRC` is the pass's output -/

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

/-- `add` before the pass (the whole-program `dsRec`). -/
def addD : Decl .impure :=
  (PureVeirTest.MainNonVacuity.dsRec.find? (·.name == addN)).getD default

-- The pass with counted headers on `dsRec` turns `add` into `addRC` (same printed body).
#guard (match (RC.rcDecl (IProg.ofDecls PureVeirTest.MainNonVacuity.dsRec) addD true).value,
    addRC.value with
  | .code b₁, .code b₂ => showC b₁ == showC b₂
  | _, _ => false)

/-! ## The derivation -/

/-- The unary naturals: `z` and `s v`. -/
inductive IsLN : IVal → Prop
  | z : IsLN (.ctor ciZ [] [])
  | s {v : IVal} : IsLN v → IsLN (.ctor ciS [v] [])

/-- The number of `s` of a unary natural. -/
def lnDepth : IVal → Nat
  | .ctor _ (v :: _) _ => lnDepth v + 1
  | _ => 0

/-- The budget of `add`: one unit per object it allocates, and one for the `inc` of a level. -/
def addBf : List IVal → Nat
  | [x, _] => lnDepth x + 1
  | _ => 0

/-- The precondition of `add`: its first argument is a unary natural. -/
def addPre (vs : List IVal) : Prop := ∃ x y, vs = [x, y] ∧ IsLN x

theorem IsLN.firstClass {v : IVal} (h : IsLN v) : IVal.FirstClass v := by
  cases h <;> trivial

theorem ne_xy : (xV == yV) = false := by decide
theorem ne_nx : (nV == xV) = false := by decide
theorem ne_ny : (nV == yV) = false := by decide
theorem ne_rn : (rV == nV) = false := by decide
theorem ne_ry : (rV == yV) = false := by decide
theorem ne_rx : (rV == xV) = false := by decide
theorem ne_yx : (yV == xV) = false := by decide

variable {R : RtCtx} [NoKinds R] {c : Veir.CallOracle} {Tx : List Nat}

/-- The `z` alternative: `dec x; return y`. -/
theorem fragZ {env : PureVeir.Compiler.Env} {ρ : IEnv} {qx qy : String} {vy : IVal} {B : Nat}
    (hx : env.vars[xV]? = some (qx, .obj)) (hy : env.vars[yV]? = some (qy, .obj))
    (hvy : ρ.find? yV = some vy) (hfy : IVal.FirstClass vy) :
    RCFragL R PgA c Tx env ρ [xV, yV] [] B codeZ :=
  .dec env ρ [yV] [] [] B xV 1 true false none (.return yV) rfl qx hx (fun _ h => by cases h)
    (.ret env ρ [] (B + 1) yV qy vy hy hvy hfy)

theorem sig_add : SigT PgA addN addRC [.obj, .obj] .obj :=
  ⟨rfl, ⟨bodyAdd, rfl⟩, rfl, rfl⟩

/-- The `s` alternative: `let n := x.0; inc n; dec x; let r := add n y; let s := s r; init s;
    return s`, under `add`'s specification. -/
theorem fragS {env : PureVeir.Compiler.Env} {ρ : IEnv} {qx qy : String} {vn vy : IVal} {B : Nat}
    (hx : env.vars[xV]? = some (qx, .obj)) (hy : env.vars[yV]? = some (qy, .obj))
    (hvx : ρ.find? xV = some (.ctor ciS [vn] [])) (hvy : ρ.find? yV = some vy)
    (hfy : IVal.FirstClass vy) (hn : IsLN vn) (hB : lnDepth vn + 2 ≤ B)
    (hspec : CallSpecC R PgA c addN 2 addBf addPre) :
    RCFragL R PgA c Tx env ρ [xV, yV] [] B codeS := by
  refine .oproj env ρ [xV, yV] [] B dN _ 0 xV qx ciS [vn] [] vn rfl rfl hx hvx (by decide) rfl hn.firstClass
    (by simp) (by simp [dN, nV, xV, yV]) (by simp) (fun r => ?_)
  refine .inc _ _ [xV, yV] [nV] B nV 1 true false _ rfl r
    (by simp [dN]) (by simp) (by omega) rfl ?_
  refine .perm _ _ _ [xV, nV, yV] _ _ _ (List.Perm.swap _ _ _) ?_
  refine .dec _ _ [nV, yV] [nV] [] (B - 1) xV 1 true false none _ rfl qx
    (by simp [dN, Std.HashMap.getElem?_insert, ne_nx, hx]) (fun _ h => by cases h) ?_
  have h1 : IEnv.find? ((dN.fvarId, vn) :: ρ) nV = some vn := by
    rw [IEnv.find?_cons]; simp [dN]
  have h2 : IEnv.find? ((dN.fvarId, vn) :: ρ) yV = some vy := by
    rw [IEnv.find?_cons]; simp [dN, ne_ny, hvy]
  have e1 : ({ env with vars := env.vars.insert dN.fvarId (r, .obj) } : PureVeir.Compiler.Env).vars[nV]?
      = some (r, .obj) := by simp [dN]
  have e2 : ({ env with vars := env.vars.insert dN.fvarId (r, .obj) } : PureVeir.Compiler.Env).vars[yV]?
      = some (qy, .obj) := by simp [dN, Std.HashMap.getElem?_insert, ne_ny, hy]
  refine RCFragL.call (R := R) (Pg := PgA) (call := c) (Tx := Tx)
    { env with vars := env.vars.insert dN.fvarId (r, .obj) } ((dN.fvarId, vn) :: ρ)
    [nV, yV] [] [] [] (B - 1 + 1) addBf addPre 1 dR (.let dS (RC.mkInit dS.fvarId
      (RC.initWord ciS.cidx ciS.size (ctorBytes ciS.size ciS.usize ciS.ssize)) (.return dS.fvarId)))
    addN #[.fvar nV, .fvar yV] [vn, vy] addRC [.obj, .obj] rfl rfl rfl
    (.cons ⟨h1, hn.firstClass⟩ (.cons ⟨h2, hfy⟩ .nil))
    (fun z hz => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact ⟨r, e1⟩
      · exact ⟨qy, e2⟩)
    sig_add (by simp) rfl hspec ⟨vn, vy, rfl, hn⟩ (fun _ h => by cases h) (by simp) (by simp)
    (by simp [addBf]; omega) (fun r' w hw => ?_)
  refine .ctor _ _ [rV] [] [] 1 dS _ ciS #[.fvar rV] [w] rfl rfl rfl
    (.cons ⟨by simp [IEnv.find?_cons, dR], hw⟩ .nil)
    (fun z hz => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      subst hz
      exact ⟨r', by simp [dR]⟩)
    rfl (by decide) (by decide) (by decide) rfl rfl (by simp) (by simp) (Nat.le_refl 1)
    (fun r'' => .ret _ _ [] 0 dS.fvarId r'' (.ctor ciS [w] []) (by simp [ctorEnv])
      (by simp [IEnv.find?_cons]) trivial)

/-- The tags of `add`'s alternatives are below `2 ^ 64`. -/
theorem add_tags : ∀ (j k : Nat),
    ((#[.ctorAlt ciZ codeZ rfl, .ctorAlt ciS codeS rfl] : Array (Alt .impure))[j]?.bind ctorTag?)
      = some k → k < 2 ^ 64 := by
  intro j k h
  rcases j with _ | _ | j
  · simp [ctorTag?, ciZ] at h; omega
  · simp [ctorTag?, ciS] at h; omega
  · simp at h

/-- **The body of `add` after the pass is in `RCFragL` under `add`'s own specification**, for
    every pair of first-class inputs whose first is a unary natural, with budget
    `addBf [x, y] = lnDepth x + 1`: the hypothesis `hF` of `callSpecC_knot` for `add`. -/
theorem add_hF : ∀ c : Veir.CallOracle, CallSpecC R PgA c addN addRC.params.size addBf addPre →
    ∀ (Tx : List Nat) (vs : List IVal), vs.length = addRC.params.size →
      (∀ v ∈ vs, IVal.FirstClass v) → addPre vs → ∀ k,
      RCFragL R PgA c Tx { vars := foldVars (addRC.params.toList.zip
        (((List.range' k addRC.params.size).map (nm "x")).zip [.obj, .obj])) ∅ }
        (bindParams [] (declParams addRC) vs) (declParams addRC) [] (addBf vs) bodyAdd := by
  intro c hspec Tx vs _ hfc hpre k
  obtain ⟨vx, vy, rfl, hx⟩ := hpre
  have hfy : IVal.FirstClass vy := hfc vy (by simp)
  have hex : ({ vars := foldVars (addRC.params.toList.zip
      (((List.range' k addRC.params.size).map (nm "x")).zip [.obj, .obj])) ∅ } :
      PureVeir.Compiler.Env).vars[xV]? = some (nm "x" k, .obj) := by
    show (((∅ : Std.HashMap FVarId (String × RTy)).insert xV (nm "x" k, .obj)).insert yV
      (nm "x" (k + 1), .obj))[xV]? = _
    rw [Std.HashMap.getElem?_insert, Std.HashMap.getElem?_insert, ne_yx]
    simp
  have hey : ({ vars := foldVars (addRC.params.toList.zip
      (((List.range' k addRC.params.size).map (nm "x")).zip [.obj, .obj])) ∅ } :
      PureVeir.Compiler.Env).vars[yV]? = some (nm "x" (k + 1), .obj) := by
    show (((∅ : Std.HashMap FVarId (String × RTy)).insert xV (nm "x" k, .obj)).insert yV
      (nm "x" (k + 1), .obj))[yV]? = _
    rw [Std.HashMap.getElem?_insert]
    simp
  have hρx : IEnv.find? (bindParams [] (declParams addRC) [vx, vy]) xV = some vx := by
    simp [bindParams, declParams, addRC, IEnv.find?_cons, ne_yx]
  have hρy : IEnv.find? (bindParams [] (declParams addRC) [vx, vy]) yV = some vy := by
    simp [bindParams, declParams, addRC, IEnv.find?_cons]
  have hO : declParams addRC = [xV, yV] := rfl
  rw [hO]
  cases hx with
  | z =>
    -- the taken alternative is `z`; the `s` alternative is derived under an environment
    -- where `x` is `s z`
    refine .cases _ _ [xV, yV] [] _ _ _ ciZ [] [] codeZ
      (fun j => if j = 1 then [(yV, vy), (xV, .ctor ciS [.ctor ciZ [] []] [])]
        else bindParams [] [xV, yV] [.ctor ciZ [] [], vy])
      (fun _ => [xV, yV]) (fun _ => []) (fun j => if j = 1 then 2 else addBf [.ctor ciZ [] [], vy])
      hex hρx add_tags rfl (Or.inl List.mem_cons_self) (fragZ hex hey hρy hfy) ?_
    intro j hj
    rcases j with _ | _ | j
    · exact fragZ hex hey hρy hfy
    · exact fragS hex hey (by simp [IEnv.find?_cons, ne_yx]) (by simp [IEnv.find?_cons]) hfy
        IsLN.z (by simp [lnDepth]) hspec
    · have : j + 1 + 1 < 2 := hj
      omega
  | @s vn hn =>
    have hB : lnDepth vn + 2 ≤ addBf [.ctor ciS [vn] [], vy] := by simp [addBf, lnDepth]
    refine .cases _ _ [xV, yV] [] _ _ _ ciS [vn] [] codeS
      (fun _ => bindParams [] [xV, yV] [.ctor ciS [vn] [], vy])
      (fun _ => [xV, yV]) (fun _ => []) (fun _ => addBf [.ctor ciS [vn] [], vy])
      hex hρx add_tags rfl (Or.inl List.mem_cons_self) (fragS hex hey hρx hρy hfy hn hB hspec) ?_
    intro j hj
    rcases j with _ | _ | j
    · exact fragZ hex hey hρy hfy
    · exact fragS hex hey hρx hρy hfy hn hB hspec
    · have : j + 1 + 1 < 2 := hj
      omega

theorem add_self : hasSelfTail addRC.name bodyAdd = false := by
  simp only [bodyAdd, codeZ, codeS, addRC, hasSelfTail]
  simp only [Array.any_eq_false]
  intro i hi
  rcases i with _ | _ | i
  · show ¬(true && hasSelfTail addN codeZ) = true
    simp [hasSelfTail, codeZ]
  · show ¬(true && hasSelfTail addN codeS) = true
    simp [hasSelfTail, codeS, dN]
  · have h2 : (Array.attach (#[.ctorAlt ciZ codeZ rfl, .ctorAlt ciS codeS rfl] :
        Array (Alt .impure))).size = 2 := rfl
    have : i + 1 + 1 < 2 := h2 ▸ hi
    omega

theorem add_nodup : (declParams addRC).Nodup := by
  show [xV, yV].Nodup
  refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩⟩
  intro h
  rw [List.mem_singleton] at h
  have := congrArg FVarId.name h
  revert this
  decide

theorem add_syms : sym (mangle (nameStr addN)) ≠ sym "pg_inc" ∧
    sym (mangle (nameStr addN)) ≠ sym "pg_dec" ∧ sym (mangle (nameStr addN)) ≠ sym "pg_free" ∧
    sym (mangle (nameStr addN)) ≠ sym "pg_alloc" := by
  have e : mangle (nameStr addN) = "PureVeirTest.Regress.lcnf.More.add" := by decide +kernel
  rw [e]
  exact ⟨sym_ne (by decide), sym_ne (by decide), sym_ne (by decide), sym_ne (by decide)⟩

-- `compileDecl` emits a function for `addRC`.
#guard match PureVeir.Compiler.compileDecl PgA {} addRC false with
  | .ok _ => true
  | .error _ => false

open Veir in
/-- **`add` after the pass satisfies its specification at every level of the knot**, with budget
    `addBf [x, y] = lnDepth x + 1` and precondition `addPre` (`x` a unary natural):
    `callSpecC_knot` with `add_hF`, every other hypothesis proved. The compiled function `fn` is
    the one `compileDecl` emits (`hc`; it succeeds, checked above). -/
theorem callSpecC_knot_add [OvfRt] {T : MTy → TypeAttr} {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) {sg16 : IntegerType.Signedness}
    (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    {N : Bool} {ms ms' : PureVeir.Compiler.ModState} {fn : MFunc}
    (hc : PureVeir.Compiler.compileDecl PgA ms addRC N = .ok (fn, ms')) (fuel : Nat) :
    ∀ n, CallSpecC R PgA (knotRC T fi [(sym (mangle (nameStr addN)), fuel, fn)] n) addN 2 addBf
      addPre :=
  callSpecC_knot hT8 hT hT16 hTp fi (f := addN) (fd := addRC) (fuel := fuel) rfl rfl (tys := [.obj, .obj]) rfl
    (by simp) rfl add_self add_nodup hc _ (by simp) add_syms.1 add_syms.2.1 add_syms.2.2.1
    add_syms.2.2.2 add_hF

open Veir in
/-- **The compiled `add` under the counted heap, at every level of the knot**: the function
    `compileDecl` emits for `addRC`, run with level `n` of the knot, on two addresses each holding
    one reference, related to `x` (a unary natural) and `y`, with the counting invariant and the
    budget `lnDepth x + 1` against 32-bit overflow, returns (if it returns) an address related to
    the λpure result of the body, holding one reference, with the counting invariant for the
    caller's references `Tx` (`compileDecl_knot_correct` with `add_hF`). -/
theorem compileDecl_knot_add [OvfRt] {T : MTy → TypeAttr} {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) {sg16 : IntegerType.Signedness}
    (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    {N : Bool} {ms ms' : PureVeir.Compiler.ModState} {fn : MFunc}
    (hc : PureVeir.Compiler.compileDecl PgA ms addRC N = .ok (fn, ms')) (fuel n : Nat)
    {U : List CEnt} {Tx : List Nat} {vx vy : IVal} (hx : IsLN vx) {as : List Nat}
    (hlenA : as.length = 2) (has : ∀ a ∈ as, a < 2 ^ 64) {m m₀ : MemoryState} {D : List Nat}
    {G : List CEnt} (hv : CountViewD (U.map CEnt.a) D m₀ m) (hinv : HeapInv m₀)
    (hgl : GlobalsOK m₀)
    (hrel : ∀ j (h1 : j < [vx, vy].length) (h2 : j < as.length), RObj R m₀ [vx, vy][j] as[j])
    (hch : CHeap U m G (as ++ Tx)) (hcl : CClosed G (as ++ Tx)) {Bk : Nat}
    (hb : total G (as ++ Tx) + (lnDepth vx + 1 + Bk) < 2 ^ 32) (f' : Nat) :
    OkOrFail (runFuncCFG T (knotRC T fi [(sym (mangle (nameStr addN)), fuel, fn)] n) f' fn
        (as.map fun a => RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩)).toArray m)
      fun r => ∃ w, (∃ kf, evalCode PgA kf (bindParams [] (declParams addRC) [vx, vy]) bodyAdd =
        .ok w) ∧ ∃ rv, r.2 = #[rv] ∧ CntPostE R m₀ Tx Bk w rv r.1 :=
  compileDecl_knot_correct hT8 hT hT16 hTp fi (f := addN) (fd := addRC) (fuel := fuel) rfl rfl
    (tys := [.obj, .obj]) rfl (by simp) rfl add_self add_nodup hc _ (by simp) add_syms.1
    add_syms.2.1 add_syms.2.2.1 add_syms.2.2.2 add_hF n (vs := [vx, vy]) rfl hlenA has hv hinv hgl hrel
    hch hcl hb ⟨vx, vy, rfl, hx⟩ f'

/-! ## The start-memory hypotheses can be met -/

/-- The unary natural `z`. -/
def lnZ : IVal := .ctor ciZ [] []

open Veir in
/-- **`compileDecl_knot_add` applies on every memory with `HeapInv`**: with `x = y = z` (boxed
    scalars, no counted object), the counting invariant holds with no counted object
    (`U = G = []`), the view is the memory itself, and the budget is `1`; the conclusion is the
    declaration theorem's, the only hypotheses left are `HeapInv m` and the success of
    `compileDecl`. -/
theorem compileDecl_knot_add_z [OvfRt] {T : MTy → TypeAttr} {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) {sg16 : IntegerType.Signedness}
    (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    {N : Bool} {ms ms' : PureVeir.Compiler.ModState} {fn : MFunc}
    (hc : PureVeir.Compiler.compileDecl PgA ms addRC N = .ok (fn, ms')) (fuel n : Nat)
    {m : MemoryState} (hinv : HeapInv m) (hgl : GlobalsOK m) (f' : Nat) :
    OkOrFail (runFuncCFG T (knotRC T fi [(sym (mangle (nameStr addN)), fuel, fn)] n) f' fn
        ([boxWord 0, boxWord 0].map fun a => RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩)).toArray m)
      fun r => ∃ w, (∃ kf, evalCode PgA kf (bindParams [] (declParams addRC) [lnZ, lnZ]) bodyAdd =
        .ok w) ∧ ∃ rv, r.2 = #[rv] ∧ CntPostE R m [] 0 w rv r.1 := by
  have hv : CountViewD (([] : List CEnt).map CEnt.a) [] m m :=
    ⟨rfl, fun i h => by simp [killIf], rfl, fun _ _ _ => rfl⟩
  have hrel : ∀ j (h1 : j < [lnZ, lnZ].length) (h2 : j < [boxWord 0, boxWord 0].length),
      RObj R m [lnZ, lnZ][j] [boxWord 0, boxWord 0][j] := by
    intro j h1 _
    have hz : RObj R m lnZ (boxWord 0) :=
      RObj_ctorN.mpr (.inl ⟨rfl, rfl, rfl, rfl, rfl, by decide, rfl⟩)
    rcases j with _ | _ | j
    · exact hz
    · exact hz
    · have : j + 1 + 1 < 2 := h1
      omega
  have hch : CHeap [] m [] ([boxWord 0, boxWord 0] ++ []) := by
    refine ⟨⟨List.nodup_nil, ?_, ?_⟩, ?_, List.nodup_nil, ?_, ?_, ?_⟩
    · intro e he; exact absurd he List.not_mem_nil
    · intro e he; exact absurd he List.not_mem_nil
    · intro e he; exact absurd he List.not_mem_nil
    · intro e he; exact absurd he List.not_mem_nil
    · intro p hp
      left
      simp [boxWord] at hp
      rcases hp with rfl | rfl <;> rfl
    · intro e he; exact absurd he List.not_mem_nil
  have hcl : CClosed [] ([boxWord 0, boxWord 0] ++ []) := fun p hp =>
    Or.inl (by simp [boxWord] at hp; rcases hp with rfl | rfl <;> rfl)
  exact compileDecl_knot_add hT8 hT hT16 hTp fi hc fuel n IsLN.z rfl
    (fun a ha => by simp [boxWord] at ha; rcases ha with rfl | rfl <;> decide) hv hinv hgl hrel hch hcl
    (by simp [total, lnDepth]) f'

/-! ## Mutual recursion: `even` and `odd` on unary naturals

`even x := cases x | z => true | s => odd x.0` and `odd` with `false` and `even`, after the pass
with counted headers: `cases x | z => dec x; let t := c; return t | s => let n := x.0; inc n;
dec x; let r := g n; return r` (`#guard`). Budget `1`, precondition: the argument is a unary
natural. `callSpecC_knot_group` gives both specifications at every level of the knot. -/

def evN : Name := `PureVeirTest.RCKnotAdd.even
def odN : Name := `PureVeirTest.RCKnotAdd.odd
def ciT : CtorInfo := { name := `Bool.true, cidx := 1, size := 0, usize := 0, ssize := 0 }
def ciF : CtorInfo := { name := `Bool.false, cidx := 0, size := 0, usize := 0, ssize := 0 }
def xE : FVarId := ⟨Name.mkNum `_uniq 900⟩
def nE : FVarId := ⟨Name.mkNum `_uniq 901⟩
def rE : FVarId := ⟨Name.mkNum `_uniq 902⟩
def tE : FVarId := ⟨Name.mkNum `_uniq 903⟩
def xO : FVarId := ⟨Name.mkNum `_uniq 910⟩
def nO : FVarId := ⟨Name.mkNum `_uniq 911⟩
def rO : FVarId := ⟨Name.mkNum `_uniq 912⟩
def tO : FVarId := ⟨Name.mkNum `_uniq 913⟩

def eoT (t : FVarId) (base : CtorInfo) : LetDecl .impure :=
  { fvarId := t, binderName := `t, type := .const `tobj [], value := .ctor base #[] }
def eoN (n x : FVarId) : LetDecl .impure :=
  { fvarId := n, binderName := `n, type := .const `tobj [], value := .oproj 0 x }
def eoR (r n : FVarId) (other : Name) : LetDecl .impure :=
  { fvarId := r, binderName := `r, type := .const `tobj [], value := .fap other #[.fvar n] }

/-- The bodies before the pass. -/
def eoPreBody (x n r t : FVarId) (base : CtorInfo) (other : Name) : Code .impure :=
  .cases (.mk `tobj (.const `tobj []) x #[
    .ctorAlt ciZ (.let (eoT t base) (.return t)) rfl,
    .ctorAlt ciS (.let (eoN n x) (.let (eoR r n other) (.return r))) rfl])

def eoZ (x t : FVarId) (base : CtorInfo) : Code .impure :=
  .dec x 1 true false none (.let (eoT t base) (.return t)) rfl
def eoS (x n r : FVarId) (other : Name) : Code .impure :=
  .let (eoN n x) (.inc n 1 true false (.dec x 1 true false none (.let (eoR r n other) (.return r))
    rfl) rfl)

/-- The bodies after the pass. -/
def eoBody (x n r t : FVarId) (base : CtorInfo) (other : Name) : Code .impure :=
  .cases (.mk `tobj (.const `tobj []) x #[.ctorAlt ciZ (eoZ x t base) rfl,
    .ctorAlt ciS (eoS x n r other) rfl])

def mkD (nm : Name) (x : FVarId) (b : Code .impure) : Decl .impure :=
  { name := nm, levelParams := [], type := .const `tobj [],
    params := #[{ fvarId := x, binderName := `x, type := .const `tobj [], borrow := false }],
    value := .code b, inlineAttr? := none }

def evenRC : Decl .impure := mkD evN xE (eoBody xE nE rE tE ciT odN)
def oddRC : Decl .impure := mkD odN xO (eoBody xO nO rO tO ciF evN)
def PgEO : IProg := IProg.ofDecls [evenRC, oddRC]

-- The pass with counted headers on the bodies before the pass gives `evenRC` and `oddRC`.
#guard
  let P := IProg.ofDecls [mkD evN xE (eoPreBody xE nE rE tE ciT odN),
    mkD odN xO (eoPreBody xO nO rO tO ciF evN)]
  [(mkD evN xE (eoPreBody xE nE rE tE ciT odN), evenRC),
    (mkD odN xO (eoPreBody xO nO rO tO ciF evN), oddRC)].all fun (d, d') =>
    match (RC.rcDecl P d true).value, d'.value with
    | .code b₁, .code b₂ => showC b₁ == showC b₂
    | _, _ => false

/-- The precondition of `even` and `odd`. -/
def eoPre (vs : List IVal) : Prop := ∃ v, vs = [v] ∧ IsLN v

/-- The `z` alternative: `dec x; let t := c; return t`. -/
theorem eoZ_frag {env : PureVeir.Compiler.Env} {ρ : IEnv} {x t : FVarId} {base : CtorInfo}
    {q : String} {B : Nat} (hx : env.vars[x]? = some (q, .obj)) (hsz : base.size = 0)
    (hus : base.usize = 0) (hss : base.ssize = 0) (hc : base.cidx < 2 ^ 63) :
    RCFragL R PgEO c Tx env ρ [x] [] B (eoZ x t base) :=
  .dec env ρ [] [] [] B x 1 true false none _ rfl q hx (fun _ h => by cases h)
    (rcFragL_ctor0 (d := eoT t base) rfl rfl hsz hus hss hc (by omega))

/-- The `s` alternative: `let n := x.0; inc n; dec x; let r := g n; return r`, under `g`'s
    specification. -/
theorem eoS_frag {env : PureVeir.Compiler.Env} {ρ : IEnv} {x n r : FVarId} {other : Name}
    {fo : Decl .impure} {q : String} {vn : IVal} {B : Nat} (hx : env.vars[x]? = some (q, .obj))
    (hvx : ρ.find? x = some (.ctor ciS [vn] [])) (hn : IsLN vn) (hB : 1 ≤ B)
    (hnx : (n == x) = false) (hsig : SigT PgEO other fo [.obj] .obj)
    (hspec : CallSpecC R PgEO c other 1 (fun _ => 1) eoPre) :
    RCFragL R PgEO c Tx env ρ [x] [] B (eoS x n r other) := by
  have hnx' : n ≠ x := fun h => by rw [h] at hnx; simp at hnx
  refine .oproj env ρ [x] [] B (eoN n x) _ 0 x q ciS [vn] [] vn rfl rfl hx hvx (by decide) rfl hn.firstClass
    (by simp) (by simpa [eoN] using hnx') (by simp) (fun r₁ => ?_)
  refine .inc _ _ [x] [n] B n 1 true false _ rfl r₁ (by simp [eoN]) (by simp) (by omega) rfl ?_
  refine .perm _ _ _ [x, n] _ _ _ (List.Perm.swap _ _ _) ?_
  refine .dec _ _ [n] [n] [] (B - 1) x 1 true false none _ rfl q
    (by simp [eoN, Std.HashMap.getElem?_insert, hnx, hx]) (fun _ h => by cases h) ?_
  have h1 : IEnv.find? (((eoN n x).fvarId, vn) :: ρ) n = some vn := by
    rw [IEnv.find?_cons]; simp [eoN]
  have e1 : ({ env with vars := env.vars.insert (eoN n x).fvarId (r₁, .obj) } :
      PureVeir.Compiler.Env).vars[n]? = some (r₁, .obj) := by simp [eoN]
  refine RCFragL.call (R := R) (Pg := PgEO) (call := c) (Tx := Tx)
    { env with vars := env.vars.insert (eoN n x).fvarId (r₁, .obj) } (((eoN n x).fvarId, vn) :: ρ)
    [n] [] [] [] (B - 1 + 1) (fun _ => 1) eoPre 0 (eoR r n other) (.return (eoR r n other).fvarId)
    other #[.fvar n] [vn] fo [.obj] rfl rfl rfl (.cons ⟨h1, hn.firstClass⟩ .nil)
    (fun z hz => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      subst hz
      exact ⟨r₁, e1⟩)
    hsig (by simp) rfl hspec ⟨vn, rfl, hn⟩ (fun _ h => by cases h) (by simp) (by simp)
    (by omega) (fun r₂ w hw => ?_)
  exact .ret _ _ [] 0 (eoR r n other).fvarId r₂ w (by simp [eoR]) (by simp [IEnv.find?_cons]) hw

/-- The environment of the declaration theorem for a declaration (`compileDecl_cntL_correct`). -/
def envOf (fd : Decl .impure) (tys : List RTy) (k : Nat) : PureVeir.Compiler.Env :=
  { vars := foldVars (fd.params.toList.zip (((List.range' k fd.params.size).map (nm "x")).zip tys)) ∅ }

theorem eo_tags (x n r t : FVarId) (base : CtorInfo) (other : Name) : ∀ (j k : Nat),
    ((#[.ctorAlt ciZ (eoZ x t base) rfl, .ctorAlt ciS (eoS x n r other) rfl] :
      Array (Alt .impure))[j]?.bind ctorTag?) = some k → k < 2 ^ 64 := by
  intro j k h
  rcases j with _ | _ | j
  · simp [ctorTag?, ciZ] at h; omega
  · simp [ctorTag?, ciS] at h; omega
  · simp at h

/-- **The body of `even` or `odd` after the pass is in `RCFragL`** under the specifications of
    the group, for every input with `eoPre`, budget `1`: the last component of `KnotDecl`. -/
theorem eo_hF {g other : Name} {x n r t : FVarId} {base : CtorInfo} {fo : Decl .impure}
    (hnx : (n == x) = false) (hsz : base.size = 0) (hus : base.usize = 0) (hss : base.ssize = 0)
    (hcb : base.cidx < 2 ^ 63) (hsig : SigT PgEO other fo [.obj] .obj) (hmem : other ∈ [evN, odN]) :
    ∀ c : Veir.CallOracle, (∀ g' ∈ [evN, odN], CallSpecC R PgEO c g' 1 (fun _ => 1) eoPre) →
    ∀ (Tx : List Nat) (vs : List IVal), vs.length = (mkD g x (eoBody x n r t base other)).params.size →
      (∀ v ∈ vs, IVal.FirstClass v) → eoPre vs → ∀ k,
      RCFragL R PgEO c Tx (envOf (mkD g x (eoBody x n r t base other)) [.obj] k)
        (bindParams [] (declParams (mkD g x (eoBody x n r t base other))) vs)
        (declParams (mkD g x (eoBody x n r t base other))) [] 1 (eoBody x n r t base other) := by
  intro c hspecs Tx vs _ _ hpre k
  obtain ⟨v, rfl, hv⟩ := hpre
  have hex : (envOf (mkD g x (eoBody x n r t base other)) [.obj] k).vars[x]?
      = some (nm "x" k, .obj) := by
    show ((∅ : Std.HashMap FVarId (String × RTy)).insert x (nm "x" k, .obj))[x]? = _
    simp
  have hρx : IEnv.find? (bindParams [] (declParams (mkD g x (eoBody x n r t base other))) [v]) x
      = some v := by
    simp [bindParams, declParams, mkD, IEnv.find?_cons]
  have hO : declParams (mkD g x (eoBody x n r t base other)) = [x] := rfl
  rw [hO]
  have hsp := hspecs other hmem
  cases hv with
  | z =>
    refine .cases _ _ [x] [] _ _ _ ciZ [] [] (eoZ x t base)
      (fun j => if j = 1 then [(x, .ctor ciS [.ctor ciZ [] []] [])] else bindParams [] [x] [.ctor ciZ [] []])
      (fun _ => [x]) (fun _ => []) (fun _ => 1)
      hex hρx (eo_tags x n r t base other) rfl (Or.inl List.mem_cons_self)
      (eoZ_frag hex hsz hus hss hcb) ?_
    intro j hj
    rcases j with _ | _ | j
    · exact eoZ_frag hex hsz hus hss hcb
    · exact eoS_frag hex (by simp [IEnv.find?_cons]) IsLN.z (Nat.le_refl 1) hnx hsig hsp
    · have : j + 1 + 1 < 2 := hj
      omega
  | @s vn hn =>
    refine .cases _ _ [x] [] _ _ _ ciS [vn] [] (eoS x n r other)
      (fun _ => bindParams [] [x] [.ctor ciS [vn] []]) (fun _ => [x]) (fun _ => []) (fun _ => 1)
      hex hρx (eo_tags x n r t base other) rfl (Or.inl List.mem_cons_self)
      (eoS_frag hex hρx hn (Nat.le_refl 1) hnx hsig hsp) ?_
    intro j hj
    rcases j with _ | _ | j
    · exact eoZ_frag hex hsz hus hss hcb
    · exact eoS_frag hex hρx hn (Nat.le_refl 1) hnx hsig hsp
    · have : j + 1 + 1 < 2 := hj
      omega

theorem eo_self (g other : Name) (x n r t : FVarId) (base : CtorInfo) :
    hasSelfTail g (eoBody x n r t base other) = false := by
  simp only [eoBody, hasSelfTail]
  simp only [Array.any_eq_false]
  intro i hi
  rcases i with _ | _ | i
  · show ¬(true && hasSelfTail g (eoZ x t base)) = true
    simp [hasSelfTail, eoZ]
  · show ¬(true && hasSelfTail g (eoS x n r other)) = true
    simp [hasSelfTail, eoS, eoN]
  · have h2 : (Array.attach (#[.ctorAlt ciZ (eoZ x t base) rfl, .ctorAlt ciS (eoS x n r other) rfl] :
        Array (Alt .impure))).size = 2 := rfl
    have : i + 1 + 1 < 2 := h2 ▸ hi
    omega

theorem eo_nodup (g : Name) (x : FVarId) (b : Code .impure) : (declParams (mkD g x b)).Nodup :=
  List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩

theorem symE : mangle (nameStr evN) = "PureVeirTest.RCKnotAdd.even" := by decide +kernel
theorem symO : mangle (nameStr odN) = "PureVeirTest.RCKnotAdd.odd" := by decide +kernel

theorem eo_syms (g : Name) (h : mangle (nameStr g) = "PureVeirTest.RCKnotAdd.even" ∨
    mangle (nameStr g) = "PureVeirTest.RCKnotAdd.odd") :
    sym (mangle (nameStr g)) ≠ sym "pg_inc" ∧ sym (mangle (nameStr g)) ≠ sym "pg_dec" ∧
    sym (mangle (nameStr g)) ≠ sym "pg_free" ∧ sym (mangle (nameStr g)) ≠ sym "pg_alloc" := by
  rcases h with h | h <;> rw [h] <;>
    exact ⟨sym_ne (by decide), sym_ne (by decide), sym_ne (by decide), sym_ne (by decide)⟩

theorem sig_even : SigT PgEO evN evenRC [.obj] .obj := ⟨rfl, ⟨_, rfl⟩, rfl, rfl⟩
theorem sig_odd : SigT PgEO odN oddRC [.obj] .obj := ⟨rfl, ⟨_, rfl⟩, rfl, rfl⟩

open Veir in
theorem knotDecl_even {T : MTy → TypeAttr} {N : Bool} {fns : List (ByteArray × Nat × MFunc)}
    {ms ms' : PureVeir.Compiler.ModState} {fn : MFunc} {fuel : Nat}
    (hc : PureVeir.Compiler.compileDecl PgEO ms evenRC N = .ok (fn, ms'))
    (hf : fns.find? (fun q => q.1 == sym (mangle (nameStr evN))) =
      some (sym (mangle (nameStr evN)), fuel, fn)) :
    KnotDecl T R PgEO N fns [evN, odN] (fun _ => 1) (fun _ _ => 1) (fun _ => eoPre) evN := by
  obtain ⟨h1, h2, h3, h4⟩ := eo_syms evN (.inl symE)
  exact ⟨evenRC, fn, eoBody xE nE rE tE ciT odN, [.obj], ms, ms', fuel, rfl, rfl, rfl, by simp, rfl,
    eo_self _ _ _ _ _ _ _, eo_nodup _ _ _, hc, hf, h1, h2, h3, h4, rfl,
    eo_hF (by decide) rfl rfl rfl (by decide) sig_odd (by simp)⟩

open Veir in
theorem knotDecl_odd {T : MTy → TypeAttr} {N : Bool} {fns : List (ByteArray × Nat × MFunc)}
    {ms ms' : PureVeir.Compiler.ModState} {fn : MFunc} {fuel : Nat}
    (hc : PureVeir.Compiler.compileDecl PgEO ms oddRC N = .ok (fn, ms'))
    (hf : fns.find? (fun q => q.1 == sym (mangle (nameStr odN))) =
      some (sym (mangle (nameStr odN)), fuel, fn)) :
    KnotDecl T R PgEO N fns [evN, odN] (fun _ => 1) (fun _ _ => 1) (fun _ => eoPre) odN := by
  obtain ⟨h1, h2, h3, h4⟩ := eo_syms odN (.inr symO)
  exact ⟨oddRC, fn, eoBody xO nO rO tO ciF evN, [.obj], ms, ms', fuel, rfl, rfl, rfl, by simp, rfl,
    eo_self _ _ _ _ _ _ _, eo_nodup _ _ _, hc, hf, h1, h2, h3, h4, rfl,
    eo_hF (by decide) rfl rfl rfl (by decide) sig_even (by simp)⟩

-- `compileDecl` emits functions for `evenRC` and `oddRC`.
#guard [evenRC, oddRC].all fun d => match PureVeir.Compiler.compileDecl PgEO {} d false with
  | .ok _ => true
  | .error _ => false

open Veir in
/-- **`even` and `odd` after the pass satisfy their specifications at every level of the knot**
    (mutual recursion, `callSpecC_knot_group`), budget `1`, precondition `eoPre`. -/
theorem callSpecC_knot_evenOdd [OvfRt] {T : MTy → TypeAttr} {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) {sg16 : IntegerType.Signedness}
    (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat) {N : Bool}
    {msE msE' msO msO' : PureVeir.Compiler.ModState} {fnE fnO : MFunc}
    (hcE : PureVeir.Compiler.compileDecl PgEO msE evenRC N = .ok (fnE, msE'))
    (hcO : PureVeir.Compiler.compileDecl PgEO msO oddRC N = .ok (fnO, msO')) (fuelE fuelO : Nat) :
    ∀ n, ∀ g ∈ [evN, odN], CallSpecC R PgEO (knotRC T fi [(sym (mangle (nameStr evN)), fuelE, fnE),
      (sym (mangle (nameStr odN)), fuelO, fnO)] n) g 1 (fun _ => 1) eoPre := by
  refine callSpecC_knot_group (N := N) hT8 hT hT16 hTp fi _ [evN, odN] (fun _ => 1) (fun _ _ => 1)
    (fun _ => eoPre) ?_
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl
  · exact knotDecl_even (fuel := fuelE) hcE (by simp)
  · refine knotDecl_odd (fuel := fuelO) hcO ?_
    rw [symE, symO]
    have hne : (sym "PureVeirTest.RCKnotAdd.even" == sym "PureVeirTest.RCKnotAdd.odd") = false := by
      decide
    simp [List.find?, hne]

open Veir in
/-- **The knot for `even`/`odd` answers `even z`** on every memory with `HeapInv`: the call of
    `even`'s symbol through level `n` of the knot on the boxed `z` returns, if it returns, the
    address of a value related to the λpure result of `even z`, holding one reference
    (`CallSpecC.spec` of `callSpecC_knot_evenOdd`). -/
theorem even_z_run [OvfRt] (R : RtCtx) [NoKinds R] {T : MTy → TypeAttr} {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) {sg16 : IntegerType.Signedness}
    (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat) {N : Bool}
    {msE msE' msO msO' : PureVeir.Compiler.ModState} {fnE fnO : MFunc}
    (hcE : PureVeir.Compiler.compileDecl PgEO msE evenRC N = .ok (fnE, msE'))
    (hcO : PureVeir.Compiler.compileDecl PgEO msO oddRC N = .ok (fnO, msO')) (fuelE fuelO n : Nat)
    {m : MemoryState} (hinv : HeapInv m) (hgl : GlobalsOK m) :
    OkOrFail (knotRC T fi [(sym (mangle (nameStr evN)), fuelE, fnE),
        (sym (mangle (nameStr odN)), fuelO, fnO)] n (sym (mangle (nameStr evN)))
        ([boxWord 0].map fun a => RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩)).toArray m)
      fun r => ∃ w, (∃ k, callDecl PgEO k evN [lnZ] = .ok w) ∧ IVal.FirstClass w ∧ ∃ p,
        r.2 = #[.addr (.val ⟨UInt64.ofNat p⟩)] ∧ p < 2 ^ 64 := by
  have hv : CountViewD (([] : List CEnt).map CEnt.a) [] m m :=
    ⟨rfl, fun i h => by simp [killIf], rfl, fun _ _ _ => rfl⟩
  have hrel : ∀ j (h1 : j < [lnZ].length) (h2 : j < [boxWord 0].length),
      RObj R m [lnZ][j] [boxWord 0][j] := by
    intro j h1 _
    rcases j with _ | j
    · exact RObj_ctorN.mpr (.inl ⟨rfl, rfl, rfl, rfl, rfl, by decide, rfl⟩)
    · have : j + 1 < 1 := h1
      omega
  have hch : CHeap [] m [] ([boxWord 0] ++ []) := by
    refine ⟨⟨List.nodup_nil, ?_, ?_⟩, ?_, List.nodup_nil, ?_, ?_, ?_⟩
    · intro e he; exact absurd he List.not_mem_nil
    · intro e he; exact absurd he List.not_mem_nil
    · intro e he; exact absurd he List.not_mem_nil
    · intro e he; exact absurd he List.not_mem_nil
    · intro p hp
      left
      simp [boxWord] at hp
      subst hp
      rfl
    · intro e he; exact absurd he List.not_mem_nil
  have hcl : CClosed [] ([boxWord 0] ++ []) := fun p hp =>
    Or.inl (by simp [boxWord] at hp; subst hp; rfl)
  have hs := callSpecC_knot_evenOdd (R := R) hT8 hT hT16 hTp fi hcE hcO fuelE fuelO n evN (by simp)
  refine (hs.spec [] [] [boxWord 0] [] [lnZ] 0 m m [] hv hinv hgl rfl rfl hrel
    (fun a ha => by simp [boxWord] at ha; subst ha; decide) hch hcl (by simp [total])
    ⟨lnZ, rfl, IsLN.z⟩).mono ?_
  rintro r ⟨w, hcd, hfc, p, hr2, hplt, -⟩
  exact ⟨w, hcd, hfc, p, hr2, hplt⟩

/-! ## Lists: `copy`, a two-field constructor and a shared field

`copy x := cases x | nil => nil | cons h t => cons h (copy t)` after the pass with counted
headers (`#guard`): `cases x | nil => dec x; let n := nil; return n | cons => let h := x.0;
inc h; let t := x.1; inc t; dec x; let r := copy t; let c := cons h r; init c; return c`. The
field `h` is shared by `x` (until `dec x`) and the new cell. Budget `2 · length + 1`. -/

def cpN : Name := `PureVeirTest.RCKnotAdd.copy
def ciNil : CtorInfo := { name := `List.nil, cidx := 0, size := 0, usize := 0, ssize := 0 }
def ciCons : CtorInfo := { name := `List.cons, cidx := 1, size := 2, usize := 0, ssize := 0 }
def xC : FVarId := ⟨Name.mkNum `_uniq 920⟩
def hC : FVarId := ⟨Name.mkNum `_uniq 921⟩
def tC : FVarId := ⟨Name.mkNum `_uniq 922⟩
def rC : FVarId := ⟨Name.mkNum `_uniq 923⟩
def cC : FVarId := ⟨Name.mkNum `_uniq 924⟩
def nC : FVarId := ⟨Name.mkNum `_uniq 925⟩
def mkL (f : FVarId) (v : LetValue .impure) : LetDecl .impure :=
  { fvarId := f, binderName := `v, type := .const `tobj [], value := v }

def preCopy : Code .impure :=
  .cases (.mk `tobj (.const `tobj []) xC #[
    .ctorAlt ciNil (.let (mkL nC (.ctor ciNil #[])) (.return nC)) rfl,
    .ctorAlt ciCons (.let (mkL hC (.oproj 0 xC)) (.let (mkL tC (.oproj 1 xC))
      (.let (mkL rC (.fap cpN #[.fvar tC])) (.let (mkL cC (.ctor ciCons #[.fvar hC, .fvar rC]))
        (.return cC))))) rfl])

def cpNil : Code .impure := .dec xC 1 true false none (.let (mkL nC (.ctor ciNil #[])) (.return nC)) rfl
def dCC : LetDecl .impure := mkL cC (.ctor ciCons #[.fvar hC, .fvar rC])
def cpK : Code .impure :=
  .let (mkL rC (.fap cpN #[.fvar tC])) (.let dCC (RC.mkInit dCC.fvarId
    (RC.initWord ciCons.cidx ciCons.size (ctorBytes ciCons.size ciCons.usize ciCons.ssize))
    (.return dCC.fvarId)))
def cpCons : Code .impure :=
  .let (mkL hC (.oproj 0 xC)) (.inc hC 1 true false (.let (mkL tC (.oproj 1 xC))
    (.inc tC 1 true false (.dec xC 1 true false none cpK rfl) rfl)) rfl)
def copyBody : Code .impure :=
  .cases (.mk `tobj (.const `tobj []) xC #[.ctorAlt ciNil cpNil rfl, .ctorAlt ciCons cpCons rfl])
def copyRC : Decl .impure := mkD cpN xC copyBody
def PgC : IProg := IProg.ofDecls [copyRC]

#guard match (RC.rcDecl (IProg.ofDecls [mkD cpN xC preCopy]) (mkD cpN xC preCopy) true).value,
    copyRC.value with
  | .code b₁, .code b₂ => showC b₁ == showC b₂
  | _, _ => false

/-- Lists with first-class elements. -/
inductive IsList : IVal → Prop
  | nil : IsList (.ctor ciNil [] [])
  | cons {h t : IVal} : IVal.FirstClass h → IsList t → IsList (.ctor ciCons [h, t] [])

def listLen : IVal → Nat
  | .ctor _ [_, t] _ => listLen t + 1
  | _ => 0

def copyBf : List IVal → Nat
  | [x] => 2 * listLen x + 1
  | _ => 0

def copyPre (vs : List IVal) : Prop := ∃ v, vs = [v] ∧ IsList v

theorem IsList.firstClass {v : IVal} (h : IsList v) : IVal.FirstClass v := by
  cases h <;> trivial

theorem sig_copy : SigT PgC cpN copyRC [.obj] .obj := ⟨rfl, ⟨_, rfl⟩, rfl, rfl⟩

theorem cp_nil {env : PureVeir.Compiler.Env} {ρ : IEnv} {q : String} {B : Nat}
    (hx : env.vars[xC]? = some (q, .obj)) : RCFragL R PgC c Tx env ρ [xC] [] B cpNil :=
  .dec env ρ [] [] [] B xC 1 true false none _ rfl q hx (fun _ h => by cases h)
    (rcFragL_ctor0 (d := mkL nC (.ctor ciNil #[])) rfl rfl rfl rfl rfl (by decide) (by omega))

theorem fne {a b : FVarId} (h : (a == b) = false) : a ≠ b := fun e => by rw [e] at h; simp at h

theorem cne_hx : (hC == xC) = false := by decide
theorem cne_tx : (tC == xC) = false := by decide
theorem cne_th : (tC == hC) = false := by decide
theorem cne_rh : (rC == hC) = false := by decide
theorem cne_rt : (rC == tC) = false := by decide

/-- The `cons` alternative under `copy`'s specification. -/
theorem cp_cons {env : PureVeir.Compiler.Env} {ρ : IEnv} {q : String} {vh vt : IVal} {B : Nat}
    (hx : env.vars[xC]? = some (q, .obj)) (hvx : ρ.find? xC = some (.ctor ciCons [vh, vt] []))
    (hfh : IVal.FirstClass vh) (ht : IsList vt) (hB : 2 * listLen vt + 3 ≤ B)
    (hspec : CallSpecC R PgC c cpN 1 copyBf copyPre) :
    RCFragL R PgC c Tx env ρ [xC] [] B cpCons := by
  refine .oproj env ρ [xC] [] B (mkL hC (.oproj 0 xC)) _ 0 xC q ciCons [vh, vt] [] vh rfl rfl hx hvx (by decide)
    rfl hfh (by simp) (by simp [mkL]; exact fne cne_hx) (by simp) (fun r1 => ?_)
  refine .inc _ _ [xC] [hC] B hC 1 true false _ rfl r1 (by simp [mkL]) (by simp) (by omega) rfl ?_
  refine .oproj _ _ [hC, xC] [hC] (B - 1) (mkL tC (.oproj 1 xC)) _ 1 xC q ciCons [vh, vt] [] vt rfl
    rfl (by simp [mkL, Std.HashMap.getElem?_insert, cne_hx, hx])
    (by rw [IEnv.find?_cons]; simp [mkL, cne_hx, hvx]) (by decide) rfl ht.firstClass (Or.inl (by simp))
    (by simp [mkL]; exact ⟨fne cne_th, fne cne_tx⟩) (by simp [mkL]; exact fne cne_th) (fun r2 => ?_)
  refine .inc _ _ [hC, xC] [tC, hC] (B - 1) tC 1 true false _ rfl r2 (by simp [mkL]) (by simp)
    (by omega) rfl ?_
  refine .perm _ _ _ [xC, tC, hC] _ _ _
    ((List.Perm.cons tC (List.Perm.swap xC hC [])).trans (List.Perm.swap xC tC [hC])) ?_
  refine .dec _ _ [tC, hC] [tC, hC] [] (B - 1 - 1) xC 1 true false none _ rfl q
    (by simp [mkL, Std.HashMap.getElem?_insert, cne_hx, cne_tx, hx]) (fun _ h => by cases h) ?_
  refine RCFragL.call (R := R) (Pg := PgC) (call := c) (Tx := Tx) _ _ [tC] [hC] [] [] (B - 1 - 1 + 1)
    copyBf copyPre 1 (mkL rC (.fap cpN #[.fvar tC])) _ cpN #[.fvar tC] [vt] copyRC [.obj] rfl rfl rfl
    (.cons ⟨by rw [IEnv.find?_cons]; simp [mkL], ht.firstClass⟩ .nil)
    (fun z hz => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      subst hz
      exact ⟨r2, by simp [mkL]⟩)
    sig_copy (by simp) rfl hspec ⟨vt, rfl, ht⟩ (fun _ h => by cases h) (by simp [mkL]; exact fne cne_rh)
    (by simp) (by simp [copyBf]; omega) (fun r3 w hw => ?_)
  refine .perm _ _ _ [hC, rC] _ _ _ (List.Perm.swap hC rC []) ?_
  refine .ctor _ _ [hC, rC] [] [] 1 dCC _ ciCons #[.fvar hC, .fvar rC] [vh, w] rfl rfl rfl
    (.cons ⟨by simp [IEnv.find?_cons, mkL, cne_rh, cne_th], hfh⟩
      (.cons ⟨by simp [IEnv.find?_cons, mkL], hw⟩ .nil))
    (fun z hz => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · refine ⟨r1, ?_⟩
        show (((env.vars.insert hC (r1, .obj)).insert tC (r2, .obj)).insert rC (r3, .obj))[hC]? = _
        rw [Std.HashMap.getElem?_insert, Std.HashMap.getElem?_insert, Std.HashMap.getElem?_insert,
          cne_rh, cne_th]
        simp
      · exact ⟨r3, by simp [mkL]⟩)
    rfl (by decide) (by decide) (by decide) rfl rfl (by simp) (by simp) (Nat.le_refl 1)
    (fun r4 => .ret _ _ [] 0 dCC.fvarId r4 (.ctor ciCons [vh, w] []) (by simp [ctorEnv])
      (by simp [IEnv.find?_cons]) trivial)

theorem cp_tags : ∀ (j k : Nat),
    ((#[.ctorAlt ciNil cpNil rfl, .ctorAlt ciCons cpCons rfl] : Array (Alt .impure))[j]?.bind
      ctorTag?) = some k → k < 2 ^ 64 := by
  intro j k h
  rcases j with _ | _ | j
  · simp [ctorTag?, ciNil] at h; omega
  · simp [ctorTag?, ciCons] at h; omega
  · simp at h

/-- **The body of `copy` after the pass is in `RCFragL`** under `copy`'s own specification, for
    every list input, budget `2 · length + 1`: the hypothesis `hF` of `callSpecC_knot`. -/
theorem cp_hF : ∀ c : Veir.CallOracle, CallSpecC R PgC c cpN copyRC.params.size copyBf copyPre →
    ∀ (Tx : List Nat) (vs : List IVal), vs.length = copyRC.params.size →
      (∀ v ∈ vs, IVal.FirstClass v) → copyPre vs → ∀ k,
      RCFragL R PgC c Tx (envOf copyRC [.obj] k) (bindParams [] (declParams copyRC) vs)
        (declParams copyRC) [] (copyBf vs) copyBody := by
  intro c hspec Tx vs _ _ hpre k
  obtain ⟨v, rfl, hv⟩ := hpre
  have hex : (envOf copyRC [.obj] k).vars[xC]? = some (nm "x" k, .obj) := by
    show ((∅ : Std.HashMap FVarId (String × RTy)).insert xC (nm "x" k, .obj))[xC]? = _
    simp
  have hρx : IEnv.find? (bindParams [] (declParams copyRC) [v]) xC = some v := by
    simp [bindParams, declParams, copyRC, mkD, IEnv.find?_cons]
  have hO : declParams copyRC = [xC] := rfl
  rw [hO]
  cases hv with
  | nil =>
    refine .cases _ _ [xC] [] _ _ _ ciNil [] [] cpNil
      (fun j => if j = 1 then [(xC, .ctor ciCons [.ctor ciNil [] [], .ctor ciNil [] []] [])]
        else bindParams [] [xC] [.ctor ciNil [] []])
      (fun _ => [xC]) (fun _ => []) (fun j => if j = 1 then 3 else copyBf [.ctor ciNil [] []])
      hex hρx cp_tags rfl (Or.inl List.mem_cons_self) (cp_nil hex) ?_
    intro j hj
    rcases j with _ | _ | j
    · exact cp_nil hex
    · exact cp_cons (vh := .ctor ciNil [] []) hex (by simp [IEnv.find?_cons]) trivial IsList.nil
        (by simp [listLen]) hspec
    · have : j + 1 + 1 < 2 := hj
      omega
  | @cons vh vt hfh ht =>
    have hB : 2 * listLen vt + 3 ≤ copyBf [.ctor ciCons [vh, vt] []] := by
      simp [copyBf, listLen]; omega
    refine .cases _ _ [xC] [] _ _ _ ciCons [vh, vt] [] cpCons
      (fun _ => bindParams [] [xC] [.ctor ciCons [vh, vt] []]) (fun _ => [xC]) (fun _ => [])
      (fun _ => copyBf [.ctor ciCons [vh, vt] []])
      hex hρx cp_tags rfl (Or.inl List.mem_cons_self) (cp_cons hex hρx hfh ht hB hspec) ?_
    intro j hj
    rcases j with _ | _ | j
    · exact cp_nil hex
    · exact cp_cons hex hρx hfh ht hB hspec
    · have : j + 1 + 1 < 2 := hj
      omega

theorem cp_self : hasSelfTail copyRC.name copyBody = false := by
  simp only [copyBody, copyRC, mkD, hasSelfTail]
  simp only [Array.any_eq_false]
  intro i hi
  rcases i with _ | _ | i
  · show ¬(true && hasSelfTail cpN cpNil) = true
    simp [hasSelfTail, cpNil]
  · show ¬(true && hasSelfTail cpN cpCons) = true
    simp [hasSelfTail, cpCons, mkL]
  · have h2 : (Array.attach (#[.ctorAlt ciNil cpNil rfl, .ctorAlt ciCons cpCons rfl] :
        Array (Alt .impure))).size = 2 := rfl
    have : i + 1 + 1 < 2 := h2 ▸ hi
    omega

theorem cp_syms : sym (mangle (nameStr cpN)) ≠ sym "pg_inc" ∧
    sym (mangle (nameStr cpN)) ≠ sym "pg_dec" ∧ sym (mangle (nameStr cpN)) ≠ sym "pg_free" ∧
    sym (mangle (nameStr cpN)) ≠ sym "pg_alloc" := by
  have e : mangle (nameStr cpN) = "PureVeirTest.RCKnotAdd.copy" := by decide +kernel
  rw [e]
  exact ⟨sym_ne (by decide), sym_ne (by decide), sym_ne (by decide), sym_ne (by decide)⟩

-- `compileDecl` emits a function for `copyRC`.
#guard match PureVeir.Compiler.compileDecl PgC {} copyRC false with
  | .ok _ => true
  | .error _ => false

open Veir in
/-- **`copy` after the pass, at every level of the knot**: the compiled function on an address
    related to a list `x` with the counting invariant and budget `2 · length x + 1` returns an
    address related to the λpure result holding one reference (`compileDecl_knot_correct` with
    `cp_hF`). -/
theorem compileDecl_knot_copy [OvfRt] {T : MTy → TypeAttr} {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) {sg16 : IntegerType.Signedness}
    (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    {N : Bool} {ms ms' : PureVeir.Compiler.ModState} {fn : MFunc}
    (hc : PureVeir.Compiler.compileDecl PgC ms copyRC N = .ok (fn, ms')) (fuel n : Nat)
    {U : List CEnt} {Tx : List Nat} {vx : IVal} (hx : IsList vx) {as : List Nat}
    (hlenA : as.length = 1) (has : ∀ a ∈ as, a < 2 ^ 64) {m m₀ : MemoryState} {D : List Nat}
    {G : List CEnt} (hv : CountViewD (U.map CEnt.a) D m₀ m) (hinv : HeapInv m₀)
    (hgl : GlobalsOK m₀)
    (hrel : ∀ j (h1 : j < [vx].length) (h2 : j < as.length), RObj R m₀ [vx][j] as[j])
    (hch : CHeap U m G (as ++ Tx)) (hcl : CClosed G (as ++ Tx)) {Bk : Nat}
    (hb : total G (as ++ Tx) + (2 * listLen vx + 1 + Bk) < 2 ^ 32) (f' : Nat) :
    OkOrFail (runFuncCFG T (knotRC T fi [(sym (mangle (nameStr cpN)), fuel, fn)] n) f' fn
        (as.map fun a => RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩)).toArray m)
      fun r => ∃ w, (∃ kf, evalCode PgC kf (bindParams [] (declParams copyRC) [vx]) copyBody =
        .ok w) ∧ ∃ rv, r.2 = #[rv] ∧ CntPostE R m₀ Tx Bk w rv r.1 :=
  compileDecl_knot_correct hT8 hT hT16 hTp fi (f := cpN) (fd := copyRC) (fuel := fuel) rfl rfl
    (tys := [.obj]) rfl (by simp) rfl cp_self (eo_nodup _ _ _) hc _ (by simp) cp_syms.1
    cp_syms.2.1 cp_syms.2.2.1 cp_syms.2.2.2 cp_hF n (vs := [vx]) rfl hlenA has hv hinv hgl hrel
    hch hcl hb ⟨vx, rfl, hx⟩ f'

open Veir in
/-- **`compileDecl_knot_copy` applies on every memory with `HeapInv`**, for `x = nil` (a boxed
    scalar, no counted object). -/
theorem compileDecl_knot_copy_nil [OvfRt] {T : MTy → TypeAttr} {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) {sg16 : IntegerType.Signedness}
    (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    {N : Bool} {ms ms' : PureVeir.Compiler.ModState} {fn : MFunc}
    (hc : PureVeir.Compiler.compileDecl PgC ms copyRC N = .ok (fn, ms')) (fuel n : Nat)
    {m : MemoryState} (hinv : HeapInv m) (hgl : GlobalsOK m) (f' : Nat) :
    OkOrFail (runFuncCFG T (knotRC T fi [(sym (mangle (nameStr cpN)), fuel, fn)] n) f' fn
        ([boxWord 0].map fun a => RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩)).toArray m)
      fun r => ∃ w, (∃ kf, evalCode PgC kf (bindParams [] (declParams copyRC)
        [.ctor ciNil [] []]) copyBody = .ok w) ∧ ∃ rv, r.2 = #[rv] ∧ CntPostE R m [] 0 w rv r.1 := by
  have hv : CountViewD (([] : List CEnt).map CEnt.a) [] m m :=
    ⟨rfl, fun i h => by simp [killIf], rfl, fun _ _ _ => rfl⟩
  have hrel : ∀ j (h1 : j < [IVal.ctor ciNil [] []].length) (h2 : j < [boxWord 0].length),
      RObj R m [IVal.ctor ciNil [] []][j] [boxWord 0][j] := by
    intro j h1 _
    rcases j with _ | j
    · exact RObj_ctorN.mpr (.inl ⟨rfl, rfl, rfl, rfl, rfl, by decide, rfl⟩)
    · have : j + 1 < 1 := h1
      omega
  have hch : CHeap [] m [] ([boxWord 0] ++ []) := by
    refine ⟨⟨List.nodup_nil, ?_, ?_⟩, ?_, List.nodup_nil, ?_, ?_, ?_⟩
    · intro e he; exact absurd he List.not_mem_nil
    · intro e he; exact absurd he List.not_mem_nil
    · intro e he; exact absurd he List.not_mem_nil
    · intro e he; exact absurd he List.not_mem_nil
    · intro p hp
      left
      simp [boxWord] at hp
      subst hp
      rfl
    · intro e he; exact absurd he List.not_mem_nil
  have hcl : CClosed [] ([boxWord 0] ++ []) := fun p hp =>
    Or.inl (by simp [boxWord] at hp; subst hp; rfl)
  exact compileDecl_knot_copy hT8 hT hT16 hTp fi hc fuel n IsList.nil rfl
    (fun a ha => by simp [boxWord] at ha; subst ha; decide) hv hinv hgl hrel hch hcl
    (by simp [total, listLen]) f'

/-! ## A run that allocates, then `copy` on its result

`single x := let n := nil; let c := cons x n; return c` after the pass (`#guard`). The compiled
`single` on `z` returns a counted object (`cons z nil`, count `1`); the compiled `copy` on it,
under the same oracle, runs its `cons` alternative and its recursive call (`single_then_copy`). -/

def sgN : Name := `PureVeirTest.RCKnotAdd.single
def xS : FVarId := ⟨Name.mkNum `_uniq 930⟩
def nS : FVarId := ⟨Name.mkNum `_uniq 931⟩
def cS : FVarId := ⟨Name.mkNum `_uniq 932⟩
def dSC : LetDecl .impure := mkL cS (.ctor ciCons #[.fvar xS, .fvar nS])

def preSingle : Code .impure :=
  .let (mkL nS (.ctor ciNil #[])) (.let dSC (.return cS))
def singleBody : Code .impure :=
  .let (mkL nS (.ctor ciNil #[])) (.let dSC (RC.mkInit dSC.fvarId
    (RC.initWord ciCons.cidx ciCons.size (ctorBytes ciCons.size ciCons.usize ciCons.ssize))
    (.return dSC.fvarId)))
def singleRC : Decl .impure := mkD sgN xS singleBody
def PgS : IProg := IProg.ofDecls [singleRC]

#guard match (RC.rcDecl (IProg.ofDecls [mkD sgN xS preSingle]) (mkD sgN xS preSingle) true).value,
    singleRC.value with
  | .code b₁, .code b₂ => showC b₁ == showC b₂
  | _, _ => false

#guard match PureVeir.Compiler.compileDecl PgS {} singleRC false with
  | .ok _ => true
  | .error _ => false

theorem sne_nx : (nS == xS) = false := by decide

theorem single_hF {v : IVal} (hv : IVal.FirstClass v) (k : Nat) :
    RCFragL R PgS c Tx (envOf singleRC [.obj] k) (bindParams [] (declParams singleRC) [v])
      (declParams singleRC) [] 2 singleBody := by
  have hex : (envOf singleRC [.obj] k).vars[xS]? = some (nm "x" k, .obj) := by
    show ((∅ : Std.HashMap FVarId (String × RTy)).insert xS (nm "x" k, .obj))[xS]? = _
    simp
  have hρx : IEnv.find? (bindParams [] (declParams singleRC) [v]) xS = some v := by
    simp [bindParams, declParams, singleRC, mkD, IEnv.find?_cons]
  refine .ctor0 _ _ [xS] [] 2 (mkL nS (.ctor ciNil #[])) _ ciNil #[] rfl rfl rfl rfl (by decide)
    (by simp [mkL]; exact fne sne_nx) (by simp) (by omega) (fun r => ?_)
  refine .perm _ _ _ [xS, nS] _ _ _ (List.Perm.swap xS nS []) ?_
  refine .ctor _ _ [xS, nS] [] [] (2 - 1) dSC _ ciCons #[.fvar xS, .fvar nS]
    [v, .ctor ciNil [] []] rfl rfl rfl
    (.cons ⟨by rw [IEnv.find?_cons]; simp [mkL, sne_nx, hρx], hv⟩
      (.cons ⟨by simp [IEnv.find?_cons, mkL], trivial⟩ .nil))
    (fun z hz => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · refine ⟨nm "x" k, ?_⟩
        show ((((∅ : Std.HashMap FVarId (String × RTy)).insert xS (nm "x" k, .obj))).insert nS
          (r, .obj))[xS]? = _
        rw [Std.HashMap.getElem?_insert, sne_nx]
        simp
      · exact ⟨r, by simp [ctorEnv, mkL]⟩)
    rfl (by decide) (by decide) (by decide) rfl rfl (by simp) (by simp) (by omega)
    (fun r' => .ret _ _ [] _ dSC.fvarId r' (.ctor ciCons [v, .ctor ciNil [] []] [])
      (by simp [ctorEnv]) (by simp [IEnv.find?_cons]) trivial)

theorem single_eval {kf : Nat} {v w : IVal}
    (h : evalCode PgS kf (bindParams [] (declParams singleRC) [v]) singleBody = .ok w) :
    w = .ctor ciCons [v, .ctor ciNil [] []] [] := by
  rcases kf with _ | _ | _ | _ | kf
  all_goals simp [evalCode, singleBody, evalLet, RC.mkInit, mkL, dSC, argVals, argVal,
    bindParams, declParams, singleRC, mkD, IEnv.find?_cons, sne_nx, PureVeir.Res.ofOption, ciNil,
    ciCons, PureVeir.Res.bind_ok, PureVeir.Res.bind_timeout] at h
  all_goals first
    | (cases h; rfl)
    | cases h

theorem single_self : hasSelfTail singleRC.name singleBody = false := by
  simp [hasSelfTail, singleBody, singleRC, mkD, mkL, dSC, RC.mkInit]

open Veir in
/-- **A run that allocates, then a recursive run on its result**: under one level `n` of the
    knot for `copy`, the compiled `single` on `z` (from any memory with `HeapInv`) returns an
    address `p` holding the one reference of a counted `cons z nil`; the compiled `copy` on `p`
    returns an address related to the λpure result of `copy`'s body on `cons z nil`, holding
    one reference, with the counting invariant. -/
theorem single_then_copy [OvfRt] {T : MTy → TypeAttr} {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) {sg16 : IntegerType.Signedness}
    (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    {N : Bool} {ms₁ ms₁' ms₂ ms₂' : PureVeir.Compiler.ModState} {fnS fnC : MFunc}
    (hcS : PureVeir.Compiler.compileDecl PgS ms₁ singleRC N = .ok (fnS, ms₁'))
    (hcC : PureVeir.Compiler.compileDecl PgC ms₂ copyRC N = .ok (fnC, ms₂')) (fuel n : Nat)
    {m : MemoryState} (hinv : HeapInv m) (hgl : GlobalsOK m) (f₁ f₂ : Nat) :
    OkOrFail ((runFuncCFG T (knotRC T fi [(sym (mangle (nameStr cpN)), fuel, fnC)] n) f₁ fnS
        ([boxWord 0].map fun a => RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩)).toArray m) >>=
        fun r => runFuncCFG T (knotRC T fi [(sym (mangle (nameStr cpN)), fuel, fnC)] n) f₂ fnC r.2 r.1)
      fun r => ∃ m₀ w, (∃ kf, evalCode PgC kf (bindParams [] (declParams copyRC)
        [.ctor ciCons [lnZ, .ctor ciNil [] []] []]) copyBody = .ok w) ∧
        ∃ rv, r.2 = #[rv] ∧ CntPostE R m₀ [] 0 w rv r.1 := by
  obtain ⟨hi, hde, hfr, hal⟩ := knotRC_rt T fi [(sym (mangle (nameStr cpN)), fuel, fnC)] n
  have hv : CountViewD (([] : List CEnt).map CEnt.a) [] m m :=
    ⟨rfl, fun i h => by simp [killIf], rfl, fun _ _ _ => rfl⟩
  have hrel : ∀ j (h1 : j < [lnZ].length) (h2 : j < [boxWord 0].length),
      RObj R m [lnZ][j] [boxWord 0][j] := by
    intro j h1 _
    rcases j with _ | j
    · exact RObj_ctorN.mpr (.inl ⟨rfl, rfl, rfl, rfl, rfl, by decide, rfl⟩)
    · have : j + 1 < 1 := h1
      omega
  have hch : CHeap [] m [] ([boxWord 0] ++ []) := by
    refine ⟨⟨List.nodup_nil, ?_, ?_⟩, ?_, List.nodup_nil, ?_, ?_, ?_⟩
    · intro e he; exact absurd he List.not_mem_nil
    · intro e he; exact absurd he List.not_mem_nil
    · intro e he; exact absurd he List.not_mem_nil
    · intro e he; exact absurd he List.not_mem_nil
    · intro p hp
      left
      simp [boxWord] at hp
      subst hp
      rfl
    · intro e he; exact absurd he List.not_mem_nil
  have hcl : CClosed [] ([boxWord 0] ++ []) := fun p hp =>
    Or.inl (by simp [boxWord] at hp; subst hp; rfl)
  refine (compileDecl_cntL_correct hT8 hT hT16 hTp fi hi hde hfr hal (d := singleRC) rfl (tys := [.obj]) rfl
    (by simp) rfl single_self (eo_nodup _ _ _) hcS (U := []) (Tx := []) (B := 2) (vs := [lnZ])
    (fun k => single_hF (v := lnZ) trivial k) rfl rfl
    (fun a ha => by simp [boxWord] at ha; subst ha; decide) hv hinv hgl hrel hch hcl (Bk := 3)
    (by simp [total]) f₁).bind ?_
  rintro ⟨m₁, rs⟩ ⟨w, ⟨kf, hev⟩, rv, hr2, U, p, hrv, hplt, m₀', D', G', hv', hinv', ⟨hrw, hext'⟩, hch',
    hcl', hb', -⟩
  have hw := single_eval hev
  subst hw
  simp only at hr2
  subst hr2
  subst hrv
  have hrw' : RObj R m₀' (.ctor ciCons [lnZ, .ctor ciNil [] []] []) p := by
    have e : (UInt64.ofNat p).toNat = p := UInt64.toNat_ofNat_of_lt (show p < 2 ^ 64 from hplt)
    have h0 : RObj R m₀' (.ctor ciCons [lnZ, .ctor ciNil [] []] []) (UInt64.ofNat p).toNat := hrw
    rwa [e] at h0
  have hrun := compileDecl_knot_copy (R := R) hT8 hT hT16 hTp fi hcC fuel n (U := U) (Tx := [])
    (IsList.cons (h := lnZ) trivial IsList.nil) (as := [p]) rfl (fun a ha => by simp at ha; subst ha; exact hplt)
    hv' hinv' (hgl.ext hext') (fun j h1 _ => by
      rcases j with _ | j
      · exact hrw'
      · have : j + 1 < 1 := h1
        omega) hch' hcl' (Bk := 0) (by simp [listLen]; simpa using hb') f₂
  refine hrun.mono ?_
  rintro r ⟨w, hw, rv, hr, hpost⟩
  exact ⟨m₀', w, hw, rv, hr, hpost⟩

end PureVeirTest.RCKnotAdd
