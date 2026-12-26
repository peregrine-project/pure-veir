import PureVeir
import PureVeirTest.RCScalarEx

/-!
# A scalar field under the counted heap

`p x y := let b : UInt8 := sproj 0 0 x; cases b | false => return y | _ => return x`: a read of the
scalar field of the object `x` (a constructor with no object field and one scalar byte), then a
`cases` on the byte. The pass with counted headers decrements the dead object parameter in each
alternative (`#guard`); `srcP_frag`: the source body has the source judgment `SrcLJ` (the scalar
rules `sproj`, `scases`); `compileDecl_pSS`: the compiled pass output is correct under the counted
heap, the `RCFragJ` derivation from the pass (`rcDecl_fragJ`). The width of the field is a fact of
the runtime context (`R.width ciB.name 0 = 1`, a hypothesis).
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof
open PureVeirTest.RCKnotAdd PureVeirTest.RCJoinEx

namespace PureVeirTest.RCSprojEx

/-- A constructor with no object field and one scalar byte. -/
def ciB : CtorInfo := { name := `PureVeirTest.RCSprojEx.B.mk, cidx := 0, size := 0, usize := 0, ssize := 1 }

def bV : FVarId := ⟨Name.mkNum `_uniq 980⟩

def dB : LetDecl .impure :=
  { fvarId := bV, binderName := `b, type := .const `UInt8 [], value := .sproj 0 0 xV }

def csSrc : Cases .impure :=
  .mk `UInt8 (.const `UInt8 []) bV #[.ctorAlt ciF (.return yV) rfl, .default (.return xV)]

def bodySrc : Code .impure := .let dB (.cases csSrc)

def pN : Name := `PureVeirTest.RCSprojEx.p

def pSrc : Decl .impure :=
  { name := pN, levelParams := [], type := .const `tobj [], params := addRC.params,
    value := .code bodySrc, inlineAttr? := none }

def PPS : IProg := IProg.ofDecls [pSrc]

def CP : RC.Ctx := RC.declCtx PPS pSrc true

/-- The alternatives after the pass. -/
def altF : Code .impure := .dec xV 1 true false none (.return yV) rfl
def altD : Code .impure := .dec yV 1 true false none (.return xV) rfl

-- The pass with counted headers decrements the dead parameter in each alternative.
#guard (match (RC.rcDecl PPS pSrc true).value with
  | .code (.let d c) => d.fvarId == bV && showJ c == showJ (.cases (.mk `UInt8 (.const `UInt8 []) bV
      #[.ctorAlt ciF altF rfl, .default altD]))
  | _ => false)

theorem ne_by : (bV == yV) = false := by decide
theorem ne_bx : (bV == xV) = false := by decide

variable {R : RtCtx} [NoKinds R] {c : Veir.CallOracle} {Tx : List Nat}

theorem cp_obj_b : CP.isObj bV = false := by decide +kernel
theorem cp_params_obj : ((declParams pSrc).all fun z => CP.isObj z) = true := by decide +kernel
theorem cp_live : ((RC.live CP bodySrc).all fun z => (declParams pSrc).contains z) = true := by
  decide +kernel

theorem src_tags : ∀ (j k : Nat), (csSrc.alts[j]?.bind ctorTag?) = some k → k < 2 ^ 8 := by
  intro j k h
  change ((#[.ctorAlt ciF (.return yV) rfl, .default (.return xV)] : Array (Alt .impure))[j]?.bind
    ctorTag?) = some k at h
  rcases j with _ | _ | j
  · simp [ctorTag?, ciF] at h; omega
  · simp [ctorTag?] at h
  · simp at h

/-- The alternative taken for the byte `v`. -/
def altOf (v : Nat) : Code .impure := if v = 0 then .return yV else .return xV

theorem altOf_spec (v : Nat) : altForTag csSrc.alts.toList v = some (altOf v) := by
  change altForTag [.ctorAlt ciF (.return yV) rfl, .default (.return xV)] v = _
  by_cases h : v = 0
  · subst h; rfl
  · have h' : (ciF.cidx == v) = false := by
      show (0 == v) = false
      exact beq_false_of_ne fun e => h e.symm
    unfold altForTag altOf
    rw [List.findSome?_cons, List.findSome?_cons]
    simp only [h', h, Bool.false_eq_true, ite_false, List.findSome?_nil]
    rfl

/-- **The source body has the source judgment** (`SrcLJ` with `sproj` and `scases`), budget `0`,
    for an object `x` with the scalar byte `v` and any first-class `y`. -/
theorem srcP_frag (hR : R.width ciB.name 0 = 1) {v : Nat} {vy : IVal} (hfy : IVal.FirstClass vy)
    (k : Nat) :
    SrcLJ R PPS c CP [] (paramEnv pSrc [.obj, .obj] k)
      (bindParams [] (declParams pSrc) [.ctor ciB [] [(0, v)], vy]) 0 bodySrc := by
  have hM : (paramEnv pSrc [.obj, .obj] k).vars =
      ((∅ : Std.HashMap FVarId (String × RTy)).insert xV (nm "x" k, .obj)).insert yV
        (nm "x" (k + 1), .obj) := rfl
  have hex : (paramEnv pSrc [.obj, .obj] k).vars[xV]? = some (nm "x" k, .obj) := by
    rw [hM, Std.HashMap.getElem?_insert, Std.HashMap.getElem?_insert, ne_yx]; simp
  have hey : (paramEnv pSrc [.obj, .obj] k).vars[yV]? = some (nm "x" (k + 1), .obj) := by
    rw [hM, Std.HashMap.getElem?_insert]; simp
  have heb : (paramEnv pSrc [.obj, .obj] k).vars[bV]? = none := by
    rw [hM]
    have h1 : (xV == bV) = false := by decide
    have h2 : (yV == bV) = false := by decide
    simp [Std.HashMap.getElem?_insert, h1, h2]
  have hρx : IEnv.find? (bindParams [] (declParams pSrc) [.ctor ciB [] [(0, v)], vy]) xV =
      some (.ctor ciB [] [(0, v)]) := by
    simp [bindParams, declParams, pSrc, addRC, IEnv.find?_cons, ne_yx]
  have hρy : IEnv.find? (bindParams [] (declParams pSrc) [.ctor ciB [] [(0, v)], vy]) yV = some vy := by
    simp [bindParams, declParams, pSrc, addRC, IEnv.find?_cons]
  refine .sproj CP [] _ _ 0 dB _ 0 0 xV (nm "x" k) 8 ciB [] [(0, v)] v rfl rfl (.inl rfl) hex hρx
    (by simp) rfl (by
      show (if 0 + 0 < ctorWords ciB then 8 else R.width ciB.name (0 + 0)) = 8 / 8
      rw [if_neg (by decide)]; exact hR) (by simp [ciB]) heb cp_obj_b fun r => ?_
  have hexB : ({ paramEnv pSrc [.obj, .obj] k with
      vars := (paramEnv pSrc [.obj, .obj] k).vars.insert dB.fvarId (r, .u 8) } :
      PureVeir.Compiler.Env).vars[xV]? = some (nm "x" k, .obj) := by
    simp [dB, Std.HashMap.getElem?_insert, ne_bx, hex]
  have heyB : ({ paramEnv pSrc [.obj, .obj] k with
      vars := (paramEnv pSrc [.obj, .obj] k).vars.insert dB.fvarId (r, .u 8) } :
      PureVeir.Compiler.Env).vars[yV]? = some (nm "x" (k + 1), .obj) := by
    simp [dB, Std.HashMap.getElem?_insert, ne_by, hey]
  have hebB : ({ paramEnv pSrc [.obj, .obj] k with
      vars := (paramEnv pSrc [.obj, .obj] k).vars.insert dB.fvarId (r, .u 8) } :
      PureVeir.Compiler.Env).vars[bV]? = some (r, .u 8) := by
    simp [dB]
  have hρb : IEnv.find? ((dB.fvarId, .num v) :: bindParams [] (declParams pSrc)
      [.ctor ciB [] [(0, v)], vy]) bV = some (.num v) := by
    rw [IEnv.find?_cons]; simp [dB]
  have hρxB : IEnv.find? ((dB.fvarId, .num v) :: bindParams [] (declParams pSrc)
      [.ctor ciB [] [(0, v)], vy]) xV = some (.ctor ciB [] [(0, v)]) := by
    rw [IEnv.find?_cons]; simp only [dB, ne_bx, Bool.false_eq_true, ite_false]; exact hρx
  have hρyB : IEnv.find? ((dB.fvarId, .num v) :: bindParams [] (declParams pSrc)
      [.ctor ciB [] [(0, v)], vy]) yV = some vy := by
    rw [IEnv.find?_cons]; simp only [dB, ne_by, Bool.false_eq_true, ite_false]; exact hρy
  have hrx : SrcLJ R PPS c CP [] _ ((dB.fvarId, .num v) :: bindParams [] (declParams pSrc)
      [.ctor ciB [] [(0, v)], vy]) 0 (.return xV) := .ret _ _ _ _ 0 xV _ _ hexB hρxB trivial
  have hry : SrcLJ R PPS c CP [] _ ((dB.fvarId, .num v) :: bindParams [] (declParams pSrc)
      [.ctor ciB [] [(0, v)], vy]) 0 (.return yV) := .ret _ _ _ _ 0 yV _ vy heyB hρyB hfy
  refine .scases CP [] _ _ 0 csSrc r 8 v (altOf v)
    (fun _ => (dB.fvarId, .num v) :: bindParams [] (declParams pSrc) [.ctor ciB [] [(0, v)], vy])
    (fun _ => 0) (fun _ => []) hebB hρb src_tags (altOf_spec v)
    (by
      unfold altOf
      split
      · exact hry
      · exact hrx) ?_
  intro j hj _
  rcases j with _ | _ | j
  · exact hry
  · exact hrx
  · have : j + 1 + 1 < 2 := hj
    omega

/-- The pass's output, in the form of `rcDecl_eq`. -/
def pdS : Decl .impure := { pSrc with value := .code (altTail CP (declParams pSrc) bodySrc) }

theorem pdS_eq : RC.rcDecl PPS pSrc true = pdS :=
  rcDecl_eq rfl (List.all_eq_true.1 cp_params_obj)

theorem pdS_self : hasSelfTail pdS.name (altTail CP (declParams pSrc) bodySrc) = false := by
  decide +kernel

def PP : IProg := IProg.ofDecls [pdS]

-- `compileDecl` emits a function for the pass's output.
#guard match PureVeir.Compiler.compileDecl PP {} pdS false with
  | .ok _ => true
  | .error _ => false

open Veir in
/-- **The compiled pass output with a scalar field read, from the pass**: on the address of an
    object with one scalar byte `v` and the address of a first-class `vy`, each holding one
    reference, the compiled function returns an address related to the λpure result holding one
    reference, with the counting invariant. The `RCFragJ` derivation is `rcDecl_fragJ` of the
    source judgment `srcP_frag`; `compileDecl`'s success is the hypothesis `hc` (checked above). -/
theorem compileDecl_pSS {T : MTy → TypeAttr} {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hinc : ∀ args m, c (sym "pg_inc") args m = runFuncCFG T c (fi + 4) incFnLit args m)
    (hdec : ∀ args m, c (sym "pg_dec") args m = runFuncCFG T c (fi + 6) decFnLit args m)
    (hfree : ∀ args m, c (sym "pg_free") args m = pgFreeModel args m)
    (hcall : ∀ a m, c (sym "pg_alloc") a m = pgAlloc a m)
    (hR : R.width ciB.name 0 = 1)
    {N : Bool} {ms ms' : PureVeir.Compiler.ModState} {fn : MFunc}
    (hc : PureVeir.Compiler.compileDecl PPS ms pdS N = .ok (fn, ms')) (hN : N = false)
    {v : Nat} {vy : IVal} (hfy : IVal.FirstClass vy) {U : List CEnt}
    {as : List Nat} (hlenA : as.length = 2) (has : ∀ a ∈ as, a < 2 ^ 64) {m m₀ : MemoryState}
    {D : List Nat} {G : List CEnt} (hv : CountViewD (U.map CEnt.a) D m₀ m) (hinv : HeapInv m₀)
    (hgl : GlobalsOK m₀)
    (hrel : ∀ j (h1 : j < [IVal.ctor ciB [] [(0, v)], vy].length) (h2 : j < as.length),
      RObj R m₀ [IVal.ctor ciB [] [(0, v)], vy][j] as[j])
    (hch : CHeap U m G (as ++ Tx)) (hcl : CClosed G (as ++ Tx)) {Bk : Nat}
    (hb : total G (as ++ Tx) + Bk < 2 ^ 32) (f : Nat) :
    OkOrFail (runFuncCFG T c f fn (as.map fun a => RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩)).toArray m)
      fun r => ∃ w, (∃ kf, evalCode PPS kf (bindParams [] (declParams pSrc) [.ctor ciB [] [(0, v)], vy])
          (altTail CP (declParams pSrc) bodySrc) = .ok w) ∧
        ∃ rv, r.2 = #[rv] ∧ CntPostE R m₀ Tx Bk w rv r.1 :=
  compileDecl_cntJ_correct (B := 0) hT8 hT hT16 hT64 hTp fi hinc hdec hfree hcall (d := pdS) rfl
    (tys := [.obj, .obj]) rfl (by simp) rfl pdS_self fRC_nodup hc hN
    (fun k => rcDecl_fragJ (P := PPS) (d := pSrc) (b := bodySrc) rfl (by simp) fRC_nodup
      (List.all_eq_true.1 cp_params_obj)
      (fun z hz => List.contains_iff_mem.1 (List.all_eq_true.1 cp_live z hz)) (srcP_frag hR hfy k))
    rfl hlenA has hv hinv hgl hrel hch hcl (by simpa using hb) f

end PureVeirTest.RCSprojEx
