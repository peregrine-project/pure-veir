import PureVeir
import PureVeirTest.RCJoinEx

/-!
# A scalar under the counted heap

`h x y := let b : UInt8 := 1; cases b | false => return y | true => return x`: a scalar binder (not
a reference) and a `cases` on a scalar. The pass with counted headers decrements the dead object
parameter in each alternative (`#guard`); `hS_frag`: the body after the pass is in `RCFragJ` with
the scalar rules `slit` and `scases`; `compileDecl_hS`: the compiled function is correct under
the counted heap.
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof
open PureVeirTest.RCKnotAdd PureVeirTest.RCJoinEx

namespace PureVeirTest.RCScalarEx

def bV : FVarId := ⟨Name.mkNum `_uniq 960⟩

def dB : LetDecl .impure :=
  { fvarId := bV, binderName := `b, type := .const `UInt8 [], value := .lit (.uint8 1) }

def hN : Name := `PureVeirTest.RCScalarEx.h

def bodySrc : Code .impure :=
  .let dB (.cases (.mk `UInt8 (.const `UInt8 []) bV
    #[.ctorAlt ciF (.return yV) rfl, .ctorAlt ciT (.return xV) rfl]))

def hSrc : Decl .impure :=
  { name := hN, levelParams := [], type := .const `tobj [], params := addRC.params,
    value := .code bodySrc, inlineAttr? := none }

/-- The alternatives after the pass. -/
def altF : Code .impure := .dec xV 1 true false none (.return yV) rfl
def altT : Code .impure := .dec yV 1 true false none (.return xV) rfl

def csRC : Cases .impure := .mk `UInt8 (.const `UInt8 []) bV #[.ctorAlt ciF altF rfl, .ctorAlt ciT altT rfl]

def bodyRC : Code .impure := .let dB (.cases csRC)

def hRC : Decl .impure := { hSrc with value := .code bodyRC }

def PH : IProg := IProg.ofDecls [hRC]

-- The pass with counted headers turns the source into `bodyRC` (same printed body).
#guard (match (RC.rcDecl (IProg.ofDecls [hSrc]) hSrc true).value with
  | .code (.let d c) => d.fvarId == bV && showJ c == showJ (.cases csRC)
  | _ => false)

theorem ne_by : (bV == yV) = false := by decide
theorem ne_bx : (bV == xV) = false := by decide

variable {R : RtCtx} [NoKinds R] {c : Veir.CallOracle} {Tx : List Nat}

theorem csRC_tags : ∀ (j k : Nat), (csRC.alts[j]?.bind ctorTag?) = some k → k < 2 ^ 8 := by
  intro j k h
  change ((#[.ctorAlt ciF altF rfl, .ctorAlt ciT altT rfl] : Array (Alt .impure))[j]?.bind ctorTag?)
    = some k at h
  rcases j with _ | _ | j
  · simp [ctorTag?, ciF] at h; omega
  · simp [ctorTag?, ciT] at h; omega
  · simp at h

/-- **The body after the pass is in `RCFragJ`**, for every pair of first-class inputs. -/
theorem hS_frag {vx vy : IVal} (hfx : IVal.FirstClass vx) (hfy : IVal.FirstClass vy) (k B : Nat) :
    RCFragJ R PH c Tx [] (paramEnv hRC [.obj, .obj] k) (bindParams [] (declParams hRC) [vx, vy])
      (declParams hRC) [] B bodyRC := by
  have hM : (paramEnv hRC [.obj, .obj] k).vars =
      ((∅ : Std.HashMap FVarId (String × RTy)).insert xV (nm "x" k, .obj)).insert yV
        (nm "x" (k + 1), .obj) := rfl
  have hex : (paramEnv hRC [.obj, .obj] k).vars[xV]? = some (nm "x" k, .obj) := by
    rw [hM, Std.HashMap.getElem?_insert, Std.HashMap.getElem?_insert, ne_yx]; simp
  have hey : (paramEnv hRC [.obj, .obj] k).vars[yV]? = some (nm "x" (k + 1), .obj) := by
    rw [hM, Std.HashMap.getElem?_insert]; simp
  have hρx : IEnv.find? (bindParams [] (declParams hRC) [vx, vy]) xV = some vx := by
    simp [bindParams, declParams, hRC, hSrc, addRC, IEnv.find?_cons, ne_yx]
  have hρy : IEnv.find? (bindParams [] (declParams hRC) [vx, vy]) yV = some vy := by
    simp [bindParams, declParams, hRC, hSrc, addRC, IEnv.find?_cons]
  have hO : declParams hRC = [xV, yV] := rfl
  rw [hO]
  refine .slit [] _ _ [xV, yV] [] B dB _ (.uint8 1) 1 8 rfl rfl rfl (by simp [dB, bV, xV, yV])
    (by simp) fun r => ?_
  -- the environment after the scalar binder
  have hexB : ({ paramEnv hRC [.obj, .obj] k with
      vars := (paramEnv hRC [.obj, .obj] k).vars.insert dB.fvarId (r, .u 8) } :
      PureVeir.Compiler.Env).vars[xV]? = some (nm "x" k, .obj) := by
    simp [dB, Std.HashMap.getElem?_insert, ne_bx, hex]
  have heyB : ({ paramEnv hRC [.obj, .obj] k with
      vars := (paramEnv hRC [.obj, .obj] k).vars.insert dB.fvarId (r, .u 8) } :
      PureVeir.Compiler.Env).vars[yV]? = some (nm "x" (k + 1), .obj) := by
    simp [dB, Std.HashMap.getElem?_insert, ne_by, hey]
  have hebB : ({ paramEnv hRC [.obj, .obj] k with
      vars := (paramEnv hRC [.obj, .obj] k).vars.insert dB.fvarId (r, .u 8) } :
      PureVeir.Compiler.Env).vars[bV]? = some (r, .u 8) := by
    simp [dB]
  have hρb : IEnv.find? ((dB.fvarId, .num 1) :: bindParams [] [xV, yV] [vx, vy]) bV = some (.num 1) := by
    rw [IEnv.find?_cons]; simp [dB]
  have hρxB : IEnv.find? ((dB.fvarId, .num 1) :: bindParams [] [xV, yV] [vx, vy]) xV = some vx := by
    rw [IEnv.find?_cons]; simp only [dB, ne_bx, Bool.false_eq_true, ite_false]; exact hρx
  have hρyB : IEnv.find? ((dB.fvarId, .num 1) :: bindParams [] [xV, yV] [vx, vy]) yV = some vy := by
    rw [IEnv.find?_cons]; simp only [dB, ne_by, Bool.false_eq_true, ite_false]; exact hρy
  have hF : RCFragJ R PH c Tx [] { paramEnv hRC [.obj, .obj] k with
      vars := (paramEnv hRC [.obj, .obj] k).vars.insert dB.fvarId (r, .u 8) }
      ((dB.fvarId, .num 1) :: bindParams [] [xV, yV] [vx, vy]) [xV, yV] [] B altF :=
    .dec _ _ _ [yV] [] [] B xV 1 true false none _ rfl _ hexB (fun _ h => by cases h)
      (.ret _ _ _ [] _ yV _ vy heyB hρyB hfy)
  have hT : RCFragJ R PH c Tx [] { paramEnv hRC [.obj, .obj] k with
      vars := (paramEnv hRC [.obj, .obj] k).vars.insert dB.fvarId (r, .u 8) }
      ((dB.fvarId, .num 1) :: bindParams [] [xV, yV] [vx, vy]) [xV, yV] [] B altT :=
    .perm _ _ _ _ [yV, xV] [] B _ (List.Perm.swap _ _ _)
      (.dec _ _ _ [xV] [] [] B yV 1 true false none _ rfl _ heyB (fun _ h => by cases h)
        (.ret _ _ _ [] _ xV _ vx hexB hρxB hfx))
  refine .scases _ _ _ [xV, yV] [] B csRC r 8 1 altT
    (fun _ => (dB.fvarId, .num 1) :: bindParams [] [xV, yV] [vx, vy]) (fun _ => [xV, yV]) (fun _ => []) (fun _ => B) (fun _ => [])
    hebB hρb csRC_tags rfl hT ?_
  intro j hj _
  rcases j with _ | _ | j
  · exact hF
  · exact hT
  · have : j + 1 + 1 < 2 := hj
    omega

theorem hRC_self : hasSelfTail hRC.name bodyRC = false := by decide +kernel

-- `compileDecl` emits a function for `hRC`.
#guard match PureVeir.Compiler.compileDecl PH {} hRC false with
  | .ok _ => true
  | .error _ => false

open Veir in
/-- **The compiled function with a scalar binder and a `cases` on it, under the counted heap**:
    on two addresses each holding one reference, it returns an address related to the λpure
    result holding one reference, with the counting invariant (`compileDecl_cntJ_correct` with
    `hS_frag`; `compileDecl`'s success is the hypothesis `hc`, checked above). -/
theorem compileDecl_hS {T : MTy → TypeAttr} {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hinc : ∀ args m, c (sym "pg_inc") args m = runFuncCFG T c (fi + 4) incFnLit args m)
    (hdec : ∀ args m, c (sym "pg_dec") args m = runFuncCFG T c (fi + 6) decFnLit args m)
    (hfree : ∀ args m, c (sym "pg_free") args m = pgFreeModel args m)
    (hcall : ∀ a m, c (sym "pg_alloc") a m = pgAlloc a m)
    {N : Bool} {ms ms' : PureVeir.Compiler.ModState} {fn : MFunc}
    (hc : PureVeir.Compiler.compileDecl PH ms hRC N = .ok (fn, ms')) (hN : N = false)
    {vx vy : IVal} (hfx : IVal.FirstClass vx) (hfy : IVal.FirstClass vy) {U : List CEnt}
    {as : List Nat} (hlenA : as.length = 2) (has : ∀ a ∈ as, a < 2 ^ 64) {m m₀ : MemoryState}
    {D : List Nat} {G : List CEnt} (hv : CountViewD (U.map CEnt.a) D m₀ m) (hinv : HeapInv m₀)
    (hgl : GlobalsOK m₀)
    (hrel : ∀ j (h1 : j < [vx, vy].length) (h2 : j < as.length), RObj R m₀ [vx, vy][j] as[j])
    (hch : CHeap U m G (as ++ Tx)) (hcl : CClosed G (as ++ Tx)) {Bk : Nat}
    (hb : total G (as ++ Tx) + Bk < 2 ^ 32) (f : Nat) :
    OkOrFail (runFuncCFG T c f fn (as.map fun a => RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩)).toArray m)
      fun r => ∃ w, (∃ kf, evalCode PH kf (bindParams [] (declParams hRC) [vx, vy]) bodyRC = .ok w) ∧
        ∃ rv, r.2 = #[rv] ∧ CntPostE R m₀ Tx Bk w rv r.1 :=
  compileDecl_cntJ_correct (B := 0) hT8 hT hT16 hT64 hTp fi hinc hdec hfree hcall rfl (tys := [.obj, .obj]) rfl
    (by simp) rfl hRC_self fRC_nodup hc hN (fun k => hS_frag hfx hfy k 0) rfl hlenA has hv hinv hgl hrel hch hcl
    (by simpa using hb) f

/-! ## The same, derived from the pass -/

def PHS : IProg := IProg.ofDecls [hSrc]

def CH : RC.Ctx := RC.declCtx PHS hSrc true

theorem ch_obj_b : CH.isObj bV = false := by decide +kernel
theorem ch_params_obj : ((declParams hSrc).all fun z => CH.isObj z) = true := by decide +kernel
theorem ch_live : ((RC.live CH bodySrc).all fun z => (declParams hSrc).contains z) = true := by
  decide +kernel

theorem src_tags : ∀ (j k : Nat), ((#[.ctorAlt ciF (.return yV) rfl, .ctorAlt ciT (.return xV) rfl] :
    Array (Alt .impure))[j]?.bind ctorTag?) = some k → k < 2 ^ 8 := by
  intro j k h
  rcases j with _ | _ | j
  · simp [ctorTag?, ciF] at h; omega
  · simp [ctorTag?, ciT] at h; omega
  · simp at h

/-- **The source body has the source judgment** (`SrcLJ` with the scalar rules), budget `0`. -/
theorem srcS_frag {vx vy : IVal} (hfx : IVal.FirstClass vx) (hfy : IVal.FirstClass vy) (k : Nat) :
    SrcLJ R PH c CH [] (paramEnv hSrc [.obj, .obj] k) (bindParams [] (declParams hSrc) [vx, vy]) 0
      bodySrc := by
  have hM : (paramEnv hSrc [.obj, .obj] k).vars =
      ((∅ : Std.HashMap FVarId (String × RTy)).insert xV (nm "x" k, .obj)).insert yV
        (nm "x" (k + 1), .obj) := rfl
  have hex : (paramEnv hSrc [.obj, .obj] k).vars[xV]? = some (nm "x" k, .obj) := by
    rw [hM, Std.HashMap.getElem?_insert, Std.HashMap.getElem?_insert, ne_yx]; simp
  have hey : (paramEnv hSrc [.obj, .obj] k).vars[yV]? = some (nm "x" (k + 1), .obj) := by
    rw [hM, Std.HashMap.getElem?_insert]; simp
  have heb : (paramEnv hSrc [.obj, .obj] k).vars[bV]? = none := by
    rw [hM]
    have h1 : (xV == bV) = false := by decide
    have h2 : (yV == bV) = false := by decide
    simp [Std.HashMap.getElem?_insert, h1, h2]
  have hρx : IEnv.find? (bindParams [] (declParams hSrc) [vx, vy]) xV = some vx := by
    simp [bindParams, declParams, hSrc, addRC, IEnv.find?_cons, ne_yx]
  have hρy : IEnv.find? (bindParams [] (declParams hSrc) [vx, vy]) yV = some vy := by
    simp [bindParams, declParams, hSrc, addRC, IEnv.find?_cons]
  refine .slit CH [] _ _ 0 dB _ (.uint8 1) 1 8 rfl rfl rfl heb ch_obj_b fun r => ?_
  have hexB : ({ paramEnv hSrc [.obj, .obj] k with
      vars := (paramEnv hSrc [.obj, .obj] k).vars.insert dB.fvarId (r, .u 8) } :
      PureVeir.Compiler.Env).vars[xV]? = some (nm "x" k, .obj) := by
    simp [dB, Std.HashMap.getElem?_insert, ne_bx, hex]
  have heyB : ({ paramEnv hSrc [.obj, .obj] k with
      vars := (paramEnv hSrc [.obj, .obj] k).vars.insert dB.fvarId (r, .u 8) } :
      PureVeir.Compiler.Env).vars[yV]? = some (nm "x" (k + 1), .obj) := by
    simp [dB, Std.HashMap.getElem?_insert, ne_by, hey]
  have hebB : ({ paramEnv hSrc [.obj, .obj] k with
      vars := (paramEnv hSrc [.obj, .obj] k).vars.insert dB.fvarId (r, .u 8) } :
      PureVeir.Compiler.Env).vars[bV]? = some (r, .u 8) := by
    simp [dB]
  have hρb : IEnv.find? ((dB.fvarId, .num 1) :: bindParams [] (declParams hSrc) [vx, vy]) bV = some (.num 1) := by
    rw [IEnv.find?_cons]; simp [dB]
  have hρxB : IEnv.find? ((dB.fvarId, .num 1) :: bindParams [] (declParams hSrc) [vx, vy]) xV = some vx := by
    rw [IEnv.find?_cons]; simp only [dB, ne_bx, Bool.false_eq_true, ite_false]; exact hρx
  have hρyB : IEnv.find? ((dB.fvarId, .num 1) :: bindParams [] (declParams hSrc) [vx, vy]) yV = some vy := by
    rw [IEnv.find?_cons]; simp only [dB, ne_by, Bool.false_eq_true, ite_false]; exact hρy
  refine .scases CH [] _ _ 0 (.mk `UInt8 (.const `UInt8 []) bV
      #[.ctorAlt ciF (.return yV) rfl, .ctorAlt ciT (.return xV) rfl]) r 8 1 (.return xV)
    (fun _ => (dB.fvarId, .num 1) :: bindParams [] (declParams hSrc) [vx, vy]) (fun _ => 0) (fun _ => [])
    hebB hρb src_tags rfl (.ret _ _ _ _ 0 xV _ vx hexB hρxB hfx) ?_
  intro j hj _
  rcases j with _ | _ | j
  · exact .ret _ _ _ _ 0 yV _ vy heyB hρyB hfy
  · exact .ret _ _ _ _ 0 xV _ vx hexB hρxB hfx
  · have : j + 1 + 1 < 2 := hj
    omega

/-- The pass's output, in the form of `rcDecl_eq`. -/
def hdS : Decl .impure := { hSrc with value := .code (altTail CH (declParams hSrc) bodySrc) }

theorem hdS_eq : RC.rcDecl PHS hSrc true = hdS :=
  rcDecl_eq rfl (List.all_eq_true.1 ch_params_obj)

theorem hdS_self : hasSelfTail hdS.name (altTail CH (declParams hSrc) bodySrc) = false := by
  decide +kernel

open Veir in
/-- **The compiled pass output with a scalar, from the pass**: as `compileDecl_hS`, with the
    `RCFragJ` derivation given by `rcDecl_fragJ` from the source judgment `srcS_frag`. -/
theorem compileDecl_hSS {T : MTy → TypeAttr} {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hinc : ∀ args m, c (sym "pg_inc") args m = runFuncCFG T c (fi + 4) incFnLit args m)
    (hdec : ∀ args m, c (sym "pg_dec") args m = runFuncCFG T c (fi + 6) decFnLit args m)
    (hfree : ∀ args m, c (sym "pg_free") args m = pgFreeModel args m)
    (hcall : ∀ a m, c (sym "pg_alloc") a m = pgAlloc a m)
    {N : Bool} {ms ms' : PureVeir.Compiler.ModState} {fn : MFunc}
    (hc : PureVeir.Compiler.compileDecl PH ms hdS N = .ok (fn, ms')) (hN : N = false)
    {vx vy : IVal} (hfx : IVal.FirstClass vx) (hfy : IVal.FirstClass vy) {U : List CEnt}
    {as : List Nat} (hlenA : as.length = 2) (has : ∀ a ∈ as, a < 2 ^ 64) {m m₀ : MemoryState}
    {D : List Nat} {G : List CEnt} (hv : CountViewD (U.map CEnt.a) D m₀ m) (hinv : HeapInv m₀)
    (hgl : GlobalsOK m₀)
    (hrel : ∀ j (h1 : j < [vx, vy].length) (h2 : j < as.length), RObj R m₀ [vx, vy][j] as[j])
    (hch : CHeap U m G (as ++ Tx)) (hcl : CClosed G (as ++ Tx)) {Bk : Nat}
    (hb : total G (as ++ Tx) + Bk < 2 ^ 32) (f : Nat) :
    OkOrFail (runFuncCFG T c f fn (as.map fun a => RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩)).toArray m)
      fun r => ∃ w, (∃ kf, evalCode PH kf (bindParams [] (declParams hSrc) [vx, vy])
          (altTail CH (declParams hSrc) bodySrc) = .ok w) ∧
        ∃ rv, r.2 = #[rv] ∧ CntPostE R m₀ Tx Bk w rv r.1 :=
  compileDecl_cntJ_correct (B := 0) hT8 hT hT16 hT64 hTp fi hinc hdec hfree hcall (d := hdS) rfl
    (tys := [.obj, .obj]) rfl (by simp) rfl hdS_self fRC_nodup hc hN
    (fun k => rcDecl_fragJ (P := PHS) (d := hSrc) (b := bodySrc) rfl (by simp) fRC_nodup
      (List.all_eq_true.1 ch_params_obj)
      (fun z hz => List.contains_iff_mem.1 (List.all_eq_true.1 ch_live z hz)) (srcS_frag hfx hfy k))
    rfl hlenA has hv hinv hgl hrel hch hcl (by simpa using hb) f

end PureVeirTest.RCScalarEx
