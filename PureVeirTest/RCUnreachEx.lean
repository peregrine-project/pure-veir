import PureVeir
import PureVeirTest.RCScalarEx

/-!
# A dead alternative under the counted heap

`u x y := cases x | zero => return y | _ => unreachable` on unary naturals: the default alternative
is `unreach` (as Lean emits for impossible cases). The pass with counted headers decrements the dead
parameters in each alternative, also before `unreach` (`#guard`). The `cases` rules need no
derivation for an alternative that is decrements then `unreach` (`deadTail`; its blocks have the
shape a triple with a false precondition needs, `ctripleJ_deadTail`). `srcU_frag`: the source
judgment for `x = zero`; `compileDecl_uSS`: the compiled pass output is correct under the counted
heap, the `RCFragJ` derivation from the pass (`rcDecl_fragJ`).
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof
open PureVeirTest.RCKnotAdd PureVeirTest.RCJoinEx

namespace PureVeirTest.RCUnreachEx

def csSrc : Cases .impure :=
  .mk `tobj (.const `tobj []) xV #[.ctorAlt ciZ (.return yV) rfl, .default (.unreach (.const `tobj []))]

def bodySrc : Code .impure := .cases csSrc

def pN : Name := `PureVeirTest.RCUnreachEx.u

def pSrc : Decl .impure :=
  { name := pN, levelParams := [], type := .const `tobj [], params := addRC.params,
    value := .code bodySrc, inlineAttr? := none }

def PPS : IProg := IProg.ofDecls [pSrc]

def CP : RC.Ctx := RC.declCtx PPS pSrc true

/-- The alternatives after the pass. -/
def altZ : Code .impure := .dec xV 1 true false none (.return yV) rfl
def altD : Code .impure :=
  .dec xV 1 true false none (.dec yV 1 true false none (.unreach (.const `tobj [])) rfl) rfl

-- The pass with counted headers decrements the dead parameters, also before `unreach`.
#guard (match (RC.rcDecl PPS pSrc true).value with
  | .code c => showJ c == showJ (.cases (.mk `tobj (.const `tobj []) xV
      #[.ctorAlt ciZ altZ rfl, .default altD]))
  | _ => false)

variable {R : RtCtx} [NoKinds R] {c : Veir.CallOracle} {Tx : List Nat}

theorem cp_params_obj : ((declParams pSrc).all fun z => CP.isObj z) = true := by decide +kernel
theorem cp_live : ((RC.live CP bodySrc).all fun z => (declParams pSrc).contains z) = true := by
  decide +kernel

theorem src_tags : ∀ (j k : Nat), (csSrc.alts[j]?.bind ctorTag?) = some k → k < 2 ^ 64 := by
  intro j k h
  change ((#[.ctorAlt ciZ (.return yV) rfl, .default (.unreach (.const `tobj []))] :
    Array (Alt .impure))[j]?.bind ctorTag?) = some k at h
  rcases j with _ | _ | j
  · simp [ctorTag?, ciZ] at h; omega
  · simp [ctorTag?] at h
  · simp at h

/-- **The source body has the source judgment** for `x = zero` and any first-class `y`, budget
    `0`; the default alternative (`unreach`) needs no derivation. -/
theorem srcU_frag {vy : IVal} (hfy : IVal.FirstClass vy) (k : Nat) :
    SrcLJ R PPS c CP [] (paramEnv pSrc [.obj, .obj] k)
      (bindParams [] (declParams pSrc) [.ctor ciZ [] [], vy]) 0 bodySrc := by
  have hM : (paramEnv pSrc [.obj, .obj] k).vars =
      ((∅ : Std.HashMap FVarId (String × RTy)).insert xV (nm "x" k, .obj)).insert yV
        (nm "x" (k + 1), .obj) := rfl
  have hex : (paramEnv pSrc [.obj, .obj] k).vars[xV]? = some (nm "x" k, .obj) := by
    rw [hM, Std.HashMap.getElem?_insert, Std.HashMap.getElem?_insert, ne_yx]; simp
  have hey : (paramEnv pSrc [.obj, .obj] k).vars[yV]? = some (nm "x" (k + 1), .obj) := by
    rw [hM, Std.HashMap.getElem?_insert]; simp
  have hρx : IEnv.find? (bindParams [] (declParams pSrc) [.ctor ciZ [] [], vy]) xV =
      some (.ctor ciZ [] []) := by
    simp [bindParams, declParams, pSrc, addRC, IEnv.find?_cons, ne_yx]
  have hρy : IEnv.find? (bindParams [] (declParams pSrc) [.ctor ciZ [] [], vy]) yV = some vy := by
    simp [bindParams, declParams, pSrc, addRC, IEnv.find?_cons]
  have hry : SrcLJ R PPS c CP [] (paramEnv pSrc [.obj, .obj] k)
      (bindParams [] (declParams pSrc) [.ctor ciZ [] [], vy]) 0 (.return yV) :=
    .ret _ _ _ _ 0 yV _ vy hey hρy hfy
  refine .cases CP [] _ _ 0 csSrc (nm "x" k) ciZ [] [] (.return yV)
    (fun _ => bindParams [] (declParams pSrc) [.ctor ciZ [] [], vy]) (fun _ => 0) (fun _ => [])
    hex hρx src_tags rfl hry ?_
  intro j hj hdt
  rcases j with _ | _ | j
  · exact hry
  · have e : csSrc.alts[0 + 1].getCode = .unreach (.const `tobj []) := rfl
    rw [e] at hdt; cases hdt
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
/-- **The compiled pass output with a dead alternative, from the pass**: on the address of
    `zero` and the address of a first-class `vy`, each holding one reference, the compiled function returns an address related to the λpure result holding one
    reference, with the counting invariant. The `RCFragJ` derivation is `rcDecl_fragJ` of the
    source judgment `srcU_frag`; `compileDecl`'s success is the hypothesis `hc` (checked above). -/
theorem compileDecl_uSS {T : MTy → TypeAttr} {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hinc : ∀ args m, c (sym "pg_inc") args m = runFuncCFG T c (fi + 4) incFnLit args m)
    (hdec : ∀ args m, c (sym "pg_dec") args m = runFuncCFG T c (fi + 6) decFnLit args m)
    (hfree : ∀ args m, c (sym "pg_free") args m = pgFreeModel args m)
    (hcall : ∀ a m, c (sym "pg_alloc") a m = pgAlloc a m)
    {N : Bool} {ms ms' : PureVeir.Compiler.ModState} {fn : MFunc}
    (hc : PureVeir.Compiler.compileDecl PPS ms pdS N = .ok (fn, ms')) (hN : N = false)
    {vy : IVal} (hfy : IVal.FirstClass vy) {U : List CEnt}
    {as : List Nat} (hlenA : as.length = 2) (has : ∀ a ∈ as, a < 2 ^ 64) {m m₀ : MemoryState}
    {D : List Nat} {G : List CEnt} (hv : CountViewD (U.map CEnt.a) D m₀ m) (hinv : HeapInv m₀)
    (hgl : GlobalsOK m₀)
    (hrel : ∀ j (h1 : j < [IVal.ctor ciZ [] [], vy].length) (h2 : j < as.length),
      RObj R m₀ [IVal.ctor ciZ [] [], vy][j] as[j])
    (hch : CHeap U m G (as ++ Tx)) (hcl : CClosed G (as ++ Tx)) {Bk : Nat}
    (hb : total G (as ++ Tx) + Bk < 2 ^ 32) (f : Nat) :
    OkOrFail (runFuncCFG T c f fn (as.map fun a => RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩)).toArray m)
      fun r => ∃ w, (∃ kf, evalCode PPS kf (bindParams [] (declParams pSrc) [.ctor ciZ [] [], vy])
          (altTail CP (declParams pSrc) bodySrc) = .ok w) ∧
        ∃ rv, r.2 = #[rv] ∧ CntPostE R m₀ Tx Bk w rv r.1 :=
  compileDecl_cntJ_correct (B := 0) hT8 hT hT16 hT64 hTp fi hinc hdec hfree hcall (d := pdS) rfl
    (tys := [.obj, .obj]) rfl (by simp) rfl pdS_self fRC_nodup hc hN
    (fun k => rcDecl_fragJ (P := PPS) (d := pSrc) (b := bodySrc) rfl (by simp) fRC_nodup
      (List.all_eq_true.1 cp_params_obj)
      (fun z hz => List.contains_iff_mem.1 (List.all_eq_true.1 cp_live z hz)) (srcU_frag hfy k))
    rfl hlenA has hv hinv hgl hrel hch hcl (by simpa using hb) f

open Veir in
/-- **`compileDecl_uSS` on every memory for boxed inputs**: with `x = y = zero` (boxed, no counted
    object: `U = G = []`, the view is the memory itself, budget `0`), the hypotheses left are
    `HeapInv m`, the success of `compileDecl` and the oracle's runtime functions. -/
theorem compileDecl_uSS_z {T : MTy → TypeAttr} {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hinc : ∀ args m, c (sym "pg_inc") args m = runFuncCFG T c (fi + 4) incFnLit args m)
    (hdec : ∀ args m, c (sym "pg_dec") args m = runFuncCFG T c (fi + 6) decFnLit args m)
    (hfree : ∀ args m, c (sym "pg_free") args m = pgFreeModel args m)
    (hcall : ∀ a m, c (sym "pg_alloc") a m = pgAlloc a m)
    {N : Bool} {ms ms' : PureVeir.Compiler.ModState} {fn : MFunc}
    (hc : PureVeir.Compiler.compileDecl PPS ms pdS N = .ok (fn, ms')) (hN : N = false)
    {m : MemoryState} (hinv : HeapInv m) (hgl : GlobalsOK m) (f' : Nat) :
    OkOrFail (runFuncCFG T c f' fn
        ([boxWord 0, boxWord 0].map fun a => RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩)).toArray m)
      fun r => ∃ w, (∃ kf, evalCode PPS kf (bindParams [] (declParams pSrc)
          [.ctor ciZ [] [], .ctor ciZ [] []]) (altTail CP (declParams pSrc) bodySrc) = .ok w) ∧
        ∃ rv, r.2 = #[rv] ∧ CntPostE R m [] 0 w rv r.1 := by
  have hv : CountViewD (([] : List CEnt).map CEnt.a) [] m m :=
    ⟨rfl, fun i h => by simp [killIf], rfl, fun _ _ _ => rfl⟩
  have hz : RObj R m (.ctor ciZ [] []) (boxWord 0) :=
    RObj_ctorN.mpr (.inl ⟨rfl, rfl, rfl, rfl, rfl, by decide, rfl⟩)
  have hrel : ∀ j (h1 : j < [IVal.ctor ciZ [] [], IVal.ctor ciZ [] []].length)
      (h2 : j < [boxWord 0, boxWord 0].length),
      RObj R m [IVal.ctor ciZ [] [], IVal.ctor ciZ [] []][j] [boxWord 0, boxWord 0][j] := by
    intro j h1 _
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
  exact compileDecl_uSS (Tx := []) (vy := .ctor ciZ [] []) hT8 hT hT16 hT64 hTp fi hinc hdec hfree hcall hc hN
    trivial rfl
    (fun a ha => by simp [boxWord] at ha; rcases ha with rfl | rfl <;> decide) hv hinv hgl hrel hch hcl
    (by simp [total]) f'

end PureVeirTest.RCUnreachEx
