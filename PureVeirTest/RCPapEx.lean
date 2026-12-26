import PureVeir
import PureVeirTest.RCScalarEx

/-!
# Partial applications under the counted heap, from the pass

`k a b := return a` (two parameters), and two declarations that build the partial application
`pap k [x]`:

* `g x := let c := pap k [x]; return c`: returns the closure;
* `h x := let c := pap k [x]; let p := Box.mk c; return p`: stores the closure in a constructor.

The pass with counted headers (`#guard`) inserts the counted header store of the closure (and of
the box) after the allocation; `x` is consumed by the closure, `c` by the box. `gSrc_frag`,
`hSrc_frag`: the source bodies have the source judgment `SrcLJ` (the rule `pap`);
`compileDecl_gPS`, `compileDecl_hPS`: the compiled pass outputs are correct under the counted heap
(`compileDecl_cntJ_correct` with the `RCFragJ` derivations from the pass, `rcDecl_fragJ`), for the
runtime context `RP` (the companion symbols `f._clo`, the arities of the program).
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof
open PureVeirTest.RCKnotAdd PureVeirTest.RCJoinEx

namespace PureVeirTest.RCPapEx

def aK : FVarId := ⟨Name.mkNum `_uniq 1100⟩
def bK : FVarId := ⟨Name.mkNum `_uniq 1101⟩
def kN : Name := `PureVeirTest.RCPapEx.k

def kSrc : Decl .impure :=
  { name := kN, levelParams := [], type := .const `tobj [],
    params := #[{ fvarId := aK, binderName := `a, type := .const `tobj [], borrow := false },
      { fvarId := bK, binderName := `b, type := .const `tobj [], borrow := false }],
    value := .code (.return aK), inlineAttr? := none }

def xG : FVarId := ⟨Name.mkNum `_uniq 1110⟩
def cG : FVarId := ⟨Name.mkNum `_uniq 1111⟩
def pG : FVarId := ⟨Name.mkNum `_uniq 1112⟩
def gN : Name := `PureVeirTest.RCPapEx.g
def hN : Name := `PureVeirTest.RCPapEx.h

/-- A constructor with one object field. -/
def ciBox : CtorInfo := { name := `PureVeirTest.RCPapEx.Box.mk, cidx := 0, size := 1, usize := 0, ssize := 0 }

def dPap : LetDecl .impure := mkL cG (.pap kN #[.fvar xG])
def dBox : LetDecl .impure := mkL pG (.ctor ciBox #[.fvar cG])

def gBody : Code .impure := .let dPap (.return cG)
def hBody : Code .impure := .let dPap (.let dBox (.return pG))

def gSrc : Decl .impure := mkD gN xG gBody
def hSrc : Decl .impure := mkD hN xG hBody

def PPA : IProg := IProg.ofDecls [kSrc, gSrc, hSrc]

def CG : RC.Ctx := RC.declCtx PPA gSrc true
def CH : RC.Ctx := RC.declCtx PPA hSrc true

/-- The runtime context: the companion symbols `f._clo`, the arities of `PPA`. -/
def RP : RtCtx :=
  { width := fun _ _ => 0, cloSym := fun f => sym (mangle (nameStr f) ++ "._clo"),
    arity := fun g => (PPA.arity? g).getD 0 }

instance : NoKinds RP := ⟨rfl, rfl⟩

/-- A printed form of a body, with partial applications. -/
partial def showP : Code .impure → String
  | .let d k => s!"let {d.fvarId.name} := {match d.value with
      | .pap f as => s!"pap {f} {as.toList.map fun (a : Arg .impure) => match a with | Arg.fvar x => toString x.name | _ => "?"}"
      | .ctor ci as => s!"ctor {ci.name} {as.toList.map fun (a : Arg .impure) => match a with | Arg.fvar x => toString x.name | _ => "?"}"
      | _ => "other"};\n" ++ showP k
  | .inc x n cc pp k _ => s!"inc {x.name} {n} {cc} {pp};\n" ++ showP k
  | .dec x n cc pp o k _ => s!"dec {x.name} {n} {cc} {pp} {o};\n" ++ showP k
  | .return x => s!"return {x.name}"
  | _ => "other"

/-- The pass's outputs: the counted header stores after the allocations. -/
def gRC : Code .impure := .let dPap (RC.mkInit cG (RC.initWord cloTag 0 (cloObjOff 1)) (.return cG))
def hRC : Code .impure := .let dPap (RC.mkInit cG (RC.initWord cloTag 0 (cloObjOff 1))
  (.let dBox (RC.mkInit pG (RC.initWord ciBox.cidx ciBox.size
    (ctorBytes ciBox.size ciBox.usize ciBox.ssize)) (.return pG))))

#guard (match (RC.rcDecl PPA gSrc true).value with
  | .code b => showP b == showP gRC
  | _ => false)
#guard (match (RC.rcDecl PPA hSrc true).value with
  | .code b => showP b == showP hRC
  | _ => false)

theorem sigK : SigT PPA kN kSrc [.obj, .obj] .obj := ⟨rfl, ⟨_, rfl⟩, rfl, rfl⟩
theorem rp_clo : RP.cloSym kN = sym (mangle (nameStr kN) ++ "._clo") := rfl
theorem rp_ar : RP.arity kN = [RTy.obj, RTy.obj].length := rfl

theorem cg_params_obj : ((declParams gSrc).all fun z => CG.isObj z) = true := by decide +kernel
theorem cg_live : ((RC.live CG gBody).all fun z => (declParams gSrc).contains z) = true := by
  decide +kernel
theorem cg_obj_c : CG.isObj cG = true := by decide +kernel
theorem ch_params_obj : ((declParams hSrc).all fun z => CH.isObj z) = true := by decide +kernel
theorem ch_live : ((RC.live CH hBody).all fun z => (declParams hSrc).contains z) = true := by
  decide +kernel
theorem ch_obj_c : CH.isObj cG = true := by decide +kernel
theorem ch_obj_p : CH.isObj pG = true := by decide +kernel

theorem x_nodup : (declParams (mkD gN xG gBody)).Nodup := by simp [declParams, mkD]
theorem xh_nodup : (declParams (mkD hN xG hBody)).Nodup := by simp [declParams, mkD]

theorem ne_cx : (cG == xG) = false := by decide
theorem ne_xc : (xG == cG) = false := by decide
theorem ne_px : (pG == xG) = false := by decide
theorem ne_xp : (xG == pG) = false := by decide
theorem ne_pc : (pG == cG) = false := by decide
theorem ne_cp : (cG == pG) = false := by decide

variable {c : Veir.CallOracle}

/-- The environment of the one parameter `x`. -/
theorem pe_x (d : Decl .impure) (hd : d.params = (mkD gN xG gBody).params) (k : Nat) :
    (paramEnv d [.obj] k).vars[xG]? = some (nm "x" k, .obj) := by
  simp [paramEnv, hd, mkD, foldVars, Std.HashMap.getElem?_insert]

theorem pe_none (d : Decl .impure) (hd : d.params = (mkD gN xG gBody).params) (k : Nat) {z : FVarId}
    (hz : (xG == z) = false) : (paramEnv d [.obj] k).vars[z]? = none := by
  simp [paramEnv, hd, mkD, foldVars, Std.HashMap.getElem?_insert, hz]

/-- **`g`'s source body has the source judgment** (`SrcLJ` with `pap`), budget `2`, for any
    first-class argument. -/
theorem gSrc_frag {vx : IVal} (hfx : IVal.FirstClass vx) (k : Nat) :
    SrcLJ RP PPA c CG [] (paramEnv gSrc [.obj] k) (bindParams [] (declParams gSrc) [vx]) 2 gBody := by
  have hρx : IEnv.find? (bindParams [] (declParams gSrc) [vx]) xG = some vx := by
    simp [bindParams, declParams, gSrc, mkD, IEnv.find?_cons]
  refine .pap CG [] _ _ [xG] 2 dPap _ kN kSrc [.obj, .obj] .obj #[.fvar xG] [vx] rfl rfl sigK rp_clo
    rp_ar (by decide) rfl (.cons ⟨hρx, hfx⟩ .nil)
    (fun z hz => by simp at hz; subst hz; exact ⟨_, pe_x gSrc rfl k⟩) (by simp)
    (pe_none gSrc rfl k ne_xc) cg_obj_c (by simp) fun r => ?_
  refine .ret CG [] _ _ _ cG r (.pap kN [vx]) (by simp [dPap, mkL]) ?_ trivial
  simp [IEnv.find?_cons, dPap, mkL]

/-- **`h`'s source body has the source judgment** (`SrcLJ` with `pap` and `ctor`), budget `4`. -/
theorem hSrc_frag {vx : IVal} (hfx : IVal.FirstClass vx) (k : Nat) :
    SrcLJ RP PPA c CH [] (paramEnv hSrc [.obj] k) (bindParams [] (declParams hSrc) [vx]) 4 hBody := by
  have hρx : IEnv.find? (bindParams [] (declParams hSrc) [vx]) xG = some vx := by
    simp [bindParams, declParams, hSrc, mkD, IEnv.find?_cons]
  refine .pap CH [] _ _ [xG] 4 dPap _ kN kSrc [.obj, .obj] .obj #[.fvar xG] [vx] rfl rfl sigK rp_clo
    rp_ar (by decide) rfl (.cons ⟨hρx, hfx⟩ .nil)
    (fun z hz => by simp at hz; subst hz; exact ⟨_, pe_x hSrc rfl k⟩) (by simp)
    (pe_none hSrc rfl k ne_xc) ch_obj_c (by simp) fun r => ?_
  have hρc : IEnv.find? ((dPap.fvarId, .pap kN [vx]) :: bindParams [] (declParams hSrc) [vx]) cG =
      some (.pap kN [vx]) := by simp [IEnv.find?_cons, dPap, mkL]
  refine .ctor CH [] _ _ [cG] (4 - 1 - 1) dBox _ ciBox #[.fvar cG] [.pap kN [vx]] rfl rfl rfl
    (.cons ⟨hρc, trivial⟩ .nil) (fun z hz => by simp at hz; subst hz; exact ⟨r, by simp [dPap, mkL]⟩)
    rfl (by decide) (by decide) (by decide) rfl rfl
    (by simp only [dBox, mkL, Std.HashMap.getElem?_insert, ne_cp, Bool.false_eq_true, ite_false]
        exact pe_none hSrc rfl k ne_xp) ch_obj_p
    (by simp) fun r' => ?_
  refine .ret CH [] _ _ _ pG r' (.ctor ciBox [.pap kN [vx]] []) (by simp [ctorEnv, dBox, mkL]) ?_ trivial
  simp [IEnv.find?_cons, dBox, mkL]

/-- The pass's outputs, in the form of `rcDecl_eq`. -/
def gdS : Decl .impure := { gSrc with value := .code (altTail CG (declParams gSrc) gBody) }
def hdS : Decl .impure := { hSrc with value := .code (altTail CH (declParams hSrc) hBody) }

theorem gdS_eq : RC.rcDecl PPA gSrc true = gdS :=
  rcDecl_eq rfl (List.all_eq_true.1 cg_params_obj)
theorem hdS_eq : RC.rcDecl PPA hSrc true = hdS :=
  rcDecl_eq rfl (List.all_eq_true.1 ch_params_obj)

theorem gdS_self : hasSelfTail gdS.name (altTail CG (declParams gSrc) gBody) = false := by
  decide +kernel
theorem hdS_self : hasSelfTail hdS.name (altTail CH (declParams hSrc) hBody) = false := by
  decide +kernel

-- `compileDecl` emits functions for the pass's outputs.
#guard match PureVeir.Compiler.compileDecl PPA {} gdS false with
  | .ok _ => true
  | .error _ => false
#guard match PureVeir.Compiler.compileDecl PPA {} hdS false with
  | .ok _ => true
  | .error _ => false

open Veir in
/-- **The compiled `g` from the pass**: on the address of a first-class `vx` holding one reference,
    the compiled function returns the address of a new closure related to `pap k [vx]` holding one
    reference (the reference of `x` moved into the closure), with the counting invariant. -/
theorem compileDecl_gPS {T : MTy → TypeAttr} {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hinc : ∀ args m, c (sym "pg_inc") args m = runFuncCFG T c (fi + 4) incFnLit args m)
    (hdec : ∀ args m, c (sym "pg_dec") args m = runFuncCFG T c (fi + 6) decFnLit args m)
    (hfree : ∀ args m, c (sym "pg_free") args m = pgFreeModel args m)
    (hcall : ∀ a m, c (sym "pg_alloc") a m = pgAlloc a m)
    {N : Bool} {ms ms' : PureVeir.Compiler.ModState} {fn : MFunc}
    (hc : PureVeir.Compiler.compileDecl PPA ms gdS N = .ok (fn, ms')) (hN : N = false)
    {vx : IVal} (hfx : IVal.FirstClass vx) {U : List CEnt} {Tx : List Nat}
    {as : List Nat} (hlenA : as.length = 1) (has : ∀ a ∈ as, a < 2 ^ 64) {m m₀ : MemoryState}
    {D : List Nat} {G : List CEnt} (hv : CountViewD (U.map CEnt.a) D m₀ m) (hinv : HeapInv m₀)
    (hgl : GlobalsOK m₀)
    (hrel : ∀ j (h1 : j < [vx].length) (h2 : j < as.length), RObj RP m₀ [vx][j] as[j])
    (hch : CHeap U m G (as ++ Tx)) (hcl : CClosed G (as ++ Tx)) {Bk : Nat}
    (hb : total G (as ++ Tx) + (2 + Bk) < 2 ^ 32) (f : Nat) :
    OkOrFail (runFuncCFG T c f fn (as.map fun a => RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩)).toArray m)
      fun r => ∃ w, (∃ kf, evalCode PPA kf (bindParams [] (declParams gSrc) [vx])
          (altTail CG (declParams gSrc) gBody) = .ok w) ∧
        ∃ rv, r.2 = #[rv] ∧ CntPostE RP m₀ Tx Bk w rv r.1 :=
  compileDecl_cntJ_correct (B := 2) hT8 hT hT16 hT64 hTp fi hinc hdec hfree hcall (d := gdS) rfl
    (tys := [.obj]) rfl (by simp) rfl gdS_self x_nodup hc hN
    (fun k => rcDecl_fragJ (P := PPA) (d := gSrc) (b := gBody) rfl (by simp) x_nodup
      (List.all_eq_true.1 cg_params_obj)
      (fun z hz => List.contains_iff_mem.1 (List.all_eq_true.1 cg_live z hz)) (gSrc_frag hfx k))
    rfl hlenA has hv hinv hgl hrel hch hcl hb f

open Veir in
/-- **The compiled `h` from the pass**: the new closure is stored in a new box; the compiled
    function returns the box's address, related to `Box.mk (pap k [vx])`, holding one reference
    (the closure's reference moved into the box), with the counting invariant. -/
theorem compileDecl_hPS {T : MTy → TypeAttr} {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hinc : ∀ args m, c (sym "pg_inc") args m = runFuncCFG T c (fi + 4) incFnLit args m)
    (hdec : ∀ args m, c (sym "pg_dec") args m = runFuncCFG T c (fi + 6) decFnLit args m)
    (hfree : ∀ args m, c (sym "pg_free") args m = pgFreeModel args m)
    (hcall : ∀ a m, c (sym "pg_alloc") a m = pgAlloc a m)
    {N : Bool} {ms ms' : PureVeir.Compiler.ModState} {fn : MFunc}
    (hc : PureVeir.Compiler.compileDecl PPA ms hdS N = .ok (fn, ms')) (hN : N = false)
    {vx : IVal} (hfx : IVal.FirstClass vx) {U : List CEnt} {Tx : List Nat}
    {as : List Nat} (hlenA : as.length = 1) (has : ∀ a ∈ as, a < 2 ^ 64) {m m₀ : MemoryState}
    {D : List Nat} {G : List CEnt} (hv : CountViewD (U.map CEnt.a) D m₀ m) (hinv : HeapInv m₀)
    (hgl : GlobalsOK m₀)
    (hrel : ∀ j (h1 : j < [vx].length) (h2 : j < as.length), RObj RP m₀ [vx][j] as[j])
    (hch : CHeap U m G (as ++ Tx)) (hcl : CClosed G (as ++ Tx)) {Bk : Nat}
    (hb : total G (as ++ Tx) + (4 + Bk) < 2 ^ 32) (f : Nat) :
    OkOrFail (runFuncCFG T c f fn (as.map fun a => RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩)).toArray m)
      fun r => ∃ w, (∃ kf, evalCode PPA kf (bindParams [] (declParams hSrc) [vx])
          (altTail CH (declParams hSrc) hBody) = .ok w) ∧
        ∃ rv, r.2 = #[rv] ∧ CntPostE RP m₀ Tx Bk w rv r.1 :=
  compileDecl_cntJ_correct (B := 4) hT8 hT hT16 hT64 hTp fi hinc hdec hfree hcall (d := hdS) rfl
    (tys := [.obj]) rfl (by simp) rfl hdS_self xh_nodup hc hN
    (fun k => rcDecl_fragJ (P := PPA) (d := hSrc) (b := hBody) rfl (by simp) xh_nodup
      (List.all_eq_true.1 ch_params_obj)
      (fun z hz => List.contains_iff_mem.1 (List.all_eq_true.1 ch_live z hz)) (hSrc_frag hfx k))
    rfl hlenA has hv hinv hgl hrel hch hcl hb f

end PureVeirTest.RCPapEx
